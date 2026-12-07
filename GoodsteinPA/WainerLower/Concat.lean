/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
module

public import GoodsteinPA.WainerLower.InternalFund
import Aesop.Main
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Concatenation of internal `ONote` codes

`icat b x` appends the Cantor-normal-form term list of `x` after that of `b`, **without merging**:
`icat 0 x = x`, `icat (oadd e k r) x = oadd e k (icat r x)`.  This is not ordinal addition (no
absorption, no coefficient merging), only list concatenation.  Its one job is the
**fundamental-sequence transport** `ifd_icat`: for `x ≠ 0` the fundamental sequence of `icat b x`
is the fundamental sequence of `x` with the prefix `b` put back in front.  That is exactly what
Gentzen's jump along fundamental sequences consumes (`GoodsteinPA.WainerLower.Jump`).
-/

open scoped FFL.FirstOrder.Bounding

set_option autoImplicit false

namespace GoodsteinPA.WainerLower

open Classical
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding.HierarchySymbol

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Table step of `icat · x` at code `c`. -/
noncomputable def catNext (x c s : V) : V :=
  if c = 0 then x else ocOadd (ocExp c) (ocCoeff c) (znth s (ocTail c))

def _root_.FFL.FirstOrder.Arithmetic.catNextDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “y x c s.
    (c = 0 ∧ y = x)
  ∨ (c ≠ 0 ∧ ∃ e, !ocExpDef e c ∧ ∃ k, !ocCoeffDef k c ∧ ∃ r, !sndIdxDef r c ∧
      ∃ t, !znthDef t s r ∧ !ocOaddDef y e k t)”

instance catNext_defined : 𝚺ᴬ₁-Function₃ (catNext : V → V → V → V) via catNextDef := .mk fun v ↦ by
  simp only [catNextDef, Bounding.HierarchySymbol.Semiformula.val_mkSigma]
  by_cases hc : v 2 = 0
  · simp [catNext, hc]
  · simp [catNext, hc, ocExp_defined.iff, ocCoeff_defined.iff, ocTail, sndIdx_defined.iff,
      znth_defined.iff, ocOadd_defined.iff]

instance catNext_definable : 𝚺ᴬ₁-Function₃ (catNext : V → V → V → V) :=
  catNext_defined.to_definable

def catTable.blueprint : PR.Blueprint 1 where
  zero := .mkSigma “y x. y = 0”
  succ := .mkSigma “y ih k x. ∃ v, !catNextDef v x k ih ∧ !seqConsDef y ih v”

noncomputable def catTable.construction : PR.Construction V catTable.blueprint where
  zero := fun _ ↦ ∅
  succ := fun x k ih ↦ seqCons ih (catNext (x 0) k ih)
  zero_defined := .mk fun v ↦ by simp [catTable.blueprint, emptyset_def]
  succ_defined := .mk fun v ↦ by
    simp [catTable.blueprint, catNext_defined.iff, seqCons_defined.iff]

/-- `catTable x N = ⟨icat 0 x, …, icat (N-1) x⟩`. -/
noncomputable def catTable (x N : V) : V := catTable.construction.result ![x] N

@[simp] lemma catTable_zero (x : V) : catTable x 0 = ∅ := by
  simp [catTable, catTable.construction]

@[simp] lemma catTable_succ (x N : V) :
    catTable x (N + 1) = seqCons (catTable x N) (catNext x N (catTable x N)) := by
  simp [catTable, catTable.construction]

/-- **Concatenation of codes**: the term list of `b` followed by that of `x`. -/
noncomputable def icat (b x : V) : V := znth (catTable x (b + 1)) b

def _root_.FFL.FirstOrder.Arithmetic.catTableDef : 𝚺ᴬ₁.Semisentence 3 :=
  catTable.blueprint.resultDef.rew (Rew.subst ![#0, #2, #1])

instance catTable_defined : 𝚺ᴬ₁-Function₂ (catTable : V → V → V) via catTableDef := .mk
  fun v ↦ by simp [catTable.construction.result_defined_iff, catTableDef]; rfl

instance catTable_definable : 𝚺ᴬ₁-Function₂ (catTable : V → V → V) :=
  catTable_defined.to_definable

def _root_.FFL.FirstOrder.Arithmetic.icatDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “y b x. ∃ t, !catTableDef t x (b + 1) ∧ !znthDef y t b”

instance icat_defined : 𝚺ᴬ₁-Function₂ (icat : V → V → V) via icatDef := .mk fun v ↦ by
  simp [icatDef, icat, catTable_defined.iff, znth_defined.iff]

instance icat_definable : 𝚺ᴬ₁-Function₂ (icat : V → V → V) := icat_defined.to_definable
instance icat_definable' (Γ) (m : ℕ) : Γᴬ_[m + 1]-Function₂ (icat : V → V → V) :=
  icat_definable.of_sigmaOne

private lemma def_catTable {k} (x : V) (i : Fin k) :
    𝚺ᴬ_[1].DefinableFunction (fun v : Fin k → V ↦ catTable x (v i)) :=
  DefinableFunction₂.comp (F := catTable) (DefinableFunction.const x) (DefinableFunction.var i)

private lemma def_catTable_succ {k} (x : V) (i : Fin k) :
    𝚺ᴬ_[1].DefinableFunction (fun v : Fin k → V ↦ catTable x (v i + 1)) :=
  DefinableFunction₂.comp (F := catTable) (DefinableFunction.const x) (by definability)

private lemma def_icat {k} (x : V) (i : Fin k) :
    𝚺ᴬ_[1].DefinableFunction (fun v : Fin k → V ↦ icat (v i) x) :=
  DefinableFunction₂.comp (F := icat) (DefinableFunction.var i) (DefinableFunction.const x)

@[simp] lemma catTable_seq (x N : V) : Seq (catTable x N) := by
  induction N using ISigma1.sigma1_succ_induction
  · exact Definable.comp₁ (def_catTable x 0)
  case zero => simp
  case succ N ih => rw [catTable_succ]; exact ih.seqCons _

@[simp] lemma catTable_lh (x N : V) : lh (catTable x N) = N := by
  induction N using ISigma1.sigma1_succ_induction
  · exact Definable.comp₂ (DefinableFunction₁.comp (F := lh) (def_catTable x 0)) (by definability)
  case zero => simp
  case succ N ih => rw [catTable_succ, Seq.lh_seqCons _ (catTable_seq x N), ih]

lemma icat_eq_catNext (b x : V) : icat b x = catNext x b (catTable x b) := by
  rw [icat, catTable_succ]
  have := znth_seqCons_self' (catTable_seq x b) (catNext x b (catTable x b))
  rwa [catTable_lh] at this

lemma znth_catTable_eq_icat (x : V) :
    ∀ N : V, ∀ k ≤ N, znth (catTable x (N + 1)) k = icat k x := by
  intro N
  induction N using ISigma1.sigma1_succ_induction
  · refine Definable.arithmetic_ball_le (by definability) ?_
    exact Definable.comp₂
      (DefinableFunction₂.comp (F := znth) (def_catTable_succ x 1) (DefinableFunction.var 0))
      (def_icat x 0)
  case zero =>
    intro k hk
    rcases (nonpos_iff_eq_zero.mp hk) with rfl
    rfl
  case succ N ih =>
    intro k hk
    rcases eq_or_lt_of_le hk with rfl | hlt
    · rfl
    · rw [catTable_succ (x := x) (N := N + 1)]
      rw [znth_seqCons_of_lt' (catTable_seq x (N + 1)) _ (by rw [catTable_lh]; exact hlt)]
      exact ih k (le_iff_lt_succ.mpr hlt)

@[simp] lemma icat_zero_left (x : V) : icat 0 x = x := by
  rw [icat_eq_catNext, catNext, if_pos rfl]

@[simp] lemma icat_ocOadd (e k r x : V) : icat (ocOadd e k r) x = ocOadd e k (icat r x) := by
  set c := ocOadd e k r with hc
  have hpos : 0 < c := ocOadd_pos e k r
  obtain ⟨M, hM⟩ : ∃ M, c = M + 1 :=
    ⟨c - 1, (sub_add_self_of_le (pos_iff_one_le.mp hpos)).symm⟩
  have htail : r ≤ M := le_iff_lt_succ.mpr (hM ▸ tail_lt_ocOadd e k r)
  rw [icat_eq_catNext, catNext, if_neg hpos.ne']
  simp only [hc, ocExp_ocOadd, ocCoeff_ocOadd, ocTail_ocOadd]
  rw [← hc, hM, znth_catTable_eq_icat x M r htail]

@[simp] lemma icat_zero_right (b : V) : icat b 0 = b := by
  induction b using ISigma1.sigma1_order_induction
  · definability
  case ind b ih =>
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    obtain ⟨e, k, r, rfl⟩ := exists_ocOadd hb
    rw [icat_ocOadd, ih r (tail_lt_ocOadd e k r)]

lemma icat_assoc (x y : V) : ∀ b : V, icat (icat b x) y = icat b (icat x y) := by
  intro b
  induction b using ISigma1.sigma1_order_induction
  · definability
  case ind b ih =>
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    obtain ⟨e, k, r, rfl⟩ := exists_ocOadd hb
    rw [icat_ocOadd, icat_ocOadd, icat_ocOadd, ih r (tail_lt_ocOadd e k r)]

lemma ocOadd_eq_icat (e k r : V) : ocOadd e k r = icat (ocOadd e k 0) r := by simp

lemma icat_ne_zero {b x : V} (hx : x ≠ 0) : icat b x ≠ 0 := by
  rcases eq_or_ne b 0 with rfl | hb
  · simpa using hx
  · obtain ⟨e, k, r, rfl⟩ := exists_ocOadd hb
    simp

/-- **Fundamental-sequence transport.**  For `x ≠ 0`, the fundamental-sequence datum of
`icat b x` is that of `x` with the prefix `b` put back in front of the value. -/
lemma ifd_icat (n x : V) (hx : x ≠ 0) :
    ∀ b : V, ifd (icat b x) n = ⟪π₁ (ifd x n), icat b (π₂ (ifd x n))⟫ := by
  intro b
  induction b using ISigma1.sigma1_order_induction
  · definability
  case ind b ih =>
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    obtain ⟨e, k, r, rfl⟩ := exists_ocOadd hb
    rw [icat_ocOadd, ifd_ocOadd, if_pos (icat_ne_zero hx), ih r (tail_lt_ocOadd e k r)]
    simp

end GoodsteinPA.WainerLower
