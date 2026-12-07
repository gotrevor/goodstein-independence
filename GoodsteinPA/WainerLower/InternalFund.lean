/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
module

public import Foundation.FirstOrder.Arithmetic.HFS
public import Mathlib.SetTheory.Ordinal.Notation
import Aesop.Main
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Internal `ONote` codes and their fundamental sequences

Codes of mathlib ordinal notations inside a model `V` of `𝗜𝚺₁`:
`0 ↦ 0` and `oadd e n r ↦ ⟪⟪ec, n⟫, rc⟫ + 1` (`ocOadd`).  Every nonzero element of `V` is the
code of an `oadd` (pairing is a bijection), so there is no "is a code" predicate: junk codes
(coefficient `0`, non-normal forms) are ordinary codes, and everything below is stated for all
of them.

`ifd c n` packs mathlib's `ONote.fundamentalSequence c` at index `n` into `⟪kind, value⟫`:

| `kind` | meaning              | `value`                    |
| ------ | -------------------- | -------------------------- |
| `0`    | `c = 0`              | `0`                        |
| `1`    | `c` is a successor   | the predecessor of `c`     |
| `2`    | `c` is a limit       | `c[n]`                     |

computed by course-of-values recursion (a table indexed by `c`, `n` a parameter), both recursive
calls being at smaller codes (the tail and the exponent).
-/

open scoped FFL.FirstOrder.Bounding

set_option autoImplicit false

namespace GoodsteinPA.WainerLower

open Classical
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding.HierarchySymbol

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ### Codes -/

/-- Code of `oadd e n r` from the subcodes `ec` (exponent), `n` (coefficient), `rc` (tail). -/
noncomputable def ocOadd (ec n rc : V) : V := ⟪⟪ec, n⟫, rc⟫ + 1

/-- The exponent subcode of a code. -/
noncomputable def ocExp (c : V) : V := π₁ (fstIdx c)

/-- The coefficient of a code. -/
noncomputable def ocCoeff (c : V) : V := π₂ (fstIdx c)

/-- The tail subcode of a code. -/
noncomputable def ocTail (c : V) : V := sndIdx c

@[simp] lemma ocOadd_pos (ec n rc : V) : 0 < ocOadd ec n rc := by simp [ocOadd]

@[simp] lemma ocOadd_ne_zero (ec n rc : V) : ocOadd ec n rc ≠ 0 :=
  (ocOadd_pos ec n rc).ne'

def _root_.FFL.FirstOrder.Arithmetic.ocOaddDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “y e n r. ∃ p, !pairDef p e n ∧ ∃ q, !pairDef q p r ∧ y = q + 1”

instance ocOadd_defined : 𝚺ᴬ₁-Function₃ (ocOadd : V → V → V → V) via ocOaddDef := .mk fun v ↦ by
  simp [ocOaddDef, ocOadd, pair_defined.iff]

instance ocOadd_definable : 𝚺ᴬ₁-Function₃ (ocOadd : V → V → V → V) := ocOadd_defined.to_definable
instance ocOadd_definable' (Γ) (m : ℕ) : Γᴬ_[m + 1]-Function₃ (ocOadd : V → V → V → V) :=
  ocOadd_definable.of_sigmaOne

def _root_.FFL.FirstOrder.Arithmetic.ocExpDef : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “n c. ∃ f <⁺ c, !fstIdxDef f c ∧ !pi₁Def n f”

instance ocExp_defined : 𝚺ᴬ₀-Function₁ (ocExp : V → V) via ocExpDef := .mk fun v ↦ by
  simp [ocExpDef, ocExp, fstIdx_defined.iff, pi₁_defined.iff]

instance ocExp_definable : 𝚺ᴬ₀-Function₁ (ocExp : V → V) := ocExp_defined.to_definable
instance ocExp_definable' (Γ) (m : ℕ) : Γᴬ_[m]-Function₁ (ocExp : V → V) :=
  ocExp_definable.of_zero

def _root_.FFL.FirstOrder.Arithmetic.ocCoeffDef : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “n c. ∃ f <⁺ c, !fstIdxDef f c ∧ !pi₂Def n f”

instance ocCoeff_defined : 𝚺ᴬ₀-Function₁ (ocCoeff : V → V) via ocCoeffDef := .mk fun v ↦ by
  simp [ocCoeffDef, ocCoeff, fstIdx_defined.iff, pi₂_defined.iff]

instance ocCoeff_definable : 𝚺ᴬ₀-Function₁ (ocCoeff : V → V) := ocCoeff_defined.to_definable
instance ocCoeff_definable' (Γ) (m : ℕ) : Γᴬ_[m]-Function₁ (ocCoeff : V → V) :=
  ocCoeff_definable.of_zero

instance ocTail_defined : 𝚺ᴬ₀-Function₁ (ocTail : V → V) via sndIdxDef := .mk fun v ↦ by
  simp [ocTail, sndIdx_defined.iff]

instance ocTail_definable : 𝚺ᴬ₀-Function₁ (ocTail : V → V) := ocTail_defined.to_definable
instance ocTail_definable' (Γ) (m : ℕ) : Γᴬ_[m]-Function₁ (ocTail : V → V) :=
  ocTail_definable.of_zero

@[simp] lemma fstIdx_ocOadd (ec n rc : V) : fstIdx (ocOadd ec n rc) = ⟪ec, n⟫ := by
  simp [fstIdx, ocOadd]

@[simp] lemma sndIdx_ocOadd (ec n rc : V) : sndIdx (ocOadd ec n rc) = rc := by
  simp [sndIdx, ocOadd]

@[simp] lemma ocExp_ocOadd (ec n rc : V) : ocExp (ocOadd ec n rc) = ec := by simp [ocExp]

@[simp] lemma ocCoeff_ocOadd (ec n rc : V) : ocCoeff (ocOadd ec n rc) = n := by simp [ocCoeff]

@[simp] lemma ocTail_ocOadd (ec n rc : V) : ocTail (ocOadd ec n rc) = rc := by simp [ocTail]

lemma ocOadd_destruct {c : V} (hc : c ≠ 0) : ocOadd (ocExp c) (ocCoeff c) (ocTail c) = c := by
  have h1 : 1 ≤ c := pos_iff_one_le.mp (pos_iff_ne_zero.mpr hc)
  simp only [ocOadd, ocExp, ocCoeff, ocTail, fstIdx, sndIdx, pair_unpair]
  exact sub_add_self_of_le h1

lemma exists_ocOadd {c : V} (hc : c ≠ 0) : ∃ e k r, c = ocOadd e k r :=
  ⟨ocExp c, ocCoeff c, ocTail c, (ocOadd_destruct hc).symm⟩

lemma ocOadd_inj {e k r e' k' r' : V} (h : ocOadd e k r = ocOadd e' k' r') :
    e = e' ∧ k = k' ∧ r = r' := by
  have h1 := congrArg ocExp h
  have h2 := congrArg ocCoeff h
  have h3 := congrArg ocTail h
  simp only [ocExp_ocOadd, ocCoeff_ocOadd, ocTail_ocOadd] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

lemma exp_lt_ocOadd (ec n rc : V) : ec < ocOadd ec n rc :=
  calc ec ≤ ⟪ec, n⟫ := le_pair_left ec n
    _ ≤ ⟪⟪ec, n⟫, rc⟫ := le_pair_left _ rc
    _ < ⟪⟪ec, n⟫, rc⟫ + 1 := by simp

lemma tail_lt_ocOadd (ec n rc : V) : rc < ocOadd ec n rc :=
  calc rc ≤ ⟪⟪ec, n⟫, rc⟫ := le_pair_right _ rc
    _ < ⟪⟪ec, n⟫, rc⟫ + 1 := by simp

/-! ### Sequence helpers -/

lemma znth_seqCons_of_lt' {s : V} (h : Seq s) (x : V) {i} (hi : i < lh s) :
    znth (seqCons s x) i = znth s i :=
  (h.seqCons x).znth_eq_of_mem (Seq.subset_seqCons s x (h.znth hi))

lemma znth_seqCons_self' {s : V} (h : Seq s) (x : V) : znth (seqCons s x) (lh s) = x :=
  (h.seqCons x).znth_eq_of_mem (lh_mem_seqCons s x)

/-! ### The table step of `ifd` -/

/-- Table step of `ifd` at code `c` (parameter `n`, table `s` of `ifd · n` below `c`).
Mirrors `ONote.fundamentalSequence` clause by clause; `i.succPNat` there is `n + 1` here. -/
noncomputable def ifdNext (n c s : V) : V :=
  if c = 0 then ⟪0, 0⟫
  else
    let e := ocExp c
    let k := ocCoeff c
    let r := ocTail c
    if r ≠ 0 then ⟪π₁ (znth s r), ocOadd e k (π₂ (znth s r))⟫
    else
      let u := znth s e
      if π₁ u = 0 then
        ⟪1, if k = 1 then 0 else ocOadd 0 (k - 1) 0⟫
      else if π₁ u = 1 then
        ⟪2, if k = 1 then ocOadd (π₂ u) (n + 1) 0
            else ocOadd e (k - 1) (ocOadd (π₂ u) (n + 1) 0)⟫
      else
        ⟪2, if k = 1 then ocOadd (π₂ u) 1 0
            else ocOadd e (k - 1) (ocOadd (π₂ u) 1 0)⟫

def _root_.FFL.FirstOrder.Arithmetic.ifdNextDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “y n c s.
    (c = 0 ∧ !pairDef y 0 0)
  ∨ (c ≠ 0 ∧ ∃ e, !ocExpDef e c ∧ ∃ k, !ocCoeffDef k c ∧ ∃ r, !sndIdxDef r c ∧
      ( (r ≠ 0 ∧ ∃ t, !znthDef t s r ∧ ∃ tk, !pi₁Def tk t ∧ ∃ tv, !pi₂Def tv t ∧
            ∃ w, !ocOaddDef w e k tv ∧ !pairDef y tk w)
      ∨ (r = 0 ∧ ∃ u, !znthDef u s e ∧ ∃ uk, !pi₁Def uk u ∧ ∃ uv, !pi₂Def uv u ∧
          ∃ km, !subDef km k 1 ∧
          ( (uk = 0 ∧ ( (k = 1 ∧ !pairDef y 1 0)
                      ∨ (k ≠ 1 ∧ ∃ w, !ocOaddDef w 0 km 0 ∧ !pairDef y 1 w) ))
          ∨ (uk = 1 ∧ ∃ b, !ocOaddDef b uv (n + 1) 0 ∧
                      ( (k = 1 ∧ !pairDef y 2 b)
                      ∨ (k ≠ 1 ∧ ∃ w, !ocOaddDef w e km b ∧ !pairDef y 2 w) ))
          ∨ (uk ≠ 0 ∧ uk ≠ 1 ∧ ∃ b, !ocOaddDef b uv 1 0 ∧
                      ( (k = 1 ∧ !pairDef y 2 b)
                      ∨ (k ≠ 1 ∧ ∃ w, !ocOaddDef w e km b ∧ !pairDef y 2 w) )) )) ))”

instance ifdNext_defined : 𝚺ᴬ₁-Function₃ (ifdNext : V → V → V → V) via ifdNextDef := .mk fun v ↦ by
  simp only [ifdNextDef, Bounding.HierarchySymbol.Semiformula.val_mkSigma]
  simp [ifdNext, ocExp_defined.iff, ocCoeff_defined.iff, ocTail, sndIdx_defined.iff,
    znth_defined.iff, ocOadd_defined.iff, pair_defined.iff, pi₁_defined.iff, pi₂_defined.iff,
    sub_defined.iff]
  by_cases hc : v 2 = 0
  · simp [hc]
  · by_cases hr : sndIdx (v 2) = 0
    · by_cases h0 : π₁ (znth (v 3) (ocExp (v 2))) = 0
      · by_cases hk : ocCoeff (v 2) = 1 <;> simp [hc, hr, h0, hk]
      · by_cases h1 : π₁ (znth (v 3) (ocExp (v 2))) = 1 <;>
          by_cases hk : ocCoeff (v 2) = 1 <;> simp [hc, hr, h0, h1, hk]
    · simp [hc, hr]

instance ifdNext_definable : 𝚺ᴬ₁-Function₃ (ifdNext : V → V → V → V) :=
  ifdNext_defined.to_definable

/-! ### The table

`ifdTable n N = ⟨ifd 0 n, …, ifd (N-1) n⟩` (length `N`), starting from the empty sequence: the
zero clause of the blueprint is then just `y = 0`.  (A zero clause `!mkSeq₁Def y 0` made the
`zero_defined` check blow past 3.5 GiB.) -/

def ifdTable.blueprint : PR.Blueprint 1 where
  zero := .mkSigma “y x. y = 0”
  succ := .mkSigma “y ih k x. ∃ v, !ifdNextDef v x k ih ∧ !seqConsDef y ih v”

noncomputable def ifdTable.construction : PR.Construction V ifdTable.blueprint where
  zero := fun _ ↦ ∅
  succ := fun x k ih ↦ seqCons ih (ifdNext (x 0) k ih)
  zero_defined := .mk fun v ↦ by simp [ifdTable.blueprint, emptyset_def]
  succ_defined := .mk fun v ↦ by
    simp [ifdTable.blueprint, ifdNext_defined.iff, seqCons_defined.iff]

/-- The `ifd` table: `ifdTable n N = ⟨ifd 0 n, …, ifd (N-1) n⟩`. -/
noncomputable def ifdTable (n N : V) : V := ifdTable.construction.result ![n] N

@[simp] lemma ifdTable_zero (n : V) : ifdTable n 0 = ∅ := by
  simp [ifdTable, ifdTable.construction]

@[simp] lemma ifdTable_succ (n N : V) :
    ifdTable n (N + 1) = seqCons (ifdTable n N) (ifdNext n N (ifdTable n N)) := by
  simp [ifdTable, ifdTable.construction]

/-- **The internal fundamental-sequence datum** `⟪kind, value⟫` of the code `c` at index `n`. -/
noncomputable def ifd (c n : V) : V := znth (ifdTable n (c + 1)) c

def _root_.FFL.FirstOrder.Arithmetic.ifdTableDef : 𝚺ᴬ₁.Semisentence 3 :=
  ifdTable.blueprint.resultDef.rew (Rew.subst ![#0, #2, #1])

instance ifdTable_defined : 𝚺ᴬ₁-Function₂ (ifdTable : V → V → V) via ifdTableDef := .mk
  fun v ↦ by simp [ifdTable.construction.result_defined_iff, ifdTableDef]; rfl

instance ifdTable_definable : 𝚺ᴬ₁-Function₂ (ifdTable : V → V → V) := ifdTable_defined.to_definable

def _root_.FFL.FirstOrder.Arithmetic.ifdDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “y c n. ∃ t, !ifdTableDef t n (c + 1) ∧ !znthDef y t c”

instance ifd_defined : 𝚺ᴬ₁-Function₂ (ifd : V → V → V) via ifdDef := .mk fun v ↦ by
  simp [ifdDef, ifd, ifdTable_defined.iff, znth_defined.iff]

instance ifd_definable : 𝚺ᴬ₁-Function₂ (ifd : V → V → V) := ifd_defined.to_definable
instance ifd_definable' (Γ) (m : ℕ) : Γᴬ_[m + 1]-Function₂ (ifd : V → V → V) :=
  ifd_definable.of_sigmaOne

/-! ### Structural correctness -/

private lemma def_ifdTable {k} (n : V) (i : Fin k) :
    𝚺ᴬ_[1].DefinableFunction (fun v : Fin k → V ↦ ifdTable n (v i)) :=
  DefinableFunction₂.comp (F := ifdTable) (DefinableFunction.const n) (DefinableFunction.var i)

private lemma def_ifdTable_succ {k} (n : V) (i : Fin k) :
    𝚺ᴬ_[1].DefinableFunction (fun v : Fin k → V ↦ ifdTable n (v i + 1)) :=
  DefinableFunction₂.comp (F := ifdTable) (DefinableFunction.const n) (by definability)

private lemma def_ifd {k} (n : V) (i : Fin k) :
    𝚺ᴬ_[1].DefinableFunction (fun v : Fin k → V ↦ ifd (v i) n) :=
  DefinableFunction₂.comp (F := ifd) (DefinableFunction.var i) (DefinableFunction.const n)

@[simp] lemma ifdTable_seq (n N : V) : Seq (ifdTable n N) := by
  induction N using ISigma1.sigma1_succ_induction
  · exact Definable.comp₁ (def_ifdTable n 0)
  case zero => simp
  case succ N ih => rw [ifdTable_succ]; exact ih.seqCons _

@[simp] lemma ifdTable_lh (n N : V) : lh (ifdTable n N) = N := by
  induction N using ISigma1.sigma1_succ_induction
  · exact Definable.comp₂ (DefinableFunction₁.comp (F := lh) (def_ifdTable n 0)) (by definability)
  case zero => simp
  case succ N ih => rw [ifdTable_succ, Seq.lh_seqCons _ (ifdTable_seq n N), ih]

lemma ifd_eq_ifdNext (c n : V) : ifd c n = ifdNext n c (ifdTable n c) := by
  rw [ifd, ifdTable_succ]
  have := znth_seqCons_self' (ifdTable_seq n c) (ifdNext n c (ifdTable n c))
  rwa [ifdTable_lh] at this

lemma znth_ifdTable_eq_ifd (n : V) :
    ∀ N : V, ∀ k ≤ N, znth (ifdTable n (N + 1)) k = ifd k n := by
  intro N
  induction N using ISigma1.sigma1_succ_induction
  · refine Definable.arithmetic_ball_le (by definability) ?_
    exact Definable.comp₂
      (DefinableFunction₂.comp (F := znth) (def_ifdTable_succ n 1) (DefinableFunction.var 0))
      (def_ifd n 0)
  case zero =>
    intro k hk
    rcases (nonpos_iff_eq_zero.mp hk) with rfl
    rfl
  case succ N ih =>
    intro k hk
    rcases eq_or_lt_of_le hk with rfl | hlt
    · rfl
    · rw [ifdTable_succ (n := n) (N := N + 1)]
      rw [znth_seqCons_of_lt' (ifdTable_seq n (N + 1)) _ (by rw [ifdTable_lh]; exact hlt)]
      exact ih k (le_iff_lt_succ.mpr hlt)

@[simp] lemma ifd_zero (n : V) : ifd 0 n = ⟪0, 0⟫ := by
  rw [ifd_eq_ifdNext, ifdNext, if_pos rfl]

/-- **The internal fundamental-sequence recursion.** -/
lemma ifd_ocOadd (e k r n : V) :
    ifd (ocOadd e k r) n =
      (if r ≠ 0 then ⟪π₁ (ifd r n), ocOadd e k (π₂ (ifd r n))⟫
       else
        if π₁ (ifd e n) = 0 then ⟪1, if k = 1 then 0 else ocOadd 0 (k - 1) 0⟫
        else if π₁ (ifd e n) = 1 then
          ⟪2, if k = 1 then ocOadd (π₂ (ifd e n)) (n + 1) 0
              else ocOadd e (k - 1) (ocOadd (π₂ (ifd e n)) (n + 1) 0)⟫
        else
          ⟪2, if k = 1 then ocOadd (π₂ (ifd e n)) 1 0
              else ocOadd e (k - 1) (ocOadd (π₂ (ifd e n)) 1 0)⟫) := by
  set c := ocOadd e k r with hc
  have hpos : 0 < c := ocOadd_pos e k r
  obtain ⟨M, hM⟩ : ∃ M, c = M + 1 :=
    ⟨c - 1, (sub_add_self_of_le (pos_iff_one_le.mp hpos)).symm⟩
  have htail : r ≤ M := le_iff_lt_succ.mpr (hM ▸ tail_lt_ocOadd e k r)
  have hexp : e ≤ M := le_iff_lt_succ.mpr (hM ▸ exp_lt_ocOadd e k r)
  rw [ifd_eq_ifdNext, ifdNext, if_neg hpos.ne']
  simp only [hc, ocExp_ocOadd, ocCoeff_ocOadd, ocTail_ocOadd]
  rw [← hc, hM, znth_ifdTable_eq_ifd n M r htail, znth_ifdTable_eq_ifd n M e hexp]

/-! ### Kinds -/

/-- **Only the zero code has kind `0`.** -/
lemma ifd_kind_ne_zero (n : V) : ∀ c : V, c ≠ 0 → π₁ (ifd c n) ≠ 0 := by
  intro c
  induction c using ISigma1.sigma1_order_induction
  · definability
  case ind c ih =>
    intro hc
    obtain ⟨e, k, r, rfl⟩ := exists_ocOadd hc
    rw [ifd_ocOadd]
    by_cases hr : r = 0
    · subst hr
      by_cases h0 : π₁ (ifd e n) = 0 <;> by_cases h1 : π₁ (ifd e n) = 1 <;> simp [h0, h1]
    · rw [if_pos hr, pi₁_pair]
      exact ih r (tail_lt_ocOadd e k r) hr

lemma ifd_kind_eq_zero_iff {c n : V} : π₁ (ifd c n) = 0 ↔ c = 0 := by
  constructor
  · intro h; by_contra hc; exact ifd_kind_ne_zero n c hc h
  · rintro rfl; simp

/-- **The kind tag is one of `0`, `1`, `2`.** -/
lemma ifd_kind_cases (n : V) : ∀ c : V,
    π₁ (ifd c n) = 0 ∨ π₁ (ifd c n) = 1 ∨ π₁ (ifd c n) = 2 := by
  intro c
  induction c using ISigma1.sigma1_order_induction
  · definability
  case ind c ih =>
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    obtain ⟨e, k, r, rfl⟩ := exists_ocOadd hc
    rw [ifd_ocOadd]
    by_cases hr : r = 0
    · subst hr
      by_cases h0 : π₁ (ifd e n) = 0 <;> by_cases h1 : π₁ (ifd e n) = 1 <;> simp [h0, h1]
    · rw [if_pos hr, pi₁_pair]
      exact ih r (tail_lt_ocOadd e k r)

/-- **The kind tag does not depend on the index.** -/
lemma ifd_kind_indep (m n : V) : ∀ c : V, π₁ (ifd c m) = π₁ (ifd c n) := by
  intro c
  induction c using ISigma1.sigma1_order_induction
  · definability
  case ind c ih =>
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    obtain ⟨e, k, r, rfl⟩ := exists_ocOadd hc
    rw [ifd_ocOadd, ifd_ocOadd]
    by_cases hr : r = 0
    · subst hr
      have he : π₁ (ifd e m) = π₁ (ifd e n) := ih e (exp_lt_ocOadd e k 0)
      simp only [ne_eq, not_true_eq_false, if_false, he]
      by_cases h0 : π₁ (ifd e n) = 0 <;> by_cases h1 : π₁ (ifd e n) = 1 <;> simp [h0, h1]
    · have hrr : π₁ (ifd r m) = π₁ (ifd r n) := ih r (tail_lt_ocOadd e k r)
      rw [if_pos hr, if_pos hr, pi₁_pair, pi₁_pair, hrr]

/-- **A successor's predecessor does not depend on the index.** -/
lemma ifd_val_indep_of_kind_one (m n : V) : ∀ c : V, π₁ (ifd c m) = 1 →
    π₂ (ifd c m) = π₂ (ifd c n) := by
  intro c
  induction c using ISigma1.sigma1_order_induction
  · definability
  case ind c ih =>
    intro h1
    rcases eq_or_ne c 0 with rfl | hc
    · simp at h1
    obtain ⟨e, k, r, rfl⟩ := exists_ocOadd hc
    rw [ifd_ocOadd] at h1
    rw [ifd_ocOadd, ifd_ocOadd]
    by_cases hr : r = 0
    · subst hr
      have he : π₁ (ifd e m) = π₁ (ifd e n) := ifd_kind_indep m n e
      simp only [ne_eq, not_true_eq_false, if_false] at h1 ⊢
      by_cases h0 : π₁ (ifd e m) = 0
      · have h0' : π₁ (ifd e n) = 0 := he ▸ h0
        simp [h0, h0']
      · by_cases h1' : π₁ (ifd e m) = 1
        · simp [h0, h1'] at h1
        · simp [h0, h1'] at h1
    · rw [if_pos hr, pi₁_pair] at h1
      rw [if_pos hr, if_pos hr, pi₂_pair, pi₂_pair, ih r (tail_lt_ocOadd e k r) h1]

end GoodsteinPA.WainerLower
