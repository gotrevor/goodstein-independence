/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
module

public import GoodsteinPA.WainerLower.Concat
public import GoodsteinPA.WainerLower.FundBridge
import Aesop.Main
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Gentzen's jump along fundamental sequences

Inside a model `V` of `𝗣𝗔`, a predicate `Q` on codes is **FS-progressive** (`FSProg`) when it
holds at `0`, passes from the predecessor to a successor code, and passes from all members of
the fundamental sequence to a limit code.  This is weaker than progressiveness along `≺`, and
it is all that totality of the fast-growing hierarchy needs (`Progressive.lean`).

**Theorem (`fsTI`).**  For every standard notation `o : ONote`, every definable FS-progressive
`Q` and every code `b`: `Q b → Q (icat b ⌜o⌝)`.  In particular `Q ⌜o⌝`.

The proof is Gentzen's jump, transplanted from `≺` to fundamental sequences:
`jump Q a := ∀ b m, Q (b ⊕ ω^a·m) → Q (b ⊕ ω^a·(m+1))` (`ostep`).  If `Q` is definable and
FS-progressive then so is `jump Q` (`jump_fsProg`; the successor clause is the only place a
`𝗣𝗔`-induction is used, on the definable predicate `j ↦ Q (b ⊕ ω^{a'}·j)`), and the external
induction on `o = ω^e·n + t` applies the induction hypothesis for `e` to `jump Q`, unfolds `n`
standard steps, and finishes with the hypothesis for `t`.  Nothing here compares notations or
assumes normal form: the order type never enters, only the shape of the fundamental sequences.
-/

open scoped FFL.FirstOrder.Bounding

set_option autoImplicit false

namespace GoodsteinPA.WainerLower

open Classical
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding.HierarchySymbol

section

variable {V : Type*} [ORingStructure V]

/-! ### Induction for every definable predicate in a model of `𝗣𝗔` -/

lemma pa_succ_induction [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {P : V → Prop} (hP : Language.DefinablePred ℒₒᵣ P)
    (zero : P 0) (succ : ∀ x, P x → P (x + 1)) : ∀ x, P x := by
  have : V↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ (fun _ ↦ True) :=
    models_of_subtheory (U := 𝗣𝗔) inferInstance
  have : Inhabited V := Classical.inhabited_of_nonempty'
  rcases hP with ⟨φ, hp⟩
  exact InductionScheme.succ_induction (C := fun _ ↦ True)
    ⟨φ.enumerateFVar, (Rew.rewriteMap φ.idxOfFVar) ▹ φ, trivial, by
      intro x; simpa [Semiformula.eval_rewriteMap] using (hp ![x]).symm⟩ zero succ

/-- Hierarchical (`𝚺`) definability gives plain first-order definability with parameters. -/
lemma definable_of_sigma {ℬ : Bounding ℒₒᵣ} {m k : ℕ} {P : (Fin k → V) → Prop}
    (h : (𝚺-[ℬ, m]).Definable P) : Language.Definable ℒₒᵣ P := by
  rcases h with ⟨φ, hφ⟩
  exact ⟨φ.val, hφ⟩

end

section

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ### Steps `b ⊕ ω^a·m` -/

/-- `ostep b a m = b ⊕ ω^a·m` (concatenation; `b` itself when `m = 0`). -/
noncomputable def ostep (b a m : V) : V := if m = 0 then b else icat b (ocOadd a m 0)

def _root_.FFL.FirstOrder.Arithmetic.ostepDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “y b a m. (m = 0 ∧ y = b) ∨ (m ≠ 0 ∧ ∃ w, !ocOaddDef w a m 0 ∧ !icatDef y b w)”

instance ostep_defined : 𝚺ᴬ₁-Function₃ (ostep : V → V → V → V) via ostepDef := .mk fun v ↦ by
  simp only [ostepDef, Bounding.HierarchySymbol.Semiformula.val_mkSigma]
  by_cases hm : v 3 = 0
  · simp [ostep, hm]
  · simp [ostep, hm, ocOadd_defined.iff, icat_defined.iff]

instance ostep_definable : 𝚺ᴬ₁-Function₃ (ostep : V → V → V → V) := ostep_defined.to_definable
instance ostep_definable' (Γ) (m : ℕ) : Γᴬ_[m + 1]-Function₃ (ostep : V → V → V → V) :=
  ostep_definable.of_sigmaOne

@[simp] lemma ostep_zero (b a : V) : ostep b a 0 = b := by simp [ostep]

lemma ostep_succ (b a m : V) : ostep b a (m + 1) = icat b (ocOadd a (m + 1) 0) := by
  simp [ostep]

lemma icat_ocOadd_tail (b a m r : V) : icat b (ocOadd a m r) = icat (icat b (ocOadd a m 0)) r := by
  rw [icat_assoc, ← ocOadd_eq_icat]

lemma ifd_omega_of_zero (a m n : V) (ha : π₁ (ifd a n) = 0) :
    ifd (ocOadd a (m + 1) 0) n = ⟪1, if m = 0 then 0 else ocOadd 0 m 0⟫ := by
  rw [ifd_ocOadd]; simp [ha]

lemma ifd_omega_of_one (a m n : V) (ha : π₁ (ifd a n) = 1) :
    ifd (ocOadd a (m + 1) 0) n = ⟪2, if m = 0 then ocOadd (π₂ (ifd a n)) (n + 1) 0
      else ocOadd a m (ocOadd (π₂ (ifd a n)) (n + 1) 0)⟫ := by
  rw [ifd_ocOadd]; simp [ha]

lemma ifd_omega_of_two (a m n : V) (ha : π₁ (ifd a n) = 2) :
    ifd (ocOadd a (m + 1) 0) n = ⟪2, if m = 0 then ocOadd (π₂ (ifd a n)) 1 0
      else ocOadd a m (ocOadd (π₂ (ifd a n)) 1 0)⟫ := by
  have h0 : π₁ (ifd a n) ≠ 0 := by rw [ha]; simp
  have h1 : π₁ (ifd a n) ≠ 1 := by rw [ha]; simp
  rw [ifd_ocOadd]; simp [h0, h1]

/-- `ω^a·(m+1)` with `a = 0`: a successor whose predecessor is `ω^0·m`. -/
lemma ifd_ostep_succ_of_zero (b m n : V) :
    ifd (ostep b 0 (m + 1)) n = ⟪1, ostep b 0 m⟫ := by
  rw [ostep_succ, ifd_icat n _ (ocOadd_ne_zero _ _ _), ifd_omega_of_zero 0 m n (by simp)]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · simp [hm, ostep]

/-- `ω^a·(m+1)` with `a` a successor with predecessor `a'`: its `n`-th member is
`ω^a·m + ω^{a'}·(n+1)`. -/
lemma ifd_ostep_succ_of_one (b a m n : V) (ha : π₁ (ifd a n) = 1) :
    ifd (ostep b a (m + 1)) n = ⟪2, ostep (ostep b a m) (π₂ (ifd a n)) (n + 1)⟫ := by
  rw [ostep_succ, ifd_icat n _ (ocOadd_ne_zero _ _ _), ifd_omega_of_one a m n ha, pi₁_pair,
    pi₂_pair]
  rcases eq_or_ne m 0 with rfl | hm
  · simp [ostep]
  · rw [if_neg hm, icat_ocOadd_tail]
    simp [ostep, hm]

/-- `ω^a·(m+1)` with `a` a limit: its `n`-th member is `ω^a·m + ω^{a[n]}`. -/
lemma ifd_ostep_succ_of_two (b a m n : V) (ha : π₁ (ifd a n) = 2) :
    ifd (ostep b a (m + 1)) n = ⟪2, ostep (ostep b a m) (π₂ (ifd a n)) 1⟫ := by
  rw [ostep_succ, ifd_icat n _ (ocOadd_ne_zero _ _ _), ifd_omega_of_two a m n ha, pi₁_pair,
    pi₂_pair]
  rcases eq_or_ne m 0 with rfl | hm
  · simp [ostep]
  · rw [if_neg hm, icat_ocOadd_tail]
    simp [ostep, hm]

/-! ### FS-progressiveness and the jump -/

/-- `Q` is closed under the three fundamental-sequence clauses. -/
def FSProg (Q : V → Prop) : Prop :=
  Q 0 ∧ (∀ c, π₁ (ifd c 0) = 1 → Q (π₂ (ifd c 0)) → Q c) ∧
    (∀ c, π₁ (ifd c 0) = 2 → (∀ n, Q (π₂ (ifd c n))) → Q c)

/-- **Gentzen's jump** along fundamental sequences. -/
def jump (Q : V → Prop) (a : V) : Prop := ∀ b m, Q (ostep b a m) → Q (ostep b a (m + 1))

private lemma def_ostep_var (b a : V) :
    Language.DefinableFunction ℒₒᵣ (fun v : Fin 1 → V ↦ ostep b a (v 0)) :=
  definable_of_sigma (DefinableFunction₃.comp (F := ostep)
    (DefinableFunction.const b) (DefinableFunction.const a) (DefinableFunction.var 0) :
      𝚺ᴬ_[1].DefinableFunction (fun v : Fin 1 → V ↦ ostep b a (v 0)))

private lemma def_ostepA :
    Language.DefinableFunction ℒₒᵣ (fun u : Fin 3 → V ↦ ostep (u 1) (u 2) (u 0)) :=
  definable_of_sigma (DefinableFunction₃.comp (F := ostep)
    (DefinableFunction.var 1) (DefinableFunction.var 2) (DefinableFunction.var 0) :
      𝚺ᴬ_[1].DefinableFunction (fun u : Fin 3 → V ↦ ostep (u 1) (u 2) (u 0)))

private lemma def_ostepB :
    Language.DefinableFunction ℒₒᵣ (fun u : Fin 3 → V ↦ ostep (u 1) (u 2) (u 0 + 1)) :=
  definable_of_sigma (DefinableFunction₃.comp (F := ostep)
    (DefinableFunction.var 1) (DefinableFunction.var 2)
    (by definability : 𝚺ᴬ_[1].DefinableFunction (fun v : Fin 3 → V ↦ v 0 + 1)) :
      𝚺ᴬ_[1].DefinableFunction (fun u : Fin 3 → V ↦ ostep (u 1) (u 2) (u 0 + 1)))

lemma jump_definable {Q : V → Prop} (hQ : Language.DefinablePred ℒₒᵣ Q) :
    Language.DefinablePred ℒₒᵣ (jump Q) := by
  have hA : Language.Definable ℒₒᵣ (fun u : Fin 3 → V ↦ Q (ostep (u 1) (u 2) (u 0))) :=
    Language.Definable.substitution (f := ![fun u ↦ ostep (u 1) (u 2) (u 0)]) hQ (by
      intro i; rw [Fin.fin_one_eq_zero i]; exact def_ostepA)
  have hB : Language.Definable ℒₒᵣ (fun u : Fin 3 → V ↦ Q (ostep (u 1) (u 2) (u 0 + 1))) :=
    Language.Definable.substitution (f := ![fun u ↦ ostep (u 1) (u 2) (u 0 + 1)]) hQ (by
      intro i; rw [Fin.fin_one_eq_zero i]; exact def_ostepB)
  have h2 : Language.Definable ℒₒᵣ (fun w : Fin 2 → V ↦
      ∀ m, Q (ostep (w 0) (w 1) m) → Q (ostep (w 0) (w 1) (m + 1))) :=
    Language.Definable.all (R := fun w m ↦ Q (ostep (w 0) (w 1) m) → Q (ostep (w 0) (w 1) (m + 1)))
      (Language.Definable.of_iff (Language.Definable.imp hA hB) (fun u ↦ Iff.rfl))
  exact Language.Definable.all (R := fun w b ↦ ∀ m, Q (ostep b (w 0) m) → Q (ostep b (w 0) (m + 1)))
    (Language.Definable.of_iff h2 (fun u ↦ Iff.rfl))

/-- **The jump of a definable FS-progressive predicate is FS-progressive.** -/
theorem jump_fsProg [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {Q : V → Prop} (hQ : Language.DefinablePred ℒₒᵣ Q)
    (hp : FSProg Q) : FSProg (jump Q) := by
  obtain ⟨hp0, hp1, hp2⟩ := hp
  refine ⟨?_, ?_, ?_⟩
  · -- `a = 0`: one successor step
    intro b m hb
    refine hp1 _ ?_ ?_
    · rw [ifd_ostep_succ_of_zero]; simp
    · rw [ifd_ostep_succ_of_zero]; simpa using hb
  · -- `a` a successor with predecessor `a'`: a `𝗣𝗔`-induction along `ω^{a'}·j`
    intro a ha hJ b m hb
    set c₀ := ostep b a m
    have hall : ∀ j, Q (ostep c₀ (π₂ (ifd a 0)) j) := by
      refine pa_succ_induction ?_ (by simpa using hb) (fun j hj ↦ hJ c₀ j hj)
      exact Language.DefinablePred.comp (hP := hQ) (def_ostep_var c₀ (π₂ (ifd a 0)))
    refine hp2 _ ?_ ?_
    · rw [ifd_ostep_succ_of_one b a m 0 ha]; simp
    · intro n
      have han : π₁ (ifd a n) = 1 := by rw [ifd_kind_indep n 0 a, ha]
      rw [ifd_ostep_succ_of_one b a m n han, pi₂_pair, ← ifd_val_indep_of_kind_one 0 n a ha]
      exact hall (n + 1)
  · -- `a` a limit: one jump step at each `a[n]`
    intro a ha hJ b m hb
    refine hp2 _ ?_ ?_
    · rw [ifd_ostep_succ_of_two b a m 0 ha]; simp
    · intro n
      have han : π₁ (ifd a n) = 2 := by rw [ifd_kind_indep n 0 a, ha]
      rw [ifd_ostep_succ_of_two b a m n han, pi₂_pair, show (1 : V) = 0 + 1 by simp]
      exact hJ n _ 0 (by simpa using hb)

/-! ### Transfinite induction along fundamental sequences up to every standard notation -/

lemma ostep_natCast_succ (b a : V) (k : ℕ) :
    ostep b a ((k + 1 : ℕ) : V) = ostep b a ((k : V) + 1) := by simp

/-- **Gentzen's theorem along fundamental sequences.**  For every standard notation `o`, every
definable FS-progressive `Q` is preserved by appending `o`. -/
theorem fsTI [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (o : ONote) :
    ∀ Q : V → Prop, Language.DefinablePred ℒₒᵣ Q → FSProg Q → ∀ b, Q b → Q (icat b (icode o)) := by
  induction o with
  | zero => intro Q _ _ b hb; simpa using hb
  | oadd e n t ihe iht =>
    intro Q hQ hp b hb
    have hJ : jump Q (icode e) := by
      have := ihe (jump Q) (jump_definable hQ) (jump_fsProg hQ hp) 0 (jump_fsProg hQ hp).1
      simpa using this
    have hk : ∀ k : ℕ, Q (ostep b (icode e) (k : V)) := by
      intro k
      induction k with
      | zero => simpa using hb
      | succ k ih => rw [ostep_natCast_succ]; exact hJ b _ ih
    have hn : Q (icat b (ocOadd (icode e) ((n : ℕ) : V) 0)) := by
      have h := hk n
      have hn0 : ((n : ℕ) : V) ≠ 0 := by
        intro h0
        exact n.ne_zero ((nat_cast_inj (M := V) (n := (n : ℕ)) (m := 0)).mp (by simp [h0]))
      simpa [ostep, hn0] using h
    have := iht Q hQ hp _ hn
    rwa [icat_assoc, ← ocOadd_eq_icat] at this

/-- `Q ⌜o⌝` for every definable FS-progressive `Q`. -/
theorem fsTI_code [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (o : ONote) {Q : V → Prop} (hQ : Language.DefinablePred ℒₒᵣ Q)
    (hp : FSProg Q) : Q (icode o) := by
  simpa using fsTI o Q hQ hp 0 hp.1

end

end GoodsteinPA.WainerLower
