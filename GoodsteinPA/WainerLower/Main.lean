/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
module

public import GoodsteinPA.WainerLower.Jump
public import GoodsteinPA.WainerLower.Progressive
public import GoodsteinPA.WainerLower.Readoff
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Wainer's classification, lower half

Every `ONote.fastGrowing o` is provably total in `𝗣𝗔`: its Σ₁ graph `fgFormula o` reads correctly
at `ℕ` and `𝗣𝗔 ⊢ ∀n ∃y fgFormula o`.

**Route.**  In a model `M` of `𝗣𝗔`, totality `fgTotal` is definable and FS-progressive
(`Progressive.lean`), so Gentzen's jump along fundamental sequences (`Jump.fsTI_code`) gives
`fgTotal ⌜o⌝`.  Completeness turns "true in every model" into provability.  The read-off at `ℕ`
(`Readoff.lean`) identifies the value.  No transfinite-induction axiom, no comparison of
notations, and no extension of the language is used; normal form is not needed either (the
hypothesis `o.NF` of the statement is kept but unused).
-/

open scoped FFL.FirstOrder.Bounding

set_option autoImplicit false

namespace GoodsteinPA.WainerLower

open Classical
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding.HierarchySymbol

section

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma fgTotal_definable : Language.DefinablePred ℒₒᵣ (fgTotal : V → Prop) := by
  have h3 : Language.Definable ℒₒᵣ (fun w : Fin 3 → V ↦ fgGraph (w 0) (w 1) (w 2)) :=
    definable_of_sigma fgGraph_definable
  have h := Language.Definable.retraction h3 (![2, 1, 0] : Fin 3 → Fin 3)
  have h2 : Language.Definable ℒₒᵣ (fun w : Fin 2 → V ↦ ∃ y, fgGraph (w 1) (w 0) y) :=
    Language.Definable.exs (Language.Definable.of_iff h (fun w ↦ by simp))
  exact Language.Definable.all (Language.Definable.of_iff h2 (fun w ↦ by simp))

lemma fsProg_fgTotal : FSProg (fgTotal : V → Prop) :=
  ⟨fgTotal_zero, fun _ hk h ↦ fgTotal_succ hk h, fun _ hk h ↦ fgTotal_limit hk h⟩

/-- **Totality in every model of `𝗣𝗔`.** -/
theorem fgTotal_icode [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (o : ONote) : fgTotal (icode (V := V) o) :=
  fsTI_code o fgTotal_definable fsProg_fgTotal

end

/-! ### The formula -/

/-- `fgGraphDef` with `⌜o⌝` plugged into the code argument, arguments reordered to `(y, n)`. -/
noncomputable def fgSem (o : ONote) : 𝚺ᴬ₁.Semisentence 2 :=
  fgGraphDef.rew (Rew.subst ![((code o : ℕ) : Semiterm ℒₒᵣ Empty 2), #1, #0])

/-- The Σ₁ graph of `fastGrowing o`, as a plain two-place arithmetic formula. -/
noncomputable def fgFormula (o : ONote) : Semisentence ℒₒᵣ 2 := (fgSem o).val

lemma hierarchy_fgFormula (o : ONote) :
    Bounding.Hierarchy ℬ[<, ℒₒᵣ] 𝚺 1 (fgFormula o) := (fgSem o).sigma_prop

lemma eval_fgFormula {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (o : ONote) (y n : V) :
    V ⊧/![y, n] (fgFormula o) ↔ fgGraph (icode (V := V) o) n y := by
  simp only [fgFormula, fgSem, Bounding.HierarchySymbol.Semiformula.val_rew,
    Semiformula.eval_substs]
  rw [show (Semiterm.val (L := ℒₒᵣ) ![y, n] (Empty.elim : Empty → V) ∘
      ![((code o : ℕ) : Semiterm ℒₒᵣ Empty 2), #1, #0]) =
      ![icode (V := V) o, n, y] from ?_]
  · exact fgGraph_defined.iff
  · funext i
    match i with
    | 0 => simp [icode_eq_natCast (V := V) o, numeral_eq_natCast]
    | 1 => rfl
    | 2 => rfl

/-- **`𝗣𝗔` proves `∀ n, ∃ y, fgFormula o`.** -/
theorem peano_fgFormula (o : ONote) : 𝗣𝗔 ⊢ ↑(∀¹ ∃¹ fgFormula o : Sentence ℒₒᵣ) := by
  apply Arithmetic.complete.{0} 𝗣𝗔 _
  intro M _ _
  have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := models_of_subtheory (U := 𝗣𝗔) inferInstance
  rw [models_iff]
  simp only [Semiformula.eval_all, Semiformula.eval_ex]
  intro n
  obtain ⟨y, hy⟩ := fgTotal_icode (V := M) o n
  exact ⟨y, (eval_fgFormula (V := M) o y n).mpr hy⟩

/-- `fgGraph` is total at the standard model, with the right value. -/
theorem fgGraph_total (o : ONote) (n : ℕ) :
    fgGraph (V := ℕ) (icode o) n (ONote.fastGrowing o n) := by
  obtain ⟨y, hy⟩ := fgTotal_icode (V := ℕ) o n
  rw [← fgGraph_sound hy]
  exact hy

/-- The graph characterization `↔`, both directions. -/
theorem eval_fgFormula_nat (o : ONote) (n y : ℕ) :
    ℕ ⊧/![y, n] (fgFormula o) ↔ y = ONote.fastGrowing o n := by
  rw [eval_fgFormula (V := ℕ)]
  constructor
  · exact fgGraph_sound
  · rintro rfl; exact fgGraph_total o n

/-! ### The lower half -/

/-- **Wainer, lower half.**  For every normal-form `o : ONote`, the function `fastGrowing o` has a
Σ₁-definable graph `φ(y, n) ↔ y = fastGrowing o n` whose totality `∀n ∃y φ` PA proves. -/
theorem fastGrowing_provably_total (o : ONote) (_ho : o.NF) :
    ∃ φ : Semisentence ℒₒᵣ 2, Bounding.Hierarchy ℬ[<, ℒₒᵣ] 𝚺 1 φ ∧
      (∀ n y : ℕ, ℕ ⊧/![y, n] φ ↔ y = ONote.fastGrowing o n) ∧
      𝗣𝗔 ⊢ ↑(∀¹ ∃¹ φ : Sentence ℒₒᵣ) :=
  ⟨fgFormula o, hierarchy_fgFormula o, eval_fgFormula_nat o, peano_fgFormula o⟩

/-! ### Anti-vacuity anchors -/

/-- At `o = 0` the produced formula reads as the successor function. -/
example (n y : ℕ) : ℕ ⊧/![y, n] (fgFormula 0) ↔ y = n + 1 := by
  rw [eval_fgFormula_nat 0, ONote.fastGrowing_zero]

/-- At `o = 1` it reads as doubling. -/
example (n y : ℕ) : ℕ ⊧/![y, n] (fgFormula 1) ↔ y = 2 * n := by
  rw [eval_fgFormula_nat 1, ONote.fastGrowing_one]

end GoodsteinPA.WainerLower
