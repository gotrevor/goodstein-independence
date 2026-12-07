/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
module

public import GoodsteinPA.WainerLower.Main
public import GoodsteinPA.WainerGeneral

@[expose] public section

/-!
# Wainer's classification of the PA-provably total functions

Both halves: the upper half is `GoodsteinPA.Wainer.pa_provable_pi2_eventually_witnessed_below_fastGrowing`
(`WainerGeneral.lean`), the lower half `GoodsteinPA.WainerLower.fastGrowing_provably_total`
(`WainerLower/Main.lean`).
-/

open scoped FFL.FirstOrder.Bounding

namespace GoodsteinPA.WainerLower

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- **Wainer's classification** of PA's provably total functions: every PA-provable Π₂ sentence
has witnesses eventually below some `fastGrowing o` with `o < ε₀` (upper half), and every such
`fastGrowing o` is itself PA-provably total (lower half). -/
theorem wainer_classification :
    (∀ (φ : Semisentence ℒₒᵣ 2), Bounding.Hierarchy ℬ[<, ℒₒᵣ] 𝚺 1 φ →
        𝗣𝗔 ⊢ ↑(∀¹ ∃¹ φ : Sentence ℒₒᵣ) →
        ∃ o : ONote, o.NF ∧ ∃ M : ℕ, ∀ m, M ≤ m →
          ∃ N ≤ ONote.fastGrowing o m, ℕ ⊧/![N, m] φ) ∧
    (∀ o : ONote, o.NF →
        ∃ φ : Semisentence ℒₒᵣ 2, Bounding.Hierarchy ℬ[<, ℒₒᵣ] 𝚺 1 φ ∧
          (∀ n y : ℕ, ℕ ⊧/![y, n] φ ↔ y = ONote.fastGrowing o n) ∧
          𝗣𝗔 ⊢ ↑(∀¹ ∃¹ φ : Sentence ℒₒᵣ)) :=
  ⟨fun φ hφ h ↦ GoodsteinPA.Wainer.pa_provable_pi2_eventually_witnessed_below_fastGrowing φ hφ h,
   fastGrowing_provably_total⟩

end GoodsteinPA.WainerLower
