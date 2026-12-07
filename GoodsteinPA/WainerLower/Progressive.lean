/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
module

public import GoodsteinPA.WainerLower.FastGrowingGraph
import Aesop.Main
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Totality of the fast-growing hierarchy is progressive along fundamental sequences

`fgTotal c` says `f_c` is total.  It is closed under the three fundamental-sequence clauses:

* `c = 0`: one singleton witness `{⟪⟪0,n⟫,⟪n+1,0⟫⟫}`;
* `c` a limit: `f_c(n) = f_{c[n]}(n)`, so totality of `c[n]` at `n` suffices;
* `c` a successor with predecessor `p`: a `𝚺₁` induction on `j ≤ n` builds the iteration
  sequence `u` with `u₀ = n`, `u_{j+1} = f_p(u_j)`.

No comparison of notations and no normal form is involved: these are exactly the closure
properties Gentzen's jump along fundamental sequences consumes (`GoodsteinPA.WainerLower.Jump`).
-/

open scoped FFL.FirstOrder.Bounding

set_option autoImplicit false

namespace GoodsteinPA.WainerLower

open Classical
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding.HierarchySymbol

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- "`f_c` is total". -/
def fgTotal (c : V) : Prop := ∀ n : V, ∃ y, fgGraph c n y

/-! ### Witness plumbing -/

lemma fgWit_insert {w e : V} (hw : fgWit w) (hj : fgJust (insert e w) e) :
    fgWit (insert e w) := by
  intro ent hent
  rcases mem_bitInsert_iff.mp hent with rfl | hent
  · exact hj
  · exact fgJust_mono (fun x hx => mem_bitInsert_iff.mpr (Or.inr hx)) (hw ent hent)

/-- The entry just inserted is itself a step of the enlarged witness. -/
lemma fgStepIn_self (w c n y u : V) :
    fgStepIn (insert ⟪⟪c, n⟫, ⟪y, u⟫⟫ w) c n y := by
  refine ⟨u, ?_, mem_bitInsert_iff.mpr (Or.inl rfl)⟩
  refine lt_of_le_of_lt (le_trans (le_pair_right y u) (le_pair_right ⟪c, n⟫ ⟪y, u⟫)) ?_
  exact lt_of_mem (mem_bitInsert_iff.mpr (Or.inl rfl))

lemma subset_insert_self (e w : V) : w ⊆ insert e w :=
  fun _ hx => mem_bitInsert_iff.mpr (Or.inr hx)

/-! ### The three clauses -/

lemma fgTotal_zero : fgTotal (0 : V) := by
  intro n
  refine ⟨n + 1, ({⟪⟪(0 : V), n⟫, ⟪n + 1, 0⟫⟫} : V), ?_, ?_⟩
  · intro ent hent
    rcases mem_singleton_iff.mp hent with rfl
    simp [fgJust]
  · exact ⟨0, pos_of_nonempty (mem_singleton_iff.mpr rfl), mem_singleton_iff.mpr rfl⟩

lemma fgTotal_limit {c : V} (hk : π₁ (ifd c 0) = 2)
    (ih : ∀ n : V, fgTotal (π₂ (ifd c n))) : fgTotal c := by
  intro n₀
  have hk' : π₁ (ifd c n₀) = 2 := by rw [ifd_kind_indep n₀ 0 c, hk]
  obtain ⟨y, w, hw, hstep⟩ := ih n₀ n₀
  refine ⟨y, insert ⟪⟪c, n₀⟫, ⟪y, (0 : V)⟫⟫ w, ?_, fgStepIn_self _ _ _ _ _⟩
  refine fgWit_insert hw ?_
  simp only [fgJust, pi₁_pair, pi₂_pair]
  exact Or.inr (Or.inr ⟨hk', fgStepIn_mono (subset_insert_self _ _) hstep⟩)

/-- The `𝚺₁` induction of the successor case: an iteration sequence of length `j + 1`
starting at `n`, each step justified by a single witness set. -/
lemma fgIter {p : V} (hp : fgTotal p) (n : V) : ∀ j : V,
    ∃ w u : V, fgWit w ∧ Seq u ∧ lh u = j + 1 ∧ znth u 0 = n ∧
      ∀ i < j, fgStepIn w p (znth u i) (znth u (i + 1)) := by
  intro j
  induction j using ISigma1.sigma1_succ_induction
  · definability
  case zero =>
    refine ⟨∅, !⟦n⟧, ?_, by simp, ?_, ?_, by simp⟩
    · intro ent hent; simp at hent
    · simp
    · exact (singleton_seq n).znth_eq_of_mem ((mem_singleton_seq_iff _ _).mpr rfl)
  case succ j IH =>
    obtain ⟨w, u, hw, hu, hlh, h0, hsteps⟩ := IH
    obtain ⟨y, w₂, hw₂, hstep⟩ := hp (znth u j)
    have hlhc : lh (u ⁀' y) = j + 1 + 1 := by rw [Seq.lh_seqCons y hu, hlh]
    have hold : ∀ i : V, i < j + 1 → znth (u ⁀' y) i = znth u i := by
      intro i hi; exact znth_seqCons_of_lt' hu y (by rw [hlh]; exact hi)
    have hnew : znth (u ⁀' y) (j + 1) = y := by
      have := znth_seqCons_self' hu y; rwa [hlh] at this
    refine ⟨w ∪ w₂, u ⁀' y, fgWit_union hw hw₂, hu.seqCons y, hlhc, ?_, ?_⟩
    · rw [hold 0 (by simp)]; exact h0
    · intro i hi
      rcases lt_or_eq_of_le (le_iff_lt_succ.mpr hi) with hij | rfl
      · have h1 : i < j + 1 := lt_trans hij (by simp)
        rw [hold i h1, hold (i + 1) (by simpa using hij)]
        exact fgStepIn_mono (union_succ_union_left w w₂) (hsteps i hij)
      · rw [hold i (by simp), hnew]
        exact fgStepIn_mono (union_succ_union_right w w₂) hstep

lemma fgTotal_succ {c : V} (hk : π₁ (ifd c 0) = 1) (ih : fgTotal (π₂ (ifd c 0))) :
    fgTotal c := by
  intro n
  obtain ⟨w, u, hw, hu, hlh, h0, hsteps⟩ := fgIter ih n n
  refine ⟨znth u n, insert ⟪⟪c, n⟫, ⟪znth u n, u⟫⟫ w, ?_, fgStepIn_self _ _ _ _ _⟩
  refine fgWit_insert hw ?_
  simp only [fgJust, pi₁_pair, pi₂_pair]
  refine Or.inr (Or.inl ⟨hk, hu, hlh, h0, trivial, fun i hi => ?_⟩)
  exact fgStepIn_mono (subset_insert_self _ _) (hsteps i hi)

end GoodsteinPA.WainerLower
