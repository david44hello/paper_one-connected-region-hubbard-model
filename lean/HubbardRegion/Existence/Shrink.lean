-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Existence.Compress

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Slab

variable {d : Dim} {j : ℕ} {i : Fin d.toNat} {b : ℝ}
variable {F : Field d (Space d) j}


def BoundedBy (F : Field d (Space d) j) (t : Fin d.toNat → ℝ) : Prop :=
  ∀ᵐ x ∂volume, x ∈ phase F → ∀ k, x k ∈ Set.Icc 0 (t k)

lemma compress_bound {t : Fin d.toNat → ℝ} (hf : BoundedBy F t) (hb : 0 ≤ b)
    (hu : b ≤ t i - 1) :
    BoundedBy (compress i b F) (Function.update t i (t i - 1)) := by
  filter_upwards [move_ae hf i b] with x hx hp k
  have hk := hx hp k
  by_cases he : k = i
  · subst k
    rw [Function.update_self]
    by_cases hl : x i < b
    · simpa only [close, ite_eq_left hl] using
        (show (close i b x) i ∈ Set.Icc 0 (t i - 1) from
          ⟨hk.1, by rw [close, ite_eq_left hl]; linarith⟩)
    · rw [close, ite_eq_right hl, shifted_at] at hk
      exact ⟨by linarith, by linarith [hk.2]⟩
  · rw [Function.update_of_ne he]
    by_cases hl : x i < b
    · simpa only [close, ite_eq_left hl] using hk
    · rw [close, ite_eq_right hl, shifted_else _ _ _ he] at hk
      exact hk

def GapSupply (d : Dim) (j : ℕ) (L : ℝ) : Prop :=
  ∀ M ≥ L, ∀ F : Field d (Space d) j, boxClass d j M F →
    energy (whole d) F = boxCost d j M →
    ∀ i : Fin d.toNat, ∃ b : ℝ, 0 ≤ b ∧ b ≤ M - 1 ∧ Gap F i b

theorem reduce_box {L M : ℝ} (hs : GapSupply d j L) (hm : L ≤ M)
    (hf : boxClass d j M F) (he : energy (whole d) F = boxCost d j M) :
    ∃ G, boxClass d j (M-1) G ∧ energy (whole d) G = boxCost d j M := by
  let t (s : Finset (Fin d.toNat)) (a : Fin d.toNat) : ℝ := if a ∈ s then M-1 else M
  have h (s : Finset (Fin d.toNat)) : ∃ G : Field d (Space d) j, Competitor (whole d) G ∧
      BoundedBy G (t s) ∧ energy (whole d) G = boxCost d j M := by
    induction s using Finset.induction_on with
    | empty => exact ⟨F,hf.1,by simpa only [BoundedBy,t, Finset.notMem_empty, ite_false] using hf.2,he⟩
    | @insert a s ha ih =>
      obtain ⟨G,hg,hb,he'⟩ := ih
      have hbox : boxClass d j M G := by
        refine ⟨hg, ?_⟩
        filter_upwards [hb] with x hx hp k
        have hk := hx hp k
        exact ⟨hk.1,hk.2.trans (by unfold t; split_ifs <;> linarith)⟩
      obtain ⟨b,hb0,hb1,hgap⟩ := hs M hm G hbox he' a
      obtain ⟨hc,hq⟩ := compress_energy hg hgap
      refine ⟨compress a b G,hc,?_,hq.trans he'⟩
      have ht : t (insert a s) = Function.update (t s) a (t s a - 1) := by
        funext k
        by_cases hk : k = a <;> simp [t,hk,ha]
      rw [ht]
      exact compress_bound hb hb0 (by simpa [t, ha] using hb1)
  obtain ⟨G,hg,hb,he'⟩ := h Finset.univ
  exact ⟨G,⟨hg,by simpa only [BoundedBy,t, Finset.mem_univ, ite_true] using hb⟩,he'⟩

end Slab

end HubbardRegion
