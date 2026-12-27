-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Orbital.Relocate

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Relocate
open Discrete Orbital
variable {V W : Type} [AddCommGroup V] [AddCommGroup W] [DecidableEq W]
    {K : Kernel V} {c : Chart V W} {z : V} {w : W}

structure Matches (c : Chart V W) (K : Kernel V) (z : V) (w : W) : Prop where
  plus : ∀ x ∈ K.sites, c.place (x+z) = c.place x + w
  minus : ∀ x ∈ K.sites, c.place (x-z) = c.place x - w

omit [AddCommGroup V] in
lemma off_bond (hk : AdmissibleKernel K) (a : ℝ) {x y : V}
    (hx : x ∉ K.sites) (hy : y ∉ K.sites) : bondContribution K a x y = 0 := by
  simp [bondContribution,((hk.2.1 x hx).2 x).1,((hk.2.1 y hy).2 y).1,
    ((hk.2.1 x hx).2 y).1,((hk.2.1 x hx).2 y).2]

lemma Matches.bond (h : Matches c K z w) (hk : AdmissibleKernel K) (a : ℝ) (x : V) :
    bondContribution (move c K) a (c.place x) (c.place x + w) =
      bondContribution K a x (x+z) := by
  by_cases he : c.place (x+z) = c.place x + w
  · rw [← he]
    simp only [bondContribution,move_P,move_Γ]
  have hx : x ∉ K.sites := fun hx => he (h.plus x hx)
  have hy : x+z ∉ K.sites := by
    intro hy
    have hm := h.minus _ hy
    rw [add_sub_cancel_right] at hm
    exact he (eq_sub_iff_add_eq.mp hm).symm
  have hn : c.place x + w ∉ (move c K).sites := by
    intro hn
    obtain ⟨y,hy',he'⟩ := Finset.mem_image.mp hn
    have hm := h.minus _ hy'
    rw [he',add_sub_cancel_right] at hm
    have hx' := c.inverse.injective hm
    exact hy (by rwa [← hx',sub_add_cancel])
  rw [off_bond hk a hx hy,off_bond (admissible_move c hk) a _ hn]
  intro hx'
  obtain ⟨y,hy',he'⟩ := Finset.mem_image.mp hx'
  exact hx (c.inverse.injective he' ▸ hy')

variable [Fintype V]

lemma Matches.cost (h : Matches c K z w) (hk : AdmissibleKernel K) (a : ℝ) :
    shiftCost (move c K) a w = shiftCost K a z := by
  unfold shiftCost
  rw [tsum_eq_sum (s := Finset.univ.image c.place) ?_,tsum_fintype,
    Finset.sum_image c.inverse.injective.injOn]
  · exact Finset.sum_congr rfl fun x _ => h.bond hk a x
  intro y hy
  apply off_bond (admissible_move c hk)
  · exact fun h' => hy (Finset.image_mono c.place (Finset.subset_univ K.sites) h')
  intro h'
  obtain ⟨x,hx,he⟩ := Finset.mem_image.mp h'
  exact hy (Finset.mem_image.mpr ⟨x-z,Finset.mem_univ _,by rw [h.minus x hx,he,add_sub_cancel_right]⟩)

theorem functional {d : Dim} {N S : ℕ} {e : Fin d.toNat → V} {e' : Fin d.toNat → W}
    (hk : AdmissibleKernel K) (h : ∀ i s, Valid N S s → Matches c K (s • e i) (s • e' i))
    (a R : ℝ) :
    scaledFunctional d (move c K) a R N S e' = scaledFunctional d K a R N S e := by
  rw [scaledFunctional,scaledFunctional,move_card]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  exact le_antisymm (block_mono fun s hs => le_of_eq
    (congrArg (· / (s:ℝ)^2) ((h i s hs).cost hk a))) (block_mono fun s hs => ge_of_eq
    (congrArg (· / (s:ℝ)^2) ((h i s hs).cost hk a)))
end Relocate

end HubbardRegion
