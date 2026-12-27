-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Regularity

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Pieces

theorem phase_symmDiff {X : Type} [MeasurableSpace X] {μ : Measure X}
    {A : ℕ → Set X} {B : Set X} (hA : ∀ n, NullMeasurableSet (A n) μ)
    (hB : NullMeasurableSet B μ) (hfin : μ B ≠ ⊤)
    (hv : Tendsto (fun n => μ (A n)) atTop (𝓝 (μ B)))
    (he : ∀ᵐ x ∂μ, x ∈ B → ∀ᶠ n in atTop, x ∈ A n) :
    Tendsto (fun n => μ (symmDiff (A n) B)) atTop (𝓝 0) := by
  let C : ℕ → Set X := fun N => {x | x ∈ B ∧ ∀ n, N ≤ n → x ∈ A n}
  have hC_mono : Monotone C := fun N M hNM x hx =>
    ⟨hx.1, fun n hMn => hx.2 n (le_trans hNM hMn)⟩
  have hC_union : μ (⋃ N, C N) = μ B := by
    have hC_sub_B : (⋃ N, C N) ⊆ B := Set.iUnion_subset fun N x hx => hx.1
    have hsub : B \ (⋃ N, C N) ⊆ {x | ¬(x ∈ B → ∀ᶠ n in atTop, x ∈ A n)} := by
      intro x hx himp
      rcases eventually_atTop.mp (himp hx.1) with ⟨N, hN⟩
      exact hx.2 (Set.mem_iUnion.mpr ⟨N, hx.1, hN⟩)
    exact measure_eq_measure_of_null_sdiff hC_sub_B (measure_mono_null hsub (ae_iff.mp he))
  have hC_lim : Tendsto (fun n => μ (C n)) atTop (𝓝 (μ B)) := by
    rw [← hC_union]
    exact tendsto_measure_iUnion_atTop (μ := μ) hC_mono
  have h_const : Tendsto (fun _ : ℕ => μ B) atTop (𝓝 (μ B)) := tendsto_const_nhds
  have h_inter : Tendsto (fun n => μ (A n ∩ B)) atTop (𝓝 (μ B)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hC_lim h_const
      (fun n => measure_mono fun x hx => ⟨hx.2 n le_rfl, hx.1⟩)
      (fun n => measure_mono (Set.inter_subset_right : A n ∩ B ⊆ B))
  have h_inter_fin : ∀ n, μ (A n ∩ B) ≠ ⊤ := fun n =>
    ne_top_of_le_ne_top hfin (measure_mono (Set.inter_subset_right : A n ∩ B ⊆ B))
  have h_sdiff1 : ∀ n, μ (A n \ B) = μ (A n) - μ (A n ∩ B) := by
    intro n
    refine ENNReal.eq_sub_of_add_eq (h_inter_fin n) ?_
    rw [add_comm]
    exact measure_inter_add_sdiff₀ (A n) hB
  have h_sdiff2 : ∀ n, μ (B \ A n) = μ B - μ (A n ∩ B) := by
    intro n
    refine ENNReal.eq_sub_of_add_eq (h_inter_fin n) ?_
    rw [add_comm, Set.inter_comm]
    exact measure_inter_add_sdiff₀ B (hA n)
  have h_eq : (fun n => μ (symmDiff (A n) B)) =
      fun n => (μ (A n) - μ (A n ∩ B)) + (μ B - μ (A n ∩ B)) := by
    funext n
    rw [measure_symmDiff_eq (hA n) hB, h_sdiff1 n, h_sdiff2 n]
  have h_lim1 : Tendsto (fun n => μ (A n) - μ (A n ∩ B)) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.sub hv h_inter (Or.inl hfin)
    rwa [tsub_self] at h
  have h_lim2 : Tendsto (fun n => μ B - μ (A n ∩ B)) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.sub h_const h_inter (Or.inl hfin)
    rwa [tsub_self] at h
  rw [h_eq]
  have h_add := Filter.Tendsto.add h_lim1 h_lim2
  rwa [add_zero] at h_add

end Pieces
end HubbardRegion
