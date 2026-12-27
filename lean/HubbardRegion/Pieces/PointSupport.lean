-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Regions

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Pieces

theorem point_support {d : Dim} {j : ℕ} {l : Period} (p : Law d l j) :
    ∀ᵐ x ∂(p : Measure (Points d l j)), ∀ i, x i ∈ region p := by
  rw [ae_all_iff]
  intro i
  let ν := (p : Measure (Points d l j)).map (fun x => x i)
  have he : ν ≤ intensity p := by
    unfold intensity
    exact Finset.single_le_sum (f := fun k => (p : Measure (Points d l j)).map (fun x => x k))
      (fun _ _ => bot_le) (Finset.mem_univ i)
  have hs : ∀ᵐ x ∂ν, x ∈ region p :=
    (show ∀ᵐ x ∂ν, x ∈ ν.support from Measure.support_mem_ae).mono fun _ hx => Measure.support_mono he hx
  exact (ae_map_iff (measurable_pi_apply i).aemeasurable
    (show MeasurableSet {x | x ∈ region p} from Measure.isClosed_support.measurableSet)).mp hs

theorem identify_support {d : Dim} {j : ℕ} {l : Period} (p : Law d l j)
    (ρ : Torus d l → ℝ) (hr : Integrable ρ (periodic d l).vol)
    (_hn : ∀ x, 0 ≤ ρ x)
    (hi : intensity p = (periodic d l).vol.withDensity (fun x => ENNReal.ofReal (ρ x)))
    (A : Set (Torus d l)) (ha : A =ᵐ[(periodic d l).vol] {x | 0 < ρ x}) :
    region p = ((periodic d l).vol.restrict A).support := by
  rw [region,hi,Measure.restrict_congr_set ha]
  have hm : AEMeasurable (fun x => ENNReal.ofReal (ρ x)) (periodic d l).vol :=
    hr.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have he : {x | ENNReal.ofReal (ρ x) ≠ 0} = {x | 0 < ρ x} := by ext; simp
  rw [← he]

  apply Set.Subset.antisymm
  · apply Measure.AbsolutelyContinuous.support_mono
    rw [← Measure.ae_le_iff_absolutelyContinuous]
    exact fun _ hs => (ae_withDensity_iff_ae_restrict' hm).mpr hs
  apply Measure.AbsolutelyContinuous.support_mono
  rw [← Measure.ae_le_iff_absolutelyContinuous]
  exact fun _ hs => (ae_withDensity_iff_ae_restrict' hm).mp hs

end Pieces
end HubbardRegion
