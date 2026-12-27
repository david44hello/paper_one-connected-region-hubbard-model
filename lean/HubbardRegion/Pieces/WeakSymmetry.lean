-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Mixture.Borel

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Pieces

theorem symmetry_limit {d : Dim} {j : ℕ} {l : Period} {p : ℕ → Law d l j} {q : Law d l j}
    (h : ∀ n, symmetricLaw (p n)) (ht : Tendsto p atTop (𝓝 q)) : symmetricLaw q := by
  have : BorelSpace (Points d l j) := Mixture.points_borel _ _ _
  intro σ
  let f := fun x : Points d l j => x ∘ σ
  have hc : Continuous f := by unfold f; fun_prop
  have he (n) : (p n).map f = p n := ProbabilityMeasure.toMeasure_injective (h n σ)
  have hw := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous p q ht hc
  simp_rw [he] at hw
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hw ht)

theorem intensity_by_tests {d : Dim} {j : ℕ} {l : Period} (p : Law d l j)
    (ρ : Torus d l → ℝ) (hr : Integrable ρ (periodic d l).vol)
    (hn : ∀ x, 0 ≤ ρ x)
    (ht : ∀ g : C(Torus d l, ℝ), testMean (⟨fun x => ∑ i, g (x i), by fun_prop⟩ : C(Points d l j, ℝ)) p =
      ∫ x, ρ x * g x ∂(periodic d l).vol) :
    intensity p = (periodic d l).vol.withDensity (fun x => ENNReal.ofReal (ρ x)) := by
  have hm := hr.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have : IsFiniteMeasure ((periodic d l).vol.withDensity fun x => ENNReal.ofReal (ρ x)) :=
    isFiniteMeasure_withDensity ((lintegral_ofReal_ne_top_iff_integrable
      hr.aestronglyMeasurable (Eventually.of_forall hn)).mpr hr)
  have : IsFiniteMeasure (intensity p) := by unfold intensity; infer_instance
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  rw [integral_withDensity_eq_integral_toReal_smul₀ hm (Eventually.of_forall fun _ =>
    ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul]
  let G : C(Torus d l,ℝ) := ⟨g,g.continuous⟩
  have he := ht G
  simp only [testMean,ContinuousMap.coe_mk,G] at he
  rw [← he,intensity,integral_finsetSum_measure,integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ =>
      integral_map (measurable_pi_apply i).aemeasurable g.continuous.aestronglyMeasurable
  · intro i _
    exact (g.continuous.comp (continuous_apply i)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  intro i _
  exact g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
end Pieces
end HubbardRegion
