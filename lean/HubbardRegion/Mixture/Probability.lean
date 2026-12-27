-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Mixture.Concentration
public import HubbardRegion.Regions

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Mixture
variable {ι : ℕ → Type} [∀ n, Fintype (ι n)] {p E y : ∀ n, ι n → ℝ} {b c : ℝ}

variable {X : Type} [MeasurableSpace X]

def mixture {I : Type} [Fintype I] {w : I → ℝ} (hw : Weights w) (z : I → X) :
    ProbabilityMeasure X := by
  refine ⟨∑ i, ENNReal.ofReal (w i) • Measure.dirac (z i),⟨?_⟩⟩
  rw [Measure.finsetSum_apply]
  simp only [Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw.pos i),hw.sum,ENNReal.ofReal_one]

variable [TopologicalSpace X] [BorelSpace X] [CompactSpace X] [T2Space X]

omit [CompactSpace X] in
lemma integral_mixture {I : Type} [Fintype I] {w : I → ℝ} (hw : Weights w)
    (z : I → X) (G : C(X,ℝ)) :
    (∫ x, G x ∂(mixture hw z : Measure X)) = mean w (fun i => G (z i)) := by
  change (∫ x, G x ∂(∑ i, ENNReal.ofReal (w i) • Measure.dirac (z i))) = _
  rw [integral_finsetSum_measure _]
  · simp [mean,integral_smul_measure,ENNReal.toReal_ofReal (hw.pos _)]
  · intro i _
    exact (integrable_dirac (f := G) (by finiteness)).smul_measure ENNReal.ofReal_ne_top

omit [T2Space X] in
lemma test_continuous (G : C(X,ℝ)) : Continuous (fun μ : ProbabilityMeasure X =>
    ∫ x, G x ∂(μ : Measure X)) :=
  ProbabilityMeasure.continuous_integral_boundedContinuousFunction (BoundedContinuousFunction.mkOfCompact G)

variable [TopologicalSpace.MetrizableSpace X]

lemma mixture_subseq (h : ∀ n, Weights (p n)) (z : ∀ n, ι n → X) :
    ∃ (k : ℕ → ℕ) (m : ProbabilityMeasure X), StrictMono k ∧
      ∀ G : C(X,ℝ), Tendsto (fun n => mean (p (k n)) (fun i => G (z (k n) i)))
        atTop (𝓝 (∫ x, G x ∂(m : Measure X))) := by
  let P := fun n => mixture (h n) (z n)
  obtain ⟨m,k,hk,hm⟩ := CompactSpace.tendsto_subseq P
  refine ⟨k,m,hk,fun G => ?_⟩
  exact (((test_continuous G).tendsto m).comp hm).congr
    (fun n => integral_mixture (h (k n)) (z (k n)) G)

end Mixture

end HubbardRegion
