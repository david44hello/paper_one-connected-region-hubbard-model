-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Gram.Kinetic
public import HubbardRegion.Gram.Transform

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Ortho
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate ComplexOrder
variable {d : Dim} {j : ℕ} {X : Type}

variable [MeasurableSpace X] {D : Geometry d X} {F : Field d X j}

lemma measurable_density (h : SobolevTuple D F) : AEMeasurable (density F) D.vol := by
  unfold density
  exact Finset.aemeasurable_fun_sum _ fun i _ => (h i).1.aestronglyMeasurable.aemeasurable.norm.pow_const 2

lemma phase_nullMeasurable (h : SobolevTuple D F) : NullMeasurableSet (phase F) D.vol :=
  (measurable_density h).nullMeasurableSet_preimage measurableSet_Ioi

lemma projected_memLp (h : SobolevTuple D F) {f : X → Spinor} (hf : MemLp f 2 D.vol) :
    MemLp (fun x => project F x (f x)) 2 D.vol := by
  refine hf.mono ?_ (Eventually.of_forall fun x => project_contraction F x (f x))
  have hm : AEMeasurable (fun x => ((density F x : ℂ))⁻¹) D.vol :=
    (Complex.continuous_ofReal.measurable.comp_aemeasurable (measurable_density h)).inv
  refine hm.aestronglyMeasurable.smul ?_
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
    ((h i).1.aestronglyMeasurable.inner (𝕜 := ℂ) hf.aestronglyMeasurable).smul
      (h i).1.aestronglyMeasurable

lemma integrable_cost (h : SobolevTuple D F) : Integrable (kineticDensity F) D.vol := by
  unfold kineticDensity
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun a _ => ?_
  have hf := ((h i).2 a).1
  have hp := projected_memLp h hf
  exact (hp.integrable_norm_pow (p := 2) (by decide)).add
    (((hf.sub hp).integrable_norm_pow (p := 2) (by decide)).const_mul (alpha d))

lemma kinetic_mix (A : Matrix (Fin j) (Fin j) ℂ)
    (h : SobolevTuple D F) (hr : RankOne D F) :
    kinetic D (corrected A F) ≤ ‖A‖ ^ 2 * kinetic D F := by
  let G := corrected A F
  have hg : SobolevTuple D G := corrected_h1 h A
  have hi := integrable_cost h
  calc
    kinetic D G ≤ ∫ x in phase G, ‖A‖ ^ 2 * kineticDensity F x ∂D.vol := by
      apply integral_mono_ae (integrable_cost hg).integrableOn (hi.const_mul _).integrableOn
      filter_upwards [ae_restrict_of_ae hr, ae_restrict_mem₀ (phase_nullMeasurable hg)] with x hx hx'
      exact cost_mix_le (F := F) (A := A) hx hx'
    _ = ‖A‖ ^ 2 * ∫ x in phase G, kineticDensity F x ∂D.vol := integral_const_mul _ _
    _ ≤ ‖A‖ ^ 2 * kinetic D F := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      exact setIntegral_mono_set hi.integrableOn
        (Eventually.of_forall fun x => kineticDensity_nonneg F x)
        (Eventually.of_forall fun _ hx => corrected_phase A F hx)

end Ortho

end HubbardRegion
