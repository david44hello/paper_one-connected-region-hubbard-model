-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Variation.LocalLift

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Variation
open Ortho
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder Matrix
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X]
  {D : Geometry d X} {F G : Field d X j}

open Closure

omit [MeasurableSpace X] in
lemma normGrad_eq {x : X} {du : Fin d.toNat → X → ℝ} (hc : Chain F du x)
    (hz : x ∉ phase F → ∀ k, du k x = 0) (k : Fin d.toNat) :
    normGrad F k x = du k x := by
  by_cases hx : x ∈ phase F
  · have hp : 0 < magnitude F x := Real.sqrt_pos.mpr hx
    rw [normGrad,← hc k,mul_div_cancel_left₀ _ hp.ne']
  rw [normGrad_zero F hx,hz hx]

lemma torus_weak {l : Period} {F : Field d (Torus d l) j}
    (hf : SobolevTuple (periodic d l) F) (a : Fin d.toNat)
    (φ : Space d → ℝ) (hp : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ x, φ x * normGrad F a ((periodic d l).cover x)) =
      -(∫ x, fderiv ℝ φ x (axis (d := d) a) * magnitude F ((periodic d l).cover x)) := by
  obtain ⟨b,hs,ht,_,he,_⟩ := OAI.Bernoulli.exists_cutoff hc.isCompact isOpen_univ
    (Set.subset_univ _)
  let H := Cutoff.trim b (lift (periodic d l) F)
  obtain ⟨du,hu,hchain,hzero⟩ := norm_rule_whole d j H (cut_lift hf hs ht)
  have hloc (x) (hx : x ∈ tsupport φ) :
      magnitude H x = magnitude F ((periodic d l).cover x) ∧
      normGrad H a x = normGrad F a ((periodic d l).cover x) := by
    have hb : b =ᶠ[𝓝 x] fun _ => 1 := he.filter_mono (nhds_le_nhdsSet hx)
    simp [magnitude,normGrad,density,H,Cutoff.trim,lift,hb.eq_of_nhds,hb.fderiv_eq]
  refine Eq.trans ?_ (((hu.2 a).2 φ hp hc).trans ?_)
  · apply integral_congr_ae
    filter_upwards [show ∀ᵐ x ∂volume, Chain H du x from hchain,
      show ∀ᵐ x ∂volume, x ∉ phase H → ∀ k, du k x = 0 from hzero] with x hx hz
    by_cases hm : x ∈ tsupport φ
    · rw [← (hloc x hm).2,normGrad_eq hx hz]
      rfl
    · simp [image_eq_zero_of_notMem_tsupport hm]
  · congr 1
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    by_cases hm : x ∈ tsupport φ
    · exact congrArg (fun z => fderiv ℝ φ x (axis (d := d) a) * z) (hloc x hm).1
    · simp [fderiv_of_notMem_tsupport ℝ hm]

theorem norm_rule_periodic (d : Dim) (l : Period) (j : ℕ) : NormRule (periodic d l) j := by
  intro F hf
  have hm : AEMeasurable (magnitude F) (periodic d l).vol :=
    Real.continuous_sqrt.measurable.comp_aemeasurable (measurable_density hf)
  refine ⟨normGrad F, ⟨?_,fun a => ⟨normGrad_mem hf a,torus_weak hf a⟩⟩,
    Eventually.of_forall (normGrad_chain F),Eventually.of_forall (fun _ => normGrad_zero F)⟩
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  simp only [Real.norm_eq_abs,sq_abs,sq_magnitude]
  exact density_integrable hf

end Variation

end HubbardRegion
