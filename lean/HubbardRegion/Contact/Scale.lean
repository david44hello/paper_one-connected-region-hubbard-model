-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Contact.RampEnergy
public import HubbardRegion.Variation.Contract

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Contact
open Closure Ortho
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X] {D : Geometry d X}
  {F : Field d X j}

open Variation
variable {R r : ℝ} {U : Set (Space d)} {u : X → ℝ}
  {du : Fin d.toNat → X → ℝ} {φ : Space d → ℝ}

def rescale (φ : Space d → ℝ) (r : ℝ) (x : Space d) := φ (r⁻¹ • x)

lemma rescale_smooth (hφ : ContDiff ℝ ∞ φ) (r : ℝ) :
    ContDiff ℝ ∞ (rescale φ r) := by
  have h : ContDiff ℝ ∞ (fun x : Space d => r⁻¹ • x) := by fun_prop
  exact hφ.comp h

lemma rescale_at (hφ : ContDiff ℝ ∞ φ) (r : ℝ) (x v : Space d) :
    fderiv ℝ (rescale φ r) x v = r⁻¹ * fderiv ℝ φ (r⁻¹ • x) v := by
  have hd := ((hφ.differentiable (by simp) (r⁻¹ • x)).hasFDerivAt).comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul r⁻¹)
  change HasFDerivAt (rescale φ r) _ x at hd
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply,smul_apply,ContinuousLinearMap.id_apply,
    map_smul,smul_eq_mul]

lemma scaled_test (hφ : InteriorTest (Metric.ball 0 2) φ) (hr : 0 < r) :
    InteriorTest (Metric.ball 0 (2*r)) (rescale φ r) := by
  let e : Space d ≃ₜ Space d := Homeomorph.smulOfNeZero (r⁻¹) (inv_ne_zero hr.ne')
  have he : rescale φ r = φ ∘ (e : Space d ≃ₜ Space d) := rfl
  refine ⟨rescale_smooth hφ.1 r,by rw [he]; exact hφ.2.1.comp_homeomorph e,?_⟩
  intro x hx
  rw [he] at hx
  have hy : r⁻¹ • x ∈ Metric.ball (0 : Space d) 2 :=
    hφ.2.2 (tsupport_comp_subset_preimage φ e.continuous hx)
  rw [Metric.mem_ball,dist_zero_right,norm_smul,norm_inv,Real.norm_eq_abs,
    abs_of_pos hr,inv_mul_lt_iff₀ hr] at hy
  rwa [Metric.mem_ball,dist_zero_right,mul_comm]

lemma scale_l2 {f : Space d → Spinor} (hf : MemLp f 2 volume) (hr : 0 < r) :
    MemLp (fun x => f (r • x)) 2 volume := by
  have hm : MemLp f 2 (Measure.map (fun x => r • x) volume) := by
    rw [Measure.map_addHaar_smul volume hr.ne']
    exact hf.smul_measure ENNReal.ofReal_ne_top
  exact hm.comp_of_map (measurable_const_smul r).aemeasurable

def zoom (G : Field d (Space d) j) (r : ℝ) := blowUp (whole d) G 0 r

lemma scale_integral {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (hr : 0 < r)
    (f : Space d → Y) :
    (∫ x, f (r • x)) = (r^d.toNat)⁻¹ • ∫ x, f x := by
  rw [Measure.integral_comp_smul_of_nonneg volume f r (hR := hr.le),finrank_euclideanSpace_fin]

lemma zoom_h1 {G : Field d (Space d) j} (hf : SobolevTuple (whole d) G) (hr : 0 < r) :
    SobolevTuple (whole d) (zoom G r) := by
  intro i
  simp only [zoom,blowUp,whole,id_eq,zero_add]
  have hv := (scale_l2 (f := G.value i) (hf i).1 hr).const_smul r⁻¹
  refine ⟨hv,fun k => ?_⟩
  have hg := scale_l2 (f := G.grad i k) ((hf i).2 k).1 hr
  refine ⟨hg,hv.locallyIntegrable (by norm_num),hg.locallyIntegrable (by norm_num),?_⟩
  intro ψ hψ hc
  have hw : WeakPartial (axis (d := d) k) (G.value i) (G.grad i k) := ((hf i).2 k).2
  have hc' : HasCompactSupport (rescale ψ r) :=
    hc.comp_homeomorph (Homeomorph.smulOfNeZero (r⁻¹) (inv_ne_zero hr.ne'))
  have he := hw.2.2 _ (rescale_smooth hψ r) hc'
  have h := congrArg (fun z => (r^d.toNat)⁻¹ • z) he
  simp only [smul_neg,← scale_integral hr,rescale_at hψ r] at h
  simpa only [rescale,inv_smul_smul₀ hr.ne',mul_smul,smul_comm r⁻¹,Function.comp_apply,id_eq] using h

lemma zoom_rank {G : Field d (Space d) j} (hf : RankOne (whole d) G) (hr : 0 < r) :
    RankOne (whole d) (zoom G r) := by
  have hm := Measure.quasiMeasurePreserving_smul (volume : Measure (Space d)) hr.ne'
  filter_upwards [hm.ae hf] with x hx
  obtain ⟨w,hw⟩ := hx
  refine ⟨w,fun i => ?_⟩
  obtain ⟨z,hz⟩ := hw i
  refine ⟨(↑r⁻¹:ℂ)*z,?_⟩
  simp only [zoom,blowUp,whole,id_eq,zero_add,hz,RCLike.real_smul_eq_coe_smul (K := ℂ),
    RCLike.ofReal_eq_complex_ofReal,Complex.ofReal_inv,mul_smul]

end Contact

end HubbardRegion
