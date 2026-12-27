-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Variation.Norm
public import HubbardRegion.Growth.Product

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

open Pieces Closure

lemma local_l2 {l : Period} {E : Type} [NormedAddCommGroup E]
    {u : Torus d l → E} (hu : MemLp u 2 (periodic d l).vol)
    {K : Set (Space d)} (hK : IsCompact K) :
    MemLp (u ∘ (periodic d l).cover) 2 (volume.restrict K) := by
  have hm := locallyIntegrable_comp_cover d l hu
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable.restrict]
  obtain ⟨N,hN⟩ := exists_boxIdx_of_isCompact d l hK
  refine IntegrableOn.mono_set ?_ hN
  rw [integrableOn_finset_iUnion]
  exact fun k _ => (hu.comp_measurePreserving (measurePreserving_halfCell d l k)).integrable_norm_pow
    (p := 2) (by decide)

lemma local_product {l : Period} {u : Torus d l → Spinor}
    (hu : MemLp u 2 (periodic d l).vol)
    {a : Space d → ℝ} (ha : Continuous a) (hc : HasCompactSupport a) :
    MemLp (fun x => a x • u ((periodic d l).cover x)) 2 volume := by
  have hl := local_l2 hu hc.isCompact
  have hv : MemLp ((tsupport a).indicator (u ∘ (periodic d l).cover)) 2 volume :=
    (memLp_indicator_iff_restrict (isClosed_tsupport a).measurableSet.nullMeasurableSet).mpr hl
  have hb : MemLp a ∞ volume := ha.memLp_of_hasCompactSupport hc
  apply (hb.smul hv).ae_eq
  refine Eventually.of_forall fun x => ?_
  by_cases hx : x ∈ tsupport a
  · simp [Set.indicator_of_mem hx]
  · simp [image_eq_zero_of_notMem_tsupport hx]

lemma cut_lift {l : Period} {F : Field d (Torus d l) j}
    (hf : SobolevTuple (periodic d l) F) {a : Space d → ℝ} (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) :
    SobolevTuple (whole d) (Cutoff.trim a (lift (periodic d l) F)) := by
  intro i
  refine ⟨local_product (hf i).1 ha.continuous hc,fun k =>
    ⟨(local_product ((hf i).2 k).1 ha.continuous hc).add (local_product (hf i).1
      ((ha.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ _)),
      Growth.weak_product ((hf i).2 k).2 ha⟩⟩

def normGrad (F : Field d X j) (a : Fin d.toNat) (x : X) :=
  (∑ i, ⟪F.value i x, F.grad i a x⟫_ℝ) / magnitude F x

omit [MeasurableSpace X] in
lemma normGrad_zero (F : Field d X j) {x : X} (hx : x ∉ phase F) (a : Fin d.toNat) :
    normGrad F a x = 0 := by simp [normGrad,zero_off_phase F hx]

omit [MeasurableSpace X] in
lemma normGrad_chain (F : Field d X j) (x : X) : Chain F (normGrad F) x := by
  intro a
  by_cases hx : x ∈ phase F
  · have hm : 0 < magnitude F x := Real.sqrt_pos.mpr hx
    unfold normGrad
    field_simp
  simp [normGrad_zero F hx,zero_off_phase F hx]

lemma normGrad_mem (hf : SobolevTuple D F) (a : Fin d.toNat) :
    MemLp (normGrad F a) 2 D.vol := by
  have hm : MemLp (fun x => ∑ i, ‖F.grad i a x‖) 2 D.vol :=
    memLp_finsetSum _ fun i _ => ((hf i).2 a).1.norm
  have hv : AEStronglyMeasurable (fun x => ∑ i, ⟪F.value i x,F.grad i a x⟫_ℝ) D.vol :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
      (hf i).1.aestronglyMeasurable.inner ((hf i).2 a).1.aestronglyMeasurable
  have hu : AEMeasurable (magnitude F) D.vol :=
    Real.continuous_sqrt.measurable.comp_aemeasurable (measurable_density hf)
  refine hm.mono (hv.aemeasurable.div hu).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ phase F
  · have hp : 0 < magnitude F x := Real.sqrt_pos.mpr hx
    rw [normGrad,norm_div,Real.norm_eq_abs (magnitude F x),abs_of_pos hp,div_le_iff₀ hp]
    refine (norm_sum_le _ _).trans ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _),
      mul_comm,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (component_le F x i) (norm_nonneg _))
  rw [normGrad_zero F hx,norm_zero]
  exact norm_nonneg _

end Variation

end HubbardRegion
