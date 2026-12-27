-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Smooth.Mollify
public import HubbardRegion.Contact.Direction

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Contact
open Closure Ortho
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X] {D : Geometry d X}
  {F : Field d X j}

open scoped Convolution
open OAI.Bernoulli.SobolevDensity
variable {U : Set (Space d)} {f : Space d → Spinor}

def Stationary (U : Set (Space d)) (f : Space d → Spinor) : Prop :=
  ∀ φ, InteriorTest U φ → ∀ v : Space d, (∫ x, fderiv ℝ φ x v • f x) = 0

lemma constant_derivative (hf : MemLp f 2 volume) (hz : Stationary U f)
    (n : ℕ) (x : Space d) (hx : Metric.closedBall x (bumps d.toNat n).rOut ⊆ U) :
    HasFDerivAt (Smooth.regularize n f) (0 : Space d →L[ℝ] Spinor) x := by
  let b := bumps d.toNat n
  let κ := b.normed volume
  let L : ℝ →L[ℝ] Spinor →L[ℝ] Spinor := ContinuousLinearMap.lsmul ℝ ℝ
  have hκ : OAI.Bernoulli.Test Set.univ κ :=
    ⟨b.contDiff_normed,b.hasCompactSupport_normed,Set.subset_univ _⟩
  have hl := hf.locallyIntegrable (by norm_num)
  have hd := hκ.2.1.hasFDerivAt_convolution_right L.flip hl (hκ.1.of_le (by simp)) x
  have he : f ⋆[L.flip,volume] κ = κ ⋆[L,volume] f := convolution_flip _
  rw [he] at hd
  have ht := test_reflected hκ x
  have hs : tsupport (fun y => κ (x-y)) ⊆ U := by
    have hcomp : tsupport (fun y => κ (x-y)) ⊆ (fun y => x-y) ⁻¹' tsupport κ :=
      tsupport_comp_subset_preimage κ (continuous_const.sub continuous_id)
    refine hcomp.trans (fun y hy => hx ?_)
    change x-y ∈ tsupport (b.normed volume) at hy
    rw [b.tsupport_normed_eq,Metric.mem_closedBall,dist_zero_right] at hy
    rwa [Metric.mem_closedBall,dist_comm,dist_eq_norm]
  have hzero : fderiv ℝ (Smooth.regularize n f) x = 0 := by
    ext1 v
    change fderiv ℝ (κ ⋆[L,volume] f) x v = (0 : Spinor)
    rw [hd.fderiv,convolution_precompR_apply _ hl (hκ.2.1.fderiv ℝ)
      (hκ.1.continuous_fderiv (by simp))]
    have hw := hz _ ⟨ht.1,ht.2.1,hs⟩ v
    simp only [fderiv_reflected hκ.1,neg_smul,integral_neg,neg_eq_zero] at hw
    exact hw
  rw [← hzero]
  exact hd.differentiableAt.hasFDerivAt

lemma constant_segment (ho : IsOpen U) (hc : Convex ℝ U)
    (hf : MemLp f 2 volume) (hz : Stationary U f)
    {x y : Space d} (hx : x ∈ U) (hy : y ∈ U) :
    ∀ᶠ n in atTop, Smooth.regularize n f x = Smooth.regularize n f y := by
  have hseg : IsCompact (segment ℝ x y) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨δ,hδ,hs⟩ := hseg.exists_thickening_subset_open
    ho (hc.segment_subset hx hy)
  filter_upwards [(bumps_tendsto d.toNat).eventually_lt_const hδ] with n hn
  have hd (z) (hz' : z ∈ segment ℝ x y) : HasFDerivAt (Smooth.regularize n f)
      (0 : Space d →L[ℝ] Spinor) z := by
    apply constant_derivative hf hz
    intro w hw
    exact hs (Metric.mem_thickening_iff.mpr ⟨z,hz',(Metric.mem_closedBall.mp hw).trans_lt hn⟩)
  have he := (convex_segment (𝕜 := ℝ) x y).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hd z hz).differentiableAt)
    (fun z hz => show ‖fderiv ℝ (Smooth.regularize n f) z‖ ≤ 0 by rw [(hd z hz).fderiv,norm_zero])
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  simpa only [zero_mul,norm_le_zero_iff,sub_eq_zero,eq_comm] using he

theorem weak_constant (ho : IsOpen U) (hc : Convex ℝ U)
    (hf : MemLp f 2 volume) (hz : Stationary U f) :
    ∃ c : Spinor, ∀ᵐ x ∂volume.restrict U, f x = c := by
  have hh : ∀ᶠ n in atTop, (bumps d.toNat n).rOut ≤ 2 * (bumps d.toNat n).rIn := by
    refine Eventually.of_forall fun n => ?_
    simp only [bumps]
    field_simp
    exact le_rfl
  have ht : ∀ᵐ x ∂volume, Tendsto (fun n => Smooth.regularize n f x) atTop (𝓝 (f x)) :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (bumps_tendsto d.toNat) hh (hf.locallyIntegrable (by norm_num))
  by_cases hu : ∃ x ∈ U, Tendsto (fun n => Smooth.regularize n f x) atTop (𝓝 (f x))
  · obtain ⟨x,hx,htx⟩ := hu
    refine ⟨f x,?_⟩
    filter_upwards [ae_restrict_mem ho.measurableSet,ae_restrict_of_ae ht] with y hy hty
    exact tendsto_nhds_unique hty (htx.congr' (constant_segment ho hc hf hz hx hy))
  refine ⟨0,?_⟩
  filter_upwards [ae_restrict_mem ho.measurableSet,ae_restrict_of_ae ht] with x hx htx
  exact (hu ⟨x,hx,htx⟩).elim

end Contact

end HubbardRegion
