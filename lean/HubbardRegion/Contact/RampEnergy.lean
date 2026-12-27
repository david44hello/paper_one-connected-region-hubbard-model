-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Contact.Ramp

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Contact
open Closure Ortho
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X] {D : Geometry d X}
  {F : Field d X j}

variable {χ : Space d → ℝ} {ν : Space d} {β : ℝ}

lemma zero_integral (hs : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hn : ∀ x, 0 ≤ χ x) (hβ : 0 < β) (ν : Space d) (k : Fin d.toNat) :
    Integrable (rampGrad χ ν β k) volume ∧ (∫ x, rampGrad χ ν β k x) = 0 := by
  obtain ⟨φ,hφ,hcφ,_,he,_⟩ :=
    OAI.Bernoulli.exists_cutoff hc.isCompact isOpen_univ (Set.subset_univ _)
  have hu := ramp_sobolev hs hc hn hβ ν
  have hv (x) : φ x * rampGrad χ ν β k x = rampGrad χ ν β k x := by
    by_cases hx : x ∈ tsupport χ
    · rw [he.self_of_nhdsSet x hx,one_mul]
    have h := image_eq_zero_of_notMem_tsupport hx
    simp [rampGrad,partialχ_zero hn h,h]
  have hz (x) : fderiv ℝ φ x (axis (d := d) k) * ramp χ ν β x = 0 := by
    by_cases hx : x ∈ tsupport χ
    · have hm : φ =ᶠ[𝓝 x] fun _ => 1 := he.filter_mono (nhds_le_nhdsSet hx)
      simp [hm.fderiv_eq]
    simp [ramp,image_eq_zero_of_notMem_tsupport hx]
  constructor
  · rw [← funext hv]
    exact (show MemLp φ 2 volume from hφ.continuous.memLp_of_hasCompactSupport hcφ).integrable_mul
      (show MemLp (rampGrad χ ν β k) 2 volume from (hu.2 k).1)
  · simpa only [whole,id_eq,hv,hz,integral_zero,neg_zero] using (hu.2 k).2 φ hφ hcφ

lemma ramp_square (hs : ContDiff ℝ ∞ χ) (ν : Space d) (β : ℝ) (k : Fin d.toNat) (x : Space d) :
    rampGrad χ ν β k x ^ 2 =
      (partialχ χ k x)^2 * (β * negativePart ν x)^2 +
        (-β * ν k) * rampGrad (fun y => χ y * χ y) ν β k x := by
  have hd : partialχ (fun y => χ y * χ y) k x = 2 * χ x * partialχ χ k x := by
    unfold partialχ
    rw [fderiv_fun_mul (hs.differentiable (by simp) x) (hs.differentiable (by simp) x)]
    simp only [add_apply,smul_apply,smul_eq_mul]
    ring
  by_cases h : ⟪x,ν⟫_ℝ < 0
  · simp only [rampGrad,h,ite_true,hd,slope,negativePart,max_eq_left (neg_pos.mpr h).le]
    ring
  simp [rampGrad,h,negativePart,max_eq_right (neg_nonpos.mpr (not_lt.mp h))]

lemma gradient_integrable {v : Space d → ℝ} {dv : Fin d.toNat → Space d → ℝ}
    (hv : RealSobolev (whole d) v dv) :
    Integrable (gradientSq (d := d) dv) volume := by
  unfold gradientSq
  refine integrable_finsetSum _ fun k _ => ?_
  simpa only [Real.norm_eq_abs,sq_abs,whole] using
    (hv.2 k).1.integrable_norm_pow (p := 2) (by decide)

def weightSq (χ : Space d → ℝ) (x : Space d) := gradientSq (d := d) (partialχ χ) x

theorem ramp_energy (hs : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hn : ∀ x, 0 ≤ χ x) (hβ : 0 < β) (ν : Space d) :
    (∫ x, gradientSq (d := d) (rampGrad χ ν β) x) =
      ∫ x, weightSq χ x * (β * negativePart ν x)^2 := by
  let W := fun k x => (-β * ν k) * rampGrad (fun y => χ y * χ y) ν β k x
  have hh (k) := zero_integral (hs.mul hs) hc.mul_right
    (fun y => mul_self_nonneg (χ y)) hβ ν k
  have hi (k) : Integrable (W k) volume := (hh k).1.const_mul _
  have he (x) : weightSq χ x * (β * negativePart ν x)^2 =
      gradientSq (d := d) (rampGrad χ ν β) x - ∑ k, W k x := by
    unfold weightSq gradientSq W
    simp_rw [ramp_square hs ν β, Finset.sum_add_distrib,add_sub_cancel_right, Finset.sum_mul]
  simp_rw [he]
  rw [integral_sub (gradient_integrable (ramp_sobolev hs hc hn hβ ν))
    (integrable_finsetSum _ (fun k _ => hi k)),integral_finsetSum _ (fun k _ => hi k)]
  have hz (k) : (∫ x, W k x) = 0 := by
    unfold W
    rw [integral_const_mul,(hh k).2,mul_zero]
  simp [hz]

end Contact

end HubbardRegion
