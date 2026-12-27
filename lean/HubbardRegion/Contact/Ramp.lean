-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Contact.Phase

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

def slope (ν : Space d) (β : ℝ) (x : Space d) := -β * ⟪x,ν⟫_ℝ

def ramp (χ : Space d → ℝ) (ν : Space d) (β : ℝ) (x : Space d) :=
  χ x * (β * negativePart ν x)

def partialχ (χ : Space d → ℝ) (a : Fin d.toNat) (x : Space d) :=
  fderiv ℝ χ x (axis (d := d) a)

def rampGrad (χ : Space d → ℝ) (ν : Space d) (β : ℝ) (a : Fin d.toNat) (x : Space d) :=
  if ⟪x,ν⟫_ℝ < 0 then partialχ χ a x * slope ν β x + χ x * (-β * ν a) else 0

lemma slope_smooth (ν : Space d) (β : ℝ) : ContDiff ℝ ∞ (slope ν β) := by
  unfold slope
  exact contDiff_const.mul (contDiff_id.inner ℝ contDiff_const)

lemma slope_deriv (ν : Space d) (β : ℝ) (a : Fin d.toNat) (x : Space d) :
    fderiv ℝ (slope ν β) x (axis (d := d) a) = -β * ν a := by
  let L := (-β) • innerSL ℝ ν
  have he : slope ν β = ⇑L := by
    funext y
    simp [slope,L,real_inner_comm]
  rw [he,L.hasFDerivAt.fderiv]
  simp [L,axis,EuclideanSpace.inner_single_right]

lemma partialχ_zero (hn : ∀ x, 0 ≤ χ x) {x : Space d} (hx : χ x = 0) (a : Fin d.toNat) :
    partialχ χ a x = 0 := by
  have hm : IsLocalMin χ x := Eventually.of_forall fun y => hx.trans_le (hn y)
  rw [partialχ,IsLocalMin.fderiv_eq_zero hm]
  rfl

lemma ramp_is_posPart (hn : ∀ x, 0 ≤ χ x) (hβ : 0 < β) (ν : Space d) :
    ramp χ ν β = fun x => max (χ x * slope ν β x) 0 := by
  funext x
  unfold ramp negativePart slope
  rw [mul_max_of_nonneg _ _ hβ.le,mul_zero,mul_max_of_nonneg _ _ (hn x),mul_zero,
    mul_neg,neg_mul]

lemma rampGrad_eq (hs : ContDiff ℝ ∞ χ) (hn : ∀ x, 0 ≤ χ x) (hβ : 0 < β)
    (ν : Space d) (a : Fin d.toNat) (x : Space d) :
    rampGrad χ ν β a x =
      ⟪(if 0 < χ x * slope ν β x then (1:ℝ) else 0) •
        gradient (fun x => χ x * slope ν β x) x,axis (d := d) a⟫_ℝ := by
  rw [real_inner_smul_left,inner_gradient_left,
    fderiv_fun_mul (hs.differentiable (by simp) x) ((slope_smooth ν β).differentiable (by simp) x)]
  simp only [add_apply,smul_apply,smul_eq_mul,slope_deriv]
  by_cases h : ⟪x,ν⟫_ℝ < 0
  · rcases (hn x).eq_or_lt with hz|hz
    · simp [rampGrad,h,hz.symm,partialχ_zero hn hz.symm]
    have hp : 0 < χ x * slope ν β x := mul_pos hz
      (mul_pos_of_neg_of_neg (neg_neg_of_pos hβ) h)
    rw [rampGrad, ite_eq_left h, ite_eq_left hp,one_mul,partialχ]
    ring
  have hm : χ x * slope ν β x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hn x)
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le) (le_of_not_gt h))
  simp [rampGrad,h,hm.not_gt]

lemma ramp_sobolev (hs : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hn : ∀ x, 0 ≤ χ x) (hβ : 0 < β) (ν : Space d) :
    RealSobolev (whole d) (ramp χ ν β) (rampGrad χ ν β) := by
  have ht : OAI.Bernoulli.Test Set.univ (fun x => χ x * slope ν β x) :=
    ⟨hs.mul (slope_smooth ν β), hc.mul_right, Set.subset_univ _⟩
  have hw := OAI.Bernoulli.SobolevCalculus.h1_positivePart isOpen_univ ht.h1
  rw [ramp_is_posPart hn hβ]
  refine ⟨by simpa [whole] using hw.1,fun a => ⟨?_,?_⟩⟩
  · simp_rw [funext (rampGrad_eq hs hn hβ ν a)]
    simpa only [Measure.restrict_univ,whole] using OAI.Bernoulli.memLp_inner_const hw.2.1
      (axis (d := d) a)
  · intro φ hp ht'
    have he := hw.2.2 φ ⟨hp,ht',Set.subset_univ _⟩ (axis (d := d) a)
    simp_rw [whole,rampGrad_eq hs hn hβ]
    simpa only [Measure.restrict_univ,mul_comm,neg_neg,id_eq] using (congrArg Neg.neg he).symm

end Contact

end HubbardRegion
