-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Boundary.Gaussian
public import HubbardRegion.Boundary.Setup

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Boundary
open Contact
variable {d : Dim} {ν x : Space d} {κ m b C R r A L : ℝ} {f g v : Space d → ℝ}

variable {U : Set (Space d)} {M K c : ℝ} {dv : Space d → Space d}

variable {a t α : ℝ}


lemma shifted_small (hν : ‖ν‖ = 1) (ht : 0 < t) (hx : ‖x + t • ν‖ ≤ 2*t) :
    ‖x‖ ≤ 3*t := by
  have ht' := norm_sub_le (x+t • ν) (t • ν)
  rw [add_sub_cancel_right,norm_smul,hν,Real.norm_eq_abs,abs_of_pos ht] at ht'
  linarith

lemma cross_bound (hν : ‖ν‖ = 1) (ht : 0 < t) (hk : 0 < κ) (hκ : 15*κ*t ≤ 1)
    (hx : ‖x + t • ν‖ ≤ 2*t) :
    ⟪(2*κ) • x - ν, x + t • ν⟫_ℝ ≤ curve ν κ x := by
  have hh := shifted_small hν ht hx
  have hi := (le_abs_self _).trans (abs_real_inner_le_norm x ν)
  rw [hν,mul_one] at hi
  rw [inner_sub_left,real_inner_smul_left,inner_add_right,inner_add_right,
    real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,hν,real_inner_comm x ν,curve_eq]
  have ha := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hh 2) hk.le
  have hb := mul_le_mul_of_nonneg_left (hi.trans hh) (show 0 ≤ 2*κ*t by positivity)
  linarith only [ha,hb,mul_le_mul_of_nonneg_right hκ ht.le]

def amplitude (L : ℝ) := Real.exp (-(9/4)*L) - Real.exp (-4*L)

lemma amplitude_pos (hL : 0 < L) : 0 < amplitude L :=
  sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))

lemma amplitude_le_one (L : ℝ) (hL : 0 < L) : amplitude L ≤ 1 :=
  (sub_le_self _ (Real.exp_pos _).le).trans (Real.exp_le_one_iff.mpr (by linarith))

lemma cutoff_nonneg (_ht : 0 < t) (hl : 0 < α) (he : α * t^2 = L)
    (hx : ‖x + t • ν‖ ≤ 2*t) : 0 ≤ cutoff ν t α L x := by
  rw [cutoff,Pi.sub_apply,sub_nonneg,gaussian,sqDist,Real.exp_le_exp]
  linarith only [he,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) hl.le]

lemma cutoff_outer (he : α * t^2 = L) (hx : ‖x + t • ν‖ = 2*t) :
    cutoff ν t α L x = 0 := by
  rw [cutoff,Pi.sub_apply,sub_eq_zero,gaussian,sqDist,hx,← he]
  congr 1
  ring

lemma cutoff_le (hl : 0 < α) (ν x : Space d) (t L : ℝ) : cutoff ν t α L x ≤ 1 :=
  (sub_le_self _ (Real.exp_pos _).le).trans (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl.le) (sq_nonneg _)))

lemma cutoff_lower (hν : ‖ν‖ = 1) (ht : 0 < t) (hl : 0 < α) (he : α * t^2 = L)
    (hx : ‖x‖ ≤ t/2) : amplitude L ≤ cutoff ν t α L x := by
  have hb := norm_add_le x (t • ν)
  rw [norm_smul,hν,Real.norm_eq_abs,abs_of_pos ht] at hb
  have ha := pow_le_pow_left₀ (norm_nonneg _) (show ‖x+t • ν‖ ≤ 3*t/2 by linarith) 2
  rw [cutoff,amplitude,Pi.sub_apply,sub_le_sub_iff_right,gaussian,sqDist,Real.exp_le_exp]
  linarith only [he,mul_le_mul_of_nonneg_left ha hl.le]

lemma shave_nonneg (hν : ‖ν‖ = 1) (ht : 0 < t) (hk : 0 < κ) (hκ : 15*κ*t ≤ 1)
    (hl : 0 < α) (he : α * t^2 = L) (ha : 3 ≤ α * ‖x + t • ν‖^2)
    (hx : ‖x + t • ν‖ ≤ 2*t) (hn : x ∈ Root ν κ) :
    0 ≤ lap (shave ν κ t α L) x := by
  rw [lap_shave]
  refine add_nonneg (mul_nonneg (cutoff_nonneg ht hl he hx) (by positivity))
    (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) (sub_nonneg.mpr ?_))
  have hd : (d.toNat:ℝ) ≤ 3 := by cases d <;> norm_num [Dim.toNat]
  have hh := cross_bound hν ht hk hκ hx
  have hz : 0 ≤ curve ν κ x := hn
  linarith only [hh,mul_le_mul_of_nonneg_left
    (show 2 ≤ 2 * (α * ‖x + t • ν‖^2) - d.toNat by linarith) hz]

end Boundary

end HubbardRegion
