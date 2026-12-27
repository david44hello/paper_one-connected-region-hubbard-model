-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.Constants

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Size
open HubbardSurface.Sec1
variable {d : Dim} {K N : ℕ} {c C B L s a W m e : ℝ}

lemma ratio_pos (d : Dim) (hN : 1 ≤ N) : 0 < boundRatio d N := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  unfold boundRatio
  positivity

lemma power_cancel (d : Dim) (hs : 0 < s) :
    (s^d.toNat) ^ (1/d.toReal) = s := by
  have hn : (d.toNat:ℝ) = d.toReal := by cases d <;> rfl
  rw [← Real.rpow_natCast_mul hs.le,hn,one_div,mul_inv_cancel₀ (dim_toReal_pos d).ne',
    Real.rpow_one]

lemma surface_cancel (d : Dim) (hs : 0 < s) :
    s * (s^d.toNat)^exponent d = s^d.toNat := by
  conv_lhs => lhs; rw [← power_cancel d hs]
  rw [← Real.rpow_add (by positivity), show 1/d.toReal + exponent d = 1 by unfold exponent; ring,
    Real.rpow_one]

namespace Scales

lemma large (h : Scales d c C B K N e) (hs : 0 < s)
    (hc : c < boundRatio d N * (e*s)^d.toNat) :
    4 + 4 * boundRatio d N < s := by
  by_contra! ht
  exact hc.not_ge ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_pos h.he hs).le (mul_le_mul_of_nonneg_left ht h.he.le) _)
    (ratio_pos d h.hN).le).trans h.start)

lemma small_shell (h : Scales d c C B K N e) (hs : 0 < s)
    (hl : 4 + 4 * boundRatio d N < s) {z : ℝ}
    (hz : s/4 * z ≤ boundRatio d N * (e*s)^d.toNat) :
    z ≤ (e*s)^d.toNat ∧ C*z ≤ ((e*s)^d.toNat)^exponent d := by
  have he := mul_pos h.he hs
  have ha := pow_pos he d.toNat
  constructor
  · exact le_of_mul_le_mul_left (hz.trans (mul_le_mul_of_nonneg_right (by linarith) ha.le))
      (by positivity : 0 < s/4)
  apply le_of_mul_le_mul_left _ he
  rw [surface_cancel d he]
  calc
    _ = 4*C*e*(s/4*z) := by ring
    _ ≤ 4*C*e*(boundRatio d N * (e*s)^d.toNat) :=
      mul_le_mul_of_nonneg_left hz (by have := h.he; have := h.hC; positivity)
    _ = (4*C*boundRatio d N*e)*(e*s)^d.toNat := by ring
    _ ≤ _ := mul_le_of_le_one_left ha.le h.thin

lemma cube_size (h : Scales d c C B K N e) (hs : 0 < s)
    (hc : c < boundRatio d N * (e*s)^d.toNat)
    (hm : m ≤ boundRatio d N * (e*s)^d.toNat) (hm' : 0 ≤ m) :
    B*(1+m)^(1/d.toReal) ≤ s/8 := by
  have hp := h.hc
  have hd := dim_toReal_pos d
  have hl := ratio_pos d h.hN
  have he := mul_pos h.he hs
  have hx : 1 + m ≤ (1+1/c)*boundRatio d N * (e*s)^d.toNat := by
    have hu := mul_le_mul_of_nonneg_left hc.le (by positivity : 0 ≤ 1/c)
    rw [one_div,inv_mul_cancel₀ hp.ne'] at hu
    rw [one_div]
    linarith only [hu,hm]
  refine le_trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hx (by positivity : 0 ≤ 1/d.toReal)) h.hB.le) ?_
  rw [Real.mul_rpow (by positivity) (by positivity),power_cancel d he]
  linarith only [mul_le_mul_of_nonneg_right h.cube hs.le]

lemma combine (h : Scales d c C B K N e) (ha : 0 < a) (hw : a ≤ W)
    (hc : c ≤ 2*W) (hm : m ≤ 2*K*W + a) (hm' : 0 ≤ m)
    {z : ℝ} (hz : C*z ≤ a^exponent d) :
    C*z + C*(1+m)^exponent d < K * W^exponent d := by
  have hW := ha.trans_le hw
  have hp := h.hc
  have hk : 1 ≤ (K:ℝ) := by exact_mod_cast h.hK
  have hk' : 0 < (K:ℝ) := by linarith
  have hs := spreadFactor_pos hp
  have hd := (exponent_pos d).le
  have h₁ : 1 ≤ 2/c * W := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hp,one_mul]
    exact hc
  have h₂ : 1+m ≤ spreadFactor c*K*W := by
    unfold spreadFactor
    linarith only [hm,hw,h₁,mul_le_mul_of_nonneg_right hk hW.le,
      mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ 2/c*W)]
  have h₃ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h₂ hd) h.hC.le
  rw [Real.mul_rpow (by positivity) hW.le] at h₃
  linarith only [hz.trans (Real.rpow_le_rpow ha.le hw hd),h₃,
    mul_lt_mul_of_pos_right h.many (Real.rpow_pos_of_pos hW (exponent d))]

end Scales

end Size

end HubbardRegion
