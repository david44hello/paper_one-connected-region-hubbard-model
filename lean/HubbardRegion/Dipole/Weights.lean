-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
public import HubbardFerro.Model

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Resistor

open Classical MeasureTheory
open scoped ComplexConjugate

/-- Finite iterations of a relaxed inverse of the discrete Laplacian.
The spectrum lies in [0,12] in dimensions two and three. -/
def weight : ℕ → ℝ → ℝ
  | 0, _ => 0
  | k + 1, s => weight k s + (1 - s * weight k s) / 12

lemma weight_continuous (k : ℕ) : Continuous (weight k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    change Continuous (fun s => weight k s + (1 - s * weight k s) / 12)
    fun_prop

lemma remainder_eq (k : ℕ) (s : ℝ) : 1 - s * weight k s = (1 - s/12)^k := by
  induction k with
  | zero => simp [weight]
  | succ k ih => rw [weight, pow_succ, ← ih]; ring

lemma weight_nonneg (k : ℕ) {s : ℝ} (hs : s ≤ 12) : 0 ≤ weight k s := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [weight, remainder_eq]
    exact add_nonneg ih (div_nonneg (pow_nonneg (by linarith) _) (by norm_num))

lemma weight_mul_le (k : ℕ) {s : ℝ} (hs : s ≤ 12) : s * weight k s ≤ 1 := by
  apply sub_nonneg.mp
  rw [remainder_eq]
  exact pow_nonneg (by linarith) _

lemma weight_limit {s : ℝ} (h : 0 < s) (hs : s ≤ 12) :
    Tendsto (fun k => weight k s) atTop (𝓝 (1/s)) := by
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ 1 - s/12 by linarith) (by linarith)
  have hlim := (tendsto_const_nhds (x := (1 : ℝ)) |>.sub hp).div_const s
  rw [sub_zero] at hlim
  apply hlim.congr
  intro k
  rw [← remainder_eq, sub_sub_cancel, mul_div_cancel_left₀ _ h.ne']

lemma weight_times_sq_le (k : ℕ) {s : ℝ} (hs : s ≤ 12)
    {b : ℝ} (hb' : b ≤ 4*s) :
    b * weight k s ≤ 4 := by
  have h₁ := mul_le_mul_of_nonneg_right hb' (weight_nonneg k hs)
  linarith [weight_mul_le k hs]

lemma weighted_limit {s b : ℝ} (h : 0 ≤ s) (hs : s ≤ 12) (hb : 0 ≤ b) (hb' : b ≤ 4*s) :
    Tendsto (fun k => b * weight k s) atTop (𝓝 (b/s)) := by
  rcases h.eq_or_lt with he|he
  · have : b = 0 := by linarith
    simp [this]
  · simpa only [mul_one_div] using (weight_limit he hs).const_mul b

end Resistor

end HubbardRegion
