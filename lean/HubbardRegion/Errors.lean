-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.TransferSize

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim} {l : Period} {t : ℕ → Sample}

def volumeRatio (d : Dim) (s : Sample) := (torusSites d s.L : ℝ) / s.U ^ 2

lemma volume_ratio_scaled (d : Dim) (s : Sample) :
    s.R d ^ 2 * volumeRatio d s = (s.ratio d ^ d.toNat) * s.U⁻¹ / 4 := by
  have hu := s.positive
  have hr := s.R_pos d
  unfold volumeRatio torusSites Sample.ratio
  rw [Nat.cast_pow, div_pow]
  have he := sample_U_eq d s
  rw [pow_add] at he
  field_simp
  linear_combination (s.L : ℝ)^d.toNat * (-he)

lemma volume_ratio_small (ht : Scaling d t (𝓝 l.val)) :
    Tendsto (fun n => volumeRatio d (t n)) atTop (𝓝 0) ∧
    Tendsto (fun n => (t n).R d ^ 2 * volumeRatio d (t n)) atTop (𝓝 0) := by
  have hu : Tendsto (fun n => (t n).U) atTop atTop := by
    apply tendsto_atTop_mono' _ _ ht.1
    filter_upwards [ht.1.eventually (eventually_ge_atTop 1)] with n hn
    exact (le_self_pow₀ hn (by decide : (3:ℕ) ≠ 0)).trans (sample_U_large hn)
  have hs : Tendsto (fun n => (t n).R d ^ 2 * volumeRatio d (t n)) atTop (𝓝 0) := by
    simp_rw [volume_ratio_scaled]
    simpa using ((ht.2.pow d.toNat).mul hu.inv_tendsto_atTop).div_const 4
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs ?_ ?_, hs⟩
  · exact Eventually.of_forall fun n => by unfold volumeRatio; positivity
  · filter_upwards [ht.1.eventually (eventually_ge_atTop 1)] with n hn
    exact le_mul_of_one_le_left (by unfold volumeRatio; positivity) (one_le_pow₀ hn)

lemma transfer_applicable (ht : Scaling d t (𝓝 l.val)) (B : ℝ) :
    ∀ᶠ n in atTop, B ≤ (t n).U ∧ (torusSites d (t n).L : ℝ) ≤ (t n).U ^ 2 := by
  filter_upwards [ht.1.eventually (eventually_ge_atTop (max B 1)),
    (volume_ratio_small ht).1.eventually (gt_mem_nhds one_pos)] with n hR hn
  obtain ⟨hB, hr⟩ := max_le_iff.mp hR
  refine ⟨hB.trans ((le_self_pow₀ hr (by decide : (3:ℕ) ≠ 0)).trans (sample_U_large hr)), ?_⟩
  exact (div_le_one (pow_pos (t n).positive 2)).mp (le_of_lt hn)

lemma trace_error (ht : Scaling d t (𝓝 l.val)) (C : ℝ) :
    Tendsto (fun n => C * Real.sqrt (torusSites d (t n).L) / (t n).U) atTop (𝓝 0) := by
  have h := (volume_ratio_small ht).1.sqrt.const_mul C
  rw [Real.sqrt_zero, mul_zero] at h
  apply h.congr
  intro n
  rw [volumeRatio, Real.sqrt_div (by positivity), Real.sqrt_sq (t n).positive.le, mul_div_assoc]

lemma energy_error (ht : Scaling d t (𝓝 l.val)) (C : ℝ) :
    Tendsto (fun n => (t n).R d ^ 2 * (C * (volumeRatio d (t n) + 1 / (t n).U))) atTop (𝓝 0) := by
  have hu : Tendsto (fun n => (t n).R d ^ 2 * (1 / (t n).U)) atTop (𝓝 0) := by
    have h₀ : 0 < d.toNat := by cases d <;> decide
    have h := (ht.1.inv_tendsto_atTop.pow d.toNat).div_const 4
    rw [zero_pow h₀.ne', zero_div] at h
    apply h.congr
    intro n
    have hr := (t n).R_pos d
    simp only [Pi.inv_apply]
    rw [sample_U_eq d (t n), pow_add]
    field_simp
    rw [one_div, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hr.ne')]
  have h := ((volume_ratio_small ht).2.add hu).const_mul C
  rw [add_zero, mul_zero] at h
  exact h.congr fun n => by ring

end HubbardRegion
