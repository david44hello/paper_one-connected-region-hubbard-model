-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
-- Adapted for the fixed-count problem from HubbardTexture.Body.Vec
-- by Dave Goel, revision 595efa3b (Apache-2.0). See NOTICE.

public import HubbardTexture.Body.Vec
import all HubbardTexture.Body.Vec
public import HubbardRegion.Cubic.Line.Defs

/-! The coefficient-dependent estimates of HubbardTexture.Body.Vec with the sharp dipole constant. -/

@[expose] public section
noncomputable section

namespace HubbardTexture

variable [Tuning]

open scoped BigOperators ComplexConjugate

open HubbardDoping.Spin (ip)

theorem sharp_formA_nonneg (χ v : Fin 2 → ℂ) : 0 ≤ sharp_formA χ v := by
  have h := sq2_nonneg v
  unfold sharp_formA
  have := slope_pos
  have := other_pos
  positivity

theorem sharp_alpha_sq2_le (χ v : Fin 2 → ℂ) : slopeA * sq2 v ≤ sharp_formA χ v := by
  exact le_add_of_nonneg_right (mul_nonneg other_pos (sq_nonneg _))

theorem sharp_formA_le {χ : Fin 2 → ℂ} (hχ : ip χ χ = 1) (v : Fin 2 → ℂ) :
    sharp_formA χ v ≤ sq2 v := by
  have hc := vec_cauchy_schwarz χ v
  rw [vec_sq2_unit hχ, one_mul] at hc
  unfold sharp_formA
  have h := mul_le_mul_of_nonneg_left hc other_pos
  unfold slopeT at *
  linarith only [h]

theorem sharp_formA_add_le (χ u v : Fin 2 → ℂ) {δ : ℝ} (hδ : 0 < δ) :
    sharp_formA χ (u + v) ≤ (1 + δ) * sharp_formA χ u + (1 + 1 / δ) * sharp_formA χ v := by
  have h0 := vec_norm_add_sq (u 0) (v 0) hδ
  have h1 := vec_norm_add_sq (u 1) (v 1) hδ
  have hs :
      sq2 (u + v) ≤ (1 + δ) * sq2 u + (1 + 1 / δ) * sq2 v := by
    simp only [vec_sq2_two, Pi.add_apply]
    nlinarith only [h0, h1]
  have hi := vec_norm_add_sq (ip χ u) (ip χ v) hδ
  rw [← vec_ip_add_right χ u v] at hi
  calc
    sharp_formA χ (u + v) ≤
        slopeA * ((1 + δ) * sq2 u + (1 + 1 / δ) * sq2 v) +
          slopeT * ((1 + δ) * ‖ip χ u‖ ^ 2 +
            (1 + 1 / δ) * ‖ip χ v‖ ^ 2) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left hs (slope_pos.le))
        (mul_le_mul_of_nonneg_left hi (by exact other_pos))
    _ = (1 + δ) * sharp_formA χ u + (1 + 1 / δ) * sharp_formA χ v := by
      unfold sharp_formA
      ring

theorem sharp_formA_change {χ χ' : Fin 2 → ℂ} (hχ : ip χ χ = 1) (hχ' : ip χ' χ' = 1) {k : ℝ} (hk : 0 ≤ k)
    (h : sq2 (χ - χ') ≤ k ^ 2) (v : Fin 2 → ℂ) : sharp_formA χ v ≤ (1 + 2 * k) * sharp_formA χ' v := by
  have hV := sq2_nonneg v
  have hn := Real.sqrt_nonneg (sq2 v)
  have hn2 := Real.sq_sqrt hV
  have hp : ‖ip χ v‖ ≤ Real.sqrt (sq2 v) := by
    have hc := vec_cauchy_schwarz χ v
    rw [vec_sq2_unit hχ, one_mul] at hc
    nlinarith only [hc, hn, hn2, norm_nonneg (ip χ v)]
  have hq : ‖ip χ' v‖ ≤ Real.sqrt (sq2 v) := by
    have hc := vec_cauchy_schwarz χ' v
    rw [vec_sq2_unit hχ', one_mul] at hc
    nlinarith only [hc, hn, hn2, norm_nonneg (ip χ' v)]
  have hdCS := vec_cauchy_schwarz (χ - χ') v
  have hd := mul_le_mul_of_nonneg_right h hV
  have hkn : 0 ≤ k * Real.sqrt (sq2 v) := mul_nonneg hk hn
  have hkn2 : (k * Real.sqrt (sq2 v)) ^ 2 = k ^ 2 * sq2 v := by
    rw [mul_pow, hn2]
  have hr : ‖ip (χ - χ') v‖ ≤ k * Real.sqrt (sq2 v) := by
    nlinarith only [hdCS, hd, hkn, hkn2, norm_nonneg (ip (χ - χ') v)]
  have hdecomp : ip χ v = ip χ' v + ip (χ - χ') v := by
    rw [vec_ip_sub_left]
    ring
  have ht : ‖ip χ v‖ ≤ ‖ip χ' v‖ + k * Real.sqrt (sq2 v) := by
    calc
      ‖ip χ v‖ = ‖ip χ' v + ip (χ - χ') v‖ := congrArg norm hdecomp
      _ ≤ ‖ip χ' v‖ + ‖ip (χ - χ') v‖ := norm_add_le _ _
      _ ≤ ‖ip χ' v‖ + k * Real.sqrt (sq2 v) := by
        linarith only [hr]
  have hprod :
      (‖ip χ v‖ - ‖ip χ' v‖) * (‖ip χ v‖ + ‖ip χ' v‖) ≤
        (k * Real.sqrt (sq2 v)) * (2 * Real.sqrt (sq2 v)) := by
    exact mul_le_mul
      (by linarith only [ht])
      (by linarith only [hp, hq])
      (add_nonneg (norm_nonneg _) (norm_nonneg _))
      hkn
  have hright :
      (k * Real.sqrt (sq2 v)) * (2 * Real.sqrt (sq2 v)) =
        2 * k * sq2 v := by
    calc
      _ = 2 * k * (Real.sqrt (sq2 v)) ^ 2 := by ring
      _ = 2 * k * sq2 v := by rw [hn2]
  rw [hright] at hprod
  have hdiff : ‖ip χ v‖ ^ 2 ≤ ‖ip χ' v‖ ^ 2 + 2 * k * sq2 v := by
    nlinarith only [hprod]
  have hbase : slopeT * sq2 v ≤ sharp_formA χ' v := by
    calc
      slopeT * sq2 v ≤ slopeA * sq2 v :=
        mul_le_mul_of_nonneg_right (by unfold slopeT; linarith [slope_floor]) hV
      _ ≤ sharp_formA χ' v := sharp_alpha_sq2_le χ' v
  have hw := mul_le_mul_of_nonneg_left hdiff
    (show 0 ≤ slopeT by exact other_pos)
  have hm := mul_le_mul_of_nonneg_left hbase
    (show 0 ≤ 2 * k by positivity)
  calc
    sharp_formA χ v ≤ sharp_formA χ' v + 2 * k * (slopeT * sq2 v) := by
      unfold sharp_formA
      nlinarith only [hw]
    _ ≤ sharp_formA χ' v + 2 * k * sharp_formA χ' v := by
      linarith only [hm]
    _ = (1 + 2 * k) * sharp_formA χ' v := by ring

theorem sharp_formA_ims {n : ℕ} (χ : Fin 2 → ℂ) (z z' : Fin n → ℝ) (hz : ∑ s, z s ^ 2 = 1) (hz' : ∑ s, z' s ^ 2 = 1) {k : ℝ}
    (hk : ∑ s, (z s - z' s) ^ 2 ≤ k) (u v : Fin 2 → ℂ) :
    ∑ s, sharp_formA χ ((z s : ℂ) • u - (z' s : ℂ) • v) ≤ sharp_formA χ (u - v) + k / 2 * (sharp_formA χ u + sharp_formA χ v) := by
  have h0 := vec_norm_ims z z' hz hz' hk (u 0) (v 0)
  have h1 := vec_norm_ims z z' hz hz' hk (u 1) (v 1)
  have hi := vec_norm_ims z z' hz hz' hk (ip χ u) (ip χ v)
  have hs :
      ∑ s, sq2 ((z s : ℂ) • u - (z' s : ℂ) • v) ≤
        sq2 (u - v) + k / 2 * (sq2 u + sq2 v) := by
    simp only [vec_sq2_two, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib]
    nlinarith only [h0, h1]
  have hip :
      ∑ s, ‖ip χ ((z s : ℂ) • u - (z' s : ℂ) • v)‖ ^ 2 ≤
        ‖ip χ (u - v)‖ ^ 2 +
          k / 2 * (‖ip χ u‖ ^ 2 + ‖ip χ v‖ ^ 2) := by
    simpa only [vec_ip_sub_right, vec_ip_smul_right] using hi
  calc
    (∑ s, sharp_formA χ ((z s : ℂ) • u - (z' s : ℂ) • v)) =
        slopeA * (∑ s, sq2 ((z s : ℂ) • u - (z' s : ℂ) • v)) +
          slopeT * (∑ s, ‖ip χ ((z s : ℂ) • u - (z' s : ℂ) • v)‖ ^ 2) := by
      simp only [sharp_formA, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ slopeA * (sq2 (u - v) + k / 2 * (sq2 u + sq2 v)) +
        slopeT * (‖ip χ (u - v)‖ ^ 2 +
          k / 2 * (‖ip χ u‖ ^ 2 + ‖ip χ v‖ ^ 2)) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left hs (slope_pos.le))
        (mul_le_mul_of_nonneg_left hip (by exact other_pos))
    _ = sharp_formA χ (u - v) + k / 2 * (sharp_formA χ u + sharp_formA χ v) := by
      unfold sharp_formA
      ring

end HubbardTexture
