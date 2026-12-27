-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
-- Adapted for the fixed-count problem from HubbardTexture.Body.WallDirs
-- by Dave Goel, revision 595efa3b (Apache-2.0). See NOTICE.

public import HubbardTexture.Body.WallDirs
import all HubbardTexture.Body.WallDirs
public import HubbardRegion.Cubic.Body.Vec

/-! The coefficient-dependent estimates of HubbardTexture.Body.WallDirs with the sharp dipole constant. -/

@[expose] public section
noncomputable section

namespace HubbardTexture

variable [Tuning]

open scoped ComplexConjugate

open HubbardDoping.Spin

theorem sharp_wall_dirs : ∃ κ₀ : ℝ, 0 < κ₀ ∧ κ₀ ≤ 1 ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ χ χ' : Fin 2 → ℂ, ip χ χ = 1 → ip χ' χ' = 1 →
    angle χ χ' ≤ κ ^ 2 → ∃ (R S : ℝ → Fin 2 → ℂ) (θ : ℝ), 0 ≤ θ ∧ θ ≤ 2 * κ ∧ slopeA * θ ^ 2 ≤ limitA * angle χ χ' ∧
      (R 0 = fun i => conj (χ i)) ∧ (S 1 = fun i => conj (χ' i)) ∧
      (∀ s t, ip (R s) (R t) = (Real.cos ((s - t) * θ) : ℂ)) ∧ (∀ s t, ip (S s) (S t) = (Real.cos ((s - t) * θ) : ℂ)) ∧
      ∀ s t, ip (S s) (R t) = (Real.cos ((s - t) * θ) : ℂ) * wallPhase χ χ' := by
  let rad := min (1/1000 : ℝ) ((limitA-slopeA)/4)
  have hrad : 0 < rad := lt_min (by norm_num) (by have := slope_gap; positivity)
  have hrad' : rad ≤ 1/1000 := min_le_left _ _
  have hrad'' : rad ≤ (limitA-slopeA)/4 := min_le_right _ _
  refine ⟨rad,hrad,by linarith,?_⟩
  intro κ hκ hκ₀ χ χ' hχ hχ' hang
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = ip χ χ' := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ‖z‖ := ⟨_, rfl⟩
  have ha : angle χ χ' = 1 - r ^ 2 := by rw [hr, hz]; rfl
  have hr0 : 0 ≤ r := by rw [hr]; exact norm_nonneg z
  have hκ2 : κ ^ 2 ≤ 1 / 1000000 := by nlinarith
  have hr1 : r ≤ 1 := by
    have e1 : ‖χ 0‖ ^ 2 + ‖χ 1‖ ^ 2 = 1 := by
      have h1 := hχ
      simp only [ip, dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def, Complex.conj_mul'] at h1
      exact_mod_cast h1
    have e2 : ‖χ' 0‖ ^ 2 + ‖χ' 1‖ ^ 2 = 1 := by
      have h1 := hχ'
      simp only [ip, dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def, Complex.conj_mul'] at h1
      exact_mod_cast h1
    have e3 : ‖ip χ χ'‖ ^ 2 + ‖χ 0 * χ' 1 - χ 1 * χ' 0‖ ^ 2 = (‖χ 0‖ ^ 2 + ‖χ 1‖ ^ 2) * (‖χ' 0‖ ^ 2 + ‖χ' 1‖ ^ 2) := by
      simp only [ip, dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def, Complex.sq_norm, Complex.normSq_apply,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
        Complex.conj_im]
      ring
    rw [e1, e2, ← hz, ← hr] at e3
    have : 0 ≤ ‖χ 0 * χ' 1 - χ 1 * χ' 0‖ ^ 2 := sq_nonneg _
    nlinarith
  have hrpos : 0 < r := by
    rcases hr0.eq_or_lt with h | h
    · rw [ha, ← h] at hang
      have : (1 : ℝ) - 0 ^ 2 = 1 := by norm_num
      linarith
    · exact h
  have hz0 : z ≠ 0 := by
    rw [← norm_ne_zero_iff, ← hr]
    exact hrpos.ne'
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hrpos.ne'
  have hzz : z * conj z = (r : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← hr]
    push_cast
    rfl
  obtain ⟨p, hp⟩ : ∃ p : ℂ, p = z / r := ⟨_, rfl⟩
  have hpp : conj p * p = 1 := by
    rw [hp, map_div₀, Complex.conj_ofReal, div_mul_div_comm, mul_comm (conj z), hzz]
    field_simp
  have hpw : wallPhase χ χ' = p := by
    unfold wallPhase
    rw [← hz, ite_eq_right hz0, hp, hr]
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = Real.arccos r := ⟨_, rfl⟩
  have hθ0 : 0 ≤ θ := by rw [hθ]; exact Real.arccos_nonneg r
  have hθ2 : θ ≤ Real.pi / 2 := by rw [hθ]; exact Real.arccos_le_pi_div_two.2 hr0
  have hcos : Real.cos θ = r := by rw [hθ]; exact Real.cos_arccos (by linarith) hr1
  have hsin0 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
  have hsin : Real.sin θ ^ 2 = angle χ χ' := by
    rw [ha, ← hcos]
    linarith [Real.sin_sq_add_cos_sq θ]
  have hsκ : Real.sin θ ≤ κ := by
    refine le_of_sq_le_sq ?_ hκ.le
    rw [hsin]
    exact hang
  have hθκ : θ ≤ 2 * κ := by
    have h1 := Real.mul_le_sin hθ0 hθ2
    have h2 : θ = Real.pi / 2 * (2 / Real.pi * θ) := by
      field_simp
    have h3 : Real.pi / 2 * (2 / Real.pi * θ) ≤ Real.pi / 2 * κ :=
      mul_le_mul_of_nonneg_left (h1.trans hsκ) (by positivity)
    have h4 : Real.pi / 2 * κ ≤ 2 * κ := mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four]) hκ.le
    linarith
  have hαθ : slopeA * θ ^ 2 ≤ limitA * angle χ χ' := by
    rw [← hsin]
    rcases hθ0.eq_or_lt with h | h
    · rw [← h]
      simp
    · have h1 : θ^2 ≤ 6*rad := by nlinarith
      have h2 := Real.sin_gt_sub_cube h
      have h3 : θ * (1 - rad) ≤ Real.sin θ := by
        linarith only [h2,mul_le_mul_of_nonneg_left h1 h.le]
      have h4 := pow_le_pow_left₀ (mul_nonneg h.le (by linarith : 0 ≤ 1-rad)) h3 2
      have h6 : slopeA ≤ limitA * (1-rad)^2 := by
        have h7 := mul_le_mul_of_nonneg_right limitA_le hrad.le
        linarith only [hrad'',h7,mul_nonneg limitA_pos.le (sq_nonneg rad),hrad]
      rw [mul_pow] at h4
      linarith only [mul_le_mul_of_nonneg_right h6 (sq_nonneg θ),
        mul_le_mul_of_nonneg_left h4 limitA_pos.le]
  have hz' : conj (χ 0) * χ' 0 + conj (χ 1) * χ' 1 = z := by
    rw [hz]
    simp only [ip, dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def]
  have hχ1 : conj (χ 0) * χ 0 + conj (χ 1) * χ 1 = 1 := by
    simpa only [ip, dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def] using hχ
  have hχ2 : conj (χ' 0) * χ' 0 + conj (χ' 1) * χ' 1 = 1 := by
    simpa only [ip, dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def] using hχ'
  obtain ⟨G, hG0, hG1, hG⟩ := exists_geodesic (fun i => conj (χ i)) (fun i => p * conj (χ' i))
    (by
      simp only [ip, dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def, Complex.conj_conj]
      linear_combination hχ1)
    (by
      simp only [ip, dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def, map_mul, Complex.conj_conj]
      linear_combination (conj p * p) * hχ2 + hpp)
    θ (by
      have h1 : conj z = χ 0 * conj (χ' 0) + χ 1 * conj (χ' 1) := by
        rw [← hz']
        simp only [map_add, map_mul, Complex.conj_conj]
      simp only [ip, dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def, Complex.conj_conj]
      have h2 : p * conj z = r := by
        rw [hp, div_mul_eq_mul_div, hzz]
        field_simp
      rw [hcos, ← h2, h1]
      ring)
  have hsm : ∀ (c d : ℂ) (u w : Fin 2 → ℂ), ip (fun i => c * u i) (fun i => d * w i) = conj c * d * ip u w := by
    intro c d u w
    simp only [ip, dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def, map_mul]
    ring
  refine ⟨G, fun s i => conj p * G s i, θ, hθ0, hθκ, hαθ, hG0, ?_, hG, ?_, ?_⟩
  · funext i
    simp only [hG1]
    rw [← mul_assoc, hpp, one_mul]
  · intro s t
    rw [hsm, Complex.conj_conj, mul_comm p, hpp, one_mul, hG]
  · intro s t
    have h1 := hsm (conj p) 1 (G s) (G t)
    simp only [one_mul, mul_one, Complex.conj_conj] at h1
    rw [hpw, h1, hG]
    ring

end HubbardTexture
