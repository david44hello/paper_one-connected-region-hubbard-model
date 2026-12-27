-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
-- Adapted for the fixed-count problem from HubbardPlane.Body.LineVec
-- by Dave Goel, revision 595efa3b (Apache-2.0). See NOTICE.

public import HubbardPlane.Body.LineVec
import all HubbardPlane.Body.LineVec
public import HubbardRegion.Plane.Body.Defs

/-! The coefficient-dependent estimates of HubbardPlane.Body.LineVec with the sharp dipole constant. -/

@[expose] public section
noncomputable section

namespace HubbardPlane.Ln

variable [Tuning]

open HubbardDoping.Spin HubbardDoping.Body

open scoped ComplexConjugate Matrix

lemma sharp_formXY_le (δ : ℝ) {χ χ' : Fin 2 → ℂ} (hχ : ip χ χ = 1) (hχ' : ip χ' χ' = 1) (v : Fin 2 → ℂ) :
    sharp_formXY δ (chiP χ) (chiP χ') v ≤ sq2 v := by
  unfold sharp_formXY
  split_ifs
  · rw [sq2_chiP hχ, sq2_chiP hχ']
    have h1 := sq2_split hχ v
    have h2 := sq2_split hχ' v
    have h3 := sq_nonneg ‖ip (perp χ) v‖
    have h4 := sq_nonneg ‖ip (perp χ') v‖
    have ha := mul_nonneg other_pos (add_nonneg h3 h4)
    unfold slopeT at *
    nlinarith only [ha,h1,h2,congrArg (slopeA * ·) h1,congrArg (slopeA * ·) h2]
  · exact le_rfl

lemma sharp_formXY_parts {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {χ χ' : Fin 2 → ℂ} (hχ : ip χ χ = 1) (hχ' : ip χ' χ' = 1)
    (hclose : ‖ip (perp χ') χ‖ ≤ δ) (v : Fin 2 → ℂ) :
    sharp_formXY δ (chiP χ) (chiP χ') v ≤ (1 + 2 * δ) * (‖ip χ' v‖ ^ 2 + slopeA * ‖ip (perp χ') v‖ ^ 2) := by
  have hs := sq2_split hχ' v
  have hu := sq2_split hχ' χ
  rw [sq2_two, sq2_unit hχ] at hu
  have hd : projDist (chiP χ) (chiP χ') ≤ δ ^ 2 := by
    unfold projDist
    rw [trace_chiP]
    have e : ‖ip χ χ'‖ = ‖ip χ' χ‖ := by
      have : ip χ χ' = conj (ip χ' χ) := by simp only [ip_two, map_add, map_mul, Complex.conj_conj]; ring
      rw [this, RCLike.norm_conj]
    rw [e]
    nlinarith [norm_nonneg (ip (perp χ') χ)]
  have hp1 : ‖ip χ' χ‖ ≤ 1 := by nlinarith [norm_nonneg (ip χ' χ), sq_nonneg ‖ip (perp χ') χ‖]

  have e : ip χ v = conj (ip χ' χ) * ip χ' v + conj (ip (perp χ') χ) * ip (perp χ') v := by
    rw [ip_two] at hχ'
    simp only [ip_two, perp_zero, perp_one, map_add, map_mul, map_neg, Complex.conj_conj]
    linear_combination (-(conj (χ 0) * v 0 + conj (χ 1) * v 1)) * hχ'
  set P := ‖ip χ' v‖ with hP
  set Q := ‖ip (perp χ') v‖ with hQ
  have hP0 : 0 ≤ P := norm_nonneg _
  have hQ0 : 0 ≤ Q := norm_nonneg _
  have h1 : ‖ip χ v‖ ≤ P + δ * Q := by
    rw [e]
    calc _ ≤ ‖conj (ip χ' χ) * ip χ' v‖ + ‖conj (ip (perp χ') χ) * ip (perp χ') v‖ := norm_add_le _ _
      _ = ‖ip χ' χ‖ * P + ‖ip (perp χ') χ‖ * Q := by simp only [norm_mul, RCLike.norm_conj, hP, hQ]
      _ ≤ 1 * P + δ * Q := by gcongr
      _ = _ := by ring
  have h2 : ‖ip χ v‖ ^ 2 ≤ (1 + δ) * P ^ 2 + 2 * δ * Q ^ 2 := by
    have : ‖ip χ v‖ ^ 2 ≤ (P + δ * Q) ^ 2 := by gcongr
    nlinarith [mul_nonneg hδ.le (sq_nonneg (P - Q)), mul_nonneg hδ.le (mul_nonneg (sub_nonneg.2 hδ1) (sq_nonneg Q))]
  unfold sharp_formXY
  rw [ite_eq_left hd, sq2_chiP hχ, sq2_chiP hχ', hs]
  have hn := mul_le_mul_of_nonneg_left h2 other_pos
  unfold slopeT at *
  have hp := mul_nonneg hδ.le (sq_nonneg P)
  have hq := mul_nonneg hδ.le (sq_nonneg Q)
  linarith only [hn,hp,mul_nonneg slope_pos.le hp,
    mul_le_mul_of_nonneg_right slope_floor hq,hq]

lemma sharp_good_form {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {χ χ' : Fin 2 → ℂ} (hχ : ip χ χ = 1) (hχ' : ip χ' χ' = 1)
    (hclose : ‖χ - χ'‖ ≤ δ / 2) (g g' n n' j : ℂ) (E : Fin 2 → ℂ)
    (h : psiV χ' g' n' - psiV χ g n = (g' - g) • χ' + j • perp χ' + E) :
    sharp_formXY δ (chiP (cj χ)) (chiP (cj χ')) (fun i => cj χ' i * g' - cj χ i * g) ≤
      (1 + 2 * δ) * ((‖g' - g‖ + 2 * ‖E‖ + 2 * ‖n‖) ^ 2 + slopeA * (‖j‖ + 2 * ‖E‖ + 2 * ‖n‖ + ‖n'‖) ^ 2) := by
  have hn : ‖χ‖ ≤ 1 := norm_unit_le hχ
  have hn' : ‖χ'‖ ≤ 1 := norm_unit_le hχ'
  have hp : ‖perp χ‖ ≤ 1 := by rw [norm_perp]; exact hn
  have hp' : ‖perp χ'‖ ≤ 1 := by rw [norm_perp]; exact hn'
  have hself : ip χ' (perp χ') = 0 := by simp only [ip_two, perp_zero, perp_one]; ring
  have hself' : ip (perp χ') χ' = 0 := by simp only [ip_two, perp_zero, perp_one, map_neg, Complex.conj_conj]; ring
  have hpp := ip_perp_unit hχ'
  have hadd : ∀ u v w : Fin 2 → ℂ, ip u (v + w) = ip u v + ip u w := by
    intro u v w; simp only [ip_two, Pi.add_apply]; ring
  have hsub : ∀ u v w : Fin 2 → ℂ, ip u (v - w) = ip u v - ip u w := by
    intro u v w; simp only [ip_two, Pi.sub_apply]; ring
  have hsm : ∀ (u v : Fin 2 → ℂ) (z : ℂ), ip u (z • v) = z * ip u v := by
    intro u v z; simp only [ip_two, Pi.smul_apply, smul_eq_mul]; ring

  have c1 := congrArg (ip χ') h
  have c2 := congrArg (ip (perp χ')) h
  simp only [psiV, hadd, hsub, hsm, hself, hself', hχ', hpp] at c1 c2
  have bE1 : ‖ip χ' E‖ ≤ 2 * ‖E‖ := (norm_ip_le _ _).trans (by nlinarith [norm_nonneg E, norm_nonneg χ'])
  have bE2 : ‖ip (perp χ') E‖ ≤ 2 * ‖E‖ := (norm_ip_le _ _).trans (by nlinarith [norm_nonneg E, norm_nonneg (perp χ')])
  have bn1 : ‖n * ip χ' (perp χ)‖ ≤ 2 * ‖n‖ := by
    rw [norm_mul]
    have : ‖ip χ' (perp χ)‖ ≤ 2 := (norm_ip_le _ _).trans (by nlinarith [norm_nonneg χ', norm_nonneg (perp χ)])
    nlinarith [norm_nonneg n]
  have bn2 : ‖n * ip (perp χ') (perp χ)‖ ≤ 2 * ‖n‖ := by
    rw [norm_mul]
    have : ‖ip (perp χ') (perp χ)‖ ≤ 2 := (norm_ip_le _ _).trans (by nlinarith [norm_nonneg (perp χ'), norm_nonneg (perp χ)])
    nlinarith [norm_nonneg n]

  have hph : ‖(1 - ip χ' χ) * g‖ ≤ 2 * ‖E‖ + 2 * ‖n‖ := by
    have e : (1 - ip χ' χ) * g = ip χ' E + n * ip χ' (perp χ) := by linear_combination c1
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add bE1 bn1)
  have hperp : ‖ip (perp χ') χ * g‖ ≤ ‖j‖ + 2 * ‖E‖ + 2 * ‖n‖ + ‖n'‖ := by
    have e : ip (perp χ') χ * g = n' - n * ip (perp χ') (perp χ) - (j + ip (perp χ') E) := by linear_combination -c2
    rw [e]
    calc _ ≤ ‖n'‖ + ‖n * ip (perp χ') (perp χ)‖ + (‖j‖ + ‖ip (perp χ') E‖) :=
          (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_add_le _ _))
      _ ≤ _ := by linarith

  set w : Fin 2 → ℂ := fun i => cj χ' i * g' - cj χ i * g with hw
  have w1 : ip (cj χ') w = g' - conj (ip χ' χ) * g := by
    rw [ip_two] at hχ'
    simp only [hw, ip_two, cj, map_add, map_mul, Complex.conj_conj]
    linear_combination g' * hχ'
  have w2 : ip (perp (cj χ')) w = -(conj (ip (perp χ') χ) * g) := by
    simp only [hw, ip_two, cj, perp_zero, perp_one, map_add, map_mul, map_neg, Complex.conj_conj]
    ring
  have b1 : ‖ip (cj χ') w‖ ≤ ‖g' - g‖ + 2 * ‖E‖ + 2 * ‖n‖ := by
    have e : ip (cj χ') w = (g' - g) + conj (1 - ip χ' χ) * g := by rw [w1, map_sub, map_one]; ring
    rw [e]
    calc _ ≤ ‖g' - g‖ + ‖conj (1 - ip χ' χ) * g‖ := norm_add_le _ _
      _ = ‖g' - g‖ + ‖(1 - ip χ' χ) * g‖ := by rw [norm_mul, norm_mul, RCLike.norm_conj]
      _ ≤ _ := by linarith
  have b2 : ‖ip (perp (cj χ')) w‖ ≤ ‖j‖ + 2 * ‖E‖ + 2 * ‖n‖ + ‖n'‖ := by
    rw [w2, norm_neg, norm_mul, RCLike.norm_conj, ← norm_mul]
    exact hperp
  have hcl : ‖ip (perp (cj χ')) (cj χ)‖ ≤ δ := by
    have e : ip (perp (cj χ')) (cj χ) = conj (ip (perp χ') (χ - χ')) := by
      simp only [ip_two, cj, perp_zero, perp_one, map_add, map_mul, map_neg, Complex.conj_conj, Pi.sub_apply, map_sub]
      ring
    rw [e, RCLike.norm_conj]
    calc _ ≤ 2 * ‖perp χ'‖ * ‖χ - χ'‖ := norm_ip_le _ _
      _ ≤ 2 * 1 * (δ / 2) := by gcongr
      _ = δ := by ring
  refine (sharp_formXY_parts hδ hδ1 (cj_unit hχ) (cj_unit hχ') hcl w).trans ?_
  have ha : (0 : ℝ) ≤ slopeA := slope_pos.le
  gcongr

end HubbardPlane.Ln
