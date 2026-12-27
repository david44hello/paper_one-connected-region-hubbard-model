-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
-- Adapted for the fixed-count problem from HubbardTexture.Line.Scales
-- by Dave Goel, revision 595efa3b (Apache-2.0). See NOTICE.

public import HubbardTexture.Line.Scales
import all HubbardTexture.Line.Scales
public import HubbardRegion.Cubic.Line.Defs

/-! The coefficient-dependent estimates of HubbardTexture.Line.Scales with the sharp dipole constant. -/

@[expose] public section
noncomputable section

namespace HubbardTexture

variable [Tuning]

open HubbardDoping.Spin (ip)

open scoped BigOperators

section Auxiliary

variable {L : ℕ} [NeZero L]

private lemma sharp_scales_formA_nonneg (χ v : Fin 2 → ℂ) : 0 ≤ sharp_formA χ v := by
  unfold sharp_formA
  exact add_nonneg
    (mul_nonneg (slope_pos.le) (scales_sq2_nonneg v))
    (mul_nonneg (other_pos) (sq_nonneg _))

private lemma sharp_scales_lineX_nonneg
    (χ : ZMod L → Fin 2 → ℂ) (h : ZMod L → ℂ) :
    0 ≤ sharp_lineX χ h := by
  unfold sharp_lineX
  exact Finset.sum_nonneg fun n _ => sharp_scales_formA_nonneg _ _

private def sharp_weakQ
    (δ : ℝ) (χ : ZMod L → Fin 2 → ℂ) (ϑ : ZMod L → ℝ)
    (F : ZMod L → Fin 2 → ℂ) (s : ℕ) : ℝ := by
  classical
  exact 1 / (2 * (s : ℝ) ^ 2) *
    ∑ n : ZMod L,
      if accumulatedAngle ϑ n s ≤ δ then
        sharp_formA (χ n) (F (n + s) - F n) +
          sharp_formA (χ (n + s)) (F (n + s) - F n)
      else 0

private def sharp_strongQ
    (δ : ℝ) (χ : ZMod L → Fin 2 → ℂ) (ϑ : ZMod L → ℝ)
    (F : ZMod L → Fin 2 → ℂ) (s : ℕ) : ℝ := by
  classical
  exact 1 / (2 * (s : ℝ) ^ 2) *
    ∑ n : ZMod L,
      if accumulatedAngle ϑ n s ≤ δ then 0
      else
        sharp_formA (χ n) (F (n + s) - F n) +
          sharp_formA (χ (n + s)) (F (n + s) - F n)

private lemma sharp_weakQ_zero
    (δ : ℝ) (χ : ZMod L → Fin 2 → ℂ) (ϑ : ZMod L → ℝ)
    (F : ZMod L → Fin 2 → ℂ) :
    sharp_weakQ δ χ ϑ F 0 = 0 := by
  simp [sharp_weakQ]

private lemma sharp_lineQ_split
    (δ : ℝ) (χ : ZMod L → Fin 2 → ℂ) (ϑ : ZMod L → ℝ)
    (F : ZMod L → Fin 2 → ℂ) (s : ℕ) :
    sharp_lineQ χ F s = sharp_weakQ δ χ ϑ F s + sharp_strongQ δ χ ϑ F s := by
  classical
  unfold sharp_lineQ sharp_weakQ sharp_strongQ
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hw : accumulatedAngle ϑ n s ≤ δ <;> simp [hw]

private lemma sharp_scales_formA_sum
    {ι : Type*} (t : Finset ι) (χ : Fin 2 → ℂ)
    (v : ι → Fin 2 → ℂ) :
    sharp_formA χ (∑ j ∈ t, v j) ≤
      (t.card : ℝ) * ∑ j ∈ t, sharp_formA χ (v j) := by
  classical
  have hsq := scales_sq2_sum t v
  have hip := scales_complex_sum_sq_le t (fun j => ip χ (v j))
  rw [← scales_ip_sum t χ v] at hip
  calc
    sharp_formA χ (∑ j ∈ t, v j) ≤
        slopeA * ((t.card : ℝ) * ∑ j ∈ t, sq2 (v j)) +
          slopeT * ((t.card : ℝ) * ∑ j ∈ t, ‖ip χ (v j)‖ ^ 2) := by
      unfold sharp_formA
      exact add_le_add
        (mul_le_mul_of_nonneg_left hsq (slope_pos.le))
        (mul_le_mul_of_nonneg_left hip (other_pos))
    _ = (t.card : ℝ) * ∑ j ∈ t, sharp_formA χ (v j) := by
      simp only [sharp_formA, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring

private lemma sharp_scales_formA_lower (χ v : Fin 2 → ℂ) :
    slopeA * sq2 v ≤ sharp_formA χ v := by
  unfold sharp_formA
  exact le_add_of_nonneg_right
    (mul_nonneg (other_pos) (sq_nonneg _))

private lemma sharp_scales_formA_bond_difference
    (χ χ' v : Fin 2 → ℂ) (t : ℝ)
    (hχ : ip χ χ = 1) (hχ' : ip χ' χ' = 1)
    (ht : 0 ≤ t) (htpi : t ≤ Real.pi / 2)
    (hangle : ‖ip χ χ'‖ = Real.cos t) :
    |sharp_formA χ v - sharp_formA χ' v| ≤ 2 * slopeT * t * sq2 v := by
  have hθ : 0 ≤ slopeT := other_pos
  have hp := scales_projection_angle_estimate χ χ' v t hχ hχ' ht htpi hangle
  have heq :
      sharp_formA χ v - sharp_formA χ' v =
        slopeT * (‖ip χ v‖ ^ 2 - ‖ip χ' v‖ ^ 2) := by
    unfold sharp_formA
    ring
  rw [heq, abs_mul, abs_of_nonneg hθ]
  calc
    slopeT * |‖ip χ v‖ ^ 2 - ‖ip χ' v‖ ^ 2| ≤
        slopeT * (2 * t * sq2 v) :=
      mul_le_mul_of_nonneg_left hp hθ
    _ = 2 * slopeT * t * sq2 v := by ring

private lemma sharp_scales_formA_chain_difference
    (χ : ZMod L → Fin 2 → ℂ) (ϑ : ZMod L → ℝ)
    (hχ : ∀ n, ip (χ n) (χ n) = 1)
    (hϑ : ∀ n, 0 ≤ ϑ n ∧ ϑ n ≤ Real.pi / 2 ∧
      ‖ip (χ n) (χ (n + 1))‖ = Real.cos (ϑ n))
    (n : ZMod L) (s : ℕ) (v : Fin 2 → ℂ) :
    |sharp_formA (χ n) v - sharp_formA (χ (n + s)) v| ≤
      2 * slopeT * accumulatedAngle ϑ n s * sq2 v := by
  induction s with
  | zero =>
      simp [accumulatedAngle]
  | succ s ih =>
      have hb := sharp_scales_formA_bond_difference
        (χ (n + s)) (χ (n + s + 1)) v (ϑ (n + s))
        (hχ _) (hχ _) (hϑ _).1 (hϑ _).2.1 (hϑ _).2.2
      have hb' :
          |sharp_formA (χ (n + s)) v -
              sharp_formA (χ (n + ((s + 1 : ℕ) : ZMod L))) v| ≤
            2 * slopeT * ϑ (n + s) * sq2 v := by
        simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hb
      calc
        |sharp_formA (χ n) v -
            sharp_formA (χ (n + ((s + 1 : ℕ) : ZMod L))) v| ≤
            |sharp_formA (χ n) v - sharp_formA (χ (n + s)) v| +
              |sharp_formA (χ (n + s)) v -
                sharp_formA (χ (n + ((s + 1 : ℕ) : ZMod L))) v| :=
          abs_sub_le _ _ _
        _ ≤ 2 * slopeT * accumulatedAngle ϑ n s * sq2 v +
            2 * slopeT * ϑ (n + s) * sq2 v :=
          add_le_add ih hb'
        _ = 2 * slopeT * accumulatedAngle ϑ n (s + 1) * sq2 v := by
          simp only [accumulatedAngle, Finset.sum_range_succ]
          ring

private lemma sharp_scales_formA_endpoint_compare
    (δ : ℝ) (hδ : 0 < δ)
    (χ : ZMod L → Fin 2 → ℂ) (ϑ : ZMod L → ℝ)
    (hχ : ∀ n, ip (χ n) (χ n) = 1)
    (hϑ : ∀ n, 0 ≤ ϑ n ∧ ϑ n ≤ Real.pi / 2 ∧
      ‖ip (χ n) (χ (n + 1))‖ = Real.cos (ϑ n))
    (n : ZMod L) (s m : ℕ) (hm : m ≤ s)
    (hw : accumulatedAngle ϑ n s ≤ δ) (v : Fin 2 → ℂ) :
    sharp_formA (χ n) v + sharp_formA (χ (n + s)) v ≤
      2 * (1 + 2 * δ) * sharp_formA (χ (n + m)) v := by
  have hcoeff : 0 ≤ 2 * slopeT * sq2 v :=
    mul_nonneg (mul_nonneg (by norm_num) other_pos) (scales_sq2_nonneg v)
  have hbound (k : ℕ) (hk : k ≤ s) :
      |sharp_formA (χ n) v - sharp_formA (χ (n + k)) v| ≤
        2 * slopeT * δ * sq2 v := by
    have hc := sharp_scales_formA_chain_difference χ ϑ hχ hϑ n k v
    have ha : accumulatedAngle ϑ n k ≤ δ :=
      (accumulatedAngle_mono ϑ (fun j => (hϑ j).1) n hk).trans hw
    have hmul := mul_le_mul_of_nonneg_left ha hcoeff
    nlinarith
  have hstart :
      sharp_formA (χ n) v - sharp_formA (χ (n + m)) v ≤
        2 * slopeT * δ * sq2 v :=
    (le_abs_self _).trans (hbound m hm)
  have hend :
      -(sharp_formA (χ n) v - sharp_formA (χ (n + s)) v) ≤
        2 * slopeT * δ * sq2 v :=
    (neg_le_abs _).trans (hbound s (le_refl s))
  have he := mul_le_mul_of_nonneg_left
    (sharp_scales_formA_lower (χ (n + m)) v) (le_of_lt hδ)
  have hq : 0 ≤ δ * sq2 v :=
    mul_nonneg (le_of_lt hδ) (scales_sq2_nonneg v)
  have hcmp :
      6 * slopeT * δ * sq2 v ≤
        4 * δ * sharp_formA (χ (n + m)) v := by
    have ht : 6 * slopeT ≤ 4 * slopeA := by unfold slopeT; linarith [slope_floor]
    linarith only [he,mul_le_mul_of_nonneg_right ht hq]
  nlinarith

private lemma sharp_weak_interval_estimate
    (δ : ℝ) (hδ : 0 < δ)
    (χ : ZMod L → Fin 2 → ℂ) (ϑ : ZMod L → ℝ)
    (F : ZMod L → Fin 2 → ℂ)
    (hχ : ∀ n, ip (χ n) (χ n) = 1)
    (hϑ : ∀ n, 0 ≤ ϑ n ∧ ϑ n ≤ Real.pi / 2 ∧
      ‖ip (χ n) (χ (n + 1))‖ = Real.cos (ϑ n))
    (n : ZMod L) (s : ℕ) (hs : 1 ≤ s)
    (hw : accumulatedAngle ϑ n s ≤ δ) :
    sharp_formA (χ n) (F (n + s) - F n) +
        sharp_formA (χ (n + s)) (F (n + s) - F n) ≤
      2 * (s : ℝ) * (1 + 2 * δ) *
        ∑ m ∈ Finset.range s,
          sharp_formA (χ (n + m)) (F (n + m + 1) - F (n + m)) := by
  classical
  let v : ℕ → Fin 2 → ℂ :=
    fun m => F (n + m + 1) - F (n + m)
  have htel : F (n + s) - F n = ∑ m ∈ Finset.range s, v m :=
    scales_telescope F n s
  calc
    sharp_formA (χ n) (F (n + s) - F n) +
        sharp_formA (χ (n + s)) (F (n + s) - F n) ≤
        (s : ℝ) * (∑ m ∈ Finset.range s, sharp_formA (χ n) (v m)) +
          (s : ℝ) * (∑ m ∈ Finset.range s, sharp_formA (χ (n + s)) (v m)) := by
      simpa only [htel, Finset.card_range] using
        add_le_add
          (sharp_scales_formA_sum (Finset.range s) (χ n) v)
          (sharp_scales_formA_sum (Finset.range s) (χ (n + s)) v)
    _ = (s : ℝ) *
        ∑ m ∈ Finset.range s,
          (sharp_formA (χ n) (v m) + sharp_formA (χ (n + s)) (v m)) := by
      rw [Finset.sum_add_distrib, mul_add]
    _ ≤ (s : ℝ) *
        ∑ m ∈ Finset.range s,
          2 * (1 + 2 * δ) * sharp_formA (χ (n + m)) (v m) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro m hm
      exact sharp_scales_formA_endpoint_compare δ hδ χ ϑ hχ hϑ n s m
        (Nat.le_of_lt (Finset.mem_range.mp hm)) hw (v m)
    _ = 2 * (s : ℝ) * (1 + 2 * δ) *
        ∑ m ∈ Finset.range s, sharp_formA (χ (n + m)) (v m) := by
      rw [← Finset.mul_sum]
      ring

private lemma sharp_weak_pairs_estimate
    (δ : ℝ) (hδ : 0 < δ)
    (χ : ZMod L → Fin 2 → ℂ) (ϑ : ZMod L → ℝ) (h : ZMod L → ℂ)
    (hχ : ∀ n, ip (χ n) (χ n) = 1)
    (hϑ : ∀ n, 0 ≤ ϑ n ∧ ϑ n ≤ Real.pi / 2 ∧
      ‖ip (χ n) (χ (n + 1))‖ = Real.cos (ϑ n))
    (s : ℕ) :
    sharp_weakQ δ χ ϑ (lineF χ h) s ≤ (1 + 2 * δ) * sharp_lineX χ h := by
  classical
  by_cases hs : s = 0
  · subst s
    rw [sharp_weakQ_zero]
    exact mul_nonneg (by linarith) (sharp_scales_lineX_nonneg χ h)
  have hspos : 1 ≤ s := by omega
  have hsR : (s : ℝ) ≠ 0 := by exact_mod_cast hs
  let a : ZMod L → ℝ :=
    fun n => sharp_formA (χ n) (lineF χ h (n + 1) - lineF χ h n)
  have ha (n : ZMod L) : 0 ≤ a n := sharp_scales_formA_nonneg _ _
  have hlocal (n : ZMod L) :
      (if accumulatedAngle ϑ n s ≤ δ then
        sharp_formA (χ n) (lineF χ h (n + s) - lineF χ h n) +
          sharp_formA (χ (n + s)) (lineF χ h (n + s) - lineF χ h n)
       else 0) ≤
        2 * (s : ℝ) * (1 + 2 * δ) *
          ∑ m ∈ Finset.range s, a (n + m) := by
    by_cases hw : accumulatedAngle ϑ n s ≤ δ
    · simpa only [ite_eq_left hw, a] using
        sharp_weak_interval_estimate δ hδ χ ϑ (lineF χ h) hχ hϑ n s hspos hw
    · rw [ite_eq_right hw]
      exact mul_nonneg (by positivity)
        (Finset.sum_nonneg fun m _ => ha _)
  calc
    sharp_weakQ δ χ ϑ (lineF χ h) s ≤
        1 / (2 * (s : ℝ) ^ 2) *
          ∑ n : ZMod L,
            (2 * (s : ℝ) * (1 + 2 * δ) *
              ∑ m ∈ Finset.range s, a (n + m)) := by
      unfold sharp_weakQ
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun n _ => hlocal n) (by positivity)
    _ = 1 / (2 * (s : ℝ) ^ 2) *
        (2 * (s : ℝ) * (1 + 2 * δ) *
          ((s : ℝ) * sharp_lineX χ h)) := by
      rw [← Finset.mul_sum, scales_sum_window] <;> rfl
    _ = (1 + 2 * δ) * sharp_lineX χ h := by
      field_simp [hsR] <;> ring

private lemma sharp_scales_formA_upper
    (χ v : Fin 2 → ℂ) (hχ : ip χ χ = 1) :
    sharp_formA χ v ≤ sq2 v := by
  have hχsq : sq2 χ = 1 := by
    simpa [hχ] using scales_sq2_eq_re_ip χ
  have hip := scales_ip_cauchy χ v
  have hθ : 0 ≤ slopeT := other_pos
  rw [hχsq, one_mul] at hip
  calc
    sharp_formA χ v ≤ slopeA * sq2 v + slopeT * sq2 v := by
      unfold sharp_formA
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hip hθ)
    _ = sq2 v := by
      unfold slopeT; ring

private lemma sharp_strong_pairs_pointwise
    (δ : ℝ) (χ : ZMod L → Fin 2 → ℂ) (ϑ : ZMod L → ℝ)
    (h : ZMod L → ℂ) (hχ : ∀ n, ip (χ n) (χ n) = 1) (s : ℕ) :
    sharp_strongQ δ χ ϑ (lineF χ h) s ≤ strongMass δ ϑ h s := by
  classical
  have hpoint (n : ZMod L) :
      sharp_formA (χ n) (lineF χ h (n + s) - lineF χ h n) +
          sharp_formA (χ (n + s)) (lineF χ h (n + s) - lineF χ h n) ≤
        4 * (‖h n‖ ^ 2 + ‖h (n + s)‖ ^ 2) := by
    have ha := sharp_scales_formA_upper (χ n)
      (lineF χ h (n + s) - lineF χ h n) (hχ n)
    have hb := sharp_scales_formA_upper (χ (n + s))
      (lineF χ h (n + s) - lineF χ h n) (hχ (n + s))
    have hc := scales_sq2_sub_le (lineF χ h (n + s)) (lineF χ h n)
    rw [scales_sq2_lineF χ h hχ (n + s), scales_sq2_lineF χ h hχ n] at hc
    nlinarith
  have hsum :
      (∑ n : ZMod L,
        if accumulatedAngle ϑ n s ≤ δ then 0
        else
          sharp_formA (χ n) (lineF χ h (n + s) - lineF χ h n) +
            sharp_formA (χ (n + s)) (lineF χ h (n + s) - lineF χ h n)) ≤
        ∑ n : ZMod L,
          4 * (if accumulatedAngle ϑ n s ≤ δ then 0
            else ‖h n‖ ^ 2 + ‖h (n + s)‖ ^ 2) := by
    apply Finset.sum_le_sum
    intro n hn
    by_cases hw : accumulatedAngle ϑ n s ≤ δ
    · simp [hw]
    · simpa only [ite_eq_right hw] using hpoint n
  have hcoeff :
      (1 / (2 * (s : ℝ) ^ 2)) * 4 = 2 / (s : ℝ) ^ 2 := by
    by_cases hs : (s : ℝ) = 0
    · simp [hs]
    · field_simp [hs] <;> ring
  unfold sharp_strongQ strongMass
  calc
    _ ≤ 1 / (2 * (s : ℝ) ^ 2) *
        ∑ n : ZMod L,
          4 * (if accumulatedAngle ϑ n s ≤ δ then 0
            else ‖h n‖ ^ 2 + ‖h (n + s)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by
      rw [← Finset.mul_sum, ← mul_assoc, hcoeff]

private lemma sharp_strong_mass_estimate
    (δ : ℝ) (hδ : 0 < δ) (hδsmall : δ < 1 / 8) :
    ∃ Cδ : ℝ, 0 < Cδ ∧
      ∀ (L : ℕ) [NeZero L] (n₀ s₀ : ℕ)
        (χ : ZMod L → Fin 2 → ℂ) (ϑ : ZMod L → ℝ) (h : ZMod L → ℂ),
        1 ≤ n₀ → 1 ≤ s₀ → 2 ^ (n₀ + 2) * s₀ ≤ L →
        (∀ n, ip (χ n) (χ n) = 1) →
        (∀ n, 0 ≤ ϑ n ∧ ϑ n ≤ Real.pi / 2 ∧
          ‖ip (χ n) (χ (n + 1))‖ = Real.cos (ϑ n)) →
        scaleAvg n₀ s₀ (strongMass δ ϑ h) ≤
          (Cδ / n₀) * sharp_lineX χ h := by
  obtain ⟨Bδ, hBδ, hmajor⟩ := scales_strong_mass_majorant δ hδ
  obtain ⟨CM, hCM, hmax⟩ := maximal_cycle
  have hα : 0 < slopeA := slope_pos
  refine ⟨Bδ * CM / slopeA, div_pos (mul_pos hBδ hCM) hα, ?_⟩
  intro L instL n₀ s₀ χ ϑ h hn₀ hs₀ hL hχ hϑ
  let u : ZMod L → ℝ :=
    fun n => Real.sqrt (sq2 (lineF χ h (n + 1) - lineF χ h n))
  have hu (n : ZMod L) : 0 ≤ u n := Real.sqrt_nonneg _
  obtain ⟨r, hr, hbound⟩ :=
    hmajor L n₀ s₀ ϑ h u hn₀ hs₀ hL
      (fun n => (hϑ n).1) hu
      (fun n => scales_amplitude_step χ h hχ n)
      (fun n => scales_angle_step χ ϑ h hχ hϑ n)
  have hM := hmax L u r hu hr
  have henergy0 :
      slopeA * (∑ n : ZMod L, u n ^ 2) ≤ sharp_lineX χ h := by
    unfold sharp_lineX
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    dsimp only [u]
    rw [Real.sq_sqrt (scales_sq2_nonneg _)]
    exact sharp_scales_formA_lower _ _
  have henergy :
      (∑ n : ZMod L, u n ^ 2) ≤ (1 / slopeA) * sharp_lineX χ h := by
    rw [one_div,le_inv_mul_iff₀ slope_pos]
    exact henergy0
  calc
    scaleAvg n₀ s₀ (strongMass δ ϑ h) ≤
        (Bδ / n₀) *
          ∑ n : ZMod L,
            (1 / (r n : ℝ) *
              ∑ i ∈ Finset.range (2 * r n + 1), u (n - r n + i)) ^ 2 :=
      hbound
    _ ≤ (Bδ / n₀) * (CM * ∑ n : ZMod L, u n ^ 2) :=
      mul_le_mul_of_nonneg_left hM (by positivity)
    _ ≤ (Bδ / n₀) * (CM * ((1 / slopeA) * sharp_lineX χ h)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left henergy (le_of_lt hCM)
    _ = ((Bδ * CM / slopeA) / n₀) * sharp_lineX χ h := by
      ring

private lemma sharp_strong_pairs_estimate
    (δ : ℝ) (hδ : 0 < δ) (hδsmall : δ < 1 / 8) :
    ∃ Cδ : ℝ, 0 < Cδ ∧
      ∀ (L : ℕ) [NeZero L] (n₀ s₀ : ℕ)
        (χ : ZMod L → Fin 2 → ℂ) (ϑ : ZMod L → ℝ) (h : ZMod L → ℂ),
        1 ≤ n₀ → 1 ≤ s₀ → 2 ^ (n₀ + 2) * s₀ ≤ L →
        (∀ n, ip (χ n) (χ n) = 1) →
        (∀ n, 0 ≤ ϑ n ∧ ϑ n ≤ Real.pi / 2 ∧
          ‖ip (χ n) (χ (n + 1))‖ = Real.cos (ϑ n)) →
        scaleAvg n₀ s₀ (sharp_strongQ δ χ ϑ (lineF χ h)) ≤
          (Cδ / n₀) * sharp_lineX χ h := by
  obtain ⟨Cδ, hCδ, hmass⟩ := sharp_strong_mass_estimate δ hδ hδsmall
  refine ⟨Cδ, hCδ, ?_⟩
  intro L instL n₀ s₀ χ ϑ h hn₀ hs₀ hL hχ hϑ
  calc
    scaleAvg n₀ s₀ (sharp_strongQ δ χ ϑ (lineF χ h)) ≤
        scaleAvg n₀ s₀ (strongMass δ ϑ h) :=
      scales_avg_mono n₀ s₀ _ _
        (fun s => sharp_strong_pairs_pointwise δ χ ϑ h hχ s)
    _ ≤ (Cδ / n₀) * sharp_lineX χ h :=
      hmass L n₀ s₀ χ ϑ h hn₀ hs₀ hL hχ hϑ

end Auxiliary

theorem sharp_lemma_A_5 : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 8 → ∃ Cδ : ℝ, 0 < Cδ ∧
    ∀ (L : ℕ) [NeZero L] (n₀ s₀ : ℕ) (χ : ZMod L → Fin 2 → ℂ) (ϑ : ZMod L → ℝ) (h : ZMod L → ℂ),
      1 ≤ n₀ → 1 ≤ s₀ → 2 ^ (n₀ + 2) * s₀ ≤ L → (∀ n, ip (χ n) (χ n) = 1) →
      (∀ n, 0 ≤ ϑ n ∧ ϑ n ≤ Real.pi / 2 ∧ ‖ip (χ n) (χ (n + 1))‖ = Real.cos (ϑ n)) →
      (∀ n, ϑ n ≤ δ ∨ (h n = 0 ∧ h (n + 1) = 0)) →
      scaleAvg n₀ s₀ (sharp_lineQ χ (lineF χ h)) ≤ (1 + C * δ + Cδ / n₀) * sharp_lineX χ h := by
  refine ⟨2, by norm_num, ?_⟩
  intro δ hδ hδsmall
  obtain ⟨Cδ, hCδ, hstrong⟩ := sharp_strong_pairs_estimate δ hδ hδsmall
  refine ⟨Cδ, hCδ, ?_⟩
  intro L instL n₀ s₀ χ ϑ h hn₀ hs₀ hL hχ hϑ _hsmall
  have hweak :
      scaleAvg n₀ s₀ (sharp_weakQ δ χ ϑ (lineF χ h)) ≤
        (1 + 2 * δ) * sharp_lineX χ h := by
    calc
      scaleAvg n₀ s₀ (sharp_weakQ δ χ ϑ (lineF χ h)) ≤
          scaleAvg n₀ s₀ (fun _ => (1 + 2 * δ) * sharp_lineX χ h) := by
        apply scales_avg_mono
        intro s
        exact sharp_weak_pairs_estimate δ hδ χ ϑ h hχ hϑ s
      _ = (1 + 2 * δ) * sharp_lineX χ h :=
        scales_avg_const n₀ s₀ hn₀ hs₀ _
  have hsbound :=
    hstrong L n₀ s₀ χ ϑ h hn₀ hs₀ hL hχ hϑ
  have hsplit :
      scaleAvg n₀ s₀ (sharp_lineQ χ (lineF χ h)) =
        scaleAvg n₀ s₀ (sharp_weakQ δ χ ϑ (lineF χ h)) +
          scaleAvg n₀ s₀ (sharp_strongQ δ χ ϑ (lineF χ h)) := by
    calc
      scaleAvg n₀ s₀ (sharp_lineQ χ (lineF χ h)) =
          scaleAvg n₀ s₀
            (fun s => sharp_weakQ δ χ ϑ (lineF χ h) s +
              sharp_strongQ δ χ ϑ (lineF χ h) s) := by
        apply congrArg (scaleAvg n₀ s₀)
        funext s
        exact sharp_lineQ_split δ χ ϑ (lineF χ h) s
      _ = _ := scales_avg_add n₀ s₀ _ _
  rw [hsplit]
  calc
    _ ≤ (1 + 2 * δ) * sharp_lineX χ h + (Cδ / n₀) * sharp_lineX χ h :=
      add_le_add hweak hsbound
    _ = (1 + 2 * δ + Cδ / n₀) * sharp_lineX χ h := by ring

end HubbardTexture
