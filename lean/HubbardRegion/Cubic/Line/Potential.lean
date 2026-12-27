-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
-- Adapted for the fixed-count problem from HubbardTexture.Line.Potential
-- by Dave Goel, revision 595efa3b (Apache-2.0). See NOTICE.

public import HubbardTexture.Line.Potential
import all HubbardTexture.Line.Potential
public import HubbardRegion.Cubic.Line.Defs

/-! The coefficient-dependent estimates of HubbardTexture.Line.Potential with the sharp dipole constant. -/

@[expose] public section
noncomputable section

namespace HubbardTexture

variable [Tuning]

open scoped BigOperators ComplexConjugate

open HubbardDoping.Line (dif ends Separated)

open HubbardDoping.Spin (ip)

private lemma sharp_potential_bond_identity
    (u v : Fin 2 → ℂ) (p a b : ℂ) (c : ℝ)
    (hp : ‖p‖ = 1) (hu : ip u u = 1) (hv : ip v v = 1)
    (hvu : ip v u = (c : ℂ) * p) :
    sharp_formA u (fun i => v i * a - u i * b) =
      ‖(c : ℂ) * a - p * b‖ ^ 2 +
        slopeA * (1 - c ^ 2) * ‖a‖ ^ 2 := by
  let w : Fin 2 → ℂ := fun i => v i * a - u i * b
  have huv : ip u v = conj ((c : ℂ) * p) := by
    rw [potential_ip_conj u v, hvu]
  have hpp : conj p * p = 1 := by
    rw [← potential_norm_cast, hp]
    norm_num
  have hconst : (slopeA : ℂ) + (slopeT : ℂ) = 1 := by
    simp [slopeT]
  have hsqw :
      ((sq2 w : ℝ) : ℂ) =
        conj a * a + conj b * b -
          (conj a * ((c : ℂ) * p) * b +
            conj b * conj ((c : ℂ) * p) * a) := by
    calc
      ((sq2 w : ℝ) : ℂ) =
          conj a * a * ip v v + conj b * b * ip u u -
            (conj a * ip v u * b + conj b * ip u v * a) := by
        rw [potential_sq2_cast]
        simp only [potential_ip_coord, w, map_sub, map_mul]
        ring
      _ = _ := by
        rw [hv, hu, hvu, huv]
        ring
  have hipw : ip u w = conj ((c : ℂ) * p) * a - b := by
    calc
      ip u w = ip u v * a - ip u u * b := by
        simp only [potential_ip_coord, w]
        ring
      _ = _ := by
        rw [huv, hu]
        ring
  have hconj (z : ℂ) : conj (conj z) = z := by simp
  have hreal (r : ℝ) : conj (r : ℂ) = (r : ℂ) := by simp
  change sharp_formA u w = _
  apply Complex.ofReal_injective
  simp only [sharp_formA, Complex.ofReal_add, Complex.ofReal_mul,
    potential_norm_cast, hsqw, hipw]
  push_cast
  simp only [map_sub, map_mul, map_add, hconj, hreal]
  linear_combination
    ((slopeT : ℂ) * (c : ℂ) ^ 2 * conj a * a - conj b * b) * hpp +
    ((c : ℂ) ^ 2 * conj a * a + conj b * b -
      (c : ℂ) * (conj a * p * b + conj b * conj p * a)) * hconst

private lemma sharp_potential_bond
    (u v : Fin 2 → ℂ) (p a b : ℂ) (t δ : ℝ)
    (hp : ‖p‖ = 1) (hu : ip u u = 1) (hv : ip v v = 1)
    (hvu : ip v u = (Real.cos t : ℂ) * p)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ht : 0 ≤ t) (htδ : t ≤ δ) :
    sharp_formA u (fun i => v i * a - u i * b) ≤
      (1 + δ) * ‖a - p * b‖ ^ 2 +
        (1 + 2 * δ) * (slopeA * t ^ 2 * ‖a‖ ^ 2) := by
  have hcos0 : 0 ≤ 1 - Real.cos t :=
    sub_nonneg.mpr (Real.cos_le_one t)
  have hcos : 1 - Real.cos t ≤ t ^ 2 / 2 := by
    have hd := Real.cos_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring] at hd
    have hs := potential_sin_sq (t / 2)
    have hi := Real.sin_sq_add_cos_sq (t / 2)
    nlinarith only [hd, hs, hi]
  have he2 : (1 - Real.cos t) ^ 2 ≤ (t ^ 2 / 2) ^ 2 := by
    have hm := mul_nonneg (sub_nonneg.mpr hcos)
      (add_nonneg (by positivity : 0 ≤ t ^ 2 / 2) hcos0)
    nlinarith only [hm]
  have htdsq : t ^ 2 ≤ δ ^ 2 := by
    have hm := mul_nonneg (sub_nonneg.mpr htδ) (add_nonneg hδ.le ht)
    nlinarith only [hm]
  have hpow := mul_le_mul_of_nonneg_left htdsq (sq_nonneg t)
  have hnum : 2 * (1 - Real.cos t) ^ 2 ≤ δ ^ 2 * t ^ 2 := by
    nlinarith only [he2, hpow, sq_nonneg (1 - Real.cos t)]
  have herror : (2 / δ) * (1 - Real.cos t) ^ 2 ≤ δ * t ^ 2 := by
    calc
      (2 / δ) * (1 - Real.cos t) ^ 2 =
          (2 * (1 - Real.cos t) ^ 2) / δ := by ring
      _ ≤ δ * t ^ 2 := by
        apply (div_le_iff₀ hδ).mpr
        nlinarith only [hnum]
  have hgeom : 1 - Real.cos t ^ 2 ≤ t ^ 2 := by
    nlinarith only [potential_sin_sq t, Real.sin_sq_add_cos_sq t]
  have hcoef :
      (2 / δ) * (1 - Real.cos t) ^ 2 +
          slopeA * (1 - Real.cos t ^ 2) ≤
        (1 + 2 * δ) * (slopeA * t ^ 2) := by
    have hg := mul_le_mul_of_nonneg_left hgeom
      (by linarith [slope_floor] : 0 ≤ slopeA)
    have ha := mul_le_mul_of_nonneg_right
      (by linarith [slope_floor] : (1 : ℝ) ≤ 2 * slopeA)
      (mul_nonneg hδ.le (sq_nonneg t))
    nlinarith only [herror, hg, ha]
  have he :
      (Real.cos t : ℂ) * a - p * b =
        (a - p * b) + (((Real.cos t - 1 : ℝ) : ℂ) * a) := by
    push_cast
    ring
  have hy := potential_young (a - p * b)
    (((Real.cos t - 1 : ℝ) : ℂ) * a) hδ hδ1
  rw [← he] at hy
  have herr :
      ‖((Real.cos t - 1 : ℝ) : ℂ) * a‖ ^ 2 =
        (1 - Real.cos t) ^ 2 * ‖a‖ ^ 2 := by
    rw [norm_mul, mul_pow, potential_real_norm_sq]
    ring
  rw [herr] at hy
  rw [sharp_potential_bond_identity u v p a b (Real.cos t) hp hu hv hvu]
  have hcoef' := mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖a‖)
  nlinarith only [hy, hcoef']

private lemma sharp_potential_lineX {L : ℕ} [NeZero L]
    (π : ZMod L → ℂ) (χ : ZMod L → Fin 2 → ℂ) (h : ZMod L → ℂ)
    (ϑ V : ZMod L → ℝ) (D : Finset (ZMod L)) (l : ℕ) (δ κ : ℝ)
    (hπ : ∀ n, ‖π n‖ = 1) (hl : 2 ≤ l)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hκδ : κ ≤ δ)
    (hχ : ∀ n, ip (χ n) (χ n) = 1)
    (hang : ∀ n, n ∉ D → 0 ≤ ϑ n ∧ ϑ n ≤ 2 * κ / l ∧
      ip (χ (n + 1)) (χ n) = (Real.cos (ϑ n) : ℂ) * π n)
    (hV : ∀ n, n ∉ D → slopeA * ϑ n ^ 2 ≤ V (n + 1))
    (hh : ∀ n ∈ ends D, h n = 0) :
    sharp_lineX χ h ≤
      (1 + δ) * ∑ n, ‖dif π h n‖ ^ 2 +
        (1 + 2 * δ) * ∑ n, V n * ‖h n‖ ^ 2 := by
  classical
  have hlreal : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hlpos : 0 < (l : ℝ) := by linarith
  have hsmall : 2 * κ / (l : ℝ) ≤ δ := by
    apply (div_le_iff₀ hlpos).mpr
    have hm := mul_nonneg hδ.le (sub_nonneg.mpr hlreal)
    nlinarith
  have hpoint : ∀ n : ZMod L,
      sharp_formA (χ n) (lineF χ h (n + 1) - lineF χ h n) ≤
        (1 + δ) * ‖dif π h n‖ ^ 2 +
          (1 + 2 * δ) * (V (n + 1) * ‖h (n + 1)‖ ^ 2) := by
    intro n
    by_cases hn : n ∈ D
    · have hn0 : h n = 0 := hh n (by simp [ends, hn])
      have hn1 : h (n + 1) = 0 := hh (n + 1) (by simp [ends, hn])
      simp [lineF, dif, hn0, hn1, sharp_formA, sq2, ip]
    · obtain ⟨ht0, htbound, hip⟩ := hang n hn
      have htδ : ϑ n ≤ δ := htbound.trans hsmall
      have hloc := sharp_potential_bond (χ n) (χ (n + 1)) (π n)
        (h (n + 1)) (h n) (ϑ n) δ
        (hπ n) (hχ n) (hχ (n + 1)) hip hδ hδ1 ht0 htδ
      have hloc' :
          sharp_formA (χ n) (lineF χ h (n + 1) - lineF χ h n) ≤
            (1 + δ) * ‖dif π h n‖ ^ 2 +
              (1 + 2 * δ) * (slopeA * ϑ n ^ 2 * ‖h (n + 1)‖ ^ 2) := by
        have he :
            lineF χ h (n + 1) - lineF χ h n =
              (fun i => χ (n + 1) i * h (n + 1) - χ n i * h n) := by
          funext i
          simp only [Pi.sub_apply, lineF]
        rw [he]
        simpa only [dif, smul_eq_mul] using hloc
      have hpot :
          slopeA * ϑ n ^ 2 * ‖h (n + 1)‖ ^ 2 ≤
            V (n + 1) * ‖h (n + 1)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (hV n hn) (sq_nonneg _)
      have hpot' := mul_le_mul_of_nonneg_left hpot
        (by linarith : 0 ≤ 1 + 2 * δ)
      exact hloc'.trans (add_le_add le_rfl hpot')
  have hshift :
      ∑ n, V (n + 1) * ‖h (n + 1)‖ ^ 2 = ∑ n, V n * ‖h n‖ ^ 2 :=
    potential_sum_shift (fun n => V n * ‖h n‖ ^ 2)
  unfold sharp_lineX
  calc
    ∑ n, sharp_formA (χ n) (lineF χ h (n + 1) - lineF χ h n) ≤
        ∑ n, ((1 + δ) * ‖dif π h n‖ ^ 2 +
          (1 + 2 * δ) * (V (n + 1) * ‖h (n + 1)‖ ^ 2)) :=
      Finset.sum_le_sum (fun n hn => hpoint n)
    _ = (1 + δ) * ∑ n, ‖dif π h n‖ ^ 2 +
        (1 + 2 * δ) * ∑ n, V (n + 1) * ‖h (n + 1)‖ ^ 2 := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ = (1 + δ) * ∑ n, ‖dif π h n‖ ^ 2 +
        (1 + 2 * δ) * ∑ n, V n * ‖h n‖ ^ 2 := by
      rw [hshift]

theorem sharp_lemma_A_6 : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ (L : ℕ) [NeZero L] (π : ZMod L → ℂ) (g : ZMod L → ℂ) (W D : Finset (ZMod L))
    (χ : ZMod L → Fin 2 → ℂ) (ϑ V : ZMod L → ℝ) (l : ℕ) (δ κ w β Λ₀ : ℝ),
    (∀ n, ‖π n‖ = 1) → 2 ≤ l → 4 * l ≤ L → 0 < δ → δ < 1 / 8 → 0 ≤ κ → κ ≤ δ → 0 < w → w ≤ 1 → 0 < β →
    0 < Λ₀ → Λ₀ ≤ 1 → Disjoint W D → Separated l W →
    C₀ / δ ^ 2 ≤ w * l → Λ₀ * (l : ℝ) ^ 2 ≤ 1 → C₀ / δ ^ 2 * Real.sqrt Λ₀ ≤ β →
    (∀ n, ip (χ n) (χ n) = 1) →
    (∀ n, n ∉ D → 0 ≤ ϑ n ∧ ϑ n ≤ 2 * κ / l ∧ ip (χ (n + 1)) (χ n) = (Real.cos (ϑ n) : ℂ) * π n) →
    (∀ n, 0 ≤ V n ∧ V n ≤ 4 * κ ^ 2 / (l : ℝ) ^ 2) → (∀ n, n ∉ D → slopeA * ϑ n ^ 2 ≤ V (n + 1)) →
    ∃ h : ZMod L → ℂ, (∀ n ∈ ends D, h n = 0) ∧
      sharp_lineX χ h + Λ₀ * ∑ n, ‖g n - h n‖ ^ 2 ≤
        (1 + C₀ * δ) * (∑ n ∈ (W ∪ D)ᶜ, ‖dif π g n‖ ^ 2 + w * ∑ n ∈ W, ‖dif π g n‖ ^ 2 +
          β * ∑ n ∈ ends D, ‖g n‖ ^ 2 + ∑ n, V n * ‖g n‖ ^ 2) := by
  classical
  obtain ⟨C₁, hC₁, weak⟩ := HubbardDoping.Line.weak_step
  obtain ⟨C₂, hC₂, shrink⟩ := shrink_step
  have hC₁0 : 0 ≤ C₁ := by linarith
  have hC₂0 : 0 ≤ C₂ := by linarith
  let C₀ : ℝ := 1000 * C₁ ^ 2 * C₂ ^ 2
  have hC₀ : 1 ≤ C₀ := by
    have hs₁ : 1 ≤ C₁ ^ 2 := by nlinarith [sq_nonneg (C₁ - 1)]
    have hs₂ : 1 ≤ C₂ ^ 2 := by nlinarith [sq_nonneg (C₂ - 1)]
    have hm := mul_le_mul_of_nonneg_left hs₂ (sq_nonneg C₁)
    dsimp only [C₀]
    nlinarith
  refine ⟨C₀, hC₀, ?_⟩
  intro L inst π g W D χ ϑ V l δ κ w β Λ₀
    hπ hl hL hδ hδsmall hκ hκδ hw hw1 hβ hΛ₀ hΛ₀1
    hWD hsep hwl hΛl hβscale hχ hang hV hVα
  have hδ1 : δ ≤ 1 := by linarith
  obtain ⟨s, hs, hinv, hΛs⟩ := potential_scale hΛ₀ hΛ₀1
  obtain ⟨g₁, hg₁W, hg₁F, hg₁dist, hg₁ends⟩ :=
    weak L ℂ π g W D l δ hπ hl hL hδ hδ1 hWD hsep
  obtain ⟨h, hhends, hhpoint, hhgrad, hhdist⟩ :=
    shrink L π g₁ D s δ hπ (by omega) hs hδ hδ1
  let F : ℝ := ∑ n ∈ (W ∪ D)ᶜ, ‖dif π g n‖ ^ 2
  let A : ℝ := ∑ n ∈ W, ‖dif π g n‖ ^ 2
  let B : ℝ := ∑ n ∈ ends D, ‖g n‖ ^ 2
  let Q : ℝ := ∑ n, V n * ‖g n‖ ^ 2
  let G : ℝ :=
    (1 + δ) * ((1 + δ) * F + C₁ / (δ * l) * A) +
      C₂ / (δ * s) * (2 * B + C₁ * A)
  let R : ℝ :=
    2 * (C₁ * l * A) + 2 * (C₂ * s * (2 * B + C₁ * A))
  let P : ℝ :=
    (1 + δ) * Q +
      (2 / δ) * (4 * κ ^ 2 / (l : ℝ) ^ 2) * (C₁ * l * A)
  have hF : 0 ≤ F := by
    dsimp only [F]
    exact Finset.sum_nonneg (fun n hn => sq_nonneg _)
  have hA : 0 ≤ A := by
    dsimp only [A]
    exact Finset.sum_nonneg (fun n hn => sq_nonneg _)
  have hB : 0 ≤ B := by
    dsimp only [B]
    exact Finset.sum_nonneg (fun n hn => sq_nonneg _)
  have hQ : 0 ≤ Q := by
    dsimp only [Q]
    exact Finset.sum_nonneg (fun n hn => mul_nonneg (hV n).1 (sq_nonneg _))
  have hsplit :
      ∑ n ∈ Dᶜ, ‖dif π g₁ n‖ ^ 2 =
        ∑ n ∈ (W ∪ D)ᶜ, ‖dif π g₁ n‖ ^ 2 := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro n hn
      simp only [Finset.mem_compl, Finset.mem_union, not_or] at hn ⊢
      exact hn.2
    · intro n hnD hnfree
      have hnW : n ∈ W := by
        by_contra hnot
        apply hnfree
        apply Finset.mem_compl.mpr
        intro hnunion
        rcases Finset.mem_union.mp hnunion with hnW | hnD'
        · exact hnot hnW
        · exact (Finset.mem_compl.mp hnD) hnD'
      simp [hg₁W n hnW]
  have hgF :
      ∑ n ∈ Dᶜ, ‖dif π g₁ n‖ ^ 2 ≤
        (1 + δ) * F + C₁ / (δ * l) * A := by
    rw [hsplit]
    exact hg₁F
  have hdiv : 0 ≤ C₂ / (δ * (s : ℝ)) := by positivity
  have hgrad : ∑ n, ‖dif π h n‖ ^ 2 ≤ G := by
    dsimp only [G]
    exact hhgrad.trans
      (add_le_add
        (mul_le_mul_of_nonneg_left hgF (by linarith))
        (mul_le_mul_of_nonneg_left hg₁ends hdiv))
  have hdist₀ :
      ∑ n, ‖g n - h n‖ ^ 2 ≤
        2 * ∑ n, ‖g₁ n - g n‖ ^ 2 +
          2 * ∑ n, ‖g₁ n - h n‖ ^ 2 := by
    calc
      ∑ n, ‖g n - h n‖ ^ 2 ≤
          ∑ n, (2 * ‖g₁ n - g n‖ ^ 2 + 2 * ‖g₁ n - h n‖ ^ 2) := by
        apply Finset.sum_le_sum
        intro n hn
        have ht := potential_two (g n - g₁ n) (g₁ n - h n)
        have he : (g n - g₁ n) + (g₁ n - h n) = g n - h n := by ring
        rw [he, norm_sub_rev (g n) (g₁ n)] at ht
        exact ht
      _ = 2 * ∑ n, ‖g₁ n - g n‖ ^ 2 +
          2 * ∑ n, ‖g₁ n - h n‖ ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have hdist₁ :
      ∑ n, ‖g₁ n - h n‖ ^ 2 ≤
        C₂ * (s : ℝ) * (2 * B + C₁ * A) := by
    exact hhdist.trans
      (mul_le_mul_of_nonneg_left hg₁ends (by positivity))
  have hdist : ∑ n, ‖g n - h n‖ ^ 2 ≤ R := by
    dsimp only [R]
    exact hdist₀.trans
      (add_le_add
        (mul_le_mul_of_nonneg_left hg₁dist (by norm_num))
        (mul_le_mul_of_nonneg_left hdist₁ (by norm_num)))
  have hpot : ∑ n, V n * ‖h n‖ ^ 2 ≤ P := by
    dsimp only [P]
    calc
      ∑ n, V n * ‖h n‖ ^ 2 ≤ ∑ n, V n * ‖g₁ n‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro n hn
        have hp := hhpoint n
        have hn0 := norm_nonneg (h n)
        have hg0 := norm_nonneg (g₁ n)
        have hsquare : ‖h n‖ ^ 2 ≤ ‖g₁ n‖ ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_left hsquare (hV n).1
      _ ≤ (1 + δ) * Q +
          (2 / δ) * (4 * κ ^ 2 / (l : ℝ) ^ 2) *
            ∑ n, ‖g₁ n - g n‖ ^ 2 :=
        potential_compare V g g₁ (4 * κ ^ 2 / (l : ℝ) ^ 2) δ hδ hδ1 hV
      _ ≤ (1 + δ) * Q +
          (2 / δ) * (4 * κ ^ 2 / (l : ℝ) ^ 2) * (C₁ * l * A) := by
        have hcoef :
            0 ≤ (2 / δ) * (4 * κ ^ 2 / (l : ℝ) ^ 2) := by positivity
        exact add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hg₁dist hcoef)
  have hline :=
    sharp_potential_lineX π χ h ϑ V D l δ κ hπ hl hδ hδ1 hκδ hχ hang hVα hhends
  have htotal :
      sharp_lineX χ h + Λ₀ * ∑ n, ‖g n - h n‖ ^ 2 ≤
        (1 + δ) * G + Λ₀ * R + (1 + 2 * δ) * P := by
    calc
      sharp_lineX χ h + Λ₀ * ∑ n, ‖g n - h n‖ ^ 2 ≤
          ((1 + δ) * ∑ n, ‖dif π h n‖ ^ 2 +
            (1 + 2 * δ) * ∑ n, V n * ‖h n‖ ^ 2) +
              Λ₀ * ∑ n, ‖g n - h n‖ ^ 2 :=
        add_le_add hline le_rfl
      _ ≤ ((1 + δ) * G + (1 + 2 * δ) * P) + Λ₀ * R :=
        add_le_add
          (add_le_add
            (mul_le_mul_of_nonneg_left hgrad (by linarith))
            (mul_le_mul_of_nonneg_left hpot (by linarith)))
          (mul_le_mul_of_nonneg_left hdist hΛ₀.le)
      _ = (1 + δ) * G + Λ₀ * R + (1 + 2 * δ) * P := by ring
  have harith :=
    potential_arithmetic C₁ C₂ C₀ l s δ κ w β Λ₀ F A B Q
      hC₁ hC₂ (le_refl _) hl hs hδ hδsmall hκ hκδ hw hw1 hβ
      hΛ₀ hΛ₀1 hwl hΛl hβscale hinv hΛs hF hA hB hQ
  exact ⟨h, hhends, htotal.trans harith⟩

end HubbardTexture
