-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Trials
public import HubbardSurface.Sec1Constants

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Size
open HubbardSurface HubbardSurface.Sec1
variable {d : Dim} {j : ℕ} {O : Set (Space d)} {n : Space d → Direction}
  {F : Field d (Space d) j} {r μ : ℝ}

def exponent (d : Dim) := 1 - 1 / d.toReal

lemma exponent_pos (d : Dim) : 0 < exponent d := by
  cases d <;> norm_num [exponent,Dim.toReal]

lemma select (j : ℕ) (ν E : Fin j → ℝ) (hν : ∀ i, ν i ∈ Set.Icc (0:ℝ) 1) (μ : ℝ) :
    ∃ S : Finset (Fin j), μ * (∑ i, ν i) - (∑ i, ν i * E i) ≤
      μ * (S.card:ℝ) - ∑ i ∈ S, E i := by
  let S := Finset.univ.filter fun i => 0 ≤ μ - E i
  have he : μ * (S.card:ℝ) - ∑ i ∈ S, E i = ∑ i ∈ S, (μ-E i) := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_comm]
  refine ⟨S,?_⟩
  rw [he,Finset.mul_sum,← Finset.sum_sub_distrib]
  unfold S
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun i _ => ?_
  split
  · rename_i h
    linarith only [mul_le_mul_of_nonneg_right (hν i).2 h]
  rename_i h
  linarith only [mul_nonpos_of_nonneg_of_nonpos (hν i).1 (le_of_not_ge h)]

def surfaceFactor (d : Dim) (c : ℝ) :=
  min (exchangeDensity d.toNat / 2)
    (c * (exchangeDensity d.toNat / (2*kappaConst d)) ^ (exponent d))

lemma surfaceFactor_pos {c : ℝ} (d : Dim) (hc : 0 < c) : 0 < surfaceFactor d c := by
  have ha := exchangeDensity_pos d
  have hk := kappaConst_pos d
  unfold surfaceFactor
  exact lt_min (by positivity) (by positivity)

lemma surface_trade {c v m q : ℝ} (hc : 0 < c) (hv : 0 ≤ v) (hm : 0 ≤ m)
    (hq : 0 ≤ q)
    (h : kappaConst d * m + c*m^(exponent d) ≤ q + exchangeDensity d.toNat*v) :
    kappaConst d * m + surfaceFactor d c * min v (v ^ exponent d) ≤ q + exchangeDensity d.toNat*v := by
  have ha := exchangeDensity_pos d
  have hk := kappaConst_pos d
  have hs := surfaceFactor_pos d hc
  by_cases he : kappaConst d * m ≤ exchangeDensity d.toNat / 2 * v
  · have hx := mul_le_mul_of_nonneg_left (min_le_left v (v^exponent d)) hs.le
    unfold surfaceFactor at *
    linarith only [he,hq,hx,mul_le_mul_of_nonneg_right
      (min_le_left (exchangeDensity d.toNat / 2)
        (c * (exchangeDensity d.toNat / (2*kappaConst d)) ^ exponent d)) hv]
  have h1 : exchangeDensity d.toNat / (2*kappaConst d) * v ≤ m := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have h2 := Real.rpow_le_rpow (by positivity) h1 (exponent_pos d).le
  rw [Real.mul_rpow (by positivity) hv] at h2
  refine le_trans (add_le_add le_rfl ?_) h
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hs.le).trans ?_
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hv _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h2 hc.le

lemma chemical_scale {d : Dim} (hr : 0 < r) (μ : ℝ) (hm : 0 < μ)
    (he : r^2 = kappaConst d / μ) :
    r^2 * (fermiL1 d * μ ^ (1 + d.toReal/2)) =
      exchangeDensity d.toNat * (r^d.toNat)⁻¹ := by
  have hd : d.toReal = (d.toNat:ℝ) := by cases d <;> norm_num [Dim.toReal,Dim.toNat]
  have hs : kappaConst d = r^2 * μ := (eq_div_iff hm.ne').mp he |>.symm
  have hv : (r^2) ^ (1 + d.toReal/2) = r^2 * r^d.toNat := by
    rw [← Real.rpow_natCast_mul hr.le,show (↑(2:ℕ):ℝ)*(1+d.toReal/2) =
      ((2:ℕ):ℝ) + d.toReal by push_cast; ring,Real.rpow_add hr,hd,Real.rpow_natCast,
      Real.rpow_natCast]
  rw [← L_one_mul_kappa_rpow_eq_a,hs,Real.mul_rpow (sq_nonneg _) hm.le,hv]
  field_simp

end Size

end HubbardRegion
