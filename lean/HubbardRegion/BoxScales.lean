-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.TransferSize
public import HubbardRegion.States

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Boxes

/-- A collar of width ⌈R⌉ already suffices for the fixed-count argument.
The normalized collar loss and the gradient error are both O(1/M). -/
lemma parameters {C δ : ℝ} {j : ℕ} (hd : 0 < δ) :
    ∃ M : ℝ, 1 ≤ M ∧ 2 * C * j ≤ δ * M := by
  refine ⟨max 1 (2 * C * j / δ), le_max_left _ _, ?_⟩
  rw [mul_comm δ]
  exact (div_le_iff₀ hd).mp (le_max_right _ _)

lemma choose_cut {R M C δ : ℝ} {j L : ℕ} (hR : 1 ≤ R) (hM : 1 ≤ M)
    (hC : 0 < C) (hd : 0 < δ) (h : 2 * C * j ≤ δ * M)
    (hL : 4 * (M+1) * R ≤ L) :
    let q := ⌈M*R⌉₊
    let w := ⌈R⌉₊
    1 ≤ w ∧ w ≤ q ∧ 2*q < L ∧ (q : ℝ) ≤ (M+1)*R ∧
      C * ((w : ℝ) / q) * j ≤ δ ∧
      R^2 * (C * j / ((w : ℝ)*q)) ≤ δ / 2 := by
  intro q w
  have hr : 0 < R := by linarith
  have hm : 0 < M := by linarith
  have hw : R ≤ w := Nat.le_ceil _
  have hq : M*R ≤ q := Nat.le_ceil _
  have hw' : 0 < (w : ℝ) := hr.trans_le hw
  have hq' : 0 < (q : ℝ) := (mul_pos hm hr).trans_le hq
  have hqw : R ≤ M * R := le_mul_of_one_le_left hr.le hM
  have hqu : (q : ℝ) ≤ (M+1)*R := by
    have hqc : (q : ℝ) < M*R + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hwu : (w : ℝ) ≤ 2 * R := by
    have hwc : (w : ℝ) < R + 1 := Nat.ceil_lt_add_one hr.le
    linarith
  refine ⟨?_, Nat.ceil_mono hqw, ?_, hqu, ?_, ?_⟩
  · exact_mod_cast hR.trans hw
  · have : 2 * (q : ℝ) < L := by linarith
    exact_mod_cast this
  · have h₁ := mul_le_mul_of_nonneg_right h hr.le
    have h₂ := mul_le_mul_of_nonneg_left hq hd.le
    have h₃ := mul_le_mul_of_nonneg_left hwu (show 0 ≤ C*j by positivity)
    field_simp
    linarith
  · have h₁ := mul_le_mul_of_nonneg_right h (sq_nonneg R)
    have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul hw hq (by positivity) hw'.le) hd.le
    field_simp
    linarith

lemma boundary {d : Dim} {s : Sample} {M C ε : ℝ} {q : ℕ}
    (hC : 0 < C) (hε : 0 < ε) (hq : (q : ℝ) ≤ (M+1) * s.R d)
    (hr : C * (M+1) ^ (d.toNat-1) / ε ≤ s.R d) :
    s.R d ^ 2 * (C * exchangeJ s.U * (q : ℝ) ^ (d.toNat-1)) ≤ ε := by
  have hR := s.R_pos d
  have h₁ := pow_le_pow_left₀ (Nat.cast_nonneg q) hq (d.toNat-1)
  rw [mul_pow] at h₁
  have h₂ := mul_le_mul_of_nonneg_left h₁ hC.le
  have h₃ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hr)
    (pow_nonneg hR.le (d.toNat-1))
  have hpow : d.toNat - 1 + 1 = d.toNat := by cases d <;> decide
  have h₄ : C * (q : ℝ) ^ (d.toNat - 1) ≤ ε * s.R d ^ d.toNat := by
    rw [mul_right_comm (s.R d), ← pow_succ', hpow] at h₃
    linarith
  rw [exchangeJ, sample_U_eq d s, pow_add]
  field_simp
  exact h₄.trans_eq (mul_comm _ _)

end Boxes

end HubbardRegion
