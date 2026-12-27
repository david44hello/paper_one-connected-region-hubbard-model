-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Trials

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Pieces

def bloch (w : Spinor) : Direction :=
  WithLp.toLp 2 ![2 * (star (w 0) * w 1).re, 2 * (star (w 0) * w 1).im,
    ‖w 0‖ ^ 2 - ‖w 1‖ ^ 2]

lemma pauliProject_zero (n : Direction) (z : Spinor) :
    pauliProject n z 0 =
      (1 / 2 : ℂ) * ((1 + (n 2 : ℂ)) * z 0 + ((n 0 : ℂ) - Complex.I * (n 1 : ℂ)) * z 1) := by
  have h01 : (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := Matrix.one_apply_ne Fin.zero_ne_one
  rw [pauliProject, PiLp.toLp_apply, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_eq, h01,
    Fin.sum_univ_three, pauli, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul]
  ring

lemma pauliProject_one (n : Direction) (z : Spinor) :
    pauliProject n z 1 =
      (1 / 2 : ℂ) * (((n 0 : ℂ) + Complex.I * (n 1 : ℂ)) * z 0 + (1 - (n 2 : ℂ)) * z 1) := by
  have h10 : (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 :=
    Matrix.one_apply_ne (Ne.symm Fin.zero_ne_one)
  rw [pauliProject, PiLp.toLp_apply, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_eq, h10,
    Fin.sum_univ_three, pauli, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul]
  ring

theorem bloch_norm (w : Spinor) (hw : ‖w‖ = 1) : ‖bloch w‖ = 1 := by
  have hw2 : (w 0).re * (w 0).re + (w 0).im * (w 0).im +
      ((w 1).re * (w 1).re + (w 1).im * (w 1).im) = 1 := by
    have h : ‖w‖ ^ 2 = 1 := by rw [hw, one_pow]
    simpa only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Complex.sq_norm,
      Complex.normSq_apply] using h
  rw [← sq_eq_sq₀ (norm_nonneg (bloch w)) (zero_le_one : (0 : ℝ) ≤ 1), ← hw2]
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, bloch,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Complex.star_def, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
  ring

theorem bloch_project (w : Spinor) (hw : ‖w‖ = 1) (v : Spinor) :
    pauliProject (bloch w) v = ⟪w,v⟫_ℂ • w := by
  have hw1 : ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 = 1 := by
    have h : ‖w‖ ^ 2 = 1 := by rw [hw, one_pow]
    simpa only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] using h
  have hb0 : bloch w 0 = 2 * ((starRingEnd ℂ) (w 0) * w 1).re := by
    simp only [bloch, PiLp.toLp_apply, Matrix.cons_val_zero, Complex.star_def]
  have hb1 : bloch w 1 = 2 * ((starRingEnd ℂ) (w 0) * w 1).im := by
    simp only [bloch, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Complex.star_def]
  have hb2 : bloch w 2 = ‖w 0‖ ^ 2 - ‖w 1‖ ^ 2 := by
    simp only [bloch, PiLp.toLp_apply, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have hb2_add_real : 1 + bloch w 2 = 2 * Complex.normSq (w 0) := by
    linarith [Complex.sq_norm (w 0)]
  have hb2_sub_real : 1 - bloch w 2 = 2 * Complex.normSq (w 1) := by
    linarith [Complex.sq_norm (w 1)]
  have hc_add : (1 : ℂ) + (bloch w 2 : ℂ) = 2 * ((starRingEnd ℂ) (w 0) * w 0) := by
    calc
      (1 : ℂ) + (bloch w 2 : ℂ) = ((1 + bloch w 2 : ℝ) : ℂ) := by push_cast; rfl
      _ = ((2 * Complex.normSq (w 0) : ℝ) : ℂ) := by rw [hb2_add_real]
      _ = 2 * (Complex.normSq (w 0) : ℂ) := by push_cast; rfl
      _ = 2 * ((starRingEnd ℂ) (w 0) * w 0) := by rw [Complex.normSq_eq_conj_mul_self]
  have hc_sub : (1 : ℂ) - (bloch w 2 : ℂ) = 2 * ((starRingEnd ℂ) (w 1) * w 1) := by
    calc
      (1 : ℂ) - (bloch w 2 : ℂ) = ((1 - bloch w 2 : ℝ) : ℂ) := by push_cast; rfl
      _ = ((2 * Complex.normSq (w 1) : ℝ) : ℂ) := by rw [hb2_sub_real]
      _ = 2 * (Complex.normSq (w 1) : ℂ) := by push_cast; rfl
      _ = 2 * ((starRingEnd ℂ) (w 1) * w 1) := by rw [Complex.normSq_eq_conj_mul_self]
  have h_conj : (starRingEnd ℂ) ((starRingEnd ℂ) (w 0) * w 1) = w 0 * (starRingEnd ℂ) (w 1) := by
    rw [map_mul, starRingEnd_self_apply]
  have h_re : (bloch w 0 : ℂ) = (starRingEnd ℂ) (w 0) * w 1 + w 0 * (starRingEnd ℂ) (w 1) := by
    rw [hb0, ← Complex.add_conj, h_conj]
  have h_im :
      Complex.I * (bloch w 1 : ℂ) = (starRingEnd ℂ) (w 0) * w 1 - w 0 * (starRingEnd ℂ) (w 1) := by
    rw [hb1, mul_comm Complex.I, ← Complex.sub_conj, h_conj]
  refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · rw [pauliProject_zero, hc_add, h_re, h_im, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
      Fin.sum_univ_two, RCLike.inner_apply, RCLike.inner_apply]
    ring
  · rw [pauliProject_one, hc_sub, h_re, h_im, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
      Fin.sum_univ_two, RCLike.inner_apply, RCLike.inner_apply]
    ring

theorem pauli_contract (n : Direction) (hn : ‖n‖ = 1) (v : Spinor) :
    ‖pauliProject n v‖ ^ 2 + ‖v - pauliProject n v‖ ^ 2 = ‖v‖ ^ 2 := by
  have hn2 : (n 0) ^ 2 + (n 1) ^ 2 + (n 2) ^ 2 = 1 := by
    have h : ‖n‖ ^ 2 = 1 := by rw [hn, one_pow]
    simpa only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] using h
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  calc
    ‖pauliProject n v‖ ^ 2 + ‖v - pauliProject n v‖ ^ 2
      = ((1 + ((n 0) ^ 2 + (n 1) ^ 2 + (n 2) ^ 2)) / 2) * ‖v‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply,
          pauliProject_zero, pauliProject_one, hhalf, Complex.sq_norm, Complex.normSq_apply,
          Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
          Complex.sub_re, Complex.sub_im,
          Complex.one_re, Complex.one_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
    _ = ((1 + 1) / 2) * ‖v‖ ^ 2 := by rw [hn2]
    _ = ‖v‖ ^ 2 := by ring

end Pieces
end HubbardRegion
