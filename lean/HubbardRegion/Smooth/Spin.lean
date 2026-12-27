-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Pieces.Pauli
public import HubbardRegion.Gram.Projection

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Smooth
open Pieces Ortho
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X]
  {D : Geometry d X} {F G : Field d X j}

lemma proj_add (n : Direction) (u v : Spinor) :
    pauliProject n (u+v) = pauliProject n u + pauliProject n v := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [pauliProject_zero,pauliProject_one] <;> ring

lemma proj_smul (n : Direction) (z : ℂ) (u : Spinor) :
    pauliProject n (z • u) = z • pauliProject n u := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [pauliProject_zero,pauliProject_one] <;> ring

lemma proj_real (n : Direction) (z : ℝ) (u : Spinor) :
    pauliProject n (z • u) = z • pauliProject n u := by
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), proj_smul]

lemma proj_idem (n : Direction) (hn : ‖n‖ = 1) (v : Spinor) :
    pauliProject n (pauliProject n v) = pauliProject n v := by
  have h₁ : (n 0)^2 + (n 1)^2 + (n 2)^2 = 1 := by
    simpa [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three] using
      (show ‖n‖^2 = 1 by rw [hn,one_pow])
  have h : (n 0:ℂ)^2 + (n 1:ℂ)^2 + (n 2:ℂ)^2 = 1 := by
    simpa only [Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_one] using
      congrArg Complex.ofReal h₁
  apply PiLp.ext
  intro i
  fin_cases i <;> simp only [Fin.zero_eta,Fin.reduceFinMk,pauliProject_zero,pauliProject_one]
  · linear_combination (v 0 / 4) * h - (v 0 * (n 1 : ℂ)^2 / 4) * Complex.I_sq
  · linear_combination (v 1 / 4) * h - (v 1 * (n 1 : ℂ)^2 / 4) * Complex.I_sq

lemma bloch_scale (v : Spinor) (z : ℂ) : bloch (z • v) = ‖z‖^2 • bloch v := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [bloch,Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,
    Complex.mul_im,mul_pow] <;> ring

lemma bloch_smooth : ContDiff ℝ ∞ bloch := by
  have hc (i : Fin 2) : ContDiff ℝ ∞ (fun v : Spinor => v i) := (contDiff_piLp_apply 2)
  have hx : ContDiff ℝ ∞ (fun v : Spinor => star (v 0) * v 1) := by
    simp only [Complex.star_def]
    exact (Complex.conjCLE.contDiff.comp (hc 0)).mul (hc 1)
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i
  · exact contDiff_const.mul (Complex.reCLM.contDiff.comp hx)
  · exact contDiff_const.mul (Complex.imCLM.contDiff.comp hx)
  · exact ((hc 0).norm_sq ℂ).sub ((hc 1).norm_sq ℂ)

lemma proj_smooth : ContDiff ℝ ∞ (fun p : Direction × Spinor => pauliProject p.1 p.2) := by
  have ha (i : Fin 3) : ContDiff ℝ ∞ (fun p : Direction × Spinor => (p.1 i:ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_piLp_apply 2).comp contDiff_fst)
  have hb (i : Fin 2) : ContDiff ℝ ∞ (fun p : Direction × Spinor => p.2 i) :=
    (contDiff_piLp_apply 2).comp contDiff_snd
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i
  · simp only [Fin.zero_eta,pauliProject_zero]
    exact contDiff_const.mul (((contDiff_const.add (ha 2)).mul (hb 0)).add
      (((ha 0).sub (contDiff_const.mul (ha 1))).mul (hb 1)))
  · simp only [Fin.reduceFinMk,pauliProject_one]
    exact contDiff_const.mul ((((ha 0).add (contDiff_const.mul (ha 1))).mul (hb 0)).add
      ((contDiff_const.sub (ha 2)).mul (hb 1)))

end Smooth

end HubbardRegion
