-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Smooth.Spin

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Trial
open scoped Matrix.Norms.L2Operator Matrix ComplexOrder
variable {d : Dim} {s : Sample} {j : ℕ} {t : ℕ → Sample} {k : ℕ → ℝ}

open Smooth Pieces

lemma proj_diff (m n : Direction) (b : Spinor) :
    ‖pauliProject n b - pauliProject m b‖^2 = ‖n-m‖^2 * ‖b‖^2 / 4 := by
  have hh : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  simp only [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
    Fin.sum_univ_three, PiLp.sub_apply, pauliProject_zero,pauliProject_one, hh,
    Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.add_re,
    Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im]
  ring

lemma zero_proj (n : Direction) : pauliProject n 0 = 0 := by
  simpa using proj_real n 0 0

lemma proj_exists {n : Direction} (hn : ‖n‖ = 1) :
    ∃ b : Spinor, ‖b‖ = 1 ∧ ∀ v, pauliProject n v = ⟪b,v⟫_ℂ • b := by
  have h : ∃ v, pauliProject n v ≠ 0 := by
    by_contra! hf
    have ha := congrArg (fun (x : Spinor) => x 0)
      (hf (EuclideanSpace.single 0 1))
    have hb := congrArg (fun (x : Spinor) => x 1)
      (hf (EuclideanSpace.single 1 1))
    simp [pauliProject_zero,pauliProject_one] at ha hb
    have he : (2 : ℂ) = 0 := by linear_combination ha + hb
    norm_num at he
  obtain ⟨v,hv⟩ := h
  let b := ‖pauliProject n v‖⁻¹ • pauliProject n v
  have hu : ‖b‖ = 1 := by
    unfold b
    rw [norm_smul,norm_inv,Real.norm_eq_abs,abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have he : pauliProject n b = b := by unfold b; rw [proj_real,proj_idem _ hn]
  have hm : pauliProject (bloch b) b = b := by
    rw [bloch_project _ hu,inner_self_eq_norm_sq_to_K,hu]
    simp
  have hq := proj_diff (bloch b) n b
  rw [he,hm,sub_self,norm_zero,hu] at hq
  have ht : n = bloch b := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))
  exact ⟨b,hu,ht.symm ▸ bloch_project b hu⟩

def projOp (n : Direction) : Spinor →L[ℝ] Spinor :=
  LinearMap.toContinuousLinearMap {
    toFun := pauliProject n
    map_add' := proj_add n
    map_smul' := proj_real n }

lemma projOp_smooth : ContDiff ℝ ∞ projOp := by
  apply contDiff_clm_apply_iff.mpr
  intro b
  change ContDiff ℝ ∞ (fun n : Direction => pauliProject n b)
  exact proj_smooth.comp (f := fun n : Direction => (n,b)) (contDiff_id.prodMk contDiff_const)

end Trial

end HubbardRegion
