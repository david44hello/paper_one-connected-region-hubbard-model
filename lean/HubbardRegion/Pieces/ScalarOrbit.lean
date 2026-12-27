-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Gram.Bound
public import HubbardRegion.Existence.Bounds

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Pieces
open Ortho

theorem scalar_orbit {d : Dim} {ρ : Space d → ℝ} {du : Fin d.toNat → Space d → ℝ}
    {m : ℝ} (hm : 0 < m) (hρ : ∀ x, 0 ≤ ρ x)
    (hi : (∫ x, ρ x) = m) (hs : RealSobolev (whole d) (fun x => Real.sqrt (ρ x)) du) :
    ∃ F : Field d (Space d) 1, Admissible (whole d) F ∧
      (∀ x, density F x = ρ x / m) ∧
      kinetic (whole d) F ≤ (5 / m) * ∫ x, gradientSq d du x := by
  let w : Spinor := (Real.sqrt m)⁻¹ • EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
  have hw : ‖w‖^2 = m⁻¹ := by
    simp [w,norm_smul,inv_pow,Real.sq_sqrt hm.le]
  let F : Field d (Space d) 1 :=
    ⟨fun _ x => Real.sqrt (ρ x) • w,fun _ a x => du a x • w⟩
  let L : ℝ →L[ℝ] Spinor := (ContinuousLinearMap.id ℝ ℝ).smulRight w
  have hF : SobolevTuple (whole d) F := by
    intro i
    have hv : MemLp (F.value i) 2 volume := L.comp_memLp' hs.1
    refine ⟨hv,fun a => ?_⟩
    have hg : MemLp (F.grad i a) 2 volume := L.comp_memLp' (hs.2 a).1
    refine ⟨hg,hv.locallyIntegrable (by norm_num),hg.locallyIntegrable (by norm_num),?_⟩
    intro φ hφ hc
    have he := (hs.2 a).2 φ hφ hc
    simp only [whole,id_eq] at he
    simp only [F,Function.comp_apply,whole,id_eq,smul_smul,integral_smul_const,he,neg_smul]
  have hd (x : Space d) (i : Fin 1) : ‖F.value i x‖^2 = ρ x / m := by
    simp [F,norm_smul,mul_pow,hw,Real.sq_sqrt (hρ x),div_eq_mul_inv]
  refine ⟨F,⟨hF,?_,?_⟩,fun x => by simp only [density,hd,Fin.sum_univ_one],?_⟩
  · ext i k
    have hi' : (∫ x, ‖F.value i x‖^2) = 1 := by
      simp_rw [hd]
      rw [integral_div,hi,div_self hm.ne']
    rw [Subsingleton.elim k i,Matrix.one_apply_eq,gram,Matrix.of_apply]
    simp only [inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,whole,
      ← Complex.ofReal_pow,integral_complex_ofReal,hi',Complex.ofReal_one]
  · exact Eventually.of_forall fun x => ⟨w,fun i => ⟨(Real.sqrt (ρ x) : ℂ),by
      simp [F]⟩⟩
  have hu : Integrable (gradientSq d du) volume :=
    integrable_finsetSum _ fun a _ => (hs.2 a).1.integrable_sq
  rw [Direct.kinetic_eq Closure.chart_whole hF,← integral_const_mul]
  refine integral_mono (integrable_cost hF) (hu.const_mul _) fun x => ?_
  unfold kineticDensity gradientSq
  rw [Fin.sum_univ_one,Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  let v := F.grad 0 a x
  let u := project F x v
  have hp : ‖u‖ ≤ ‖v‖ := project_contraction F x v
  have hq : ‖v-u‖ ≤ 2*‖v‖ := by linarith [norm_sub_le v u]
  have hn : ‖v‖^2 = (du a x)^2 / m := by
    simp [v,F,norm_smul,mul_pow,hw,div_eq_mul_inv]
  change ‖u‖^2 + alpha d * ‖v-u‖^2 ≤ _
  rw [div_eq_mul_inv] at hn ⊢
  linarith only [hn,pow_le_pow_left₀ (norm_nonneg _) hp 2,
    pow_le_pow_left₀ (norm_nonneg _) hq 2,mul_le_of_le_one_left (sq_nonneg ‖v-u‖) (alpha_le_one d)]

end Pieces

end HubbardRegion
