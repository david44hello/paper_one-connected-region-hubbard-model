-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Existence.Expanding
public import HubbardRegion.Existence.Cut

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Cutoff
open scoped Matrix.Norms.L2Operator
variable {d : Dim} {j : ℕ} {F : Field d (Space d) j}

abbrev approx (F : Field d (Space d) j) (n : ℕ) := trim (cutoff d n) F

lemma approx_h1 (hf : SobolevTuple (whole d) F) (n : ℕ) :
    SobolevTuple (whole d) (approx F n) :=
  trim_h1 (cutoff_smooth _ _) (cutoff_compact _ _) hf

lemma settled (F : Field d (Space d) j) (x : Space d) :
    ∀ᶠ n in atTop, (∀ i, (approx F n).value i x = F.value i x) ∧
      (∀ i a, (approx F n).grad i a x = F.grad i a x) := by
  filter_upwards [cutoff_eventually x] with n hn
  simp [approx, trim, hn.eq_of_nhds, hn.fderiv_eq]

lemma gram_tendsto (hf : SobolevTuple (whole d) F) :
    Tendsto (fun n => gram (whole d) (approx F n)) atTop (𝓝 (gram (whole d) F)) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun k => ?_
  have hnorm (n i) (x : Space d) : ‖(approx F n).value i x‖ ≤ ‖F.value i x‖ := by
    simp only [approx, trim, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (cutoff_small _ _)
  exact tendsto_integral_of_dominated_convergence (μ := (whole d).vol)
    (F := fun n x => ⟪(approx F n).value i x, (approx F n).value k x⟫_ℂ)
    (f := fun x => ⟪F.value i x, F.value k x⟫_ℂ)
    (fun x => ‖F.value i x‖ * ‖F.value k x‖)
    (fun n => (Ortho.pairing (approx_h1 hf n i).1 (approx_h1 hf n k).1).aestronglyMeasurable)
    ((hf i).1.norm.integrable_mul (hf k).1.norm)
    (fun n => Eventually.of_forall fun x => (norm_inner_le_norm _ _).trans
      (mul_le_mul (hnorm n i x) (hnorm n k x) (norm_nonneg _) (norm_nonneg _)))
    (Eventually.of_forall fun x => tendsto_const_nhds.congr'
      ((settled F x).mono fun _ h => by simp only [h.1]))

lemma local_upper (F : Field d (Space d) j) (x : Space d) (v : Spinor) :
    Closure.Q F x v ≤ 5 * ‖v‖ ^ 2 := by
  have hp := Ortho.project_contraction F x v
  have hs := norm_sub_le v (project F x v)
  have hc := pow_le_pow_left₀ (norm_nonneg _) (hs.trans (add_le_add_right hp _)) 2
  have hw := mul_le_of_le_one_left (sq_nonneg ‖v - project F x v‖) (alpha_le_one d)
  unfold Closure.Q
  linarith only [hc,hw,pow_le_pow_left₀ (norm_nonneg _) hp 2]

lemma kinetic_tendsto (hf : SobolevTuple (whole d) F) :
    Tendsto (fun n => kinetic (whole d) (approx F n)) atTop (𝓝 (kinetic (whole d) F)) := by
  obtain ⟨C,hC,hb⟩ := cutoff_derivative d
  let f := fun i a x => ‖F.grad i a x‖ + C * ‖F.value i x‖
  have hbound (n i a x) : ‖(approx F n).grad i a x‖ ≤ f i a x := by
    unfold f
    simp only [approx,trim]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (cutoff_small n x))
      (mul_le_mul_of_nonneg_right (hb n x a) (norm_nonneg _))
  have hm (i a) : MemLp (f i a) 2 volume :=
    ((hf i).2 a).1.norm.add ((hf i).1.norm.const_mul C)
  simp_rw [Direct.kinetic_eq Closure.chart_whole hf,
    fun n => Direct.kinetic_eq Closure.chart_whole (approx_h1 hf n)]
  apply tendsto_integral_of_dominated_convergence (fun x => ∑ i, ∑ a, 5 * (f i a x)^2)
    (fun n => (Ortho.integrable_cost (approx_h1 hf n)).aestronglyMeasurable)
    (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun a _ =>
      ((hm i a).integrable_norm_pow (p := 2) (by decide) |>.const_mul 5).congr
        (Eventually.of_forall fun x => by simp))
  · intro n
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (kineticDensity_nonneg _ _)]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ =>
        (local_upper (approx F n) x _).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hbound n i a x) 2) (by norm_num))
  · refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
    filter_upwards [settled F x] with n hn
    simp [kineticDensity,project,density,hn.1,hn.2]

end Cutoff

end HubbardRegion
