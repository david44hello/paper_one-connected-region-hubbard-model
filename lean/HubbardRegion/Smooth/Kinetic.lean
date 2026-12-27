-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Smooth.Convergence
public import HubbardRegion.Smooth.Energy

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Smooth
open Pieces Ortho
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X]
  {D : Geometry d X} {F G : Field d X j}

variable {S : ℕ → Field d X j} {b : X → ℝ} {x : X}

open Closure

lemma texture_ae (hf : SobolevTuple D F) : AEMeasurable (texture F) D.vol := by
  have hm : AEMeasurable (values F) D.vol :=
    aemeasurable_pi_iff.mpr (fun i => (hf i).1.aemeasurable)
  have ht := moment_smooth.continuous.measurable.comp_aemeasurable hm
  exact ht.norm.inv.smul ht

omit [MeasurableSpace X] in
lemma term_limit (h : Fast S F b x) (hx : x ∈ phase F) (hr : ∃ w, LineAt F x w)
    {v : ℕ → Spinor} {w : Spinor} (hv : Tendsto v atTop (𝓝 w)) :
    Tendsto (fun n => term d (texture (S n) x) (v n)) atTop (𝓝 (Q F x w)) := by
  have hn : moment (values F x) ≠ 0 := (retract_line hx hr).1
  have ht := (polar_smooth hn).continuousAt.tendsto.comp h.val_limit
  have hlim := (term_cont d).continuousAt.tendsto.comp (ht.prodMk_nhds hv)
  have he : Q F x w = term d (polar (values F x)) w := by
    unfold term Q
    rw [show pauliProject (polar (values F x)) = project F x from (retract_line hx hr).2.2]
  rw [he]
  exact hlim

omit [MeasurableSpace X] in
lemma total_limit (h : Fast S F b x) (hr : ∃ w, LineAt F x w)
    (hl : ∀ i a, Tendsto (fun n => (aligned S n).grad i a x) atTop (𝓝 (F.grad i a x))) :
    Tendsto (fun n => (active S n).indicator (total (texture (S n)) (aligned S n)) x)
      atTop (𝓝 ((phase F).indicator (kineticDensity F) x)) := by
  by_cases hx : x ∈ phase F
  · rw [Set.indicator_of_mem hx]
    have ht : Tendsto (fun n => total (texture (S n)) (aligned S n) x) atTop
        (𝓝 (kineticDensity F x)) :=
      tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun a _ => term_limit h hx hr (hl i a)
    apply ht.congr'
    filter_upwards [h.inside hx hr] with n hn
    rw [Set.indicator_of_mem hn]
  · rw [Set.indicator_of_notMem hx]
    apply tendsto_const_nhds.congr'
    filter_upwards [h.outside hx] with n hn
    rw [Set.indicator_of_notMem hn]

lemma expense_limit {U : Set (Space d)} (hc : Chart D U) (hf : Admissible D F)
    (hfast : ∀ᵐ x ∂D.vol, Fast S F b x) (hb : MemLp b 2 D.vol)
    (hs : ∀ n, SobolevTuple D (S n)) (hg : ∀ n, SobolevTuple D (aligned S n))
    (hm : ∀ n, MeasurableSet (active S n)) :
    Tendsto (fun n => expense D (active S n) (texture (S n)) (aligned S n)) atTop
      (𝓝 (kinetic D F)) := by
  obtain ⟨M,hM,hbound⟩ := retract_bound j
  have hi (n) := (integrable_indicator_iff (hm n)).mpr
    (total_int (texture_ae (hs n)) (hm n) (fun _ hx => patch_unit hx) (hg n))
  have hsq : Integrable (fun x => ‖M*b x‖^2) D.vol :=
    (hb.const_mul M).integrable_norm_pow (p := 2) (by decide)
  let v := fun x => ∑ _ : Fin j, ∑ _ : Fin d.toNat, ‖M*b x‖^2
  have hv : Integrable v D.vol :=
    integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => hsq
  simp only [expense,kinetic,← integral_indicator (hm _),
    ← integral_indicator₀ (phase_nullMeasurable hf.1)]
  refine tendsto_integral_of_dominated_convergence v
    (fun n => (hi n).aestronglyMeasurable) hv ?_ ?_
  · intro n
    filter_upwards [hfast] with x hx
    by_cases ha : x ∈ active S n
    · rw [Set.indicator_of_mem ha,Real.norm_eq_abs,
        abs_of_nonneg (show 0 ≤ total (texture (S n)) (aligned S n) x from
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => term_pos _ _ _)]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => ?_
      rw [Real.norm_eq_abs,sq_abs]
      exact (term_le d (patch_unit ha) _).trans
        (pow_le_pow_left₀ (norm_nonneg _) (aligned_grad_norm hM hbound hx n i a) 2)
    · rw [Set.indicator_of_notMem ha,norm_zero]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  · filter_upwards [hfast,hf.2.2,aligned_limits hc hf hfast hb hg] with x hx hr hl
    exact total_limit hx hr (fun i => (hl i).2)

end Smooth

end HubbardRegion
