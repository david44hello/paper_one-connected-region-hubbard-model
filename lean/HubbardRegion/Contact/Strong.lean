-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Existence.Bounds

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Contact
open Closure Ortho
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X] {D : Geometry d X}
  {F : Field d X j}

variable {G : Field d X j} {S : ℕ → Field d X j}

lemma penalty_total (hf : ∀ n, Square D.vol (S n)) (hg : Square D.vol G)
    (hs : weakSequence D.vol S G) (hz : Vanish D.vol G) (i : Fin j) (a : Fin d.toNat) :
    Tendsto (fun n => ∫ x, penalty (S n) G x (G.grad i a x) ∂D.vol) atTop (𝓝 0) := by
  refine (penalty_integral_limit hf hg hs (hg.grad i a) hg.phase Set.Subset.rfl).congr
    (fun n => ?_)
  rw [← integral_indicator₀ hg.phase]
  apply integral_congr_ae
  filter_upwards [hz] with x hx
  by_cases h : x ∈ phase G
  · exact Set.indicator_of_mem h _
  · simp [Set.indicator_of_notMem h,hx h,penalty,Closure.shift,Z,project]

lemma lower_total (hf : ∀ n, Square D.vol (S n)) (hg : Square D.vol G)
    (hs : weakSequence D.vol S G) (hz : Vanish D.vol G) (i : Fin j) (a : Fin d.toNat) :
    Tendsto (fun n => lower D.vol (S n) G (G.grad i a) ((S n).grad i a)) atTop
      (𝓝 (∫ x, Q G x (G.grad i a x) ∂D.vol)) := by
  have hw := weak_real (fun n => (hf n).grad i a) (hg.grad i a) ((hs i).2 a)
    (hg.test (hg.grad i a)) MeasurableSet.univ.nullMeasurableSet
  simp only [setIntegral_univ] at hw
  have ht := ((hw.const_mul 2).sub_const (∫ x, Q G x (G.grad i a x) ∂D.vol)).sub
    (penalty_total hf hg hs hz i a)
  simp only [test_eq, sub_zero,two_mul,add_sub_cancel_right] at ht
  simpa only [Closure.lower,two_mul] using ht

lemma split_total (hg : Square D.vol G) :
    (∫ x, kineticDensity G x ∂D.vol) =
      ∑ i, ∑ a, ∫ x, Q G x (G.grad i a x) ∂D.vol := by
  simpa only [setIntegral_univ] using Closure.split hg Set.univ

theorem gradients_strong {U : Set (Space d)} (hc : Chart D U)
    (hf : ∀ n, SobolevTuple D (S n)) (hg : SobolevTuple D G)
    (hs : weakSequence D.vol S G)
    (hk : Tendsto (fun n => kinetic D (S n)) atTop (𝓝 (kinetic D G))) :
    ∀ i a, StrongL2 D.vol (fun n => (S n).grad i a) (G.grad i a) := by
  have h₁ (n) : Square D.vol (S n) := ⟨fun i => (hf n i).1,fun i a => ((hf n i).2 a).1⟩
  have h₂ : Square D.vol G := ⟨fun i => (hg i).1, fun i a => ((hg i).2 a).1⟩
  have hz : Vanish D.vol G := vanish_of_components (D := D) (fun i a =>
    chart_zero hc (hg i).1 ((hg i).2 a).1 (interior_zero hc.1 (lift_interior hc hg) i a))
  let L := fun n i a => lower D.vol (S n) G (G.grad i a) ((S n).grad i a)
  let E := fun n i a => alpha d / 4 *
    ∫ x, ‖(S n).grad i a x - G.grad i a x‖ ^ 2 ∂D.vol
  have hl : Tendsto (fun n => ∑ i, ∑ a, L n i a) atTop (𝓝 (kinetic D G)) := by
    rw [Direct.kinetic_eq hc hg,split_total h₂]
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun a _ => lower_total h₁ h₂ hs hz i a
  have he (n i a) : 0 ≤ E n i a := mul_nonneg (by have := alpha_pos d; positivity)
    (integral_nonneg fun _ => sq_nonneg _)
  have hb (n) : (∑ i, ∑ a, E n i a) + (∑ i, ∑ a, L n i a) ≤ kinetic D (S n) := by
    rw [Direct.kinetic_eq hc (hf n),split_total (h₁ n),← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    simpa only [Measure.restrict_univ] using lower_bound (h₁ n) h₂
      (h₂.grad i a) ((h₁ n).grad i a) Set.univ
  intro i a
  apply integral_to_strong (fun n => (h₁ n).grad i a) (h₂.grad i a)
  have ht := (hk.sub hl).div_const (alpha d/4)
  rw [sub_self,zero_div] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_)
  rw [le_div_iff₀ (by have := alpha_pos d; positivity),mul_comm,le_sub_iff_add_le]
  exact (add_le_add_left ((Finset.single_le_sum (fun k _ => he n i k) (Finset.mem_univ a)).trans
    (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun s _ => he n k s)
      (Finset.mem_univ i))) _).trans (hb n)

end Contact

end HubbardRegion
