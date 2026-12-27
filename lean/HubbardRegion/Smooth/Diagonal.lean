-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Smooth.Fast
public import HubbardRegion.Existence.Approximation

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Smooth
open scoped Convolution
open OAI.Bernoulli.SobolevDensity OAI.Bernoulli.Mollification
variable {d : Dim} {j : ℕ} {F : Field d (Space d) j}

open Cutoff

lemma cut_converges (hf : SobolevTuple (whole d) F) : StrongField volume (approx F) F := by
  obtain ⟨C,hC,hb⟩ := cutoff_derivative d
  intro i
  have hv : MemLp (F.value i) 2 volume := (hf i).1
  constructor
  · refine OAI.Bernoulli.SobolevCalculus.tendsto_eLpNorm_zero_of_dominated
      (fun n => (show MemLp ((approx F n).value i) 2 volume from
        (approx_h1 hf n i).1).aestronglyMeasurable.sub hv.aestronglyMeasurable)
      (hv.norm.add hv.norm) ?_ ?_
    · intro n
      refine Eventually.of_forall fun x => ?_
      simp only [Pi.sub_apply,Pi.add_apply]
      refine (norm_sub_le _ _).trans ((add_le_add_left ?_ _).trans (le_abs_self _))
      rw [approx,trim,norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (cutoff_small n x)
    · refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
      filter_upwards [settled F x] with n hn
      simp [hn.1]
  · intro a
    have hg : MemLp (F.grad i a) 2 volume := ((hf i).2 a).1
    refine OAI.Bernoulli.SobolevCalculus.tendsto_eLpNorm_zero_of_dominated
      (fun n => (show MemLp ((approx F n).grad i a) 2 volume from
        ((approx_h1 hf n i).2 a).1).aestronglyMeasurable.sub hg.aestronglyMeasurable)
      ((hg.norm.add (hv.norm.const_mul C)).add hg.norm) ?_ ?_
    · intro n
      refine Eventually.of_forall fun x => ?_
      simp only [Pi.sub_apply,Pi.add_apply]
      refine (norm_sub_le _ _).trans ((add_le_add_left ?_ _).trans (le_abs_self _))
      unfold approx trim
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,norm_smul]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (cutoff_small n x))
        (mul_le_mul_of_nonneg_right (hb n x a) (norm_nonneg _))
    · refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
      filter_upwards [settled F x] with n hn
      simp [hn.2]

lemma strong_diag {S : ℕ → Field d (Space d) j} {U : ℕ → ℕ → Field d (Space d) j}
    (hs : StrongField volume S F) (hu : ∀ n, StrongField volume (U n) (S n)) :
    ∃ k : ℕ → ℕ, StrongField volume (fun n => U n (k n)) F := by
  have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (1/((n:ℝ)+1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have he (n : ℕ) : ∃ m, ∀ i, eLpNorm (component (U n m) i - component (S n) i) 2 volume <
      ENNReal.ofReal (1/((n:ℝ)+1)) := by
    refine Eventually.exists (f := atTop (α := ℕ)) (eventually_all.mpr fun i => ?_)
    rcases i with ⟨i,_|a⟩
    · exact (hu n i).1.eventually_lt_const (by positivity)
    · exact (hu n i).2 a |>.eventually_lt_const (by positivity)
  choose k hk using he
  have hl (i) : StrongL2 volume (fun n => component (U n (k n)) i) (component F i) := by
    have hs' : StrongL2 volume (fun n => component (S n) i) (component F i) := by
      rcases i with ⟨i,_|a⟩
      · exact (hs i).1
      · exact (hs i).2 a
    have hlim := ht.add hs'
    rw [add_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => zero_le) fun n => ?_
    rw [← sub_add_sub_cancel (component (U n (k n)) i) (component (S n) i) (component F i)]
    exact (eLpNorm_add_le (by norm_num)).trans (add_le_add_left (hk n i).le _)
  exact ⟨k,fun i => ⟨hl (i,none),fun a => hl (i,some a)⟩⟩

end Smooth

end HubbardRegion
