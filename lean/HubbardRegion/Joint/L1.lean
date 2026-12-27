-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Joint.Empirical

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Joint
open HubbardSurface HubbardSurface.CellMeas HubbardCoexistence.Phys Mixture Readout
variable {d : Dim} {s : Sample} {j : ℕ} {l : Period} {ρ : Operators d s}

open Discrete
variable {t : ℕ → Sample} {σ : ∀ n, Operators d (t n)} {a E : ℝ}

open Pieces

variable (ht : Scaling d t (𝓝 l.val)) (g : C(Torus d l,ℝ))

lemma distance_int (s : Sample) (g : C(Torus d l,ℝ)) :
    Integrable (fun x => ‖approximate s g x - g x‖) (periodic d l).vol := by
  let : IsFiniteMeasure (periodic d l).vol :=
    ⟨by rw [volume_periodic]; finiteness⟩
  have hg := g.continuous.integrable_of_hasCompactSupport (μ := (periodic d l).vol)
    (HasCompactSupport.of_compactSpace _)
  exact ((approximate_int s g).sub hg).norm

lemma distance_le (s : Sample) (g : C(Torus d l,ℝ)) (K : Kernel (Sites d s)) :
    |observe s g K.sites - predicted (s := s) l K g| ≤
      exchangeDensity d.toNat * ∫ x, ‖approximate s g x - g x‖ ∂(periodic d l).vol := by
  let : IsFiniteMeasure (periodic d l).vol :=
    ⟨by rw [volume_periodic]; finiteness⟩
  have hg := g.continuous.integrable_of_hasCompactSupport (μ := (periodic d l).vol)
    (HasCompactSupport.of_compactSpace _)
  rw [observe_integral,predicted,← mul_sub,abs_mul,abs_of_pos (exchange_pos d),
    ← integral_sub (approximate_int s g).integrableOn hg.integrableOn,← Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans ?_) (exchange_pos d).le
  exact setIntegral_le_integral (distance_int s g) (Eventually.of_forall fun _ => norm_nonneg _)

include ht

theorem distance_limit :
    Tendsto (fun n => ∫ x, ‖approximate (t n) g x - g x‖ ∂(periodic d l).vol) atTop (𝓝 0) := by
  let : IsFiniteMeasure (periodic d l).vol :=
    ⟨by rw [volume_periodic]; finiteness⟩
  have hL := tendsto_atTop.mpr (side_eventually_large ht)
  have hr := ratio_limit ht
  obtain ⟨M,hM⟩ := hr.norm.bddAbove_range
  have hp (x : Torus d l) : Tendsto (fun n => approximate (t n) g x) atTop (𝓝 (g x)) := by
    have hx : Tendsto (fun n => val (t n) g (plocate d l (t n).L x)) atTop (𝓝 (g x)) := by
      refine Metric.tendsto_nhds.mpr fun ε he => ?_
      filter_upwards [mesh_approx t hL g (ε/2) (by positivity)] with n hn
      rw [Real.dist_eq]
      exact (hn x).trans_lt (half_lt_self he)
    simpa only [one_mul] using! hr.mul hx
  have hm (n x) : ‖approximate (t n) g x‖ ≤ M*‖g‖ := by
    rw [approximate,norm_mul]
    have ha : ‖ratio d l (t n)‖ ≤ M := hM ⟨n,rfl⟩
    exact mul_le_mul ha (g.norm_coe_le_norm _) (norm_nonneg _) ((norm_nonneg _).trans ha)
  have hu := tendsto_integral_of_dominated_convergence (μ := (periodic d l).vol)
    (F := fun n x => ‖approximate (t n) g x - g x‖) (f := fun _ => 0)
    (fun _ => M*‖g‖+‖g‖) (fun n => (distance_int (t n) g).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun x => by
      rw [norm_norm]
      exact (norm_sub_le _ _).trans (add_le_add (hm n x) (g.norm_coe_le_norm _)))
    (Eventually.of_forall fun x => by simpa using ((hp x).sub_const (g x)).norm)
  simpa using hu

end Joint

end HubbardRegion
