-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Joint.Provide
public import HubbardRegion.Joint.Sites
public import HubbardRegion.Readout.Periodic

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Joint
open HubbardSurface HubbardSurface.CellMeas HubbardCoexistence.Phys Mixture Readout
variable {d : Dim} {s : Sample} {j : ℕ} {l : Period} {ρ : Operators d s}

open Discrete Orbital
variable {n : ℕ} {r C E ε : ℝ} {c : Cut d (s.R d) n}
  (p : Plan d j s ρ r) (q : ∀ i, Refine d j s (p.result.state i) c ε)

def phases (l : Period) (i : Fin (Fintype.card (Index p.result q))) :=
  pointLaw l (selected p.result q i).norm

lemma phase_mean {τ : Operators d s} (y : Refine d j s τ c ε)
    (G : C(Points d l j,ℝ)) (hg : symmetricTest G) :
    mean y.w (fun a => testMean G (pointLaw l (y.data a).norm)) = vacancies d s G τ := by
  simp only [vacancies,y.law,mean_identity _ _ hg,mean,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun a _ => mul_left_comm _ _ _

lemma mean_sites (G : C(Points d l j,ℝ)) (hg : symmetricTest G) :
    stateExpect (positionOp s G) ρ =
      mean (prob p.result q) (fun i => testMean G (phases p q l i)) := by
  refine Eq.trans ?_ (total p.result q
    (fun i a => testMean G (pointLaw l ((q i).data a).norm))).symm
  rw [position_exact p.read.state]
  simp only [fun i => phase_mean (q i) G hg]
  simp only [vacancies,p.result.law,mean,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma tests_refined (G : C(Points d l j,ℝ)) (hg : symmetricTest G) (g : C(Torus d l,ℝ)) :
    mean (prob p.result q) (fun i => testMean G (phases p q l i) *
      observe s g (sampleKernel p.result q i).sites) =
      mean p.result.p (fun i => vacancies d s G (p.result.state i) * observe s g (p.result.cells i)) := by
  refine (total p.result q (fun i a => testMean G (pointLaw l ((q i).data a).norm) *
    observe s g (p.result.cells i))).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  rw [← phase_mean (q i) G hg]
  simp only [mean,Finset.sum_mul,mul_assoc]

lemma expense_loss (he : 0 < ε) (hc : 0 < C) (hs : s.R d ^ 2 ≤ C * (c.step:ℝ)^2)
    (hE : scaledState d j s ρ ≤ E) :
    mean (prob p.result q) (fun i => scaledFunctional d (sampleKernel p.result q i) c.coeff (s.R d)
        c.blocks c.step (fun i => Pi.single i 1)) + p.loss ≤
      scaledState d j s ρ + excess d E ε C r := by
  let u := p.result
  have hp := prob_weights u q
  refine le_trans (add_le_add (hp.mono fun i => (selected u q i).cut (domain u q i) he hs) le_rfl) ?_
  rw [mean_add,mean_add,mean_scale,mean_scale,sample_charge]
  have h1 := mul_le_mul_of_nonneg_left (sample_cost u q) (by positivity : 0 ≤ 1+ε)
  have h2 := mul_le_mul_of_nonneg_left (sample_loss u q)
    (show 0 ≤ Readout.penalty d C ε by unfold Readout.penalty; positivity)
  have h3 := mul_le_mul_of_nonneg_left p.budget (sq_nonneg (1+ε))
  have h4 : 0 ≤ (1+ε)^2-1 := by nlinarith
  have h5 := mul_le_mul_of_nonneg_left (u.hp.le_mean fun i => volume_nonneg d s (u.cells i)) h4
  have h6 := mul_le_mul_of_nonneg_left p.loss_pos h4
  change (1+ε) * _ + Readout.penalty d C ε * mean (prob u q) (fun i =>
    j - particleCount (sampleKernel u q i)) + _ + _ ≤ _
  unfold excess
  dsimp only [u,Plan.loss] at *
  linarith only [h1,h2,h3,h5,h6,mul_le_mul_of_nonneg_left hE h4]

end Joint

end HubbardRegion
