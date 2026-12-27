-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Joint.Refinement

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

structure Ensemble (d : Dim) (j : ℕ) (s : Sample) (ρ : Operators d s) (l : Period) (n : ℕ) where
  data : TorSlice d j s ρ n
  width : ℕ
  pos : 1 ≤ width
  fit : width ≤ s.L
  small : (width:ℝ) ≤ tol n * s.R d
  loss : ℝ
  fixed : ∀ i, data.loss i = loss
  law : Fin data.count → Law d l j
  marginal : ∀ i, Marginal (s := s) (data.kernel i) (law i)
  exact_mean : ∀ G : C(Points d l j,ℝ), symmetricTest G →
    stateExpect (positionOp s G) ρ = mean data.mass (fun i => testMean G (law i))
  close : ∀ G : C(Points d l j,ℝ), symmetricTest G →
    ∀ (g : C(Torus d l,ℝ)) (δ : ℝ), 0 ≤ δ →
    (∀ x y, torCell width x = torCell width y → |val s g x - val s g y| ≤ δ) →
    |stateExpect (jointOp s G g) ρ - mean data.mass (fun i =>
      testMean G (law i) * observe s g (data.kernel i).sites)| ≤
      ‖G‖ * (‖g‖ * loss + δ*(envelope d s / (s.R d)^d.toNat))

def sample (he : 0 < ε) (hc : 0 < C) (hs : s.R d ^ 2 ≤ C * (c.step:ℝ)^2)
    (hE : scaledState d j s ρ ≤ E) (hr : r ≤ tol n) (hb : excess d E ε C r ≤ tol n) :
    TorSlice d j s ρ n where
  cut := c
  count := Fintype.card (Index p.result q)
  mass := prob p.result q
  weights := prob_weights p.result q
  kernel := sampleKernel p.result q
  admissible i := (selected p.result q i).norm.kernel (selected p.result q i).unit _
  loss _ := p.loss
  nonneg _ := p.loss_pos
  trace i := (selected p.result q i).norm.particle_le (selected p.result q i).unit _
  short := (sample_loss p.result q).trans hr
  expense := by
    rw [(prob_weights p.result q).const]
    exact (expense_loss p q he hc hs hE).trans (add_le_add le_rfl hb)

include p q in
lemma assemble (l : Period) (he : 0 < ε) (hc : 0 < C) (hs : s.R d ^ 2 ≤ C * (c.step:ℝ)^2)
    (hE : scaledState d j s ρ ≤ E) (hr : r ≤ tol n) (hb : excess d E ε C r ≤ tol n) :
    Nonempty (Ensemble d j s ρ l n) := by
  refine ⟨⟨sample p q he hc hs hE hr hb,p.width,p.read.pos,p.read.fit,
    p.small.trans (mul_le_mul_of_nonneg_right hr (s.R_pos d).le),p.loss,fun _ => rfl,
    phases p q l,fun i => law_marginal (selected p.result q i).norm (selected p.result q i).unit l _,
    mean_sites p q,?_⟩⟩
  intro G hG g δ hd ho
  have h := compare_joint p.read G g hd ho
  rw [← tests_refined p q G hG g] at h
  exact h

end Joint

end HubbardRegion
