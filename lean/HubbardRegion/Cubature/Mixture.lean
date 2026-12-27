-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Cubature.Integral
public import HubbardRegion.Cubature.Physical
public import HubbardRegion.Readout.Consequences

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Cubature
open Mixture Readout Orbital Discrete HubbardDoping.Body
variable {d : Dim} {s : Sample} {j k : ℕ}
  {sg : Sites d s → Sites d s → ℝ} {f : Finset (Sites d s) → ℂ} {χ : Sites d s → Spinor}

open HubbardDoping HubbardDoping.Spin HubbardCoexistence.Phys HubbardSurface.CellMeas

variable {ε : ℝ} {c : Cut d (s.R d) k} {ρ : Operators d s}

lemma SpinEstimate.mixed (h : SpinEstimate d j s c ε) (hρ : Projected d j s ρ) :
    Bound d j s c (stdSign _).sgn (holeSetProb ρ) ((1+ε) * scaledK d j s ρ + ε) := by
  obtain ⟨n,w,ψ,hw,hw1,hψ,he⟩ := density_spectral_decomp hρ.2.1 hρ.2.2.1 hρ.2.2.2
  have hp : Weights w := ⟨hw,hw1⟩
  choose F hF hl hk using fun i => pure_represent (d := d) (s := s) j hρ.1
    (ψ i) (hψ i).1 (hψ i).2
  intro g p hp0 ht
  have h1 (i) := h _ (F i) (signRule_isSignRule (stdSign _)) (hF i) g p hp0 ht
  have h2 := hp.mono h1
  rw [mean_scale,mean_add,mean_scale,mean_scale,hp.const] at h2
  simp only [he,holeSetProb_sum_real_smul,hl,scaledK,stateExpect_sum_real_smul,hk,Finset.mul_sum]
  simp only [mean,Finset.mul_sum] at h2
  rw [Finset.sum_comm]
  refine le_trans (le_of_eq ?_) h2
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun X _ => mul_left_comm _ _ _

theorem one_body (h : SpinBound d j) : OneBody d j := by
  intro k a ε ha he
  obtain ⟨C,R,hc,hb⟩ := h k a ε ha he
  refine ⟨C,R,hc,fun s hs hl => ?_⟩
  obtain ⟨c,hs',h'⟩ := hb s hs hl
  exact ⟨c,hs',fun ρ hρ => (h'.mixed hρ).refinement (signRule_isSignRule _) hρ⟩

end Cubature

end HubbardRegion
