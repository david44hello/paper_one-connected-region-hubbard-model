-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Orbital.Box
import all HubbardSurface.CellMeas

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Readout
open HubbardSurface HubbardSurface.CellMeas Mixture
variable {d : Dim} {j : ℕ} {s : Sample} {ρ : Operators d s}

lemma hole_sum (ρ : Operators d s) (g : Finset (Sites d s) → ℝ) :
    (∑ X, g X * holeSetProb ρ X) = ∑ S, g (emptySites S) * basisProb ρ S := by
  simp only [holeSetProb,Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  simp [emptySites]

lemma vacancy (hρ : Projected d j s ρ) (x : Sites d s) :
    stateExpect (emptyOp x) ρ = ∑ X : Finset (Sites d s), (if x ∈ X then 1 else 0 : ℝ) *
      holeSetProb ρ X := by
  rw [hole_sum (d := d) (s := s)]
  obtain ⟨k,p,ψ,_,_,_,he⟩ := density_spectral_decomp hρ.2.1 hρ.2.2.1 hρ.2.2.2
  rw [he,stateExpect_sum_real_smul]
  simp only [basisProb_sum_real_smul,basisProb_pureOp,stateExpect_emptyOp_pureOp,
    Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun S _ => ?_
  simp [emptySites,mul_ite,ite_mul]

lemma no_vacancy (hρ : Projected d j s ρ) {Q : Box d.toNat} (hb : InBox d s ρ Q)
    (x : Sites d s) (hx : x ∉ Relocate.boxImage d s Q) : stateExpect (emptyOp x) ρ = 0 := by
  rw [vacancy hρ,hole_sum (d := d) (s := s)]
  refine Finset.sum_eq_zero fun S _ => ?_
  rcases (basisProb_nonneg hρ.2.1 S).eq_or_lt with he|hp
  · rw [← he,mul_zero]
  have hn : x ∉ emptySites S := fun h => hx (hb S hp h)
  rw [ite_eq_right hn,zero_mul]

lemma mix_vacancy (hρ : Projected d j s ρ) {n : ℕ} {p : Fin n → ℝ}
    {σ : Fin n → Operators d s} (hs : ∀ i, Projected d j s (σ i))
    (he : ∀ X, holeSetProb ρ X = mean p (fun i => holeSetProb (σ i) X))
    (x : Sites d s) :
    stateExpect (emptyOp x) ρ = mean p (fun i => stateExpect (emptyOp x) (σ i)) := by
  rw [vacancy hρ]
  simp only [fun i => vacancy (hs i),he,mean,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end Readout

end HubbardRegion
