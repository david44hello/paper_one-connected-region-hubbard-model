-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Readout.Measurement
public import HubbardCoexistence.Phys.PhaseMeasure.Cells
public import HubbardCoexistence.Phys.PhaseMeasure.Abstract
public import HubbardCoexistence.Phys.PhaseMeasure.Hopping
import HubbardCoexistence.Phys.PhaseMeasure.Window
import all HubbardSurface.CellMeas
public import HubbardRegion.Joint.Block
import all HubbardRegion.Joint.Block

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Joint
open HubbardSurface HubbardSurface.CellMeas HubbardCoexistence.Phys

open Measurement PhaseMeasure
variable {d : Dim} {s : Sample} {j b : ℕ} {ρ : Operators d s}

def subtotal (ρ : Operators d s) (X : Finset (Sites d s)) :=
  ∑ x, ∑ y, bond ρ X x y

lemma pure_cross (hb : 1 ≤ b) (hL : b ≤ s.L)
    {ψ : Fock (Sites d s × Fin 2)} (hψ : ψ ∈ projectedSpace (Sites d s))
    (X : Finset (Sites d s)) :
    (∀ x y, 0 ≤ bond (pureOp ψ) X x y) ∧
    subtotal (d := d) (s := s) (pureOp ψ) X ≤ ∑ i, block b (pureOp ψ) X i +
      2 * d.toNat * (s.L:ℝ)^d.toNat / b * holeSetProb (pureOp ψ) X := by
  obtain ⟨g,hg,_⟩ := exists_global_vacancyGauge (torusGraph d.toNat s.L)
    (torus_bipartite d.toNat s.L s.valid.2)
  let φ := toAmp g ψ
  have he : fromAmp g φ = ψ := fromAmp_toAmp hg.sq_one hψ
  rw [← he]
  constructor
  · intro x y
    unfold bond
    split
    · rename_i ha
      rw [projected_pair hg φ ha]
      exact div_nonneg (Crossover.sngl_nonneg _ _ _) (by norm_num)
    exact le_rfl
  let χ := dia (mark X) φ
  have ht := (PhaseCells.sum_cellSinglets_aux hb hL (fun η => χ η)).2
  rw [Crossover.qf_exchangeMat,nsq,← Measurement.norm_sq_eq χ] at ht
  simp only [block_pure hg,holeSetProb_pureOp_fromAmp hg.sq_one]
  refine le_trans (le_of_eq ?_) ht
  unfold subtotal
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold bond
  split
  · rename_i ha
    rw [projected_pair hg φ ha]
    unfold χ
    ring
  rw [mul_zero]

variable {D L : ℕ} [NeZero L]

lemma bond_sum {m : ℕ} (p : Fin m → ℝ) (σ : Fin m → Module.End ℂ (Fock (Site D L × Fin 2)))
    (X : Finset (Site D L)) (x y : Site D L) :
    bond (∑ a, (p a:ℂ) • σ a) X x y = ∑ a, p a * bond (σ a) X x y := by
  unfold bond
  by_cases he : (torusGraph D L).Adj x y
  · simp only [ite_eq_left he,stateExpect_sum_real_smul,Finset.sum_div,mul_div_assoc]
  simp [he]

end Joint
end HubbardRegion
