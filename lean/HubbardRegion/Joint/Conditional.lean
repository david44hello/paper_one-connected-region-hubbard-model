-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Readout.Measurement
public import HubbardCoexistence.Phys.PhaseMeasure.Cells
public import HubbardCoexistence.Phys.PhaseMeasure.Abstract
public import HubbardCoexistence.Phys.PhaseMeasure.Hopping
import HubbardCoexistence.Phys.PhaseMeasure.Window
import all HubbardSurface.CellMeas
import all HubbardRegion.Joint.Block
public import HubbardRegion.Joint.Cap

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Joint
open HubbardSurface HubbardSurface.CellMeas HubbardCoexistence.Phys

open PhaseMeasure Measurement
variable {D L u q : ℕ} [NeZero L] {g : TJConf (Site D L) → ℝ}

def outside (z : Site D L) (Y : Finset (Site D L)) (r : ℝ) := if z ∈ Y then 0 else r

def Caps (b : ℕ) (δ : ℝ) (ρ : Module.End ℂ (Fock (Site D L × Fin 2)))
    {m : ℕ} (w : Fin m → ℝ) (σ : Fin m → Module.End ℂ (Fock (Site D L × Fin 2)))
    (Ω : Fin m → Finset (Site D L)) : Prop :=
  ∀ X z, block b ρ X (torCell b z) ≤
    (exchangeDensity D * (∑ a, w a * outside z (Ω a) (holeSetProb (σ a) X)) +
      δ * holeSetProb ρ X) * cellCard D L b (torCell b z)

private lemma caps_pure (hd : 1 ≤ D) (hq : 1 ≤ q)
    {c C τ : ℝ} (hc : 0 < c) (hc' : c ≤ C) (hτ : 0 < τ)
    (h13 : (D:ℝ)*(13 / ((q+1:ℕ):ℝ)) ≤ C / q)
    (hu : 0 < (u:ℝ))
    (hcell : ∀ i (χ : Amp (Site D L)), number u i χ ≤
        (exchangeDensity D + c/u) * cellCard D L u i * nsq (fun η => χ η))
    (hg : IsVacancyGauge (torusGraph D L) g) (φ : Amp (Site D L))
    {m : ℕ} (e : Fin m ≃ Reads D L q)
    (w : Fin m → ℝ) (σ : Fin m → Module.End ℂ (Fock (Site D L × Fin 2)))
    (hw : ∀ X a, w a * holeSetProb (σ a) X =
      holeSetProb (pureOp (fromAmp g (pick u (e a) φ))) X) :
    Caps u (τ+C*(1/(u:ℝ)+1/(q:ℝ))) (pureOp (fromAmp g φ)) w σ
      (fun a => Finset.univ.filter fun z => (D:ℝ)*readAngle (e a (torCell u z)) < τ/2) := by
  intro X z
  let Φ := dia (mark X) φ
  let i := torCell u z
  have he (a : Fin m) : w a * holeSetProb (σ a) X = ‖pick u (e a) Φ‖^2 := by
    rw [hw,holeSetProb_pureOp_fromAmp hg.sq_one]
    have hcomm : ∀ j, Commute (dia (mark X)) (torOp D L u j) :=
      fun _ => dia_comm_exOp (mark_fun X) _
    exact congrArg (fun v => ‖v‖^2) (commute_meas hcomm (e a) φ)
  rw [block_pure hg,holeSetProb_pureOp_fromAmp hg.sq_one]
  refine (cell_cap hd hq i Φ hc hc' hτ h13 hu (hcell i)).trans_eq ?_
  rw [← Equiv.sum_comp e]
  congr 3
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [outside,Finset.mem_filter,Finset.mem_univ,true_and,i]
  split
  · simp
  exact (he a).symm

end Joint
end HubbardRegion
