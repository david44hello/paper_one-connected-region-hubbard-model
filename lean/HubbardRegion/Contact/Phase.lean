-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Closed.Lemma
public import HubbardRegion.Pieces.EnergyLimitSets

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Contact
open Closure Ortho
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X] {D : Geometry d X}
  {F : Field d X j}

def unitBall (d : Dim) := Metric.ball (0 : Space d) 1

lemma profile_density (ν : Space d) (β : ℝ) {g : EuclideanSpace ℂ (Fin j)} {χ : Spinor}
    (hg : ‖g‖ = 1) (hc : ‖χ‖ = 1) (x : Space d) :
    density (profile ν β g χ) x = (β * negativePart ν x)^2 := by
  simp only [profile,density,norm_smul,hc,mul_one,mul_pow,Real.norm_eq_abs,sq_abs,
    ← Finset.mul_sum,← EuclideanSpace.norm_sq_eq,hg,one_pow]

lemma profile_positive {ν : Space d} {β : ℝ} {g : EuclideanSpace ℂ (Fin j)} {χ : Spinor}
    (hβ : 0 < β) (hg : ‖g‖ = 1) (hc : ‖χ‖ = 1) {x : Space d} (hx : ⟪x,ν⟫_ℝ < 0) :
    x ∈ phase (profile ν β g χ) := by
  change 0 < density _ _
  rw [profile_density ν β hg hc]
  exact pow_pos (mul_pos hβ (lt_max_of_lt_left (neg_pos.mpr hx))) _

end Contact

end HubbardRegion
