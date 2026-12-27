-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.TorusLower
public import HubbardSurface.CellMeas
public import HubbardSurface.Sec1Constants

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardSurface

variable {d : Dim} {j : ℕ} {l : Period}

/-- Finite-volume projected states below every strict upper test of the infimum.
The sign of the shifted kinetic energy and the nonnegative exchange deficit
supply a lower bound independent of the volume. -/
theorem projected_test_state (hj : 1 ≤ j) (s : Sample) (hL : 100 ≤ s.L)
    (hN : j ≤ torusSites d s.L) (c : ℝ) (hc : s.scaledY d j < c) :
    ∃ ρ : Operators d s, Projected d j s ρ ∧
      0 ≤ scaledState d j s ρ ∧ scaledState d j s ρ ≤ c := by
  have hr := s.R_pos d
  let η := (c - s.scaledY d j) / s.R d ^ 2
  have hη : 0 < η := div_pos (sub_pos.mpr hc) (by positivity)
  obtain ⟨ρ, hpos, htr, hsub, hlow⟩ :=
    CellMeas.exists_near_ground_pure d s.L j s.U η hN hη
  refine ⟨ρ, ⟨hN, hpos, htr, hsub⟩, ?_, ?_⟩
  · have ha := Sec1.exchangeDensity_pos d
    obtain ⟨_, _, hK⟩ := CellMeas.tJ_doping_lower_of_cell_meas d
    have hz := (hK s.L 1 1 j s.U (exchangeDensity d.toNat / 2) ρ s.valid s.positive
      le_rfl (by simpa using hL) le_rfl hj hN (half_pos ha) (half_lt_self ha) hpos htr hsub).1
    have hY := CellMeas.stateExpect_torusKOp_le_stateDopingY d s.L j s.U s.valid s.positive
      ρ hpos htr (hsub.trans inf_le_left)
    exact mul_nonneg (sq_nonneg _) (hz.trans hY)
  · apply le_trans (mul_le_mul_of_nonneg_left hlow (sq_nonneg _))
    rw [mul_add, show s.R d ^ 2 * η = c - s.scaledY d j from
      mul_div_cancel₀ _ (pow_ne_zero 2 hr.ne')]
    unfold Sample.scaledY
    linarith

theorem torus_limit_of_steps (hj : 1 ≤ j) (hp : TorusStates d j l)
    (ha : SmoothApprox (periodic d l) j) (ht : TrialUpper (periodic d l) j (𝓝 l.val)) :
    EnergyLimit d j (𝓝 l.val) (cost (periodic d l) j) :=
  limit_bounded_tori hj hp (projected_test_state hj) ha ht

end HubbardRegion
