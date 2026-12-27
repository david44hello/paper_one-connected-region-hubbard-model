-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.States
public import HubbardSurface.CellMeas

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardSurface

/-- The finite-dimensional variational principle for mixed states, obtained
by applying the unit-vector infimum to each term of a spectral decomposition. -/
theorem ground_le_expect {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Module.End ℂ (Fock ι)) (K : Submodule ℂ (Fock ι))
    (σ : Module.End ℂ (Fock ι)) (hpos : σ.IsPositive) (htr : LinearMap.trace ℂ _ σ = 1)
    (hsupp : LinearMap.range σ ≤ K) : groundEnergy A K ≤ stateExpect A σ := by
  obtain ⟨k, w, ψ, hw, hw1, hψ, hdec⟩ := CellMeas.density_spectral_decomp hpos htr hsupp
  rw [hdec, CellMeas.stateExpect_sum_real_smul]
  have hbdd : BddBelow {r : ℝ | ∃ φ : Fock ι,
      φ ∈ K ∧
      ‖φ‖ = 1 ∧ r = (⟪φ, A φ⟫_ℂ).re} := by
    refine ⟨-‖LinearMap.toContinuousLinearMap A‖, ?_⟩
    rintro r ⟨φ, _, hφ1, rfl⟩
    have h1 : |(⟪φ, A φ⟫_ℂ).re| ≤
        ‖LinearMap.toContinuousLinearMap A‖ := by
      calc |(⟪φ, A φ⟫_ℂ).re|
          ≤ ‖⟪φ, A φ⟫_ℂ‖ := Complex.abs_re_le_norm _
        _ ≤ ‖φ‖ * ‖A φ‖ := norm_inner_le_norm _ _
        _ ≤ ‖φ‖ * (‖LinearMap.toContinuousLinearMap A‖ * ‖φ‖) :=
            mul_le_mul_of_nonneg_left
              ((LinearMap.toContinuousLinearMap A).le_opNorm φ) (norm_nonneg _)
        _ = ‖LinearMap.toContinuousLinearMap A‖ := by rw [hφ1]; ring
    exact neg_le_of_abs_le h1
  calc groundEnergy A K = (∑ i, w i) * groundEnergy A K := by rw [hw1, one_mul]
    _ = ∑ i, w i * groundEnergy A K := Finset.sum_mul _ _ _
    _ ≤ ∑ i, w i * stateExpect A (HubbardCoexistence.Phys.pureOp (ψ i)) := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i)
        rw [CellMeas.stateExpect_pureOp]
        exact csInf_le hbdd ⟨ψ i, (hψ i).2, (hψ i).1, rfl⟩


theorem near_energy_sandwich {d : Dim} {s : Sample} {j : ℕ} {η : ℝ}
    {ρ : Operators d s} (h : IsNearTJGround d s.L s.U j η ρ) :
    s.scaledY d j ≤ scaledState d j s ρ ∧
    scaledState d j s ρ ≤ s.scaledY d j + s.R d ^ 2 * η := by
  have he : torusF d s.L s.U j ≤
      stateExpect (tJOp (torusGraph d.toNat s.L) (exchangeJ s.U)) ρ :=
    ground_le_expect _ _ ρ h.1 h.2.1 h.2.2.1
  have h₁ := mul_le_mul_of_nonneg_left he (sq_nonneg (s.R d))
  have h₂ := mul_le_mul_of_nonneg_left h.2.2.2 (sq_nonneg (s.R d))
  unfold Sample.scaledY torusY excessY scaledState stateDopingY
  constructor <;> linarith

end HubbardRegion
