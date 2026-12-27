-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Mixed
public import HubbardCoexistence.Phys.MixedStates

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Block

open HubbardCoexistence.Phys HubbardSurface.CellMeas
open scoped ComplexOrder
variable {d : Dim} {s : Sample} {j : ℕ} {ε δ : ℝ}

abbrev HubVector (d : Dim) (j : ℕ) (s : Sample) (ψ : Fock (Sites d s × Fin 2)) :=
  IsGroundVector (hubbardOp (torusGraph d.toNat s.L) s.U)
    (electronSector (Sites d s × Fin 2) (torusSites d s.L - j)) ψ

lemma mixed_transfer (hv : ∀ ψ, HubVector d j s ψ → ∃ σ : Operators d s,
    IsNearTJGround d s.L s.U j ε σ ∧ CloseProjected d s (pureOp ψ) σ δ)
    (ρ : Operators d s) (hρ : Ground .hubbard d j s ρ) :
    ∃ σ : Operators d s, IsNearTJGround d s.L s.U j ε σ ∧ CloseProjected d s ρ σ δ := by
  obtain ⟨n,w,ψ,hw,hw1,hψ,rfl⟩ := ground_state_mixture _ _ ρ hρ.2
  choose σ hσ hc using fun i => hv (ψ i) (hψ i)
  refine ⟨∑ i, (w i : ℂ) • σ i, ⟨?_,?_,?_,?_⟩, ?_⟩
  · exact LinearMap.isPositive_sum _ fun i _ =>
      (hσ i).1.smul_of_nonneg (Complex.zero_le_real.mpr (hw i))
  · rw [map_sum]
    simp_rw [map_smul, fun i => (hσ i).2.1, smul_eq_mul, mul_one]
    rw [← Complex.ofReal_sum, hw1, Complex.ofReal_one]
  · rintro _ ⟨v,rfl⟩
    rw [LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ((hσ i).2.2.1 ⟨v,rfl⟩)
  · rw [stateExpect_sum_real_smul]
    apply le_trans (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hσ i).2.2.2 (hw i))
    rw [← Finset.sum_mul, hw1, one_mul]
  · intro O hO
    let T := projectionOp (Sites d s) * O * projectionOp (Sites d s)
    let q := fun i => LinearMap.trace ℂ _ (T * pureOp (ψ i)) - LinearMap.trace ℂ _ (T * σ i)
    have ht : ‖∑ i, (w i : ℂ) * q i‖ ≤ δ := by
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ i, w i * δ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i)]
          exact mul_le_mul_of_nonneg_left (hc i O hO) (hw i)
        _ = δ := by rw [← Finset.sum_mul, hw1, one_mul]
    simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul]
    simpa only [q, T, mul_sub, Finset.sum_sub_distrib] using ht

end Block

end HubbardRegion
