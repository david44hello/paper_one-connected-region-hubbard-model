-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Statements
public import HubbardRegion.Energy

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

/-- Theorem 1.1(i) and only the strict binding conclusion of Theorem 1.2
suffice for Corollary 1.3. -/
theorem binding_from_energy_and_strict (d : Dim)
    (hl : ∀ j : ℕ, 1 ≤ j → EnergyLimit d j atTop (cost (whole d) j))
    (hs : StrictBinding d) : BindingCorollary d := by
  intro j k hj hk
  exact binding_of_limits d j k (hl j hj) (hl k hk) (hl (j+k) (by omega)) (hs j k hj hk)

theorem corollary_1_3_of_theorems (d : Dim)
    (h₁ : LimitTheorem d) (h₂ : ConnectedTheorem d) : BindingCorollary d :=
  binding_from_energy_and_strict d (fun j hj => (h₁ j hj).1.2) h₂.2

/-- Existence of a separated competitor of exactly additive energy with
disconnected support suffices for strict binding. No existence of a
minimizer at the combined count is required. -/
theorem strict_of_separated_competitor {d : Dim} {j k : ℕ}
    (hc : ConnectedMinimizers (whole d) (j+k))
    (F : Field d (Space d) (j+k)) (hf : Competitor (whole d) F)
    (he : energy (whole d) F = cost (whole d) j + cost (whole d) k)
    (hs : ¬ IsConnected (support (whole d) F)) :
    cost (whole d) (j+k) < cost (whole d) j + cost (whole d) k := by
  have hle := cost_le hf
  rw [← he]
  exact lt_of_le_of_ne hle fun h => hs (hc F ⟨hf, h.symm⟩).2.1

end HubbardRegion
