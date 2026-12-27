-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Plane.Spin
public import HubbardRegion.Cubic.Spin

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


theorem one_body_estimate (d : Dim) (j : ℕ) : Readout.OneBody d j := by
  apply Cubature.one_body
  cases d with
  | d2 => exact Cubature.plane_spin j
  | d3 => exact Cubature.cubic_spin j

/-- Proposition 5.2(a). -/
theorem proposition_5_2_a (d : Dim) (j : ℕ) (hj : 1 ≤ j) : BoxStates d j :=
  Readout.box_states_of_one_body hj (one_body_estimate d j)

/-- Corollary 5.3. -/
theorem corollary_5_3 (d : Dim) (j : ℕ) (hj : 1 ≤ j) : BoxLower d j :=
  Boxes.box_lower hj (proposition_5_2_a d j hj)

/-- Energy conclusion of Proposition 5.2(b), in the original scale. -/
theorem periodic_energy (d : Dim) (j : ℕ) (hj : 1 ≤ j) (l : Period)
    (t : ℕ → Sample) (ρ : ∀ n, Operators d (t n)) (b : ℝ)
    (ht : Scaling d t (𝓝 l.val)) (hρ : ∀ i, Projected d j (t i) (ρ i))
    (hb : Tendsto (fun i => scaledState d j (t i) (ρ i)) atTop (𝓝 b)) :
    cost (periodic d l) j ≤ b :=
  Readout.limit_floor hj (one_body_estimate d j) ht hρ hb

/-- Theorem 1.1, Corollary 1.3 and Lemma 6.1 given just Proposition 4.2. -/
theorem limits_of_trials (d : Dim)
    (hu : ∀ j : ℕ, 1 ≤ j → TrialUpper (whole d) j atTop ∧
      ∀ l : Period, TrialUpper (periodic d l) j (𝓝 l.val)) :
    LimitTheorem d ∧ BindingCorollary d ∧ ∀ j : ℕ, 1 ≤ j → Clustering d j :=
  energy_of_one_body d hu (fun j _ => one_body_estimate d j)

end HubbardRegion
