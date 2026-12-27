-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.BoxCosts

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Pieces

theorem total_observation {d : Dim} {j r : ℕ} {τ g R ε γ : ℝ}
    (hj : 1 ≤ j) (hτ : 0 < τ) (hg : τ ≤ g) (hε : 0 < ε) (hγ : 0 < γ)
    (n : Fin r → ℕ) (hn : ∑ i, n i ≤ j) (T B E : Fin r → ℝ)
    (hgap : g / j * dispersed j n + cost (whole d) j ≤
      (∑ i, cost (whole d) (n i)) + (cost (whole d) 1 + g) * shortfall j n)
    (hcost : ∀ i, 1 ≤ n i → cost (whole d) (n i) +
      τ / j * n i * (1 - T i - B i - ε - (if (n i : ℝ) < j then 1 else 0)) ≤
      R^2 * E i + 2*γ) :
    cost (whole d) j + τ / j * ((j : ℝ) -
      (∑ i with 1 ≤ n i, (n i : ℝ)*T i) - (∑ i with 1 ≤ n i, (n i : ℝ)*B i)) ≤
    R^2 * (∑ i with 1 ≤ n i, E i) + 2*γ*j + τ*ε +
      (cost (whole d) 1 + g) * shortfall j n := by
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  have hc (i : Fin r) :
      cost (whole d) (n i) + τ / j * ((n i:ℝ) -
        (if 1 ≤ n i then (n i:ℝ)*T i else 0) - (if 1 ≤ n i then (n i:ℝ)*B i else 0) -
        ε*n i - (if (n i:ℝ) < j then (n i:ℝ) else 0)) ≤
        R^2 * (if 1 ≤ n i then E i else 0) + 2*γ*n i := by
    by_cases hi : 1 ≤ n i
    · simp only [ite_eq_left hi]
      have hh := (hcost i hi).trans (add_le_add le_rfl
        (le_mul_of_one_le_right (by positivity : 0 ≤ 2*γ) (by exact_mod_cast hi : (1:ℝ) ≤ n i)))
      split_ifs at hh ⊢ <;> linarith only [hh]
    simp [Nat.eq_zero_of_not_pos hi,cost_zero]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hc i
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    ← Finset.sum_filter] at hs
  have hu : (∑ i, (n i:ℝ)) ≤ j := by exact_mod_cast hn
  have hd : 0 ≤ dispersed j n := add_nonneg (sub_nonneg.mpr hu)
    (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
  have hgap' := (add_le_add (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hg hj'.le) hd) le_rfl).trans hgap
  have he := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ τ / j * ε)
  rw [mul_right_comm _ _ (j:ℝ),div_mul_cancel₀ _ hj'.ne'] at he
  unfold dispersed shortfall at hgap'
  unfold shortfall
  linarith only [hs,hgap',he,mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*γ)]

end Pieces

end HubbardRegion
