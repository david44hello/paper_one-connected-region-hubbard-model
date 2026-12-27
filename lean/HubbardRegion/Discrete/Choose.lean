-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Discrete.Penalty
public import HubbardRegion.Pieces.QuotaChoice

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Discrete
open scoped Matrix ComplexConjugate ComplexOrder
variable {V : Type} {K : Kernel V} {d : Dim} {m j : ℕ} {p : Fin m → ℝ}
  {u : Fin m → V → Spinor} {a : ℝ}

variable [AddCommGroup V] {N S : ℕ} {e : Fin d.toNat → V} {R δ : ℝ} {w : V → ℝ}

theorem Resolution.choose_family (h : Resolution K p u) (hk : AdmissibleKernel K)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hw : ∀ x, 0 ≤ w x)
    (hδ : δ ∈ Set.Ico (0:ℝ) 1) (hj : (j:ℝ) - δ ≤ particleCount K) :
    ∃ f : Fin j → V → Spinor, Family K f ∧
      (1-δ) * (orbitSum (d := d) K a f R N S e + penaltySum K w f) ≤
        R^2 * differenceForm d K a N S e + totalPenalty K w := by
  rw [h.count] at hj
  rw [h.budget hk]
  let E := fun i => R^2 * costOrbital (d := d) K a (u i) N S e + penalty K w (u i)
  have hp (i) : p i ∈ Set.Icc (0:ℝ) 1 := ⟨(h.weights i).1.le, (h.weights i).2⟩
  have hn (i) : 0 ≤ E i :=
    add_nonneg (mul_nonneg (sq_nonneg _) (costOrbital_nonneg K ha _ N S e))
      (penalty_nonneg K hw _)
  obtain ⟨k,_,hc⟩ := Pieces.select_slots p E hp hn δ hδ hj
  refine ⟨_,h.reindex k,?_⟩
  unfold orbitSum penaltySum
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  exact hc

end Discrete

end HubbardRegion
