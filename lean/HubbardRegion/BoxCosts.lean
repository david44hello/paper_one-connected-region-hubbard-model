-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.BoxAverage
public import HubbardRegion.Mixed

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Boxes
open HubbardSurface

variable {d : Dim} {j : ℕ}

/-- Corollary 5.3 is uniform over all positive box counts at most j. -/
lemma uniform {M ε : ℝ} (hM : 1 ≤ M) (he : 0 < ε) (h : ∀ n, 1 ≤ n → BoxLower d n)
    (j : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (s : Sample), B ≤ s.R d →
      ∀ Q, boxSides d Q M (s.R d) → ∀ n : ℕ, 1 ≤ n → n ≤ j → n ≤ Q.sites.card →
        cost (whole d) n - ε ≤ s.R d ^ 2 * (boxEnergy Q (exchangeJ s.U) n +
          exchangeDensity d.toNat * exchangeJ s.U * Q.sites.card) := by
  induction j with
  | zero => exact ⟨1, one_pos, fun _ _ _ _ _ hn hj _ => by omega⟩
  | succ k ih =>
    obtain ⟨B, hb, hi⟩ := ih
    obtain ⟨B', _, hp⟩ := h (k+1) (by omega) M hM (cost (whole d) (k+1) - ε)
      (sub_lt_self _ he)
    refine ⟨max B B', hb.trans_le (le_max_left _ _), ?_⟩
    intro s hr Q hQ n hn hj hc
    obtain ⟨hr₁, hr₂⟩ := max_le_iff.mp hr
    rcases hj.eq_or_lt with rfl | hj
    · exact hp s.U s.positive hr₂ Q hQ hc
    · exact hi s hr₁ Q hQ n hn (by omega) hc

/-- Sum the finite-box lower bounds and charge both local errors to
retained particles. Empty boxes pay no error. -/
lemma count_sum {r : ℕ} (n : Fin r → ℕ) (hn : ∑ i, n i ≤ j)
    (R ε : ℝ) (he : 0 < ε) (E : Fin r → ℝ)
    (h : ∀ i, 1 ≤ n i → cost (whole d) (n i) ≤ R^2 * E i + 2*ε) :
    (∑ i, cost (whole d) (n i)) ≤ R^2 * (∑ i with 1 ≤ n i, E i) + 2*ε*j := by
  have h₁ (i : Fin r) :
      cost (whole d) (n i) ≤ R^2 * (if 1 ≤ n i then E i else 0) + 2*ε*n i := by
    split
    · rename_i hi
      have hcount : (1 : ℝ) ≤ n i := by exact_mod_cast hi
      exact (h i hi).trans (add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hcount))
    · rename_i hi
      have hz : n i = 0 := by omega
      simp [hz, cost_zero]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => h₁ i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.sum_filter, ← Nat.cast_sum] at hsum
  exact hsum.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast hn)
    (by positivity)))

lemma average {m r : ℕ} (p : Fin m → ℝ) (n : Fin m → Fin r → ℕ)
    (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1) (hn : ∀ a, ∑ i, n a i ≤ j)
    (R ε δ y loss : ℝ) (he : 0 < ε) (he' : 2*ε*j ≤ δ/2)
    (E : Fin m → Fin r → ℝ)
    (h : ∀ a i, 1 ≤ n a i → cost (whole d) (n a i) ≤ R^2 * E a i + 2*ε)
    (hl : R^2 * loss ≤ δ/2)
    (hy : (∑ a, p a * ∑ i with 1 ≤ n a i, E a i) - loss ≤ y) :
    (∑ a, p a * ∑ i, cost (whole d) (n a i)) ≤ R^2 * y + δ := by
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun a _ =>
    mul_le_mul_of_nonneg_left (count_sum (n a) (hn a) R ε he (E a) (h a)) (hp a)
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hs, one_mul,
    mul_left_comm _ (R^2), ← Finset.mul_sum] at hsum
  linarith [mul_le_mul_of_nonneg_left hy (sq_nonneg R)]

end Boxes

end HubbardRegion
