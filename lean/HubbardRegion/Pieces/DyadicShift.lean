-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Continuum

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Pieces

/-- Translations of length at most half of the block length. -/
private theorem dyadic_small_shift (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (hminus : ∀ m n, a m ≤ a (m+n) + a n)
    (S : ℕ) (hs : 1 ≤ S) (C : ℝ) (hc : 0 ≤ C)
    (h : (∑ s ∈ Finset.Ico S (2*S), (a s)^2 / (s:ℝ)^2) ≤ S * C^2)
    (k : ℕ) (hk : 2 * k ≤ S) : a k ≤ 6 * C * (S:ℝ) := by
  have hS : (0:ℝ) < (S:ℝ) := by exact_mod_cast (by omega : 0 < S)
  have h1 : (∑ s ∈ Finset.Ico S (2*S), (a s)^2) ≤ 4 * (S:ℝ)^3 * C^2 := by
    calc (∑ s ∈ Finset.Ico S (2*S), (a s)^2)
        ≤ ∑ s ∈ Finset.Ico S (2*S), (4 * (S:ℝ)^2) * ((a s)^2 / (s:ℝ)^2) := by
          apply Finset.sum_le_sum
          intro s hmem
          rw [Finset.mem_Ico] at hmem
          have hs0 : (0:ℝ) < (s:ℝ) := by exact_mod_cast (by omega : 0 < s)
          have hs2 : (s:ℝ) ≤ 2 * (S:ℝ) := by exact_mod_cast (by omega : s ≤ 2 * S)
          have hq : (0:ℝ) ≤ (a s)^2 / (s:ℝ)^2 := by positivity
          have e : (a s)^2 = (s:ℝ)^2 * ((a s)^2 / (s:ℝ)^2) := by
            field_simp
          have hsq : (s:ℝ)^2 ≤ 4 * (S:ℝ)^2 := by nlinarith
          calc (a s)^2 = (s:ℝ)^2 * ((a s)^2 / (s:ℝ)^2) := e
            _ ≤ (4 * (S:ℝ)^2) * ((a s)^2 / (s:ℝ)^2) :=
              mul_le_mul_of_nonneg_right hsq hq
      _ = (4 * (S:ℝ)^2) * ∑ s ∈ Finset.Ico S (2*S), (a s)^2 / (s:ℝ)^2 := by
          rw [Finset.mul_sum]
      _ ≤ (4 * (S:ℝ)^2) * (S * C^2) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = 4 * (S:ℝ)^3 * C^2 := by ring
  have h2 : (∑ s ∈ Finset.Ico S (2*S-k), (a s)^2) ≤ ∑ s ∈ Finset.Ico S (2*S), (a s)^2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro s hmem
      rw [Finset.mem_Ico] at hmem ⊢
      omega
    · intro i _ _
      exact sq_nonneg _
  have h3 : (∑ s ∈ Finset.Ico S (2*S-k), (a (k+s))^2) ≤
      ∑ s ∈ Finset.Ico S (2*S), (a s)^2 := by
    have e : (∑ s ∈ Finset.Ico S (2*S-k), (a (k+s))^2) =
        ∑ s ∈ Finset.Ico (S+k) (2*S-k+k), (a s)^2 :=
      Finset.sum_Ico_add (fun s => (a s)^2) S (2*S-k) k
    rw [e]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro s hmem
      rw [Finset.mem_Ico] at hmem ⊢
      omega
    · intro i _ _
      exact sq_nonneg _
  have h4 : (∑ s ∈ Finset.Ico S (2*S-k), (a k)^2) ≤
      ∑ s ∈ Finset.Ico S (2*S-k), (2 * (a (k+s))^2 + 2 * (a s)^2) := by
    apply Finset.sum_le_sum
    intro s _
    have h5 := pow_le_pow_left₀ (ha k) (hminus k s) 2
    nlinarith [sq_nonneg (a (k+s) - a s)]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 2*S-k-S := ⟨_, rfl⟩
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← hN] at h4
  have hN2 : (S:ℝ) ≤ 2 * (N:ℝ) := by exact_mod_cast (by omega : S ≤ 2 * N)
  have h6 : (S:ℝ) * (a k)^2 ≤ (2 * (N:ℝ)) * (a k)^2 :=
    mul_le_mul_of_nonneg_right hN2 (sq_nonneg _)
  have h7 : (S:ℝ) * (a k)^2 ≤ (S:ℝ) * (32 * (S:ℝ)^2 * C^2) := by
    have e : (S:ℝ) * (32 * (S:ℝ)^2 * C^2) = 8 * (4 * (S:ℝ)^3 * C^2) := by ring
    rw [e]
    linarith
  have h8 : (a k)^2 ≤ 32 * (S:ℝ)^2 * C^2 := le_of_mul_le_mul_left h7 hS
  by_contra hcon
  have hcon' : 6 * C * (S:ℝ) < a k := not_le.mp hcon
  have h9 : (6 * C * (S:ℝ))^2 < (a k)^2 :=
    pow_lt_pow_left₀ hcon' (by positivity) (by norm_num)
  nlinarith [sq_nonneg ((S:ℝ) * C)]

/-- One step length comparable with `S` whose translation is controlled. -/
private theorem dyadic_step (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (hminus : ∀ m n, a m ≤ a (m+n) + a n)
    (S : ℕ) (hs : 1 ≤ S) (C : ℝ) (hc : 0 ≤ C)
    (h : (∑ s ∈ Finset.Ico S (2*S), (a s)^2 / (s:ℝ)^2) ≤ S * C^2) :
    ∃ m : ℕ, 1 ≤ m ∧ S ≤ 3 * m ∧ 2 * m ≤ S + 1 ∧ a m ≤ 6 * C * (S:ℝ) := by
  by_cases h1 : S = 1
  · subst h1
    refine ⟨1, le_refl _, by omega, by omega, ?_⟩
    have e : Finset.Ico 1 (2*1) = {1} := by decide
    rw [e, Finset.sum_singleton] at h
    simp only [Nat.cast_one, one_pow, div_one, one_mul] at h
    have h2 : a 1 ≤ C := by
      by_contra hcon
      have h3 : C^2 < (a 1)^2 := pow_lt_pow_left₀ (not_le.mp hcon) hc (by norm_num)
      linarith
    rw [Nat.cast_one]
    linarith
  · refine ⟨S/2, by omega, by omega, by omega, ?_⟩
    exact dyadic_small_shift a ha hminus S hs C hc h (S/2) (by omega)

/-- Averaged translations in one block control every integer translation. -/
theorem integer_shift_bound (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (_hz : a 0 = 0)
    (hplus : ∀ m n, a (m+n) ≤ a m + a n) (hminus : ∀ m n, a m ≤ a (m+n) + a n)
    (S : ℕ) (hs : 1 ≤ S) (C : ℝ) (hc : 0 ≤ C)
    (h : (∑ s ∈ Finset.Ico S (2*S), (a s)^2 / (s:ℝ)^2) ≤ S * C^2) :
    ∀ n : ℕ, a n ≤ 100 * C * ((n:ℝ) + S) := by
  obtain ⟨m, hm1, hm3, hm2, ham⟩ := dyadic_step a ha hminus S hs C hc h
  have hm3' : (S:ℝ) ≤ 3 * (m:ℝ) := by exact_mod_cast hm3
  have hstep : C * (S:ℝ) ≤ C * (3 * (m:ℝ)) := mul_le_mul_of_nonneg_left hm3' hc
  have key : ∀ n : ℕ, a n ≤ 18 * (C * (n:ℝ)) + 6 * (C * (S:ℝ)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : 2 * n ≤ S
      · have h1 := dyadic_small_shift a ha hminus S hs C hc h n hn
        have h2 : 0 ≤ C * (n:ℝ) := mul_nonneg hc (Nat.cast_nonneg n)
        linarith
      · obtain ⟨r, rfl⟩ : ∃ r : ℕ, n = m + r := ⟨n - m, by omega⟩
        have h1 := ih r (by omega)
        have h2 := hplus m r
        have e : C * (((m + r : ℕ)) : ℝ) = C * (m:ℝ) + C * (r:ℝ) := by
          rw [Nat.cast_add, mul_add]
        rw [e]
        linarith
  intro n
  have h1 := key n
  have h2 : 0 ≤ C * (n:ℝ) := mul_nonneg hc (Nat.cast_nonneg n)
  have h3 : 0 ≤ C * (S:ℝ) := mul_nonneg hc (Nat.cast_nonneg S)
  have e : 100 * C * ((n:ℝ) + S) = 100 * (C * (n:ℝ)) + 100 * (C * (S:ℝ)) := by ring
  rw [e]
  linarith

end Pieces
end HubbardRegion
