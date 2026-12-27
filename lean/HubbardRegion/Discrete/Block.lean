-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Discrete.Bond

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Discrete
open scoped Matrix ComplexConjugate ComplexOrder
variable {V : Type} {K : Kernel V} {d : Dim} {m j : ℕ} {p : Fin m → ℝ}
  {u : Fin m → V → Spinor} {a : ℝ}

variable {f g : ℕ → ℝ} {N S : ℕ}

def Valid (N S s : ℕ) := S ≤ s ∧ s < 2^N*S

lemma valid_of_block {n s : ℕ} (hn : n ∈ Finset.range N)
    (hs : s ∈ Finset.Ico (2^n*S) (2*(2^n*S))) : Valid N S s := by
  rw [Finset.mem_range] at hn
  rw [Finset.mem_Ico] at hs
  refine ⟨(Nat.le_mul_of_pos_left _ (by positivity)).trans hs.1,hs.2.trans_le ?_⟩
  rw [← mul_assoc,← pow_succ']
  exact Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by decide) hn)

lemma block_mono (h : ∀ s, Valid N S s → f s ≤ g s) :
    blockAverage N S f ≤ blockAverage N S g := by
  unfold blockAverage
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine Finset.sum_le_sum fun n hn => div_le_div_of_nonneg_right ?_ (by positivity)
  exact Finset.sum_le_sum fun s hs => h s (valid_of_block hn hs)

lemma block_const (hN : 1 ≤ N) (hS : 1 ≤ S) (c : ℝ) :
    blockAverage N S (fun _ => c) = c := by
  have he (n : ℕ) :
      (∑ _ ∈ Finset.Ico (2^n*S) (2*(2^n*S)), c) / (↑(2^n*S : ℕ) : ℝ) = c := by
    rw [Finset.sum_const,Nat.card_Ico,show 2*(2^n*S)-2^n*S = 2^n*S by omega,nsmul_eq_mul,
      mul_div_cancel_left₀ _ (by positivity)]
  unfold blockAverage
  simp only [he]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity)

lemma block_nonneg (h : ∀ s, Valid N S s → 0 ≤ f s) : 0 ≤ blockAverage N S f := by
  have ht := block_mono (N := N) (S := S) (f := fun _ => 0) h
  simpa [blockAverage] using ht

lemma block_sum (N S : ℕ) (p : Fin m → ℝ) (f : Fin m → ℕ → ℝ) :
    blockAverage N S (fun s => ∑ i, p i * f i s) =
      ∑ i, p i * blockAverage N S (f i) := by
  simp only [blockAverage,Finset.sum_div,Finset.mul_sum,mul_div_assoc]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_comm]

end Discrete

end HubbardRegion
