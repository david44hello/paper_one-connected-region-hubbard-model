-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Discrete.Penalty

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Discrete
open scoped Matrix ComplexConjugate ComplexOrder
variable {V : Type} {K : Kernel V} {d : Dim} {m j : ℕ} {p : Fin m → ℝ}
  {u : Fin m → V → Spinor} {a : ℝ}

variable {N S : ℕ}

lemma choose_block (hN : 1 ≤ N) (f : ℕ → ℝ) :
    ∃ m : ℕ, S ≤ m ∧ 2*m ≤ 2^N*S ∧
      (∑ s ∈ Finset.Ico m (2*m), f s) / (m:ℝ) ≤ blockAverage N S f := by
  let F (n : ℕ) := (∑ s ∈ Finset.Ico (2^n*S) (2*(2^n*S)), f s) / (↑(2^n*S : ℕ):ℝ)
  obtain ⟨n,hn,hmin⟩ := (Finset.range N).exists_min_image F ⟨0,by simp; omega⟩
  refine ⟨2^n*S,Nat.le_mul_of_pos_left S (by positivity),?_,?_⟩
  · rw [← mul_assoc,← pow_succ']
    exact Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by decide) (Finset.mem_range.mp hn))
  have he : (∑ _ ∈ Finset.range N, F n) ≤ ∑ k ∈ Finset.range N, F k :=
    Finset.sum_le_sum (fun _ hk => hmin _ hk)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm] at he
  exact (le_div_iff₀ (by positivity : 0 < (N:ℝ))).mpr he

lemma choose_step (hN : 1 ≤ N) (hS : 1 ≤ S) (f : ℕ → ℝ) :
    ∃ s, Valid N S s ∧ f s ≤ blockAverage N S f := by
  obtain ⟨m,hms,hm,h⟩ := choose_block hN f
  have hp : 0 < m := hS.trans hms
  obtain ⟨s,hs,hmin⟩ := (Finset.Ico m (2*m)).exists_min_image f ⟨m,by simp; omega⟩
  rw [Finset.mem_Ico] at hs
  refine ⟨s,⟨hms.trans hs.1,hs.2.trans_le hm⟩,le_trans ?_ h⟩
  have he := Finset.sum_le_sum hmin
  rw [Finset.sum_const,Nat.card_Ico,show 2*m-m = m by omega,nsmul_eq_mul,mul_comm] at he
  exact (le_div_iff₀ (by positivity : 0 < (m:ℝ))).mpr he

lemma block_sums (N S : ℕ) (f : Fin m → ℕ → ℝ) :
    blockAverage N S (fun s => ∑ i, f i s) = ∑ i, blockAverage N S (f i) := by
  simpa using block_sum N S (fun _ => 1) f

lemma block_scale (N S : ℕ) (q : ℝ) (f : ℕ → ℝ) :
    blockAverage N S (fun s => q * f s) = q * blockAverage N S f := by
  simp only [blockAverage, Finset.mul_sum, Finset.sum_div,mul_div_assoc]

variable [AddCommGroup V]

def stepCost (K : Kernel V) (a : ℝ) (f : Fin j → V → Spinor)
    (e : Fin d.toNat → V) (s : ℕ) :=
  ∑ i, ∑ k, costStep K a (f i) (s • e k) / (s:ℝ)^2

lemma step_average (K : Kernel V) (a : ℝ) (f : Fin j → V → Spinor)
    (e : Fin d.toNat → V) (N S : ℕ) :
    blockAverage N S (stepCost (d := d) K a f e) =
      ∑ i, costOrbital (d := d) K a (f i) N S e := by
  unfold stepCost costOrbital
  rw [block_sums N S (fun i s => ∑ k, costStep K a (f i) (s • e k) / (s:ℝ)^2)]
  exact Finset.sum_congr rfl fun i _ =>
    block_sums N S (fun k s => costStep K a (f i) (s • e k) / (s:ℝ)^2)

lemma pick_shift (K : Kernel V) (R a : ℝ) (f : Fin j → V → Spinor)
    (e : Fin d.toNat → V) (hN : 1 ≤ N) (hS : 1 ≤ S) :
    ∃ s, Valid N S s ∧ R^2 * stepCost (d := d) K a f e s ≤ orbitSum (d := d) K a f R N S e := by
  obtain ⟨s,hs,hh⟩ := choose_step hN hS (stepCost (d := d) K a f e)
  rw [step_average] at hh
  exact ⟨s,hs,mul_le_mul_of_nonneg_left hh (sq_nonneg _)⟩

end Discrete

end HubbardRegion
