-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Discrete.Occupation

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Mixture
variable {ι : ℕ → Type} [∀ n, Fintype (ι n)] {p E y : ∀ n, ι n → ℝ} {b c : ℝ}

def mean {I : Type} [Fintype I] (p f : I → ℝ) := ∑ i, p i * f i

structure Weights {I : Type} [Fintype I] (p : I → ℝ) : Prop where
  pos : ∀ i, 0 ≤ p i
  sum : ∑ i, p i = 1

section
variable {I : Type} [Fintype I] {w : I → ℝ} {f g : I → ℝ}

lemma Weights.nonempty (h : Weights w) : (Finset.univ : Finset I).Nonempty := by
  by_contra hh
  have hs := h.sum
  rw [Finset.not_nonempty_iff_eq_empty.mp hh,Finset.sum_empty] at hs
  norm_num at hs

lemma Weights.const (h : Weights w) (r : ℝ) : mean w (fun _ => r) = r := by
  rw [mean,← Finset.sum_mul,h.sum,one_mul]

lemma Weights.mono (h : Weights w) (he : ∀ i, f i ≤ g i) : mean w f ≤ mean w g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (he i) (h.pos i)

lemma mean_add (w f g : I → ℝ) :
    mean w (fun i => f i + g i) = mean w f + mean w g := by
  simp [mean,mul_add,Finset.sum_add_distrib]

lemma mean_sub (w f g : I → ℝ) :
    mean w (fun i => f i - g i) = mean w f - mean w g := by
  simp [mean,mul_sub,Finset.sum_sub_distrib]

lemma mean_scale (w f : I → ℝ) (t : ℝ) :
    mean w (fun i => t * f i) = t * mean w f := by
  simp only [mean,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma Weights.mean_le (h : Weights w) {c : ℝ} (hf : ∀ i, f i ≤ c) : mean w f ≤ c :=
  (h.mono (g := fun _ => c) hf).trans_eq (h.const c)

lemma Weights.le_mean (h : Weights w) {c : ℝ} (hf : ∀ i, c ≤ f i) : c ≤ mean w f :=
  (h.const c).symm.trans_le (h.mono (f := fun _ => c) hf)

lemma Weights.abs_mean (h : Weights w) (f : I → ℝ) :
    |mean w f| ≤ mean w (fun i => |f i|) := by
  unfold mean
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  exact Finset.sum_congr rfl fun i _ => by rw [abs_mul,abs_of_nonneg (h.pos i)]

end

def Lower {ι : ℕ → Type} (E : ∀ n, ι n → ℝ) (c : ℝ) : Prop :=
  ∀ (k : ℕ → ℕ) (i : ∀ n, ι (k n)) (a : ℝ), StrictMono k →
    Tendsto (fun n => E (k n) (i n)) atTop (𝓝 a) → c ≤ a

structure Budget (p E : ∀ n, ι n → ℝ) (b : ℝ) : Prop where
  weights : ∀ n, Weights (p n)
  pos : ∀ n i, 0 ≤ E n i
  upper : ∃ z : ℕ → ℝ, Tendsto z atTop (𝓝 b) ∧ ∀ n, mean (p n) (E n) ≤ z n

theorem Budget.minima (h : Budget p E b) :
    ∃ i : ∀ n, ι n, (∀ n j, E n (i n) ≤ E n j) ∧
      ∀ n, E n (i n) ≤ mean (p n) (E n) := by
  choose i _ hi using fun n => Finset.exists_min_image _ (E n) (h.weights n).nonempty
  have ht (n j) := hi n j (Finset.mem_univ _)
  exact ⟨i,ht,fun n => (h.weights n).le_mean (ht n)⟩

theorem Budget.lower (h : Budget p E b) (hl : Lower E c) : c ≤ b := by
  obtain ⟨i,_,hi⟩ := h.minima
  obtain ⟨z,hz,hb⟩ := h.upper
  obtain ⟨M,hM⟩ := hz.bddAbove_range
  have hu (n) : E n (i n) ≤ z n := (hi n).trans (hb n)
  obtain ⟨a,_,k,hk,ht⟩ := isCompact_Icc.tendsto_subseq (x := fun n => E n (i n))
    (fun n => ⟨h.pos _ _,(hu n).trans (hM ⟨n,rfl⟩)⟩)
  exact (hl k (fun n => i (k n)) a hk ht).trans
    (le_of_tendsto_of_tendsto ht (hz.comp hk.tendsto_atTop) (Eventually.of_forall fun n => hu _))

end Mixture

end HubbardRegion
