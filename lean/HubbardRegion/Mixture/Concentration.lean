-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Mixture.Mean

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Mixture
variable {ι : ℕ → Type} [∀ n, Fintype (ι n)] {p E y : ∀ n, ι n → ℝ} {b c : ℝ}

theorem energy_close (h : Budget p E b) (hl : Lower E b)
    (i : ∀ n, ι n) (hi : ∀ n, E n (i n) ≤ mean (p n) (E n)) :
    Tendsto (fun n => E n (i n)) atTop (𝓝 b) := by
  obtain ⟨z,hz,hb⟩ := h.upper
  obtain ⟨M,hM⟩ := hz.bddAbove_range
  have hu (n) : E n (i n) ≤ z n := (hi n).trans (hb n)
  apply tendsto_of_subseq_tendsto
  intro r hr
  obtain ⟨v,_,hv⟩ := strictMono_subseq_of_tendsto_atTop hr
  obtain ⟨a,_,k,hk,ht⟩ := isCompact_Icc.tendsto_subseq (x := fun n => E (r (v n)) (i (r (v n))))
    (fun n => ⟨h.pos _ _,(hu _).trans (hM ⟨_,rfl⟩)⟩)
  have he := hv.comp hk
  have hlo := hl _ (fun n => i _) a he ht
  have hhi := le_of_tendsto_of_tendsto ht (hz.comp he.tendsto_atTop)
    (Eventually.of_forall fun n => hu _)
  exact ⟨v ∘ k,(le_antisymm hhi hlo) ▸ ht⟩

theorem Budget.concentrates (h : Budget p E b) (hl : Lower E b)
    {M : ℝ} (hb : ∀ n i, |y n i| ≤ M)
    (hy : ∀ i : ∀ n, ι n, Tendsto (fun n => E n (i n)) atTop (𝓝 b) →
      Tendsto (fun n => y n (i n)) atTop (𝓝 0)) :
    Tendsto (fun n => mean (p n) (y n)) atTop (𝓝 0) := by
  obtain ⟨m,hmin,hml⟩ := h.minima
  have hm := energy_close h hl m hml
  obtain ⟨z,hz,hle⟩ := h.upper
  have hc := tendsto_of_tendsto_of_tendsto_of_le_of_le hm hz hml hle
  have hv := hc.sub hm
  rw [sub_self] at hv
  obtain ⟨T,hT,ht,hsmall⟩ := Discrete.gentle_rate
    (fun n => sub_nonneg.mpr (hml n)) hv
  let R := fun n i => |y n i| - T n * (E n i - E n (m n))
  choose i _ hi using fun n => Finset.exists_max_image _ (R n) (h.weights n).nonempty
  have hcost : Tendsto (fun n => E n (i n) - E n (m n)) atTop (𝓝 0) := by
    have hlim := ht.mul_const M
    rw [zero_mul] at hlim
    refine squeeze_zero (fun n => sub_nonneg.mpr (hmin n _)) (fun n => ?_) hlim
    rw [le_inv_mul_iff₀ (hT n)]
    have hh : 0 ≤ R n (i n) :=
      le_trans (show 0 ≤ R n (m n) from by simp [R]) (hi n _ (Finset.mem_univ _))
    exact (sub_nonneg.mp hh).trans (hb n _)
  have hp := hy i (by simpa using hcost.add hm)
  have htop := hp.abs.add hsmall
  rw [abs_zero,zero_add] at htop
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) htop
  rw [Real.norm_eq_abs]
  refine ((h.weights n).abs_mean _).trans ?_
  have he (a) : |y n a| ≤ |y n (i n)| + T n * (E n a - E n (m n)) := by
    have hh := hi n a (Finset.mem_univ _)
    unfold R at hh
    linarith only [hh,mul_nonneg (hT n).le (sub_nonneg.mpr (hmin n (i n)))]
  refine ((h.weights n).mono he).trans_eq ?_
  rw [mean_add,(h.weights n).const,mean_scale,mean_sub,(h.weights n).const]

end Mixture

end HubbardRegion
