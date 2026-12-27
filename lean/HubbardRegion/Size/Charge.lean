-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.Levels

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Size
open Ortho Variation HubbardSurface.Sec1
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder ComplexConjugate
variable {d : Dim} {j m : ℕ} {X : Type} [MeasurableSpace X]
  {D : Geometry d X} {F G : Field d X j} {p : Fin j → ℝ} {i : Fin j}

lemma choose_level (p E : Fin j → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (hE : ∀ i, 0 ≤ E i) (μ : ℝ) :
    ∃ (S : Finset (Fin j)) (b : Fin j → ℝ), (∀ i ∈ S, b i^2*p i = 1) ∧
      μ * (∑ i, p i) - ∑ i, E i ≤ μ * S.card - ∑ i ∈ S, b i^2 * E i := by
  let S := Finset.univ.filter fun i => 0 < μ*p i - E i
  let b := fun i => (Real.sqrt (p i))⁻¹
  have hb (i : Fin j) (hi : 0 < μ*p i - E i) : b i^2*p i = 1 := by
    have hn : p i ≠ 0 := by
      intro he
      rw [he,mul_zero] at hi
      linarith [hE i]
    unfold b
    rw [inv_pow,Real.sq_sqrt (hp i).1,inv_mul_cancel₀ hn]
  refine ⟨S,b,fun i h => hb i (Finset.mem_filter.mp h).2,?_⟩
  have he : μ * (S.card:ℝ) - (∑ i ∈ S, b i^2*E i) = ∑ i ∈ S, (μ-b i^2*E i) := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_comm]
  rw [he,Finset.mul_sum,← Finset.sum_sub_distrib]
  unfold S
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun i _ => ?_
  split
  · rename_i h
    have hl : 1 ≤ b i^2 := by
      rw [← hb i h]
      exact mul_le_of_le_one_right (sq_nonneg _) (hp i).2
    exact (le_mul_of_one_le_left h.le hl).trans_eq (by
      rw [mul_sub,← mul_assoc,mul_right_comm,hb i h,one_mul])
  exact le_of_not_gt (by assumption)

/-- Optimizing the linear expression at a fixed chemical potential
rounds a contraction to a competitor of some integral rank. -/
theorem charge [NeZero j] (hs : SobolevTuple D G) (hr : RankOne D G)
    (hfin : D.vol (phase G) ≠ ⊤) (hh : (1-gram D G).PosSemidef) (μ : ℝ) :
    ∃ n : ℕ, n ≤ j ∧ cost D n - μ * (n:ℝ) ≤ energy D G - μ * (gram D G).trace.re := by
  obtain ⟨H,p,hH,hR,hsub,hk,hp,hν,htr⟩ := diagonalize hs hr hh
  have hn (i) : 0 ≤ level D H i := integral_nonneg (part_nonneg H i)
  obtain ⟨S,b,hb,hl⟩ := choose_level p _ hν hn μ
  have hv := measure_mono (μ := D.vol) hsub
  have hcost := subfamily_cost hH hR (ne_top_of_le_ne_top hfin hv) hp S b hb
  rw [htr,← level_sum hH] at hl
  refine ⟨S.card,?_,?_⟩
  · simpa using Finset.card_le_univ S
  unfold energy
  linarith only [hcost,hl,hk,mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hfin hv)
    (exchangeDensity_pos d).le]

lemma one_nonneg (d : Dim) : 0 ≤ cost (whole d) 1 := by
  obtain ⟨F,hf⟩ := (theorem_1_1 d 1 le_rfl).1.1
  exact (energy_nonneg _ F).trans_eq hf.2

structure Stable (D : Geometry d X) (F : Field d X j) (Λ : ℝ) : Prop where
  valid : Competitor D F
  nonneg : 0 ≤ Λ
  vary : ∀ G : Field d X j, SobolevTuple D G → Shrinks D F G →
    energy D F ≤ energy D G + Λ * (∫ x, density F x - density G x ∂D.vol)

theorem stable [NeZero j] (hf : Minimizes D F) (hi : Increment D j) :
    Stable D F (cost (whole d) 1) := by
  refine ⟨hf.1,one_nonneg _,?_⟩
  intro G hg hs
  have hh := gram_difference hf.1.1.1 hg hs
  rw [hf.1.1.2.1] at hh
  obtain ⟨n,hn,he⟩ := charge hg (hs.rank hf.1.1.2.2)
    (ne_top_of_le_ne_top hf.1.2.1 (measure_mono_ae hs.phase_le)) hh (cost (whole d) 1)
  rw [hf.2,integral_sub (density_integrable hf.1.1.1) (density_integrable hg),
    ← trace_gram hf.1.1.1,← trace_gram hg,hf.1.1.2.1]
  have hj : (1 : Matrix (Fin j) (Fin j) ℂ).trace.re = j := by simp
  rw [hj]
  linarith only [he,hi n hn]

variable {Λ : ℝ}

lemma Stable.decrease (h : Stable D F Λ) (hg : SobolevTuple D G)
    (hs : Shrinks D F G) {m : ℝ} (hm : (∫ x, density F x - density G x ∂D.vol) ≤ m) :
    kinetic D F - kinetic D G ≤ Λ * m := by
  have hv := ENNReal.toReal_mono h.valid.2.1 (measure_mono_ae hs.phase_le)
  have hv' := mul_le_mul_of_nonneg_left hv (exchangeDensity_pos d).le
  have hh := h.vary G hg hs
  unfold energy at hh
  linarith only [hv',hh,mul_le_mul_of_nonneg_left hm h.nonneg]

end Size

end HubbardRegion
