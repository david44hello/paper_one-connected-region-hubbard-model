-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.Slots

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

lemma assigned_cost [NeZero j] (hs : SobolevTuple D F) (ht : SobolevTuple D G)
    (hf : RankOne D F) (hg : RankOne D G)
    (hF : D.vol (phase F) ≠ ⊤) (hG : D.vol (phase G) ≠ ⊤)
    (h : gram D F + gram D G = 1) :
    ∃ n : ℕ, n ≤ j ∧ ∃ v w : ℝ, 0 ≤ v ∧ 0 ≤ w ∧ v+w ≤ kinetic D F + kinetic D G ∧
      cost D n ≤ v + exchangeDensity d.toNat * (D.vol (phase F)).toReal ∧
      cost D (j-n) ≤ w + exchangeDensity d.toNat * (D.vol (phase G)).toReal := by
  obtain ⟨A,p,hn,hA,hB,hp⟩ := common_basis hs ht h
  have h₁ := corrected_h1 hs A
  have h₂ := corrected_h1 ht A
  have h₃ := measure_mono (μ := D.vol) (corrected_phase A F)
  have h₄ := measure_mono (μ := D.vol) (corrected_phase A G)
  have hk (F : Field d X j) (i) : 0 ≤ level D F i := integral_nonneg (part_nonneg _ _)
  obtain ⟨S,b,hb,hc,hv⟩ := assign p _ _ hp (hk (corrected A F)) (hk (corrected A G))
  have hV := subfamily_cost h₁ (corrected_rank hf A) (ne_top_of_le_ne_top hF h₃) hA S b hb
  have hW := subfamily_cost h₂ (corrected_rank hg A) (ne_top_of_le_ne_top hG h₄)
    (p := fun i => 1-p i) hB Sᶜ b hc
  rw [Finset.card_compl,Fintype.card_fin] at hW
  refine ⟨S.card,by simpa using Finset.card_le_univ S,
    (∑ i ∈ S, b i^2 * level D (corrected A F) i),
    (∑ i ∈ Sᶜ, b i^2 * level D (corrected A G) i),
    Finset.sum_nonneg (fun i _ => mul_nonneg (sq_nonneg _) (hk _ _)),
    Finset.sum_nonneg (fun i _ => mul_nonneg (sq_nonneg _) (hk _ _)),?_,
    hV.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hF h₃)
      (exchangeDensity_pos d).le)),
    hW.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hG h₄)
      (exchangeDensity_pos d).le))⟩
  rw [← level_sum h₁,← level_sum h₂] at hv
  exact hv.trans (add_le_add (by simpa only [hn,one_mul] using kinetic_mix A hs hf)
    (by simpa only [hn,one_mul] using kinetic_mix A ht hg))

def DivisionGap (d : Dim) (j : ℕ) (g : ℝ) :=
  ∀ n : ℕ, 0 < n → n < j →
    cost (whole d) j + g ≤ cost (whole d) n + cost (whole d) (j-n)

variable {g z : ℝ} {P Q : Field d (Space d) j}

lemma division [NeZero j] (hh : DivisionGap d j g) (hz : z ≤ g)
    (hs : SobolevTuple (whole d) P) (ht : SobolevTuple (whole d) Q)
    (hf : RankOne (whole d) P) (hg : RankOne (whole d) Q)
    (hF : volume (phase P) ≠ ⊤) (hG : volume (phase Q) ≠ ⊤)
    (h : gram (whole d) P + gram (whole d) Q = 1)
    (hp : z ≤ exchangeDensity d.toNat * (volume (phase P)).toReal)
    (hq : z ≤ exchangeDensity d.toNat * (volume (phase Q)).toReal) :
    cost (whole d) j + z ≤ energy (whole d) P + energy (whole d) Q := by
  obtain ⟨n,hn,v,w,hv,hw,hvw,hV,hW⟩ := assigned_cost hs ht hf hg hF hG h
  change _ ≤ v + exchangeDensity d.toNat * (volume (phase P)).toReal at hV
  change _ ≤ w + exchangeDensity d.toNat * (volume (phase Q)).toReal at hW
  change _ ≤ kinetic (whole d) P + exchangeDensity d.toNat * (volume (phase P)).toReal +
      (kinetic (whole d) Q + exchangeDensity d.toNat * (volume (phase Q)).toReal)
  by_cases h₁ : n = 0
  · rw [h₁,Nat.sub_zero] at hW
    linarith only [hW,hvw,hv,hp]
  rcases hn.eq_or_lt with h₂|h₂
  · rw [h₂] at hV
    linarith only [hV,hvw,hw,hq]
  linarith only [hh n (Nat.pos_of_ne_zero h₁) h₂,hz,hV,hW,hvw]

end Size

end HubbardRegion
