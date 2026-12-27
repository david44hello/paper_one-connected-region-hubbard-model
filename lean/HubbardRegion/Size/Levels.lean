-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.Remove
public import HubbardRegion.Size.Induction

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

lemma subfamily_cost (hs : SobolevTuple D F) (hr : RankOne D F) (hfin : D.vol (phase F) ≠ ⊤)
    (hg : gram D F = Matrix.diagonal (fun i => (p i:ℂ)))
    (S : Finset (Fin j)) (b : Fin j → ℝ) (hb : ∀ i ∈ S, b i^2 * p i = 1) :
    cost D S.card ≤ (∑ i ∈ S, b i^2 * level D F i) +
      exchangeDensity d.toNat * (D.vol (phase F)).toReal := by
  let u := S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype fun x => x ∈ S)
  have hu (i) : u i ∈ S := (S.equivFin.symm i).property
  have ht := measure_mono (μ := D.vol) (subfamily_phase F u b)
  have hc : Competitor D (subfamily F u b) := by
    refine competitor_iff.mpr ⟨⟨subfamily_h1 hs u b,subfamily_gram u b hg (fun i => hb _ (hu i)),
      ?_⟩,ne_top_of_le_ne_top hfin ht⟩
    filter_upwards [hr] with x hx
    obtain ⟨w,hw⟩ := hx
    exact ⟨w,subfamily_line hw u b⟩
  refine (cost_le hc).trans (add_le_add ((subfamily_kinetic hs hr u b).trans_eq ?_)
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hfin ht) (exchangeDensity_pos d).le))
  exact (Equiv.sum_comp S.equivFin.symm
    (fun i : S => b i.val^2 * level D F i.val)).trans (Finset.sum_coe_sort S (fun i => b i^2 * level D F i))

theorem level_bound (hf : Minimizes D F) (h : Increment D j) (i : Fin j) :
    level D F i ≤ cost (whole d) 1 := by
  have he : gram D F = Matrix.diagonal (fun _ => ((1:ℝ):ℂ)) := by
    rw [hf.1.1.2.1]
    simp
  let S := Finset.univ.erase i
  have hc := subfamily_cost (p := fun _ => 1) hf.1.1.1 hf.1.1.2.2 hf.1.2.1 he S
    (fun _ => 1) (by simp)
  simp only [one_pow,one_mul] at hc
  have hj : 1 ≤ j := Nat.zero_lt_of_lt i.isLt
  have hS : S.card = j-1 := by simp [S]
  have hi := h S.card (by omega)
  rw [hS] at hc
  rw [hS,Nat.cast_sub hj,Nat.cast_one] at hi
  have hl : (∑ k ∈ S, level D F k) + level D F i = kinetic D F := by
    rw [level_sum hf.1.1.1]
    exact Finset.sum_erase_add _ _ (Finset.mem_univ i)
  rw [← hf.2,energy] at hi
  linarith only [hc,hi,hl]

theorem eigenvalue_bound (hf : Minimizes D F) (h : Increment D j)
    (he : EigenTuple D F p) (i : Fin j) : p i ≤ cost (whole d) 1 :=
  (level_eigen hf.1.1 he i).symm.trans_le (level_bound hf h i)

lemma diagonalize [NeZero j] (hs : SobolevTuple D F) (hr : RankOne D F)
    (hh : (1-gram D F).PosSemidef) :
    ∃ (G : Field d X j) (p : Fin j → ℝ), SobolevTuple D G ∧ RankOne D G ∧
      phase G ⊆ phase F ∧ kinetic D G ≤ kinetic D F ∧
      gram D G = Matrix.diagonal (fun i => (p i:ℂ)) ∧ (∀ i, p i ∈ Set.Icc (0:ℝ) 1) ∧
      ∑ i, p i = (gram D F).trace.re := by
  have hg := gram_pos hs
  let A : Matrix (Fin j) (Fin j) ℂ := hg.isHermitian.eigenvectorUnitary
  let p := hg.isHermitian.eigenvalues
  have hu : Aᴴ * A = 1 := Unitary.coe_star_mul_self hg.isHermitian.eigenvectorUnitary
  have hv : A * Aᴴ = 1 := Unitary.coe_mul_star_self hg.isHermitian.eigenvectorUnitary
  have hd : Aᴴ * gram D F * A = Matrix.diagonal (fun i => (p i:ℂ)) := by
    simpa [A,p,Unitary.conjStarAlgAut_star_apply,Matrix.star_eq_conjTranspose,Function.comp_def]
      using hg.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  refine ⟨corrected A F,p,corrected_h1 hs _,corrected_rank hr _,corrected_phase _ _,?_,
    (corrected_gram hs A).trans hd,fun i => ⟨hg.eigenvalues_nonneg i,?_⟩,?_⟩
  · have hnorm := Matrix.l2_opNorm_conjTranspose_mul_self A
    rw [hu,norm_one,← sq] at hnorm
    exact (kinetic_mix A hs hr).trans_eq (by rw [← hnorm,one_mul])
  · have ht := hh.conjTranspose_mul_mul_same A
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,hu,hd] at ht
    have hn : (0:ℂ) ≤ (1 - Matrix.diagonal (fun i => (p i:ℂ))) i i := ht.diag_nonneg
    simpa [Complex.le_def] using hn
  · have ht := congrArg Matrix.trace hd
    rw [Matrix.trace_mul_cycle, hv, Matrix.one_mul, Matrix.trace_diagonal] at ht
    simp [ht]

end Size

end HubbardRegion
