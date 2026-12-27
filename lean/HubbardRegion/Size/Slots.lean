-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.Charge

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

lemma slot {p e f : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (he : 0 ≤ e) (hf : 0 ≤ f) :
    (∃ b : ℝ, b^2*p = 1 ∧ b^2*e ≤ e+f) ∨
    (∃ b : ℝ, b^2*(1-p) = 1 ∧ b^2*f ≤ e+f) := by
  have normed (q x : ℝ) (hq : 0 < q) (hx : x ≤ q*(e+f)) :
      ∃ b : ℝ, b^2*q = 1 ∧ b^2*x ≤ e+f := by
    refine ⟨(Real.sqrt q)⁻¹,?_,?_⟩
    · rw [inv_pow,Real.sq_sqrt hq.le,inv_mul_cancel₀ hq.ne']
    rw [inv_pow,Real.sq_sqrt hq.le,inv_mul_le_iff₀ hq]
    exact hx
  by_cases h : 0 < p ∧ e ≤ p*(e+f)
  · exact Or.inl (normed p e h.1 h.2)
  right
  apply normed
  · by_contra! hn
    have hz : p = 1 := by linarith [hp.2]
    exact h ⟨by linarith,by rw [hz,one_mul]; linarith⟩
  by_cases hx : 0 < p
  · linarith only [lt_of_not_ge (fun hh => h ⟨hx,hh⟩ : ¬ e ≤ p*(e+f))]
  rw [le_antisymm (not_lt.mp hx) hp.1]
  linarith

lemma assign (p e f : Fin j → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ i, 0 ≤ e i) (hf : ∀ i, 0 ≤ f i) :
    ∃ (S : Finset (Fin j)) (b : Fin j → ℝ), (∀ i ∈ S, b i^2*p i = 1) ∧
      (∀ i ∈ Sᶜ, b i^2*(1-p i) = 1) ∧
      (∑ i ∈ S, b i^2*e i) + (∑ i ∈ Sᶜ, b i^2*f i) ≤ (∑ i, e i) + ∑ i, f i := by
  classical
  let P := fun i => ∃ b : ℝ, b^2*p i = 1 ∧ b^2*e i ≤ e i+f i
  let S := Finset.univ.filter P
  have hh (i) : ∃ b : ℝ, (i ∈ S → b^2*p i = 1 ∧ b^2*e i ≤ e i+f i) ∧
      (i ∈ Sᶜ → b^2*(1-p i) = 1 ∧ b^2*f i ≤ e i+f i) := by
    by_cases h : i ∈ S
    · obtain ⟨b,hb⟩ := (Finset.mem_filter.mp h).2
      exact ⟨b,fun _ => hb,fun h' => (Finset.mem_compl.mp h' h).elim⟩
    obtain ⟨b,hb⟩ := (slot (hp i) (he i) (hf i)).resolve_left fun hs =>
      h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩)
    exact ⟨b,fun hi => (h hi).elim,fun _ => hb⟩
  choose b hb using hh
  refine ⟨S,b,fun i hi => ((hb i).1 hi).1,fun i hi => ((hb i).2 hi).1,?_⟩
  rw [← Finset.sum_add_distrib,← Finset.sum_add_sum_compl S]
  exact add_le_add (Finset.sum_le_sum fun i hi => ((hb i).1 hi).2)
    (Finset.sum_le_sum fun i hi => ((hb i).2 hi).2)

lemma common_basis [NeZero j] (hs : SobolevTuple D F) (ht : SobolevTuple D G)
    (h : gram D F + gram D G = 1) :
    ∃ (A : Matrix (Fin j) (Fin j) ℂ) (p : Fin j → ℝ), ‖A‖^2 = 1 ∧
      gram D (corrected A F) = Matrix.diagonal (fun i => (p i:ℂ)) ∧
      gram D (corrected A G) = Matrix.diagonal (fun i => ((1-p i:ℝ):ℂ)) ∧
      ∀ i, p i ∈ Set.Icc (0:ℝ) 1 := by
  have hg := gram_pos hs
  let A : Matrix (Fin j) (Fin j) ℂ := hg.isHermitian.eigenvectorUnitary
  let p := hg.isHermitian.eigenvalues
  have hu : Aᴴ * A = 1 := Unitary.coe_star_mul_self hg.isHermitian.eigenvectorUnitary
  have hd : Aᴴ * gram D F * A = Matrix.diagonal (fun i => (p i:ℂ)) := by
    simpa [A,p,Unitary.conjStarAlgAut_star_apply,Matrix.star_eq_conjTranspose,Function.comp_def]
      using hg.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have hb : gram D (corrected A G) = Matrix.diagonal (fun i => ((1-p i:ℝ):ℂ)) := by
    have h' : gram D G = 1 - gram D F := by rw [← h]; abel
    rw [corrected_gram ht,h',Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,hu,hd]
    ext i k
    by_cases hik : i = k <;> simp [Matrix.diagonal_apply,Matrix.one_apply,hik]
  have hnorm := Matrix.l2_opNorm_conjTranspose_mul_self A
  rw [hu,norm_one,← sq] at hnorm
  refine ⟨A,p,hnorm.symm,(corrected_gram hs A).trans hd,hb,fun i => ⟨hg.eigenvalues_nonneg i,?_⟩⟩
  have hn : (0:ℂ) ≤ gram D (corrected A G) i i := (gram_pos (corrected_h1 ht A)).diag_nonneg
  rw [hb,Matrix.diagonal_apply_eq] at hn
  simpa [Complex.le_def] using hn

end Size

end HubbardRegion
