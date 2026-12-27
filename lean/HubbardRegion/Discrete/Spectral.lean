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

section
variable {I : Type} [Fintype I] [DecidableEq I] {A P : Matrix I I ℂ}

omit [DecidableEq I] in
lemma image_le (ha : A.PosSemidef) (hle : (P-A).PosSemidef)
    (hh : P.IsHermitian) (hid : P * P = P) : P * A = A := by
  have he : A * P = A := by
    rw [Matrix.ext_iff_mulVec]
    intro v
    let w := P *ᵥ v - v
    have hp : P *ᵥ w = 0 := by
      rw [show w = P *ᵥ v - v from rfl, Matrix.mulVec_sub, Matrix.mulVec_mulVec,hid,sub_self]
    have hz := hle.dotProduct_mulVec_nonneg w
    rw [Matrix.sub_mulVec,hp,zero_sub,dotProduct_neg,neg_nonneg] at hz
    have h0 := ha.dotProduct_mulVec_zero_iff.mp (le_antisymm hz (ha.dotProduct_mulVec_nonneg w))
    change A *ᵥ (P *ᵥ v - v) = 0 at h0
    rwa [Matrix.mulVec_sub, Matrix.mulVec_mulVec, sub_eq_zero] at h0
  simpa only [Matrix.conjTranspose_mul,hh.eq,ha.isHermitian.eq] using
    congrArg Matrix.conjTranspose he

lemma evec_aligned (ha : A.PosSemidef) (hpa : P * A = A)
    (k : I) (hk : 0 < ha.1.eigenvalues k) :
    P *ᵥ (ha.1.eigenvectorBasis k).ofLp = (ha.1.eigenvectorBasis k).ofLp := by
  have he := congrArg (fun M : Matrix I I ℂ => M *ᵥ (ha.1.eigenvectorBasis k).ofLp) hpa
  dsimp only at he
  rw [← Matrix.mulVec_mulVec, ha.1.mulVec_eigenvectorBasis,Matrix.mulVec_smul] at he
  exact smul_right_injective _ hk.ne' he

lemma evalue_bound (ha : A.PosSemidef) (hle : (P-A).PosSemidef)
    (hpa : P * A = A) (k : I) (hk : 0 < ha.1.eigenvalues k) :
    ha.1.eigenvalues k ≤ 1 := by
  have hs := hle.re_dotProduct_nonneg (ha.1.eigenvectorBasis k).ofLp
  rw [Matrix.sub_mulVec,evec_aligned ha hpa k hk,dotProduct_sub,map_sub,
    ← ha.1.eigenvalues_eq,dotProduct_comm,← EuclideanSpace.inner_eq_star_dotProduct,
    inner_self_eq_norm_sq_to_K,ha.1.eigenvectorBasis.norm_eq_one] at hs
  simpa using hs

lemma matrix_spectrum (hh : A.IsHermitian) (x y : I) :
    A x y = ∑ i, (hh.eigenvalues i : ℂ) * hh.eigenvectorBasis i x *
      conj (hh.eigenvectorBasis i y) := by
  conv_lhs => rw [hh.spectral_theorem,Unitary.conjStarAlgAut_apply,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.star_apply,Matrix.IsHermitian.eigenvectorUnitary_apply,
    Function.comp_apply,RCLike.ofReal_eq_complex_ofReal,Complex.star_def]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma select_spectrum (ha : A.PosSemidef) (hle : (P-A).PosSemidef)
    (hh : P.IsHermitian) (hid : P * P = P) :
    ∃ (m : ℕ) (p : Fin m → ℝ) (v : Fin m → EuclideanSpace ℂ I),
    (∀ i, p i ∈ Set.Ioc (0:ℝ) 1) ∧
    (∀ i k, ⟪v i, v k⟫_ℂ = if i = k then 1 else 0) ∧
    (∀ i, P *ᵥ (v i).ofLp = (v i).ofLp) ∧
    ∀ x y, A x y = ∑ i, (p i : ℂ) * v i x * conj (v i y) := by
  classical
  let T := Finset.univ.filter (fun i => 0 < ha.1.eigenvalues i)
  let e := (T.equivFinOfCardEq rfl).symm
  have hpa := image_le ha hle hh hid
  have he (i : Fin T.card) : 0 < ha.1.eigenvalues (e i) := (Finset.mem_filter.mp (e i).2).2
  refine ⟨T.card,fun i => ha.1.eigenvalues (e i),fun i => ha.1.eigenvectorBasis (e i),
    fun i => ⟨he i,evalue_bound ha hle hpa _ (he i)⟩,?_,fun i => evec_aligned ha hpa _ (he i),?_⟩
  · intro i k
    simpa only [Subtype.val_inj,e.injective.eq_iff] using
      orthonormal_iff_ite.mp ha.1.eigenvectorBasis.orthonormal (e i) (e k)
  intro x y
  let c := fun i => (ha.1.eigenvalues i : ℂ) * ha.1.eigenvectorBasis i x *
    conj (ha.1.eigenvectorBasis i y)
  rw [matrix_spectrum ha.1]
  refine Eq.trans ?_ ((Equiv.sum_comp e (fun i : T => c i)).trans (Finset.sum_coe_sort T c)).symm
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i hi hnot
  have hz := le_antisymm (not_lt.mp fun h => hnot (Finset.mem_filter.mpr ⟨hi,h⟩))
    (ha.eigenvalues_nonneg i)
  simp [c,hz]

end

end Discrete

end HubbardRegion
