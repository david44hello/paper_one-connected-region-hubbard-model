-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Orbital.Pauli

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Orbital
open Discrete HubbardDoping.Body
open scoped ComplexConjugate Matrix ComplexOrder
variable {V : Type} [Fintype V] [DecidableEq V] {j : ℕ}
  {sg : V → V → ℝ} {f : Finset V → ℂ} {χ : V → Spinor} {Ω : Finset V}

def compressed (A : Matrix V V ℂ) (χ : V → Spinor) (Ω : Finset V) : Kernel V where
  sites := Ω
  P x := if x ∈ Ω then outer (χ x) else 0
  Γ x y := if x ∈ Ω ∧ y ∈ Ω then
    A x y • Matrix.vecMulVec (χ x).ofLp (star (χ y).ofLp) else 0

def liftMatrix (χ : V → Spinor) (Ω : Finset V) : Matrix (↥Ω × Fin 2) V ℂ :=
  Matrix.of fun x y => if x.1.val = y then χ x.1.val x.2 else 0

lemma lift_formula (A : Matrix V V ℂ) (χ : V → Spinor) (Ω : Finset V)
    (x y : ↥Ω) (a b : Fin 2) :
    (liftMatrix χ Ω * A * (liftMatrix χ Ω)ᴴ) (x,a) (y,b) =
      A x.val y.val * (χ x.val a * conj (χ y.val b)) := by
  simp [Matrix.mul_apply,liftMatrix,apply_ite (starRingEnd ℂ),mul_ite,mul_assoc,mul_comm]

lemma outer_sq {v : Spinor} (hv : ‖v‖ = 1) : outer v * outer v = outer v := by
  have he : star v.ofLp ⬝ᵥ v.ofLp = 1 := by
    rw [dotProduct_comm,← EuclideanSpace.inner_eq_star_dotProduct,inner_self_eq_norm_sq_to_K,hv]
    simp
  rw [outer,Matrix.vecMulVec_mul_vecMulVec,he,one_smul]

lemma admissible {A : Matrix V V ℂ} (ha : A.PosSemidef) (hb : (1-A).PosSemidef)
    (hc : ∀ x, ‖χ x‖ = 1) (Ω : Finset V) :
    AdmissibleKernel (compressed A χ Ω) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    change x ∈ Ω at hx
    simp only [compressed,hx,ite_true,outer_hermitian,outer_sq (hc x),trace_outer,hc]
    norm_num
  · intro x hx
    change x ∉ Ω at hx
    simp [compressed,hx]
  let B := liftMatrix χ Ω
  have he : restricted (compressed A χ Ω) = B * A * Bᴴ := by
    ext ⟨x,a⟩ ⟨y,b⟩
    change (compressed A χ Ω).Γ x.val y.val a b = _
    refine Eq.trans ?_ (lift_formula _ χ Ω x y a b).symm
    have hx : x.val ∈ Ω := x.property
    have hy : y.val ∈ Ω := y.property
    simp [compressed,hx,hy,Matrix.vecMulVec_apply]
  have hp : fibreMatrix (compressed A χ Ω) = B * (1 : Matrix V V ℂ) * Bᴴ := by
    ext ⟨x,a⟩ ⟨y,b⟩
    refine Eq.trans ?_ (lift_formula _ χ Ω x y a b).symm
    have hx : x.val ∈ Ω := x.property
    rw [fibreMatrix,Matrix.of_apply]
    dsimp only
    by_cases h : x = y
    · subst y
      rw [ite_eq_left rfl]
      change (if x.val ∈ Ω then outer (χ x.val) else 0) a b = _
      rw [ite_eq_left hx,Matrix.one_apply_eq,one_mul]
      rfl
    have hn : x.val ≠ y.val := fun hv => h (Subtype.ext hv)
    simp [h,hn]
  change (restricted (compressed A χ Ω)).PosSemidef ∧
    (fibreMatrix (compressed A χ Ω) - restricted (compressed A χ Ω)).PosSemidef
  rw [he,hp]
  have h := hb.mul_mul_conjTranspose_same B
  rw [Matrix.mul_sub,Matrix.sub_mul] at h
  exact ⟨ha.mul_mul_conjTranspose_same _,h⟩

end Orbital
end HubbardRegion
