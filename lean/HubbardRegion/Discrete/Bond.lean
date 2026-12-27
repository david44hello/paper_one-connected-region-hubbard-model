-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Compactness

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Discrete
open scoped Matrix ComplexConjugate ComplexOrder
variable {V : Type} {K : Kernel V} {d : Dim} {m j : ℕ} {p : Fin m → ℝ}
  {u : Fin m → V → Spinor} {a : ℝ}

structure Resolution (K : Kernel V) (p : Fin m → ℝ) (u : Fin m → V → Spinor) : Prop where
  weights : ∀ i, p i ∈ Set.Ioc (0:ℝ) 1
  off : ∀ i x, x ∉ K.sites → u i x = 0
  ortho : ∀ i k, (∑ x ∈ K.sites, ⟪u i x,u k x⟫_ℂ) = if i = k then 1 else 0
  aligned : ∀ i x, (K.P x).mulVec (u i x).ofLp = (u i x).ofLp
  kernel : ∀ x y a b, K.Γ x y a b = ∑ i, (p i : ℂ) * u i x a * conj (u i y b)

def outer (v : Spinor) : SpinMatrix := Matrix.vecMulVec v.ofLp (star v.ofLp)

def act (P : SpinMatrix) (v : Spinor) : Spinor := WithLp.toLp 2 (P.mulVec v.ofLp)

def endpoint (P : SpinMatrix) (a : ℝ) (v : Spinor) :=
  a * ‖v‖^2 + (1-a) * ‖act P v‖^2

def edge (P Q : SpinMatrix) (a : ℝ) (v : Spinor) :=
  (endpoint P a v + endpoint Q a v) / 2

def Projection (P : SpinMatrix) : Prop := P.IsHermitian ∧ P * P = P

lemma projection_at (h : AdmissibleKernel K) (x : V) : Projection (K.P x) := by
  by_cases hx : x ∈ K.sites
  · exact ⟨(h.1 x hx).1,(h.1 x hx).2.1⟩
  rw [(h.2.1 x hx).1]
  exact ⟨Matrix.isHermitian_zero,zero_mul _⟩

lemma trace_outer (v : Spinor) : (outer v).trace = (‖v‖^2 : ℝ) := by
  rw [outer,Matrix.trace_vecMulVec,← EuclideanSpace.inner_eq_star_dotProduct,
    inner_self_eq_norm_sq_to_K]
  simp

lemma trace_projected {P : SpinMatrix} (h : Projection P) (v : Spinor) :
    (P * outer v).trace = (‖act P v‖^2 : ℝ) := by
  have he : P * outer v * P = outer (act P v) := by
    rw [outer,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,outer]
    change _ = Matrix.vecMulVec (P *ᵥ v.ofLp) (star (P *ᵥ v.ofLp))
    rw [Matrix.star_mulVec,h.1.eq]
  rw [← trace_outer,← he,Matrix.trace_mul_comm (P * outer v),← mul_assoc,h.2]

lemma edge_trace {P Q : SpinMatrix} (hp : Projection P) (hq : Projection Q)
    (a : ℝ) (v : Spinor) :
    ((((a : ℂ) • (1 : SpinMatrix) + (((1-a)/2 : ℝ) : ℂ) • (P + Q)) * outer v).trace).re =
      edge P Q a v := by
  rw [add_mul,smul_mul_assoc,one_mul,smul_mul_assoc,add_mul,
    Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_add,
    trace_outer,trace_projected hp,trace_projected hq]
  simp only [edge,endpoint,smul_eq_mul,Complex.add_re,Complex.add_im,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

lemma Resolution.diagonal (h : Resolution K p u) (x : V) :
    (K.Γ x x).trace.re = ∑ i, p i * ‖u i x‖^2 := by
  have he : K.Γ x x = ∑ i, (p i : ℂ) • outer (u i x) := by
    ext a b
    simp [h.kernel,Matrix.sum_apply,outer,Matrix.vecMulVec_apply,mul_assoc]
  simp [he,Matrix.trace_sum,trace_outer,Complex.re_sum,-Complex.ofReal_pow]

lemma Resolution.count (h : Resolution K p u) : particleCount K = ∑ i, p i := by
  simp only [particleCount,h.diagonal]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := congrArg Complex.re (h.ortho i i)
  simp [Complex.re_sum,inner_self_eq_norm_sq_to_K,← Complex.ofReal_pow] at hi
  rw [← Finset.mul_sum,hi,mul_one]

lemma Resolution.difference (h : Resolution K p u) (x y : V) :
    K.Γ x x + K.Γ y y - K.Γ x y - K.Γ y x =
      ∑ i, (p i : ℂ) • outer (u i y - u i x) := by
  ext a b
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,h.kernel,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    simp [outer,Matrix.vecMulVec_apply]
    ring

lemma Resolution.bond (h : Resolution K p u) (hk : AdmissibleKernel K)
    (a : ℝ) (x y : V) :
    bondContribution K a x y = ∑ i, p i * edge (K.P x) (K.P y) a (u i y - u i x) := by
  simp only [bondContribution,h.difference,Finset.mul_sum,Matrix.trace_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm,Matrix.trace_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    edge_trace (projection_at hk x) (projection_at hk y)]

end Discrete

end HubbardRegion
