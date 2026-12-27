-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Discrete.Resolve
public import HubbardRegion.Closed.Quadratic

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Discrete
open scoped Matrix ComplexConjugate ComplexOrder
variable {V : Type} {K : Kernel V} {d : Dim} {m j : ℕ} {p : Fin m → ℝ}
  {u : Fin m → V → Spinor} {a : ℝ}

variable {P : SpinMatrix}

lemma act_outer (w v : Spinor) : act (outer w) v = ⟪w,v⟫_ℂ • w := by
  ext k
  simp only [act,outer,WithLp.ofLp_toLp,Matrix.mulVec,dotProduct,Matrix.vecMulVec_apply,
    PiLp.smul_apply,smul_eq_mul,EuclideanSpace.inner_eq_star_dotProduct,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma outer_hermitian (w : Spinor) : (outer w).IsHermitian := by
  ext i j
  simp [outer,Matrix.vecMulVec_apply,mul_comm]

lemma outer_of_aligned (hp : Projection P) (ht : P.trace = 1)
    {w : Spinor} (hw : ‖w‖ = 1) (he : P *ᵥ w.ofLp = w.ofLp) : P = outer w := by
  have hpo : P * outer w = outer w := by rw [outer,Matrix.mul_vecMulVec,he]
  have hop : outer w * P = outer w := by
    simpa only [Matrix.conjTranspose_mul,hp.1.eq,(outer_hermitian w).eq] using
      congrArg Matrix.conjTranspose hpo
  have ho : outer w * outer w = outer w := by
    have h : star w.ofLp ⬝ᵥ w.ofLp = 1 := by
      rw [dotProduct_comm,← EuclideanSpace.inner_eq_star_dotProduct,inner_self_eq_norm_sq_to_K,hw]
      simp
    rw [outer,Matrix.vecMulVec_mul_vecMulVec,h,one_smul]
  have hh : (P - outer w).PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self (P - outer w)
    rwa [Matrix.conjTranspose_sub,hp.1.eq,(outer_hermitian w).eq,sub_mul,mul_sub,mul_sub,
      hp.2,hpo,hop,ho,sub_self,sub_zero] at h
  exact sub_eq_zero.mp (hh.trace_eq_zero_iff.mp (by simp [Matrix.trace_sub,ht,trace_outer,hw]))

theorem fibre_projection (hp : Projection P) (ht : P.trace = 1) :
    ∃ χ : Spinor, ‖χ‖ = 1 ∧ ∀ v : Spinor, act P v = ⟪χ,v⟫_ℂ • χ := by
  have hn : ∃ v, P *ᵥ v ≠ 0 := by
    by_contra! h
    have hz : P = 0 := Matrix.ext_iff_mulVec.mpr fun v => by rw [h,Matrix.zero_mulVec]
    simp [hz] at ht
  obtain ⟨v,hv⟩ := hn
  let u : Spinor := WithLp.toLp 2 (P *ᵥ v)
  have hu : u ≠ 0 := by
    intro hz
    exact hv (congrArg WithLp.ofLp hz)
  let w := ‖u‖⁻¹ • u
  have hw : ‖w‖ = 1 := by
    unfold w
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  have he : P *ᵥ w.ofLp = w.ofLp := by
    simp only [w,u,WithLp.ofLp_smul, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec,hp.2]
  refine ⟨w,hw,fun z => ?_⟩
  rw [outer_of_aligned hp ht hw he,act_outer]

open Ortho Closure

lemma aligned_lines {X : Type} {F : Field d X j} {x : X}
    (hp : Projection P) (ht : P.trace = 1 ∨ P = 0)
    (hf : ∀ i, act P (F.value i x) = F.value i x) :
    (∃ w, LineAt F x w) ∧ (x ∈ phase F → ∀ v, project F x v = act P v) := by
  rcases ht with ht|hz
  · obtain ⟨w,hw,he⟩ := fibre_projection hp ht
    have hl : LineAt F x w := fun i => ⟨_,(hf i).symm.trans (he _)⟩
    exact ⟨⟨w,hl⟩,fun hx v => (projected_unit hx hw hl v).trans (he v).symm⟩
  have h0 (i) : F.value i x = 0 := by simpa [hz,act] using (hf i).symm
  exact ⟨⟨0,fun i => ⟨0,by simp [h0]⟩⟩,fun hx => by simp [phase,density,h0] at hx⟩


lemma act_smul (P : SpinMatrix) (t : ℝ) (v : Spinor) :
    act P (t • v) = t • act P v := by
  change WithLp.toLp 2 (P *ᵥ (t • v.ofLp)) = _
  rw [Matrix.mulVec_smul]
  rfl

lemma endpoint_smul (P : SpinMatrix) (a t : ℝ) (v : Spinor) :
    endpoint P a (t • v) = t^2 * endpoint P a v := by
  simp only [endpoint,act_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

lemma endpoint_dom {X : Type} {F : Field d X j} {x : X} (v : Spinor)
    (hp : Projection P) (ht : P.trace = 1 ∨ P = 0)
    (hf : ∀ i, act P (F.value i x) = F.value i x) (ha : a ≤ alpha d) :
    a / alpha d * Q F x v ≤ endpoint P a v := by
  have hα := alpha_pos d
  by_cases hx : x ∈ phase F
  · have he := (aligned_lines hp ht hf).2 hx
    have hi : project F x (project F x v) = project F x v := by
      simp only [he,act,Matrix.mulVec_mulVec,hp.2]
    have hh := adjoint F x (project F x v) v
    rw [hi,real_inner_self_eq_norm_sq] at hh
    have hsq : ‖v - project F x v‖^2 = ‖v‖^2 - ‖project F x v‖^2 := by
      rw [norm_sub_sq_real,real_inner_comm,hh]
      ring
    rw [Q,hsq,endpoint,← he,div_mul_eq_mul_div,div_le_iff₀ hα]
    linarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg ‖project F x v‖)]
  have hz : project F x v = 0 := by simp [project,zero_off_phase F hx]
  rw [Q,hz,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add,sub_zero,
    ← mul_assoc,div_mul_cancel₀ _ hα.ne']
  exact endpoint_lb P v (ha.trans (alpha_le_one d))

end Discrete

end HubbardRegion
