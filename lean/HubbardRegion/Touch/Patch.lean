-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Touch.Edit

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Touch
open Growth Closure Ortho
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X]
  {D : Geometry d X} {F G : Field d X j} {A B : Set X} {p v : Space d} {R : ℝ}

open Contact Smooth
variable {ν : Space d} {r : ℝ} {s : ℕ → ℝ} {u w : Fin j → Spinor} {χ : Spinor}

open Variation
variable {i : Fin j} {y : Spinor} {τ b : X → ℝ} {dτ db : Fin d.toNat → X → ℝ} {φ : Space d → ℝ}

lemma scaled_mem (hr : 0 < r) (x : Space d) :
    r • x ∈ Metric.ball 0 r ↔ x ∈ unitBall d := by
  rw [unitBall,Metric.mem_ball,Metric.mem_ball,dist_zero_right,dist_zero_right,norm_smul,
    Real.norm_eq_abs,abs_of_pos hr]
  exact ⟨fun h => (mul_lt_mul_iff_right₀ hr).mp (by simpa using h),
    mul_lt_of_lt_one_right hr⟩

lemma unscale (hr : 0 < r) {x : Space d} (hx : x ∈ Metric.ball 0 r) :
    r⁻¹ • x ∈ unitBall d := (scaled_mem hr _).mp (by rwa [smul_inv_smul₀ hr.ne'])

variable [TopologicalSpace X] [T2Space X]

structure Patch (D : Geometry d X) (r : ℝ) (φ : Space d → ℝ) (u : X → ℝ)
    (du : Fin d.toNat → X → ℝ) : Prop extends Multiplier D u du where
  inside : ∀ x ∈ unitBall d, u (D.cover (r • x)) = φ x ∧
    ∀ a, du a (D.cover (r • x)) = r⁻¹ * partialχ φ a x
  outside : ∀ z ∉ localBall D 0 r, u z = 0 ∧ ∀ a, du a z = 0

lemma patch_of_test (hd : Atlas D R) (hr : 0 < r) (hr' : r ≤ R)
    (hp : InteriorTest (unitBall d) φ) :
    ∃ u du, Patch D r φ u du := by
  let e : Space d ≃ₜ Space d := Homeomorph.smulOfNeZero (r⁻¹) (inv_ne_zero hr.ne')
  have hc : HasCompactSupport (rescale φ r) := hp.2.1.comp_homeomorph e
  have ht : tsupport (rescale φ r) ⊆ Metric.ball 0 r := by
    intro x hx
    have h : r⁻¹ • x ∈ unitBall d :=
      hp.2.2 (tsupport_comp_subset_preimage φ e.continuous hx)
    simpa only [smul_inv_smul₀ hr.ne'] using (scaled_mem hr _).mpr h
  obtain ⟨σ,hσ,hm,hs,hder⟩ := hd.descend hr' (rescale_smooth hp.1 r) hc ht
  let u := rescale φ r ∘ σ
  let du := fun a z => partialχ (rescale φ r) a (σ z)
  have hsupp : HasCompactSupport u := HasCompactSupport.intro (hc.isCompact.image hd.cont)
    (fun z hz => image_eq_zero_of_notMem_tsupport (f := rescale φ r) (x := σ z)
      (fun hy => hz ⟨_,hy,hσ _⟩))
  refine ⟨u,du,⟨hs,fun a x => congrArg (fun L : Space d →L[ℝ] ℝ =>
    L (axis (d := d) a)) (hder x).symm,hsupp⟩,?_,?_⟩
  · intro x hx
    obtain ⟨_,hu,hb⟩ := hd.around 0
    have hi := hu.inj.mono ((Metric.ball_subset_ball hr').trans hb)
    have hx' := (scaled_mem hr x).mpr hx
    have he' := hi (hm _ ⟨_,hx',rfl⟩) hx' (hσ _)
    simp only [u,du,Function.comp_apply,he',partialχ,rescale_at hp.1]
    simp [rescale,inv_smul_smul₀ hr.ne']
  intro z hz
  have hn : σ z ∉ tsupport (rescale φ r) := fun hy => hz ⟨_,ht hy,hσ _⟩
  simp [u,du,partialχ,image_eq_zero_of_notMem_tsupport hn,fderiv_of_notMem_tsupport ℝ hn]

end Touch

end HubbardRegion
