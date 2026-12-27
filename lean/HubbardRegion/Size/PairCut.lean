-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.Localizer

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Size
open Growth
variable {d : Dim} {j N : ℕ} {X : Type} [MeasurableSpace X] [TopologicalSpace X]
  [OpensMeasurableSpace X] [T2Space X] {D : Geometry d X} {G : Field d X j}
  {A : Set X} {R r s t : ℝ} {p : Space d}

open Variation Ortho Contact Radial HubbardSurface.Sec1
variable {Λ K V C c : ℝ} {u : X → ℝ}

open Closure
variable {U : Set (Space d)} {χ : X → ℝ} {dχ : Fin d.toNat → X → ℝ} {φ : Space d → ℝ}

open HubbardSurface
open scoped ComplexOrder
variable {c' C' μ : ℝ}

variable {η : X → ℝ} {dη : Fin d.toNat → X → ℝ}
lemma descend_bump (h : Atlas D R) (hr : r ≤ R) (hs : s ≤ r)
    (hφ : InteriorTest (Metric.ball p r) φ) (h₀ : ∀ x, φ x ∈ Set.Icc 0 1)
    (h₁ : ∀ x ∈ Metric.ball p s, φ x = 1)
    (hK : ∀ x k, ‖fderiv ℝ φ x (axis (d := d) k)‖ ≤ K) :
    ∃ χ dχ, Localizer D p r s K χ dχ ∧
      ∀ x ∈ Metric.ball p r, χ (D.cover x) = φ x := by
  obtain ⟨U,hd,hh⟩ := h.around p
  have hu := (Metric.ball_subset_ball hr).trans hh
  obtain ⟨ψ,dψ,hm,hsec,he⟩ := lower_cut h hd hr hu hφ
  refine ⟨ψ,dψ,⟨hm,?_,?_,?_,?_,fun _ hf => copy_weight h hd hu hφ hm he hf⟩,
    fun x hx => (he x (hu hx)).1⟩
  · intro x
    obtain ⟨y,_,hy,_⟩ := hsec x
    rw [hy]
    exact h₀ _
  · rintro _ ⟨y,hy,rfl⟩
    exact (he _ (hu (Metric.ball_subset_ball hs hy))).1.trans (h₁ y hy)
  · intro x hx
    obtain ⟨y,hy,hv,hg⟩ := hsec x
    have hn : y ∉ tsupport φ := fun hz => hx ⟨y,hφ.2.2 hz,hy⟩
    exact ⟨hv.trans (image_eq_zero_of_notMem_tsupport hn),
      fun i => (hg i).trans (by simp [partialχ,fderiv_of_notMem_tsupport ℝ hn])⟩
  intro k x
  obtain ⟨y,_,_,hy⟩ := hsec x
  rw [hy]
  exact hK _ _

structure PairCut (D : Geometry d X) (p : Space d) (r s K : ℝ)
    (χ : X → ℝ) (dχ : Fin d.toNat → X → ℝ) (η : X → ℝ) (dη : Fin d.toNat → X → ℝ) : Prop where
  left : Localizer D p r s K χ dχ
  right : Localizer D p r s K η dη
  partition : ∀ x, χ x ^ 2 + (1-η x)^2 = 1

lemma pair_cut (h : Atlas D R) (hr : r ≤ R) (hs : s ≤ r)
    (hφ : InteriorTest (Metric.ball p r) φ) (h₀ : ∀ x, φ x ∈ Set.Icc 0 1)
    (h₁ : ∀ x ∈ Metric.ball p s, φ x = 1)
    (hK : ∀ x k, ‖fderiv ℝ φ x (axis (d := d) k)‖ ≤ K) :
    ∃ χ dχ η dη, PairCut D p r s (Real.pi/2*K) χ dχ η dη := by
  let θ := fun x => Real.pi/2*φ x
  let f := fun x => Real.sin (θ x)
  let g := fun x => 1 - Real.cos (θ x)
  have hp : 0 < Real.pi/2 := by positivity
  have ht : ContDiff ℝ ∞ θ := contDiff_const.mul hφ.1
  have hd (x) := ht.differentiable (by simp) x
  have hθ (x) : θ x ∈ Set.Icc 0 (Real.pi/2) :=
    ⟨mul_nonneg hp.le (h₀ x).1,mul_le_of_le_one_right hp.le (h₀ x).2⟩
  have hb (x k) : ‖fderiv ℝ θ x (axis (d := d) k)‖ ≤ Real.pi/2*K := by
    unfold θ
    rw [fderiv_const_mul (hφ.1.differentiable (by simp) x),smul_apply,norm_smul,
      Real.norm_eq_abs,abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left (hK x k) hp.le
  have hf : InteriorTest (Metric.ball p r) f := by
    have hh : tsupport f ⊆ tsupport φ := closure_minimal (fun x hx =>
      Classical.byContradiction fun hn => hx (by simp [f,θ,image_eq_zero_of_notMem_tsupport hn]))
      (isClosed_tsupport _)
    exact ⟨ht.sin,hφ.2.1.isCompact.of_isClosed_subset (isClosed_tsupport _) hh,hh.trans hφ.2.2⟩
  have hg : InteriorTest (Metric.ball p r) g := by
    have hh : tsupport g ⊆ tsupport φ := closure_minimal (fun x hx =>
      Classical.byContradiction fun hn => hx (by simp [g,θ,image_eq_zero_of_notMem_tsupport hn]))
      (isClosed_tsupport _)
    exact ⟨contDiff_const.sub ht.cos,hφ.2.1.isCompact.of_isClosed_subset (isClosed_tsupport _) hh,
      hh.trans hφ.2.2⟩
  have hfr (x) : f x ∈ Set.Icc 0 1 := ⟨Real.sin_nonneg_of_nonneg_of_le_pi (hθ x).1
    (by linarith [(hθ x).2]),Real.sin_le_one _⟩
  have hgr (x) : g x ∈ Set.Icc 0 1 := ⟨sub_nonneg.mpr (Real.cos_le_one _),
    sub_le_self _ (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [(hθ x).1]) (hθ x).2)⟩
  have hdf (x k) : ‖fderiv ℝ f x (axis (d := d) k)‖ ≤ Real.pi/2*K := by
    unfold f
    rw [fderiv_sin (hd x),smul_apply,norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)).trans (hb x k)
  have hdg (x k) : ‖fderiv ℝ g x (axis (d := d) k)‖ ≤ Real.pi/2*K := by
    unfold g
    rw [fderiv_const_sub,fderiv_cos (hd x),neg_apply,norm_neg,smul_apply,norm_smul,norm_neg,
      Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)).trans (hb x k)
  obtain ⟨χ,dχ,hχ,he⟩ := descend_bump h hr hs hf hfr
    (fun x hx => by simp [f,θ,h₁ x hx]) hdf
  obtain ⟨η,dη,hη,hv⟩ := descend_bump h hr hs hg hgr
    (fun x hx => by simp [g,θ,h₁ x hx]) hdg
  refine ⟨χ,dχ,η,dη,hχ,hη,fun x => ?_⟩
  by_cases hx : x ∈ localBall D p r
  · obtain ⟨z,hz,rfl⟩ := hx
    rw [he _ hz,hv _ hz]
    simpa [f,g] using Real.sin_sq_add_cos_sq (θ z)
  simp [(hχ.outer _ hx).1,(hη.outer _ hx).1]

end Size

end HubbardRegion
