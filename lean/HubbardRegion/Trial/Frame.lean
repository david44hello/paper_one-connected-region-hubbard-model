-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Trial.Normal

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Trial
open Resistor Discrete
open scoped Matrix.Norms.L2Operator Matrix ComplexOrder
variable {d : Dim} {s : Sample} {j : ℕ} {t : ℕ → Sample} {k : ℕ → ℝ}

variable {X : Type} [MeasurableSpace X] {D : Geometry d X} {O K : Set X}

variable [PseudoMetricSpace X] {n : X → Direction} {G : Field d X j}

structure Frame (n : X → Direction) (G : Field d X j) where
  M : ℝ
  dir : Directions d X
  amp : Fin j → X → ℂ
  nonneg : 0 ≤ M
  bound : ∀ a x, ‖dir.slope a x‖ ≤ M
  base : ∀ i x, amp i x • dir.base x = G.value i x
  normal : ∀ i a x, amp i x • dir.slope a x = normalPart n G i a x

lemma frame_at (h : Texture D O n G) (x : X) (M : ℝ) (hm : 0 ≤ M)
    (lift : x ∈ pack G → ∃ y, D.cover y = x ∧ ‖fderiv ℝ (projOp ∘ n ∘ D.cover) y‖ ≤ M) :
    ∃ (b : Spinor) (s : Fin d.toNat → Spinor) (z : Fin j → ℂ), ‖b‖ = 1 ∧
    (∀ a, ⟪b,s a⟫_ℂ = 0) ∧ (∀ a, ‖s a‖ ≤ M) ∧ (∀ i, z i • b = G.value i x) ∧
    ∀ i a, z i • s a = normalPart n G i a x := by
  by_cases hx : x ∈ pack G
  · obtain ⟨y,rfl,hb⟩ := lift hx
    let H := projOp ∘ n ∘ D.cover
    have hy := h.subset hx
    obtain ⟨b,hu,he⟩ := proj_exists (h.smooth.2.2.2.1 _ hy)
    have hd : DifferentiableAt ℝ H y :=
      (h.operator.contDiffAt (h.opened.mem_nhds hy)).differentiableAt (by simp)
    let z := fun i => ⟪b,G.value i (D.cover y)⟫_ℂ
    have hz (i) : z i • b = G.value i (D.cover y) :=
      (he _).symm.trans ((h.smooth.2.2.2.2.2 i).2.2.2.2 _ hy)
    have hi : ∀ᶠ w in 𝓝 y, ∀ u, H w (H w u) = H w u :=
      Eventually.mono (show ∀ᶠ w in 𝓝 y, D.cover w ∈ O from h.opened.mem_nhds hy) fun _ hw =>
        Smooth.proj_idem _ (h.smooth.2.2.2.1 _ hw)
    refine ⟨b,fun a => fderiv ℝ H y (axis a) b,z,hu,derivative_tangent hd hi hu he,?_,hz,?_⟩
    · intro a
      apply ((fderiv ℝ H y (axis a)).le_opNorm b).trans
      rw [hu,mul_one]
      apply ((fderiv ℝ H y).le_opNorm _).trans
      rw [show ‖axis (d := d) a‖ = 1 by simp [axis],mul_one]
      exact hb
    intro i a
    rw [h.formula hy,← hz]
    exact (derivative_smul hd (fun y => Smooth.proj_smul _) a _ _).symm
  refine ⟨EuclideanSpace.single 0 1,fun _ => 0,fun _ => 0,by simp,by simp,fun _ => by simpa using hm,?_,?_⟩
  · simp [vanish hx]
  simp [h.off hx]

lemma frame_exists [T2Space X] (h : Texture D O n G) (g : Grid D O (pack G) t k) :
    Nonempty (Frame n G) := by
  obtain ⟨W,hW,hw⟩ := g.bounded
  have hc := hW.inter_right (h.compact.isClosed.preimage h.cover)
  have hs : W ∩ D.cover ⁻¹' pack G ⊆ D.cover ⁻¹' O := fun _ hx => h.subset hx.2
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn
    ((h.operator.continuousOn_fderiv_of_isOpen h.opened (by simp)).mono hs)
  have hp := le_max_left (0:ℝ) C
  have hl (x) (hx : x ∈ pack G) : ∃ y, D.cover y = x ∧
      ‖fderiv ℝ (projOp ∘ n ∘ D.cover) y‖ ≤ max 0 C := by
    have ho := h.subset hx
    have hb := hW.isClosed.mem_of_tendsto (g.limit x ho) (hw.mono fun _ he => he x ho)
    exact ⟨_,g.right x ho,(hC (g.center x) ⟨hb,by simpa [g.right x ho] using hx⟩).trans
      (le_max_right _ _)⟩
  choose b s z hu ht hb hz hv using fun x => frame_at h x _ hp (hl x)
  exact ⟨⟨_,⟨b,fun a x => s x a,hu,fun a x => ht x a⟩,fun i x => z x i,hp,fun a x => hb x a,
    fun i x => hz x i,fun i a x => hv x i a⟩⟩

end Trial

end HubbardRegion
