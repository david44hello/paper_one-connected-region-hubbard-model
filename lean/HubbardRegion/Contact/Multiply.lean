-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Contact.Comparison
public import HubbardRegion.Growth.Product
public import HubbardRegion.Growth.Descend
public import HubbardRegion.Contact.RampEnergy

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Contact
open Closure Ortho
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X] {D : Geometry d X}
  {F : Field d X j}

open Growth Variation
variable {R r : ℝ} {U : Set (Space d)} {u : X → ℝ}
  {du : Fin d.toNat → X → ℝ} {φ : Space d → ℝ}

variable [TopologicalSpace X] [OpensMeasurableSpace X] [T2Space X]

structure Multiplier (D : Geometry d X) (u : X → ℝ) (du : Fin d.toNat → X → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ (u ∘ D.cover)
  derivative : ∀ k x, du k (D.cover x) = fderiv ℝ (u ∘ D.cover) x (axis (d := d) k)
  compact : HasCompactSupport u

omit [OpensMeasurableSpace X] [T2Space X] in
lemma Multiplier.squared (h : Multiplier D u du) :
    Multiplier D (fun y => u y ^ 2) (fun k y => 2 * u y * du k y) := by
  refine ⟨h.smooth.pow 2,fun k x => ?_,h.compact.comp_left (g := fun t : ℝ => t^2) (by simp)⟩
  have hd := h.smooth.differentiable (by simp) x
  change 2 * (u ∘ D.cover) x * du k (D.cover x) =
    fderiv ℝ (fun y => (u ∘ D.cover) y ^ 2) x (axis (d := d) k)
  simp only [pow_two,h.derivative,fderiv_fun_mul hd hd,add_apply,smul_apply,smul_eq_mul]
  ring

omit [OpensMeasurableSpace X] in
lemma Multiplier.grad_compact (h : Multiplier D u du) (hd : Atlas D R) (k : Fin d.toNat) :
    HasCompactSupport (du k) := by
  refine HasCompactSupport.intro h.compact.isCompact (fun y hy => ?_)
  obtain ⟨x,rfl⟩ := hd.onto y
  have hx : x ∉ tsupport (u ∘ D.cover) :=
    fun hx => hy (tsupport_comp_subset_preimage u hd.cont hx)
  rw [h.derivative,fderiv_of_notMem_tsupport ℝ hx]
  rfl

omit [OpensMeasurableSpace X] [T2Space X] in
lemma Multiplier.grad_cont (h : Multiplier D u du) (hd : Atlas D R) (k : Fin d.toNat) :
    Continuous (du k) := by
  apply hd.down_cont
  simp only [Function.comp_def,h.derivative]
  exact (h.smooth.continuous_fderiv (by simp)).clm_apply continuous_const

lemma Multiplier.mul (h : Multiplier D u du) (hd : Atlas D R) (hf : SobolevTuple D F) :
    SobolevTuple D (weighted F u du) :=
  smooth_weight hf ((hd.down_cont h.smooth.continuous).memLp_top_of_hasCompactSupport h.compact _)
    (fun k => (h.grad_cont hd k).memLp_top_of_hasCompactSupport (h.grad_compact hd k) _)
    h.smooth h.derivative

lemma Multiplier.int (h : Multiplier D u du) (hd : Atlas D R) (hf : SobolevTuple D F) :
    Integrable (fun x => gradientSq (d := d) du x * density F x) D.vol := by
  have hm (k) : MemLp (fun x => du k x ^ 2) ∞ D.vol := by
    have hv : MemLp (du k) ∞ D.vol := (h.grad_cont hd k).memLp_top_of_hasCompactSupport
      (h.grad_compact hd k) D.vol
    simp only [pow_two]
    exact hv.mul hv
  have hg : MemLp (gradientSq (d := d) du) ∞ D.vol :=
    memLp_finsetSum _ fun k _ => hm k
  exact (density_integrable hf).mul_of_top_right hg

theorem Multiplier.cut_bound [NeZero j] {Λ : ℝ} (h : Multiplier D u du)
    (hd : Atlas D R) (hf : MinimalInside D F Λ) :
    kinetic D (weighted F u du) ≤ Λ * (∫ x, density (weighted F u du) x ∂D.vol) +
      ∫ x, gradientSq (d := d) du x * density F x ∂D.vol := by
  have hc := hd.down_cont h.smooth.continuous
  obtain ⟨C,hC⟩ := (show Continuous (fun y => u y ^ 2) from hc.pow 2).bddAbove_range_of_hasCompactSupport h.squared.compact
  exact localized_energy (C := C) hf (h.mul hd hf.1.1.1) (h.squared.mul hd hf.1.1.1)
    hc.aemeasurable (fun x => hC (Set.mem_range_self x)) (h.int hd hf.1.1.1)

end Contact

end HubbardRegion
