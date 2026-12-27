-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Smooth.Density
public import HubbardRegion.Growth.Atlas

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Smooth
open Pieces Ortho
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X]
  {D : Geometry d X} {F G : Field d X j}

variable [TopologicalSpace X] [OpensMeasurableSpace X] [T2Space X] {R : ℝ}
open Growth

omit [OpensMeasurableSpace X] [T2Space X] in
lemma continuous_of_lift {Y : Type} [TopologicalSpace Y] {u : X → Y}
    (h : Atlas D R) (hu : Continuous (u ∘ D.cover)) : Continuous u := by
  obtain ⟨_,hd,_⟩ := h.around 0
  rw [continuous_def]
  intro s ho
  have he : D.cover '' (D.cover ⁻¹' (u ⁻¹' s)) = u ⁻¹' s := by
    ext x
    obtain ⟨y,rfl⟩ := h.onto x
    exact ⟨by rintro ⟨z,hz,he⟩; rw [← he]; exact hz, fun h => ⟨y,h,rfl⟩⟩
  rw [← he]
  exact hd.openMap _ (ho.preimage hu)

omit [OpensMeasurableSpace X] [T2Space X] in
lemma classical_cont (h : Atlas D R) (hf : ClassicalField D F) (i : Fin j) :
    Continuous (F.value i) :=
  continuous_of_lift h (hf i).1.continuous

lemma classical_h1 [IsLocallyFiniteMeasure D.vol] (h : Atlas D R) (hf : ClassicalField D F) :
    SobolevTuple D F := by
  intro i
  obtain ⟨hs,hc,he⟩ := hf i
  refine ⟨(classical_cont h hf i).memLp_of_hasCompactSupport hc,fun a => ⟨?_,?_⟩⟩
  · have hd : Continuous (F.grad i a) := by
      apply continuous_of_lift h
      simp only [Function.comp_def,he]
      exact (hs.continuous_fderiv (by simp)).clm_apply continuous_const
    apply hd.memLp_of_hasCompactSupport
    refine HasCompactSupport.intro hc.isCompact (fun x hx => ?_)
    obtain ⟨y,rfl⟩ := h.onto x
    have hy : y ∉ tsupport (F.value i ∘ D.cover) :=
      fun hy => hx ((tsupport_comp_subset_preimage (F.value i) h.cont) hy)
    rw [he, fderiv_of_notMem_tsupport ℝ hy]
    rfl
  · have hgrad : F.grad i a ∘ D.cover =
        fun x => fderiv ℝ (F.value i ∘ D.cover) x (axis (d := d) a) := funext (he a)
    rw [hgrad]
    exact weakPartial_of_C1 _ (hs.of_le (by simp))

omit [OpensMeasurableSpace X] in
lemma classical_mix (hf : ClassicalField D F) (A : Matrix (Fin j) (Fin j) ℂ) :
    ClassicalField D (corrected A F) := by
  intro i
  have hval : (corrected A F).value i ∘ D.cover =
      fun x => ∑ k, A k i • (F.value k ∘ D.cover) x := rfl
  rw [hval]
  refine ⟨ContDiff.sum (fun k _ => (contDiff_const (c := A k i)).smul (hf k).1), ?_, ?_⟩
  · have hc : IsCompact (⋃ k, tsupport (F.value k)) := isCompact_iUnion fun k => (hf k).2.1
    apply HasCompactSupport.intro hc
    intro y hy
    have hz (k) : F.value k y = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hy (Set.mem_iUnion.mpr ⟨k,h⟩))
    simp [corrected,mix,hz]
  · intro a x
    have hd (k) := ((hf k).1.differentiable (by simp) x).hasFDerivAt.const_smul (A k i)
    change _ = fderiv ℝ (fun y => ∑ k, (A k i • (F.value k ∘ D.cover)) y) x (axis (d := d) a)
    rw [(HasFDerivAt.fun_sum (fun k _ => hd k)).fderiv]
    simp only [corrected,mix,sum_apply,smul_apply]
    exact Finset.sum_congr rfl fun k _ => congrArg (fun v => A k i • v) ((hf k).2.2 a x)

end Smooth

end HubbardRegion
