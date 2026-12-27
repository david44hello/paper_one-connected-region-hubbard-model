-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Smooth.Classical
public import HubbardRegion.Smooth.Project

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

variable {t : ℝ}
omit [T2Space X] [OpensMeasurableSpace X] in
lemma score_cont (h : Atlas D R) (hf : ClassicalField D F) (ht : 0 < t) :
    Continuous (fun x => score (t,values F x)) := by
  have hv : Continuous (values F) := continuous_of_lift h (values_smooth hf).continuous
  have he : Continuous (fun x => (t, values F x)) := continuous_const.prodMk hv
  exact continuous_iff_continuousAt.mpr fun x =>
    (score_smooth (not_origin (values F x) ht)).continuousAt.comp (f := fun y => (t, values F y)) (he.continuousAt (x := x))

omit [T2Space X] [OpensMeasurableSpace X] in
lemma patch_open (h : Atlas D R) (hf : ClassicalField D F) (ht : 0 < t) :
    IsOpen (patch F t) := isOpen_lt continuous_const (score_cont h hf ht)

omit [T2Space X] [OpensMeasurableSpace X] in
lemma patch_bounded (hf : ClassicalField D F) (t : ℝ) :
    ∃ K, IsCompact K ∧ patch F t ⊆ K := by
  refine ⟨⋃ i, tsupport (F.value i),isCompact_iUnion (fun i => (hf i).2.1),?_⟩
  intro x hx
  by_contra hn
  have hz (i) : F.value i x = 0 := image_eq_zero_of_notMem_tsupport
    (fun hi => hn (Set.mem_iUnion.mpr ⟨i,hi⟩))
  have hl := good_mass (p := (t,values F x)) hx
  simp only [values,mass,hz,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    Finset.sum_const_zero] at hl
  exact (sq_nonneg t).not_gt hl

omit [T2Space X] [OpensMeasurableSpace X] in
lemma patch_support (h : Atlas D R) (hf : ClassicalField D F) (ht : 0 < t) (i : Fin j) :
    tsupport ((projected F t).value i) ⊆ patch F t := by
  let S := {x | 1/2 ≤ score (t,values F x)}
  have hs : IsClosed S := isClosed_le continuous_const (score_cont h hf ht)
  have hsub : Function.support ((projected F t).value i) ⊆ S := by
    intro x hx
    by_contra hn
    have hl : score (t,values F x) ≤ 1/2 := le_of_not_ge hn
    exact hx (congrFun (retract_off hl) i)
  refine (closure_minimal hsub hs).trans (fun x hx => ?_)
  exact lt_of_lt_of_le (by norm_num : (1:ℝ)/4 < 1/2) hx

omit [T2Space X] [OpensMeasurableSpace X] in
lemma projected_classical (h : Atlas D R) (hf : ClassicalField D F) (ht : 0 < t) :
    ClassicalField D (projected F t) := by
  intro i
  obtain ⟨K,hK,hs⟩ := patch_bounded hf t
  exact ⟨(projected_lift ht hf i).1,hK.of_isClosed_subset (isClosed_tsupport _)
    ((patch_support h hf ht i).trans hs),(projected_lift ht hf i).2⟩

omit [T2Space X] [OpensMeasurableSpace X] [MeasurableSpace X] in
lemma mixed_support {O : Set X} (h : ∀ i, tsupport (F.value i) ⊆ O)
    (A : Matrix (Fin j) (Fin j) ℂ) (i : Fin j) :
    tsupport ((corrected A F).value i) ⊆ O := by
  have hc : IsClosed (⋃ k, tsupport (F.value k)) := isClosed_iUnion_of_finite
    (fun _ => isClosed_tsupport _)
  refine (closure_minimal ?_ hc).trans (Set.iUnion_subset h)
  intro x hx
  by_contra hn
  have hz (k) : F.value k x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hh => hn (Set.mem_iUnion.mpr ⟨k,hh⟩))
  exact hx (by simp [corrected,mix,hz])

end Smooth

end HubbardRegion
