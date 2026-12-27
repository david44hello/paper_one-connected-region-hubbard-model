-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Smooth.Patch
public import HubbardRegion.Smooth.Energy

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Smooth
open Pieces Ortho
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X]
  {D : Geometry d X} {F G : Field d X j}

open Growth
open scoped Matrix.Norms.L2Operator

lemma corrected_fixed (n : Direction) (A : Matrix (Fin j) (Fin j) ℂ) (v : Fibre j)
    (hv : ∀ i, pauliProject n (v i) = v i) (i : Fin j) :
    pauliProject n (mix A v i) = mix A v i := by
  simp only [pauli_mix,hv]

variable [PseudoMetricSpace X] [OpensMeasurableSpace X] [T2Space X]
  [IsLocallyFiniteMeasure D.vol] {R : ℝ}

theorem correct_trial [NeZero j] (h : Atlas D R) {t : ℝ} (ht : 0 < t)
    (hf : ClassicalField D F) (hn : AEMeasurable (texture F) D.vol)
    (hg : ‖gram D (projected F t) - 1‖ ≤ 1/2) :
    ∃ G : Field d X j, Bornology.IsBounded (patch F t) ∧
      SmoothTexture D (patch F t) (texture F) G ∧
      trialCost D (patch F t) (texture F) G ≤
        (1 + 2*‖gram D (projected F t) - 1‖) *
          expense D (patch F t) (texture F) (projected F t) +
        exchangeDensity d.toNat * D.vol.real (patch F t) := by
  have hc := projected_classical h hf ht
  have hs := classical_h1 h hc
  obtain ⟨A,hA,_,hbound⟩ := correction (gram_pos hs) hg
  obtain ⟨K,hK,hsub⟩ := patch_bounded hf t
  have hopen := patch_open h hf ht
  have hu : ∀ x ∈ patch F t, ‖texture F x‖ = 1 := fun _ hx => patch_unit hx
  have hm := classical_mix hc A
  refine ⟨corrected A (projected F t),hK.isBounded.subset hsub,
    ⟨hopen,(measure_mono hsub |>.trans_lt hK.measure_lt_top).ne,
      texture_smooth hf t,hu,(corrected_gram hs A).trans hA,fun i =>
      ⟨(hm i).1,(hm i).2.1,mixed_support (patch_support h hf ht) A i,(hm i).2.2,
        fun x hx => corrected_fixed _ A (fun k => (projected F t).value k x)
          (patch_fixed hx) i⟩⟩,?_⟩
  rw [trial_eq hn hopen.measurableSet hu (corrected_h1 hs A)]
  refine add_le_add_left ((corrected_expense hn hopen.measurableSet hu hs A).trans
    (mul_le_mul_of_nonneg_right hbound ?_)) _
  exact integral_nonneg fun _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => term_pos _ _ _

end Smooth

end HubbardRegion
