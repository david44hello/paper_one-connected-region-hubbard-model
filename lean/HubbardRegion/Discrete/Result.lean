-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Discrete.Assembly

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Discrete

lemma in_cube (d : Dim) (M : ℝ) (R : ℕ → ℝ) (K : ℕ → Kernel (Lattice d))
    (hR : ∀ n, 0 < R n) (ht : Tendsto R atTop atTop)
    (hK : ∀ n, ∀ z ∈ (K n).sites, ∀ i, (z i : ℝ) ∈ Set.Icc 0 (M * R n)) :
    ∃ B : Set (Space d), IsCompact B ∧ ∀ n, occupied (K n) (locate d (R n)) ⊆ B := by
  obtain ⟨C,hC⟩ := (tendsto_inv_atTop_zero.comp ht).bddAbove_range
  let S : Set (Fin d.toNat → ℝ) := Set.univ.pi fun _ => Set.Icc 0 (M+C)
  have hS : IsCompact S := isCompact_univ_pi fun _ => isCompact_Icc
  refine ⟨WithLp.toLp 2 '' S,hS.image (PiLp.continuous_toLp 2 _),fun n x hx => ?_⟩
  refine ⟨x.ofLp,fun i _ => ?_,by simp⟩
  have hz : (⌊R n * x i⌋ : ℝ) ∈ Set.Icc 0 (M * R n) := hK n _ hx i
  have hb : (R n)⁻¹ ≤ C := hC ⟨n,rfl⟩
  constructor
  · exact nonneg_of_mul_nonneg_right (hz.1.trans (Int.floor_le _)) (hR n)
  rw [← mul_le_mul_iff_right₀ (hR n)]
  have hc : 1 ≤ C * R n := by rwa [← div_le_iff₀ (hR n),one_div]
  linarith only [hc,hz.2,Int.lt_floor_add_one (R n * x i)]

lemma setting_whole (d : Dim) {B : Set (Space d)} (hB : IsCompact B) :
    Setting (whole d) B :=
  ⟨⟨1,one_pos,Growth.whole_atlas d⟩,fun _ _ => rfl,test_whole d,norm_rule_whole d 1,
    hB.measurableSet,(show volume B ≠ ⊤ from hB.measure_lt_top.ne)⟩

lemma setting_periodic (d : Dim) (l : Period) : Setting (periodic d l) Set.univ :=
  ⟨⟨_,lt_min one_pos (div_pos l.property (by norm_num)),Growth.torus_atlas d l⟩,fun _ _ => rfl,
    test_periodic d l,Variation.norm_rule_periodic d l 1,MeasurableSet.univ,
      by rw [volume_periodic]; finiteness⟩

end Discrete

open Discrete

/-- Lemma 5.1 on the lattice and on tori. The finite selection uses the mass
outside the limiting positive set as a penalty before taking limits. -/
theorem lemma_5_1 (d : Dim) (j : ℕ) : KernelCompactness d j := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  constructor
  · intro M R K _ hR ht hK
    obtain ⟨B,hB,hb⟩ := in_cube d M R K hR ht hK
    let : (whole d).vol.IsAddRightInvariant := by change (volume : Measure (Space d)).IsAddRightInvariant; infer_instance
    let : SFinite (whole d).vol := by change SFinite (volume : Measure (Space d)); infer_instance
    let : SecondCountableTopology (Lp Spinor 2 (whole d).vol) := by
      change SecondCountableTopology (Lp Spinor 2 (volume : Measure (Space d)))
      infer_instance
    exact mesh_compact (setting_whole d hB) (fun i => mesh_whole d (hR i)) hb
  intro l t _ R K
  let : (periodic d l).vol.IsAddRightInvariant := by unfold periodic; dsimp; infer_instance
  let : IsFiniteMeasure (periodic d l).vol :=
    ⟨by rw [volume_periodic]; exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top⟩
  let : (periodic d l).vol.WeaklyRegular := by
    change (volume : Measure (Torus d l)).WeaklyRegular
    infer_instance
  let : SecondCountableTopology (Lp Spinor 2 (periodic d l).vol) := by
    change SecondCountableTopology (Lp Spinor 2 (volume : Measure (Torus d l)))
    infer_instance
  exact mesh_compact (setting_periodic d l) (fun i => mesh_periodic d l (t i).L)
    (fun _ => Set.subset_univ _)

end HubbardRegion
