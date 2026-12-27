-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Touch.Patch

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

lemma pick_cut (d : Dim) : ∃ φ : Space d → ℝ, InteriorTest (unitBall d) φ ∧
    ∀ x, bump x = 0 ∨ φ x = 1 := by
  obtain ⟨_,_,hb⟩ := ball_bump d
  obtain ⟨φ,hφ,hc,ht,_,hφ',_⟩ := hb 0 1 one_pos
  refine ⟨φ,⟨hφ,hc,ht⟩,fun x => or_iff_not_imp_left.mpr fun hx => ?_⟩
  exact hφ' x ((bump_test d).2.2 (subset_tsupport _ hx))

variable [TopologicalSpace X] [OpensMeasurableSpace X] [T2Space X]
    [IsLocallyFiniteMeasure D.vol]

lemma spike_h1 (hd : Atlas D R) (hb : Multiplier D b db) (i : Fin j) (y : Spinor) :
    SobolevTuple D (spike i y b db) := by
  apply classical_h1 hd
  intro k
  by_cases h : k = i
  · simp only [spike,h,ite_true]
    refine ⟨hb.smooth.smul contDiff_const,hb.compact.smul_right,fun a x => ?_⟩
    have he := ((hb.smooth.differentiable (by simp) x).hasFDerivAt.smul_const y).fderiv
    change db a (D.cover x) • y =
      fderiv ℝ (fun z => (b ∘ D.cover) z • y) x (axis (d := d) a)
    rw [he,hb.derivative]
    rfl
  · simp [spike,h,Function.comp_def]
    exact ⟨contDiff_const,HasCompactSupport.intro isCompact_empty (fun _ _ => rfl)⟩

omit [OpensMeasurableSpace X] [IsLocallyFiniteMeasure D.vol] [T2Space X] in
lemma patch_inside (hτ : Patch D r φ τ dτ) (hb : Patch D r bump b db) (hr : 0 < r)
    (hφ : ∀ x, bump x = 0 ∨ φ x = 1) (z : X) : b z = 0 ∨ τ z = 1 := by
  by_cases hz : z ∈ localBall D 0 r
  · obtain ⟨x,hx,rfl⟩ := hz
    have hl := (hτ.inside _ (unscale hr hx)).1
    have hm := (hb.inside _ (unscale hr hx)).1
    rw [smul_inv_smul₀ hr.ne'] at hl hm
    rw [hl,hm]
    exact hφ _
  · exact Or.inl (hb.outside z hz).1

omit [OpensMeasurableSpace X] [IsLocallyFiniteMeasure D.vol] [T2Space X] in
lemma patch_away (hτ : Patch D r φ τ dτ) (hb : Patch D r bump b db)
    {z : X} (hz : z ∉ localBall D 0 r) :
    Matches (modify F χ i y τ dτ b db) F z z := by
  have he := hτ.outside z hz
  have hh := hb.outside z hz
  simp [Matches,modify,adjust,plus,weighted,spike,he.1,he.2,hh.1,hh.2]

omit [OpensMeasurableSpace X] [IsLocallyFiniteMeasure D.vol] [T2Space X] in
lemma patch_at (hτ : Patch D r φ τ dτ) (hb : Patch D r bump b db) (hr : 0 < r)
    (F : Field d X j) (χ : Spinor) (i : Fin j) (y : Spinor) (x : Space d) (hx : x ∈ unitBall d) :
    Matches (blowUp D (modify F χ i (r • y) τ dτ b db) 0 r)
      (edit (blowUp D F 0 r) χ i y φ) x x := by
  have ht := hτ.inside x hx
  have he := hb.inside x hx
  let L := onto χ - 1
  have hm (z : Spinor) (s : ℝ) : r⁻¹ • s • L z = s • L (r⁻¹ • z) := by
    rw [real_map,smul_comm]
  have hh (s : ℝ) : (r⁻¹ * s) • r • y = s • y := by
    rw [mul_smul,smul_comm s,inv_smul_smul₀ hr.ne']
  have ha (s : ℝ) (z : Spinor) : (r⁻¹ * s) • L z = s • L (r⁻¹ • z) := by
    rw [mul_smul,hm]
  unfold L at hm ha
  constructor
  · intro k
    by_cases hk : k = i <;>
      simp only [blowUp,modify,adjust,edit,plus,weighted,spike,transform,Function.comp_apply,
        zero_add,ht.1,he.1,hk,ite_true,ite_false,smul_add,hm,smul_zero,
        show r⁻¹ • bump x • r • y = bump x • y by rw [← mul_smul,hh]]
  · intro k a
    by_cases hk : k = i <;>
      simp only [blowUp,modify,adjust,edit,plus,weighted,spike,transform,Function.comp_apply,
        zero_add,ht.1,ht.2,he.2,hk,ite_true,ite_false,hh,ha]

end Touch

end HubbardRegion
