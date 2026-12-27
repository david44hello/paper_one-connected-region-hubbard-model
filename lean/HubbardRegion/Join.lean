-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Continuum

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

/-! Concatenating tuples living on disjoint closed sets. -/

variable {d : Dim} {j k : ℕ} {X : Type}

def join (F : Field d X j) (G : Field d X k) : Field d X (j+k) where
  value := Fin.append F.value G.value
  grad := Fin.append F.grad G.grad

lemma join_density (F : Field d X j) (G : Field d X k) (x : X) :
    density (join F G) x = density F x + density G x := by
  simp only [density, Fin.sum_univ_add, join, Fin.append_left, Fin.append_right]

lemma zero_off_phase (F : Field d X j) {x : X} (hx : x ∉ phase F) (i : Fin j) :
    F.value i x = 0 := by
  have h : ‖F.value i x‖ ^ 2 ≤ density F x :=
    Finset.single_le_sum (f := fun r => ‖F.value r x‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  by_contra hn
  exact hx (lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hn) 2) h)

lemma join_phase (F : Field d X j) (G : Field d X k) :
    phase (join F G) = phase F ∪ phase G := by
  ext x
  change 0 < density (join F G) x ↔ 0 < density F x ∨ 0 < density G x
  rw [join_density]
  have hf : 0 ≤ density F x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hg : 0 ≤ density G x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  constructor
  · contrapose!
    exact fun h => add_nonpos h.1 h.2
  · rintro (h|h) <;> linarith

def ZeroAt (F : Field d X j) (x : X) :=
  (∀ i, F.value i x = 0) ∧ ∀ i a, F.grad i a x = 0

lemma join_kinetic_left (F : Field d X j) (G : Field d X k) {x : X} (hz : ZeroAt G x) :
    kineticDensity (join F G) x = kineticDensity F x := by
  have hp (v : Spinor) : project (join F G) x v = project F x v := by
    simp [project, density, join, Fin.sum_univ_add, hz.1]
  unfold kineticDensity
  rw [Fin.sum_univ_add]
  simp only [hp]
  simp [join, hz.2, project]

lemma join_kinetic_right (F : Field d X j) (G : Field d X k) {x : X} (hz : ZeroAt F x) :
    kineticDensity (join F G) x = kineticDensity G x := by
  have hp (v : Spinor) : project (join F G) x v = project G x v := by
    simp [project, density, join, Fin.sum_univ_add, hz.1]
  unfold kineticDensity
  rw [Fin.sum_univ_add]
  simp only [hp]
  simp [join, hz.2, project]

variable [MeasurableSpace X] {D : Geometry d X} {F : Field d X j} {G : Field d X k}

lemma join_admissible (hf : Admissible D F) (hg : Admissible D G)
    (hz : ∀ᵐ x ∂D.vol, ZeroAt F x ∨ ZeroAt G x) : Admissible D (join F G) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    cases i using Fin.addCases with
    | left i => simpa [join] using hf.1 i
    | right i => simpa [join] using hg.1 i
  · ext i r
    cases i using Fin.addCases <;> cases r using Fin.addCases
    · rename_i i r
      simpa [gram, join, Matrix.one_apply] using congrFun (congrFun hf.2.1 i) r
    · rename_i i r
      have hne : Fin.castAdd k i ≠ Fin.natAdd j r := by
        intro h
        have := congrArg Fin.val h
        simp at this
        omega
      simp only [Matrix.one_apply, ite_eq_right hne, gram, Matrix.of_apply, join, Fin.append_left,
        Fin.append_right]
      apply integral_eq_zero_of_ae
      filter_upwards [hz] with x hx
      rcases hx with h|h <;> simp [h.1]
    · rename_i i r
      have hne : Fin.natAdd j i ≠ Fin.castAdd k r := by
        intro h
        have := congrArg Fin.val h
        simp at this
        omega
      simp only [Matrix.one_apply, ite_eq_right hne, gram, Matrix.of_apply, join, Fin.append_left,
        Fin.append_right]
      apply integral_eq_zero_of_ae
      filter_upwards [hz] with x hx
      rcases hx with h|h <;> simp [h.1]
    · rename_i i r
      simpa [gram, join, Matrix.one_apply] using congrFun (congrFun hg.2.1 i) r
  · filter_upwards [hf.2.2, hg.2.2, hz] with x hfx hgx hx
    rcases hx with h|h
    · obtain ⟨χ, hχ⟩ := hgx
      refine ⟨χ, ?_⟩
      intro i
      cases i using Fin.addCases with
      | left i => exact ⟨0, by simp [join, h.1]⟩
      | right i => simpa [join] using hχ i
    · obtain ⟨χ, hχ⟩ := hfx
      refine ⟨χ, ?_⟩
      intro i
      cases i using Fin.addCases with
      | left i => simpa [join] using hχ i
      | right i => exact ⟨0, by simp [join, h.1]⟩

/-- Vanishing of the gradient on open sets on which a whole-space field is zero.
Only compact tests supported in that open set are needed. -/
lemma zero_off_closed {F : Field d (Space d) j} (hf : Admissible (whole d) F)
    {A : Set (Space d)} (ha : IsClosed A) (hA : phase F =ᵐ[volume] A) :
    ∀ᵐ x ∂volume, x ∉ A → ZeroAt F x := by
  have hv : ∀ᵐ x ∂volume, x ∉ A → ∀ i, F.value i x = 0 := by
    filter_upwards [hA] with x hx
    exact fun h => zero_off_phase F (fun h' => h ((show x ∈ phase F ↔ x ∈ A from Iff.of_eq hx).mp h'))
  have hg (i : Fin j) (a : Fin d.toNat) : ∀ᵐ x ∂volume, x ∉ A → F.grad i a x = 0 := by
    have hw : WeakPartial (axis (d := d) a) (F.value i) (F.grad i a) := (hf.1 i).2 a |>.2
    apply ha.isOpen_compl.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hw.2.1.locallyIntegrableOn _)
    intro φ hφ hc hs
    rw [hw.2.2 φ hφ hc, neg_eq_zero]
    apply integral_eq_zero_of_ae
    filter_upwards [hv] with x hx
    by_cases ht : x ∈ tsupport φ
    · simp [hx (hs ht) i]
    · simp [fderiv_of_notMem_tsupport ℝ ht]
  filter_upwards [hv, ae_all_iff.mpr (fun i => ae_all_iff.mpr (hg i))] with x hx hy
  exact fun h => ⟨hx h, fun i a => hy i a h⟩

end HubbardRegion
