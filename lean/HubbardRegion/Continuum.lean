-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardFerro.Model
public import Mathlib

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

/-! The continuum problem in physical coordinates. On a flat torus the derivatives
are those of the periodic lift. Integrals and supports live on the quotient. -/

abbrev Period := {r : ℝ // 0 < r}
instance periodPositive (l : Period) : Fact (0 < l.val) := ⟨l.property⟩
abbrev Space (d : Dim) := EuclideanSpace ℝ (Fin d.toNat)
abbrev Torus (d : Dim) (l : Period) := Fin d.toNat → AddCircle l.val
abbrev Spinor := EuclideanSpace ℂ (Fin 2)

structure Geometry (d : Dim) (X : Type) [MeasurableSpace X] where
  vol : Measure X
  cover : Space d → X

def whole (d : Dim) : Geometry d (Space d) := ⟨volume, id⟩

def periodic (d : Dim) (l : Period) : Geometry d (Torus d l) where
  vol := Measure.pi (fun _ : Fin d.toNat => (volume : Measure (AddCircle l.val)))
  cover x i := (x i : AddCircle l.val)

theorem volume_periodic (d : Dim) (l : Period) :
    (periodic d l).vol Set.univ = ENNReal.ofReal l.val ^ d.toNat := by
  simp [periodic, Measure.pi_univ, AddCircle.measure_univ]

/-- Difference of Green values at zero and at twice the first unit vector.
In dimension three the denominator is the discrete Laplacian symbol. -/
def gamma : Dim → ℝ
  | .d2 => 1 - 2 / Real.pi
  | .d3 =>
    ∫ t : UnitAddTorus (Fin 3),
      2 * (UnitAddTorus.mFourier (Pi.single 0 (1 : ℤ)) t : ℂ).im ^ 2 /
        ∑ i : Fin 3, ‖(UnitAddTorus.mFourier (Pi.single i (1 : ℤ)) t : ℂ) - 1‖ ^ 2

def alpha (d : Dim) := (1 - gamma d) / (1 + gamma d)

theorem alpha_two : alpha .d2 = 1 / (Real.pi - 1) := by
  have hp : 0 < Real.pi := Real.pi_pos
  have hq : 1 < Real.pi := by linarith [Real.pi_gt_three]
  have hden : 0 < 1 + (1 - 2 / Real.pi) := by
    rw [← add_sub_assoc, sub_pos, div_lt_iff₀ hp]
    linarith
  unfold alpha gamma
  apply (div_eq_div_iff hden.ne' (sub_pos.mpr hq).ne').mpr
  field_simp
  ring

variable {d : Dim} {X : Type} [MeasurableSpace X] {j : ℕ}

def axis (i : Fin d.toNat) : Space d := EuclideanSpace.single i 1

/-- A weak derivative on the cover, tested against every smooth compactly
supported scalar function. We require local integrability here and impose L² on the base in H1. -/
def WeakPartial (v : Space d) (f g : Space d → Spinor) : Prop :=
  LocallyIntegrable f volume ∧ LocallyIntegrable g volume ∧
  ∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, φ x • g x) = -(∫ x, (fderiv ℝ φ x v) • f x)

def H1 (D : Geometry d X) (f : X → Spinor) (g : Fin d.toNat → X → Spinor) : Prop :=
  MemLp f 2 D.vol ∧ ∀ a, MemLp (g a) 2 D.vol ∧
    WeakPartial (axis (d := d) a) (f ∘ D.cover) (g a ∘ D.cover)

/-- For C¹ fields this test agrees with classical differentiation. -/
theorem weakPartial_of_C1 (v : Space d) {f : Space d → Spinor} (hf : ContDiff ℝ 1 f) :
    WeakPartial v f (fun x => fderiv ℝ f x v) := by
  have hdf := (hf.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v))
  refine ⟨hf.continuous.locallyIntegrable, hdf.locallyIntegrable, ?_⟩
  intro φ hφ hc
  have hdφ := (hφ.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v))
  exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    ((hdφ.smul hf.continuous).integrable_of_hasCompactSupport
      ((hc.fderiv_apply ℝ v).smul_right (f' := f)))
    ((hφ.continuous.smul hdf).integrable_of_hasCompactSupport
      (hc.smul_right (f' := fun x => fderiv ℝ f x v)))
    ((hφ.continuous.smul hf.continuous).integrable_of_hasCompactSupport
      (hc.smul_right (f' := f)))
    (fun x _ => hφ.differentiable (by simp) x)
    (fun x _ => hf.differentiable (by simp) x)

structure Field (d : Dim) (X : Type) (j : ℕ) where
  value : Fin j → X → Spinor
  grad : Fin j → Fin d.toNat → X → Spinor

def density (F : Field d X j) (x : X) := ∑ i, ‖F.value i x‖ ^ 2

def phase (F : Field d X j) : Set X := {x | 0 < density F x}

def support [TopologicalSpace X] (D : Geometry d X) (F : Field d X j) : Set X :=
  (D.vol.restrict (phase F)).support

def RankOne (D : Geometry d X) (F : Field d X j) : Prop :=
  ∀ᵐ x ∂D.vol, ∃ χ : Spinor, ∀ i, ∃ z : ℂ, F.value i x = z • χ

/-- On a nonzero rank-one fibre the normalized sum of outer products
is the orthogonal projector onto the common line. It vanishes at zero. -/
def project (F : Field d X j) (x : X) (v : Spinor) : Spinor :=
  ((density F x : ℂ)⁻¹) • ∑ i, ⟪F.value i x, v⟫_ℂ • F.value i x

def kineticDensity (F : Field d X j) (x : X) : ℝ :=
  ∑ i, ∑ a,
    let v := F.grad i a x
    let w := project F x v
    ‖w‖ ^ 2 + alpha d * ‖v - w‖ ^ 2

def kinetic (D : Geometry d X) (F : Field d X j) : ℝ :=
  ∫ x in phase F, kineticDensity F x ∂D.vol

def gram (D : Geometry d X) (F : Field d X j) : Matrix (Fin j) (Fin j) ℂ :=
  Matrix.of fun i k => ∫ x, ⟪F.value i x, F.value k x⟫_ℂ ∂D.vol

def Admissible (D : Geometry d X) (F : Field d X j) : Prop :=
  (∀ i, H1 D (F.value i) (F.grad i)) ∧ gram D F = 1 ∧ RankOne D F

/-- Restrict the real-valued infimum to finite-energy competitors. -/
def Competitor (D : Geometry d X) (F : Field d X j) : Prop :=
  Admissible D F ∧ D.vol (phase F) ≠ ⊤ ∧ IntegrableOn (kineticDensity F) (phase F) D.vol

def energy (D : Geometry d X) (F : Field d X j) : ℝ :=
  kinetic D F + exchangeDensity d.toNat * (D.vol (phase F)).toReal

def cost (D : Geometry d X) (j : ℕ) : ℝ :=
  sInf {r | ∃ F : Field d X j, Competitor D F ∧ energy D F = r}

def Minimizes (D : Geometry d X) (F : Field d X j) : Prop :=
  Competitor D F ∧ energy D F = cost D j

def Attained (D : Geometry d X) (j : ℕ) : Prop :=
  ∃ F : Field d X j, Minimizes D F

def ConnectedMinimizers [TopologicalSpace X] (D : Geometry d X) (j : ℕ) : Prop :=
  ∀ F : Field d X j, Minimizes D F →
    IsCompact (support D F) ∧ IsConnected (support D F) ∧ support D F =ᵐ[D.vol] phase F

def StrictBinding (d : Dim) : Prop :=
  ∀ j k : ℕ, 1 ≤ j → 1 ≤ k →
    cost (whole d) (j+k) < cost (whole d) j + cost (whole d) k

end HubbardRegion
