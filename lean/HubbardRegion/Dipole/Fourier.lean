-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
-- Adapted for the fixed-count problem from HubbardTexture.Flip.Dipole
-- by Dave Goel, revision 595efa3b (Apache-2.0). See NOTICE.

public import Mathlib

@[expose] public section
noncomputable section
namespace HubbardRegion

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Resistor

open Classical MeasureTheory
open scoped ComplexConjugate

/-! Fourier identities for finitely supported functions in arbitrary dimension.
Adapted from the three-dimensional dipole calculation, with the bond sum
ordered by direction first. -/

abbrev Z (n : ℕ) := Fin n → ℤ
abbrev T (n : ℕ) := UnitAddTorus (Fin n)

variable {n : ℕ}

abbrev ez (a : Fin n) : Z n := Pi.single a 1

def latSymbol (t : T n) : ℝ := ∑ a, ‖(UnitAddTorus.mFourier (ez a) t : ℂ) - 1‖ ^ 2

def latHat (u : Z n → ℂ) (t : T n) : ℂ :=
  ∑' x, UnitAddTorus.mFourier (-x) t * u x

def fullEnergy (u : Z n → ℂ) : ℝ :=
  ∑ a, ∑' x, ‖u (x + ez a) - u x‖ ^ 2

lemma dipole_hat_eq_sum (u : Z n → ℂ)
    (hu : u.support.Finite) (t : T n) :
    latHat u t =
      ∑ x ∈ hu.toFinset, UnitAddTorus.mFourier (-x) t * u x := by
  unfold latHat
  apply tsum_eq_sum
  intro x hx
  have hux : u x = 0 := by
    by_contra h
    apply hx
    simpa only [Set.Finite.mem_toFinset, Function.mem_support] using h
  simp [hux]

lemma dipole_hat_continuous (u : Z n → ℂ)
    (hu : u.support.Finite) :
    Continuous (latHat u) := by
  have h : latHat u = fun t : T n =>
      ∑ x ∈ hu.toFinset, UnitAddTorus.mFourier (-x) t * u x := by
    funext t
    exact dipole_hat_eq_sum u hu t
  rw [h]
  fun_prop

lemma dipole_continuous_integrable {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : T n → E) (hf : Continuous f) :
    Integrable f := by
  apply hf.integrable_of_hasCompactSupport
  exact isCompact_univ.of_isClosed_subset isClosed_closure (Set.subset_univ _)

lemma dipole_vanishes_off (u : Z n → ℂ)
    (hu : u.support.Finite) {x : Z n} (hx : x ∉ hu.toFinset) :
    u x = 0 := by
  by_contra h
  apply hx
  simpa only [Set.Finite.mem_toFinset, Function.mem_support] using h

lemma dipole_weighted_summable (u : Z n → ℂ)
    (hu : u.support.Finite) (F : Z n → ℂ) :
    Summable (fun x => F x * u x) := by
  apply summable_of_ne_finset_zero (s := hu.toFinset)
  intro x hx
  simp [dipole_vanishes_off u hu hx]

lemma dipole_norm_summable (u : Z n → ℂ)
    (hu : u.support.Finite) :
    Summable (fun x => ‖u x‖ ^ 2) := by
  apply summable_of_ne_finset_zero (s := hu.toFinset)
  intro x hx
  simp [dipole_vanishes_off u hu hx]

lemma dipole_mFourier_pair (x y : Z n) :
    (∫ t : T n,
      UnitAddTorus.mFourier x t * UnitAddTorus.mFourier (-y) t) =
        if x = y then (1 : ℂ) else 0 := by
  have h := (orthonormal_iff_ite.mp
    (UnitAddTorus.orthonormal_mFourier (d := Fin n))) y x
  simp only [ContinuousMap.inner_toLp, ← UnitAddTorus.mFourier_neg] at h
  have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))
  have htvol : (volume : Measure (T n)) =
      Measure.pi (fun _ : Fin n => (AddCircle.haarAddCircle : Measure UnitAddCircle)) := by
    change Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle)) = _
    rw [hvol]
  rw [htvol]
  refine Eq.trans h ?_
  by_cases hxy : x = y
  · subst y
    simp
  · rw [ite_eq_right hxy, ite_eq_right (Ne.symm hxy)]

lemma dipole_fourier_inversion (u : Z n → ℂ)
    (hu : u.support.Finite) (x : Z n) :
    (∫ t : T n, UnitAddTorus.mFourier x t * latHat u t) = u x := by
  have hterm (y : Z n) :
      Integrable (fun t : T n =>
        (UnitAddTorus.mFourier x t * UnitAddTorus.mFourier (-y) t) * u y) :=
    dipole_continuous_integrable _ (by fun_prop)
  calc
    (∫ t : T n, UnitAddTorus.mFourier x t * latHat u t) =
        ∫ t : T n, ∑ y ∈ hu.toFinset,
          (UnitAddTorus.mFourier x t * UnitAddTorus.mFourier (-y) t) * u y := by
      apply integral_congr_ae
      filter_upwards [] with t
      rw [dipole_hat_eq_sum u hu t, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y hy
      ring
    _ = ∑ y ∈ hu.toFinset, ∫ t : T n,
          (UnitAddTorus.mFourier x t * UnitAddTorus.mFourier (-y) t) * u y :=
      integral_finsetSum _ (fun y hy => hterm y)
    _ = ∑ y ∈ hu.toFinset, (if x = y then (1 : ℂ) else 0) * u y := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [integral_mul_const, dipole_mFourier_pair]
    _ = u x := by
      by_cases hx : x ∈ hu.toFinset
      · simp [hx]
      · have hux := dipole_vanishes_off u hu hx
        simp [hx, hux]

lemma dipole_conj_mul_re (z : ℂ) :
    (conj z * z).re = ‖z‖ ^ 2 := by
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

lemma dipole_scalar_parseval (u : Z n → ℂ)
    (hu : u.support.Finite) :
    (∫ t : T n, ‖latHat u t‖ ^ 2) = ∑' x, ‖u x‖ ^ 2 := by
  have hc := dipole_hat_continuous u hu
  have hconj (t : T n) :
      conj (latHat u t) =
        ∑ y ∈ hu.toFinset, conj (u y) * UnitAddTorus.mFourier y t := by
    rw [dipole_hat_eq_sum u hu t]
    simp [UnitAddTorus.mFourier_neg, mul_comm]
  have hprod :
      Integrable (fun t : T n => conj (latHat u t) * latHat u t) :=
    dipole_continuous_integrable _ (by fun_prop)
  have hterm (y : Z n) :
      Integrable (fun t : T n =>
        conj (u y) * (UnitAddTorus.mFourier y t * latHat u t)) :=
    dipole_continuous_integrable _ (by fun_prop)
  have hcomplex :
      (∫ t : T n, conj (latHat u t) * latHat u t) =
        ∑ y ∈ hu.toFinset, conj (u y) * u y := by
    calc
      (∫ t : T n, conj (latHat u t) * latHat u t) =
          ∫ t : T n, ∑ y ∈ hu.toFinset,
            conj (u y) * (UnitAddTorus.mFourier y t * latHat u t) := by
        apply integral_congr_ae
        filter_upwards [] with t
        rw [hconj, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro y hy
        ring
      _ = ∑ y ∈ hu.toFinset, ∫ t : T n,
            conj (u y) * (UnitAddTorus.mFourier y t * latHat u t) :=
        integral_finsetSum _ (fun y hy => hterm y)
      _ = ∑ y ∈ hu.toFinset, conj (u y) * u y := by
        apply Finset.sum_congr rfl
        intro y hy
        rw [integral_const_mul, dipole_fourier_inversion u hu y]
  calc
    (∫ t : T n, ‖latHat u t‖ ^ 2) =
        ∫ t : T n, (conj (latHat u t) * latHat u t).re := by
      apply integral_congr_ae
      filter_upwards [] with t
      exact (dipole_conj_mul_re _).symm
    _ = (∫ t : T n, conj (latHat u t) * latHat u t).re := by
      exact integral_re hprod
    _ = (∑ y ∈ hu.toFinset, conj (u y) * u y).re :=
      congrArg Complex.re hcomplex
    _ = ∑ y ∈ hu.toFinset, ‖u y‖ ^ 2 := by
      change Complex.reCLM (∑ y ∈ hu.toFinset, conj (u y) * u y) = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro y hy
      exact dipole_conj_mul_re _
    _ = ∑' y, ‖u y‖ ^ 2 := by
      symm
      apply tsum_eq_sum
      intro y hy
      simp [dipole_vanishes_off u hu hy]

lemma dipole_translate_support (u : Z n → ℂ)
    (hu : u.support.Finite) (z : Z n) :
    (fun x => u (x + z)).support.Finite := by
  refine (hu.image (fun y : Z n => y - z)).subset ?_
  intro x hx
  refine ⟨x + z, hx, ?_⟩
  abel

lemma dipole_difference_support (u : Z n → ℂ)
    (hu : u.support.Finite) (a : Fin n) :
    (fun x => u (x + ez a) - u x).support.Finite := by
  refine ((dipole_translate_support u hu (ez a)).union hu).subset ?_
  intro x hx
  change u (x + ez a) - u x ≠ 0 at hx
  change u (x + ez a) ≠ 0 ∨ u x ≠ 0
  by_cases hstep : u (x + ez a) = 0
  · right
    intro hux
    exact hx (by simp [hstep, hux])
  · exact Or.inl hstep

lemma dipole_hat_translate (u : Z n → ℂ)
    (_hu : u.support.Finite) (z : Z n) (t : T n) :
    latHat (fun x => u (x + z)) t =
      UnitAddTorus.mFourier z t * latHat u t := by
  unfold latHat
  calc
    (∑' x, UnitAddTorus.mFourier (-x) t * u (x + z)) =
        ∑' y, UnitAddTorus.mFourier (-(y - z)) t * u y := by
      have h := (Equiv.addRight z).tsum_eq
        (fun y : Z n => UnitAddTorus.mFourier (-(y - z)) t * u y)
      change (∑' x : Z n,
        UnitAddTorus.mFourier (-((x + z) - z)) t * u (x + z)) =
          (∑' y : Z n, UnitAddTorus.mFourier (-(y - z)) t * u y) at h
      simpa only [add_sub_cancel_right] using h
    _ = ∑' y, UnitAddTorus.mFourier z t *
          (UnitAddTorus.mFourier (-y) t * u y) := by
      apply tsum_congr
      intro y
      rw [show -(y - z) = z + -y by abel, UnitAddTorus.mFourier_add]
      ring
    _ = UnitAddTorus.mFourier z t *
          ∑' y, UnitAddTorus.mFourier (-y) t * u y := by
      rw [tsum_mul_left]

lemma dipole_hat_difference (u : Z n → ℂ)
    (hu : u.support.Finite) (a : Fin n) (t : T n) :
    latHat (fun x => u (x + ez a) - u x) t =
      (UnitAddTorus.mFourier (ez a) t - 1) * latHat u t := by
  calc
    latHat (fun x => u (x + ez a) - u x) t =
        latHat (fun x => u (x + ez a)) t - latHat u t := by
      unfold latHat
      simp_rw [mul_sub]
      exact (dipole_weighted_summable
        (fun x => u (x + ez a)) (dipole_translate_support u hu (ez a))
        (fun x => UnitAddTorus.mFourier (-x) t)).tsum_sub
          (dipole_weighted_summable u hu
            (fun x => UnitAddTorus.mFourier (-x) t))
    _ = (UnitAddTorus.mFourier (ez a) t - 1) * latHat u t := by
      rw [dipole_hat_translate u hu (ez a) t]
      ring


lemma mFourier_norm (x : Z n) (t : T n) :
    ‖(UnitAddTorus.mFourier x t : ℂ)‖ = 1 := by
  simp [UnitAddTorus.mFourier, norm_prod]

lemma full_parseval (u : Z n → ℂ) (hu : u.support.Finite) :
    (∫ t : T n, ‖latHat u t‖ ^ 2 * latSymbol t) = fullEnergy u := by
  have hc := dipole_hat_continuous u hu
  simp only [latSymbol, Finset.mul_sum]
  rw [integral_finsetSum _ (fun a _ => dipole_continuous_integrable _ (by fun_prop))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← dipole_scalar_parseval _ (dipole_difference_support u hu a)]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [dipole_hat_difference u hu a t, norm_mul, mul_pow, mul_comm]

end Resistor

end HubbardRegion
