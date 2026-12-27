-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Existence.Diagonal
public import HubbardRegion.Witness

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Direct
open scoped ComplexConjugate

variable {d : Dim} {l : Period} {j : ℕ}

def firstAxis (d : Dim) : Fin d.toNat := ⟨0, by cases d <;> decide⟩

def frequency (d : Dim) (l : Period) (m : ℤ) : Space d →L[ℝ] ℂ :=
  (2 * Real.pi * Complex.I * m / l.val : ℂ) •
    Complex.ofRealCLM.comp (EuclideanSpace.proj (firstAxis d))

def character (d : Dim) (l : Period) (m : ℤ) (x : Torus d l) : ℂ :=
  fourier m (x (firstAxis d))

lemma lifted_character (m : ℤ) (x : Space d) :
    character d l m ((periodic d l).cover x) = Complex.exp (frequency d l m x) := by
  unfold character periodic
  rw [fourier_coe_apply]
  congr 1
  change _ = (2 * Real.pi * Complex.I * m / l.val : ℂ) * (x (firstAxis d) : ℂ)
  ring

lemma character_zero (d : Dim) (l : Period) {m : ℤ} (hm : m ≠ 0) :
    (∫ x, character d l m x ∂(periodic d l).vol) = 0 := by
  let : (periodic d l).vol.IsAddRightInvariant := by unfold periodic; infer_instance
  apply integral_eq_zero_of_add_right_eq_neg (g := fun _ => (↑(l.val / 2 / m) : AddCircle l.val))
  intro x
  exact fourier_add_half_inv_index hm l.property (x (firstAxis d))

def waves (d : Dim) (l : Period) (j : ℕ) (c : ℝ) : Field d (Torus d l) j where
  value i x := character d l i.val x • ((c : ℂ) • spinUp)
  grad i a x := (character d l i.val x * frequency d l i.val (axis (d := d) a)) •
    ((c : ℂ) • spinUp)

lemma waves_H1 (c : ℝ) : SobolevTuple (periodic d l) (waves d l j c) := by
  have : IsFiniteMeasure (periodic d l).vol :=
    ⟨by rw [volume_periodic]; finiteness⟩
  intro i
  have hχ : Continuous (character d l i.val) :=
    (fourier _).continuous.comp (continuous_apply _)
  refine ⟨(hχ.smul continuous_const).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    fun a => ⟨((hχ.mul continuous_const).smul continuous_const).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _), ?_⟩⟩
  let u := (c : ℂ) • spinUp
  let f := frequency d l i.val
  have hd : ContDiff ℝ 1 (fun x => Complex.exp (f x) • u) :=
    f.contDiff.cexp.smul contDiff_const
  have hderiv (x : Space d) : fderiv ℝ (fun y => Complex.exp (f y) • u) x =
      (Complex.exp (f x) • f).smulRight u :=
    (f.hasFDerivAt.cexp.smul_const u).fderiv
  have hw := weakPartial_of_C1 (axis (d := d) a) hd
  simp_rw [hderiv, ContinuousLinearMap.smulRight_apply, smul_apply,
    smul_eq_mul] at hw
  simpa only [waves, Function.comp_def, lifted_character] using hw

lemma waves_gram (c : ℝ) (hc : ((periodic d l).vol Set.univ).toReal * c ^ 2 = 1) :
    gram (periodic d l) (waves d l j c) = 1 := by
  ext i k
  have he (x : Torus d l) :
      ⟪(waves d l j c).value i x,(waves d l j c).value k x⟫_ℂ =
      character d l ((k.val : ℤ) + -(i.val : ℤ)) x * (c : ℂ)^2 := by
    simp only [waves, character, inner_smul_left, inner_smul_right, fourier_add, fourier_neg,
      Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, spinUp_norm, RCLike.ofReal_one]
    ring
  rw [gram, Matrix.of_apply, Matrix.one_apply]
  simp_rw [he, integral_mul_const]
  split_ifs with hik
  · subst k
    have heq : character d l 0 = fun _ => 1 := funext fun _ => fourier_zero
    rw [add_neg_cancel, heq, integral_const, Complex.real_smul, mul_one]
    exact_mod_cast hc
  · have hm : (k.val : ℤ) + -(i.val : ℤ) ≠ 0 := by omega
    rw [character_zero d l hm, zero_mul]

lemma periodic_nonempty (d : Dim) (l : Period) (j : ℕ) :
    ∃ F : Field d (Torus d l) j, Competitor (periodic d l) F := by
  let m := ((periodic d l).vol Set.univ).toReal
  let c := (Real.sqrt m)⁻¹
  have hl := l.property
  have hp : 0 < m := by
    unfold m
    rw [volume_periodic, ENNReal.toReal_pow, ENNReal.toReal_ofReal hl.le]
    positivity
  refine ⟨waves d l j c, Ortho.competitor_iff.mpr
    ⟨⟨waves_H1 c, waves_gram c ?_, ?_⟩, ?_⟩⟩
  · change m * (Real.sqrt m)⁻¹ ^ 2 = 1
    rw [inv_pow, Real.sq_sqrt hp.le, mul_inv_cancel₀ hp.ne']
  · exact Eventually.of_forall fun x => ⟨spinUp, fun i =>
      ⟨character d l i.val x * c, smul_smul _ _ _⟩⟩
  · apply ne_top_of_le_ne_top _ (measure_mono (Set.subset_univ _))
    rw [volume_periodic]
    finiteness

theorem torus_minimizer (d : Dim) (l : Period) (j : ℕ)
    (hr : RellichOn (periodic d l) Set.univ) : Attained (periodic d l) j :=
  attained_torus hr (periodic_nonempty d l j)

end Direct

end HubbardRegion
