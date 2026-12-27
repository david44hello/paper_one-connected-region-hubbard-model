-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Smooth.Project
public import HubbardRegion.Gram.Transform

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Smooth
open Pieces Ortho
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X]
  {D : Geometry d X} {F G : Field d X j}

open scoped Matrix.Norms.L2Operator

def term (d : Dim) (n : Direction) (v : Spinor) :=
  ‖pauliProject n v‖^2 + alpha d * ‖v - pauliProject n v‖^2

def total (n : X → Direction) (F : Field d X j) (x : X) :=
  ∑ i, ∑ a, term d (n x) (F.grad i a x)

def expense (D : Geometry d X) (O : Set X) (n : X → Direction) (F : Field d X j) :=
  ∫ x in O, total n F x ∂D.vol

lemma term_pos (d : Dim) (n : Direction) (v : Spinor) : 0 ≤ term d n v :=
  add_nonneg (sq_nonneg _) (mul_nonneg (alpha_pos d).le (sq_nonneg _))

lemma term_le (d : Dim) {n : Direction} (hn : ‖n‖ = 1) (v : Spinor) :
    term d n v ≤ ‖v‖^2 :=
  (add_le_add_right (mul_le_of_le_one_left (sq_nonneg _) (alpha_le_one d)) _).trans_eq
    (pauli_contract n hn v)

lemma term_cont (d : Dim) : Continuous (fun p : Direction × Spinor => term d p.1 p.2) :=
  (proj_smooth.continuous.norm.pow 2).add (continuous_const.mul
    ((continuous_snd.sub proj_smooth.continuous).norm.pow 2))

variable {n : X → Direction} {O : Set X}

lemma term_int (hn : AEMeasurable n D.vol) (ho : MeasurableSet O)
    (hu : ∀ x ∈ O, ‖n x‖ = 1) (hf : SobolevTuple D F) (i : Fin j) (a : Fin d.toNat) :
    IntegrableOn (fun x => term d (n x) (F.grad i a x)) O D.vol := by
  have hg := ((hf i).2 a).1
  have hm := (term_cont d).measurable.comp_aemeasurable (hn.prodMk hg.aemeasurable)
  refine (hg.integrable_norm_pow (p := 2) (by decide)).integrableOn.mono'
    hm.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem ho] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (term_pos _ _ _)]
  exact term_le d (hu _ hx) _

lemma total_int (hn : AEMeasurable n D.vol) (ho : MeasurableSet O)
    (hu : ∀ x ∈ O, ‖n x‖ = 1) (hf : SobolevTuple D F) :
    IntegrableOn (total n F) O D.vol :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun a _ =>
    term_int hn ho hu hf i a

lemma trial_eq (hn : AEMeasurable n D.vol) (ho : MeasurableSet O)
    (hu : ∀ x ∈ O, ‖n x‖ = 1) (hf : SobolevTuple D F) :
    trialCost D O n F = expense D O n F + exchangeDensity d.toNat * D.vol.real O := by
  unfold trialCost expense total
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun a _ =>
    term_int hn ho hu hf i a)]
  rfl

def pauliLin (n : Direction) : Spinor →ₗ[ℂ] Spinor where
  toFun := pauliProject n
  map_add' := proj_add n
  map_smul' := proj_smul n

lemma pauli_mix (n : Direction) (A : Matrix (Fin j) (Fin j) ℂ) (v : Fibre j) (i : Fin j) :
    pauliProject n (mix A v i) = mix A (fun k => pauliProject n (v k)) i := by
  change pauliLin n (mix A v i) = _
  simp only [mix,map_sum,map_smul]
  rfl

omit [MeasurableSpace X] in
lemma total_mix (n : X → Direction) (A : Matrix (Fin j) (Fin j) ℂ)
    (F : Field d X j) (x : X) :
    total n (corrected A F) x ≤ ‖A‖^2 * total n F x := by
  unfold total
  rw [Finset.sum_comm,Finset.sum_comm (s := Finset.univ (α := Fin j))
    (t := Finset.univ (α := Fin d.toNat)),Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  let v := fun i => F.grad i a x
  have hg (i) : (corrected A F).grad i a x = mix A v i := rfl
  have he (i) : mix A v i - mix A (fun k => pauliProject (n x) (v k)) i =
      mix A (fun k => v k - pauliProject (n x) (v k)) i := by
    simp [mix,smul_sub,Finset.sum_sub_distrib]
  simp only [term,hg,pauli_mix,he,Finset.sum_add_distrib,← Finset.mul_sum,mul_add]
  refine add_le_add (mix_bound A _) ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mix_bound A _) (alpha_pos d).le

lemma corrected_expense (hn : AEMeasurable n D.vol) (ho : MeasurableSet O)
    (hu : ∀ x ∈ O, ‖n x‖ = 1) (hf : SobolevTuple D F) (A : Matrix (Fin j) (Fin j) ℂ) :
    expense D O n (corrected A F) ≤ ‖A‖^2 * expense D O n F := by
  unfold expense
  rw [← integral_const_mul]
  exact integral_mono (total_int hn ho hu (corrected_h1 hf A))
    ((total_int hn ho hu hf).const_mul _) (total_mix n A F)

end Smooth

end HubbardRegion
