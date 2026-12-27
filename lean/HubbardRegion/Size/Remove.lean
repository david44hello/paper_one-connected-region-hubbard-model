-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.Density

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Size
open Ortho Variation HubbardSurface.Sec1
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder ComplexConjugate
variable {d : Dim} {j m : ℕ} {X : Type} [MeasurableSpace X]
  {D : Geometry d X} {F G : Field d X j} {p : Fin j → ℝ} {i : Fin j}

def part (F : Field d X j) (i : Fin j) (x : X) :=
  ∑ a, let v := F.grad i a x
       let w := project F x v
       ‖w‖^2 + alpha d * ‖v-w‖^2

def level (D : Geometry d X) (F : Field d X j) (i : Fin j) :=
  ∫ x in phase F, part F i x ∂D.vol

lemma part_nonneg (F : Field d X j) (i : Fin j) (x : X) : 0 ≤ part F i x :=
  Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (mul_nonneg (alpha_pos d).le (sq_nonneg _))

lemma part_int (h : SobolevTuple D F) (i : Fin j) : Integrable (part F i) D.vol := by
  refine integrable_finsetSum _ fun a _ => ?_
  have hf := ((h i).2 a).1
  have hp := projected_memLp h hf
  exact (hp.integrable_norm_pow (p := 2) (by decide)).add
    (((hf.sub hp).integrable_norm_pow (p := 2) (by decide)).const_mul (alpha d))

lemma level_sum (h : SobolevTuple D F) : kinetic D F = ∑ i, level D F i :=
  integral_finsetSum _ (fun i _ => (part_int h i).integrableOn)

lemma level_eigen (h : Admissible D F) (he : EigenTuple D F p) (i : Fin j) :
    level D F i = p i := by
  have hp : ∀ᵐ x ∂D.vol, project F x (F.value i x) = F.value i x := by
    filter_upwards [h.2.2] with x hx
    by_cases hv : x ∈ phase F
    · exact fixes hv hx i
    simp [zero_off_phase F hv,project]
  have hi := he i _ _ (h.1 i) hp
  have hg : (∫ x, ⟪F.value i x, F.value i x⟫_ℂ ∂D.vol) = 1 := by
    change gram D F i i = _
    rw [h.2.1,Matrix.one_apply_eq]
  rw [hg,mul_one] at hi
  apply Complex.ofReal_injective
  rw [← hi,level,← integral_complex_ofReal]
  simp [part,inner_self_eq_norm_sq_to_K]

def subfamily (F : Field d X j) (u : Fin m ↪ Fin j) (b : Fin j → ℝ) : Field d X m where
  value i x := (b (u i) : ℂ) • F.value (u i) x
  grad i k x := (b (u i) : ℂ) • F.grad (u i) k x

lemma subfamily_line {x : X} {w : Spinor} (h : LineAt F x w)
    (u : Fin m ↪ Fin j) (b : Fin j → ℝ) : LineAt (subfamily F u b) x w := by
  intro i
  obtain ⟨z,hz⟩ := h (u i)
  exact ⟨b (u i)*z,by simp only [subfamily,hz,smul_smul]⟩

lemma subfamily_phase (F : Field d X j) (u : Fin m ↪ Fin j) (b : Fin j → ℝ) :
    phase (subfamily F u b) ⊆ phase F := by
  intro x hx
  by_contra hn
  simp [phase,density,subfamily,zero_off_phase F hn] at hx

lemma subfamily_h1 (h : SobolevTuple D F) (u : Fin m ↪ Fin j) (b : Fin j → ℝ) :
    SobolevTuple D (subfamily F u b) := by
  intro i
  exact ⟨(h (u i)).1.const_smul (b (u i):ℂ), fun k => ⟨((h (u i)).2 k).1.const_smul (b (u i):ℂ),
    weak_smul ((h (u i)).2 k).2 (b (u i):ℂ)⟩⟩

lemma subfamily_gram (u : Fin m ↪ Fin j) (b : Fin j → ℝ)
    (hg : gram D F = Matrix.diagonal (fun i => (p i:ℂ)))
    (hb : ∀ i, b (u i)^2 * p (u i) = 1) : gram D (subfamily F u b) = 1 := by
  ext i k
  simp only [gram,Matrix.of_apply,subfamily,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    integral_const_mul]
  change (b (u k):ℂ) * (b (u i) * gram D F (u i) (u k)) = _
  rw [hg,Matrix.diagonal_apply,Matrix.one_apply]
  by_cases hik : i = k
  · subst k
    simpa [sq,mul_assoc] using congrArg Complex.ofReal (hb i)
  simp [hik,u.injective.ne hik]


lemma subfamily_part {x : X} (hr : ∃ w, LineAt F x w) (u : Fin m ↪ Fin j) (b : Fin j → ℝ)
    (hx : x ∈ phase (subfamily F u b)) (i : Fin m) :
    part (subfamily F u b) i x = b (u i)^2 * part F (u i) x := by
  obtain ⟨w,hw⟩ := hr
  have hp := subfamily_phase F u b hx
  obtain ⟨v,hv,hℓ⟩ := line_unit hp hw
  have he (z) : project (subfamily F u b) x ((b (u i):ℂ) • z) =
      (b (u i):ℂ) • project F x z := by
    rw [projected_unit hx hv (subfamily_line hℓ u b),projected_unit hp hv hℓ,inner_smul_right,
      mul_smul]
  unfold part
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [show (subfamily F u b).grad i a x = (b (u i):ℂ) • F.grad (u i) a x from rfl,
    he,← smul_sub,norm_smul,mul_pow,Complex.norm_real, Real.norm_eq_abs,sq_abs]
  ring

lemma subfamily_kinetic (hs : SobolevTuple D F) (hr : RankOne D F)
    (u : Fin m ↪ Fin j) (b : Fin j → ℝ) :
    kinetic D (subfamily F u b) ≤ ∑ i, b (u i)^2 * level D F (u i) := by
  have hg := subfamily_h1 hs u b
  rw [level_sum hg]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold level
  rw [← integral_const_mul]
  have hi := (part_int hs (u i)).const_mul (b (u i)^2)
  refine le_trans ?_ (setIntegral_mono_set hi.integrableOn
    (Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (part_nonneg _ _ _))
    (Eventually.of_forall fun _ hx => subfamily_phase F u b hx))
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem₀ (phase_nullMeasurable hg),ae_restrict_of_ae hr] with x hx h
  exact subfamily_part h u b hx i

end Size

end HubbardRegion
