-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Contact.Angular

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Contact
open Closure Ortho
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X] {D : Geometry d X}
  {F : Field d X j}

open Variation
variable {x : X} {χ : X → ℝ} {dχ : Fin d.toNat → X → ℝ}

omit [MeasurableSpace X] in
lemma square_identity (F : Field d X j) (x : X) (v w : Spinor) (hw : project F x w = w)
    (c e : ℝ) :
    Q F x (c • v + e • w) =
      pairingQ F x v (c^2 • v + (2*c*e) • w) + e^2 * ‖w‖^2 := by
  rw [paired_linear v w hw]
  unfold Q
  rw [projected_mul_add,hw,add_sub_add_right_eq_sub,← smul_sub,
    norm_add_sq_real]
  simp only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,real_inner_smul_right,real_inner_smul_left]
  rw [adjoint F x,hw,real_inner_comm v w]
  ring

def twice (F : Field d X j) (χ : X → ℝ) (dχ : Fin d.toNat → X → ℝ) :=
  weighted F (fun y => χ y ^ 2) (fun k y => 2 * χ y * dχ k y)

omit [MeasurableSpace X] in
lemma square_formula (hx : x ∈ phase F) (hr : ∃ w, LineAt F x w) :
    fixedK F (weighted F χ dχ) x = mixedK F (twice F χ dχ) x +
      gradientSq (d := d) dχ x * density F x := by
  unfold fixedK mixedK twice gradientSq density
  simp only [weighted,square_identity _ _ _ _ (fixes hx hr _), Finset.sum_add_distrib]
  congr 1
  simp only [Finset.mul_sum,Finset.sum_mul]

omit [MeasurableSpace X] in
lemma weighted_subset (F : Field d X j) (χ : X → ℝ) (dχ : Fin d.toNat → X → ℝ) :
    phase (weighted F χ dχ) ⊆ phase F := by
  intro x hx
  by_contra hn
  simp [phase,weighted,density,zero_off_phase F hn] at hx

lemma weighted_bound (hf : SobolevTuple D F) (hg : SobolevTuple D (weighted F χ dχ)) :
    kinetic D (weighted F χ dχ) ≤ ∫ x in phase F, fixedK F (weighted F χ dχ) x ∂D.vol := by
  have he : kineticDensity (weighted F χ dχ) =ᵐ[D.vol.restrict (phase (weighted F χ dχ))]
      fixedK F (weighted F χ dχ) := by
    filter_upwards [ae_restrict_mem₀ (phase_nullMeasurable hg)] with x hx
    have hn : χ x ≠ 0 := by
      intro hz
      simp [phase,weighted,density,hz] at hx
    have hproj := scaled_project (F := F) _ hn (weighted F χ dχ) (fun _ => rfl)
    simp only [kineticDensity,fixedK,Q,hproj]
  unfold kinetic
  rw [integral_congr_ae he]
  refine setIntegral_mono_set (fixedK_integrable hf hg).integrableOn
    (Eventually.of_forall fun _ => ?_) (Eventually.of_forall fun _ hx => weighted_subset F χ dχ hx)
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Q_nonneg _ _ _

theorem localized_energy [NeZero j] {Λ C : ℝ}
    (hf : MinimalInside D F Λ) (hg : SobolevTuple D (weighted F χ dχ))
    (hh : SobolevTuple D (twice F χ dχ)) (hm : AEMeasurable χ D.vol)
    (hb : ∀ x, χ x ^ 2 ≤ C)
    (hi : Integrable (fun x => gradientSq (d := d) dχ x * density F x) D.vol) :
    kinetic D (weighted F χ dχ) ≤
      Λ * (∫ x, density (weighted F χ dχ) x ∂D.vol) +
      ∫ x, gradientSq (d := d) dχ x * density F x ∂D.vol := by
  have he := first_variation hf hh
    (contract (b := fun x => χ x ^ 2) hf.1.1.1 hh (fun _ _ => rfl)
      (hm.pow_const 2) (fun x => ⟨sq_nonneg _,hb x⟩) (density_integrable hg)
      (fun x => (scaled_density (F := F) (c := χ x) (G := weighted F χ dχ) (x := x)
        (fun _ => rfl)).ge))
  have hq : fixedK F (weighted F χ dχ) =ᵐ[D.vol.restrict (phase F)]
      fun x => mixedK F (twice F χ dχ) x + gradientSq (d := d) dχ x * density F x := by
    filter_upwards [ae_restrict_mem₀ (phase_nullMeasurable hf.1.1.1),
      ae_restrict_of_ae hf.1.1.2.2] with x hx hr
    exact square_formula hx hr
  refine (weighted_bound hf.1.1.1 hg).trans ?_
  rw [integral_congr_ae hq,integral_add (mixedK_integrable hf.1.1.1 hh).integrableOn hi.integrableOn]
  exact add_le_add he (setIntegral_le_integral hi (Eventually.of_forall fun x =>
    mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (density_nonneg F x)))

end Contact

end HubbardRegion
