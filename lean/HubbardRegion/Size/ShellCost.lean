-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.Areas
public import HubbardRegion.Size.Split

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Size
open Growth
variable {d : Dim} {j N : ℕ} {X : Type} [MeasurableSpace X] [TopologicalSpace X]
  [OpensMeasurableSpace X] [T2Space X] {D : Geometry d X} {G : Field d X j}
  {A : Set X} {R r s t : ℝ} {p : Space d}

open Variation Ortho Contact Radial HubbardSurface.Sec1
variable {Λ K V C c : ℝ} {u : X → ℝ}

open Closure
variable {U : Set (Space d)} {χ : X → ℝ} {dχ : Fin d.toNat → X → ℝ} {φ : Space d → ℝ}

open HubbardSurface
open scoped ComplexOrder
variable {c' C' μ : ℝ}

variable {η : X → ℝ} {dη : Fin d.toNat → X → ℝ}

variable {y : Fin N → Space d} {t₀ : Fin N → ℝ}

namespace Bundle
variable (B : Bundle D y t₀ K)

lemma integral_in_phase (ha : Atlas D R) (hg : Competitor D G) {f : X → ℝ}
    (hf : Integrable f D.vol) (hz : ∀ x ∉ phase G, f x = 0) (hm : MeasurableSet A)
    (ho : ∀ x ∉ A, f x = 0) (hb : ∀ᵐ x ∂D.vol, f x ≤ C) :
    (∫ x, f x ∂D.vol) ≤ C * (D.vol.restrict (phase G)).real A := by
  have hfin := measure_ne_top_of_subset (Set.inter_subset_left (t := A)) hg.2.1
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := phase G ∩ A) (f := f)
      (by intro x hx; by_cases h : x ∈ phase G
          · exact ho x fun h' => hx ⟨h,h'⟩
          · exact hz x h)]
  refine (integral_mono_ae hf.integrableOn (integrableOn_const hfin)
    (ae_restrict_of_ae hb)).trans_eq ?_
  rw [setIntegral_const,smul_eq_mul,mul_comm,measureReal_def,measureReal_def,
    Measure.restrict_apply hm,Set.inter_comm]

def shellCost (d : Dim) (K V : ℝ) := 2*(d.toNat:ℝ)*K^2*V^2

lemma gradient_bound (h : Localizer D p r s K χ dχ) (x : X) :
    gradientSq (d := d) dχ x ≤ (d.toNat:ℝ) * K^2 := by
  calc
    _ ≤ ∑ _ : Fin d.toNat, K^2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h.deriv i x) 2
    _ = _ := by simp

lemma shell_error (ha : Atlas D R) (hg : Competitor D G)
    (hv : ∀ᵐ x ∂D.vol, magnitude G x ≤ V) (i : Fin N) :
    (∫ x, B.bill G i x ∂D.vol) ≤ shellCost d K V *
      (phaseVolume D G (y i) (t₀ i+1) - phaseVolume D G (y i) (t₀ i)) := by
  have h := B.pair i
  let ν := D.vol.restrict (phase G)
  letI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hg.2.1
  have hh := measureReal_sdiff (μ := ν) (local_mono (D := D) (y i) (t₀ i))
    (ball_meas ha _ _)
  simp_rw [mass_restrict ha]
  change _ ≤ _ * (ν.real _ - ν.real _)
  rw [← hh]
  refine integral_in_phase ha hg (B.bill_int ha hg.1.1 i)
    (fun x hx => by simp [bill,density,zero_off_phase G hx])
    ((ball_meas ha _ _).diff (ball_meas ha _ _)) ?_ ?_
  · intro x hx
    by_cases hm : x ∈ localBall D (y i) (t₀ i+1)
    · have hi : x ∈ localBall D (y i) (t₀ i) := Classical.byContradiction fun hn => hx ⟨hm,hn⟩
      simp [bill,gradientSq,h.left.flat ha x hi,h.right.flat ha x hi]
    exact (B.away G i hm).2.1
  filter_upwards [hv] with x hx
  have hd : density G x ≤ V^2 := by rw [← sq_magnitude]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hx _
  unfold bill shellCost
  exact mul_le_mul (by linarith only [gradient_bound h.left x,gradient_bound h.right x])
    hd (density_nonneg G x) (by positivity)

lemma piece_mass (ha : Atlas D R) (hg : Competitor D G)
    (hv : ∀ᵐ x ∂D.vol, magnitude G x ≤ V) (i : Fin N) :
    (∫ x, density (B.piece G i) x ∂D.vol) ≤ V^2 * phaseVolume D G (y i) (t₀ i+1) := by
  rw [mass_restrict ha]
  refine integral_in_phase ha hg (density_integrable (B.piece_h1 ha hg.1.1 i))
    (fun x hx => by simp [density,piece,weighted,zero_off_phase G hx]) (ball_meas ha _ _)
    (fun x hx => (B.away G i hx).2.2) ?_
  filter_upwards [hv] with x hx
  rw [scaled_density (G := B.piece G i) (F := G) (c := B.inner i x) (fun _ => rfl)]
  refine le_trans (mul_le_of_le_one_left (density_nonneg G x)
    (pow_le_one₀ ((B.pair i).left.range _).1 ((B.pair i).left.range _).2)) ?_
  rw [← sq_magnitude]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hx _

end Bundle

end Size

end HubbardRegion
