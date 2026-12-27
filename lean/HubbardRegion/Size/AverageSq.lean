-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.Localizer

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

lemma square_average {μ : Measure X} [IsFiniteMeasure μ] (hu : MemLp u 2 μ)
    (hv : 0 < μ.real Set.univ) :
    (∫ x, u x ∂μ)^2 ≤ μ.real Set.univ * ∫ x, u x^2 ∂μ := by
  let a := (∫ x, u x ∂μ)/μ.real Set.univ
  have hi := hu.integrable (by norm_num)
  have he := integral_mono (hi.const_mul (2*a)) ((integrable_const (a^2)).add hu.integrable_sq)
    (fun x => show 2*a*u x ≤ a^2+(u x)^2 by linarith [sq_nonneg (a-u x)])
  simp only [Pi.add_apply,integral_const_mul,integral_add (integrable_const _) hu.integrable_sq,
    integral_const,smul_eq_mul] at he
  unfold a at he
  field_simp at he
  linarith only [he]

def meanFactor (d : Dim) (C : ℝ) :=
  (C/(1/2)^d.toNat)^2 * (unitBall d * (1/2)^d.toNat)

lemma factor_pos (d : Dim) (hc : 0 < C) : 0 < meanFactor d C := by
  have := unitBall_pos d
  unfold meanFactor
  positivity

lemma Mean.square (h : Mean D G C u) (ha : Atlas D 1) (hg : Admissible D G)
    (p : Space d) :
    u (D.cover p)^2 ≤ meanFactor d C * ∫ x in localBall D p (1/2), density G x ∂D.vol := by
  let S := localBall D p (1/2)
  obtain ⟨_,hd,_⟩ := ha.around p
  letI : IsFiniteMeasure (D.vol.restrict S) := isFiniteMeasure_restrict.mpr (hd.locallyFinite _ _).ne
  have hv : (D.vol.restrict S).real Set.univ = unitBall d * (1/2)^d.toNat := by
    rw [measureReal_def,Measure.restrict_apply_univ]
    exact ha.ball_volume p (by norm_num) (by norm_num)
  have hp : 0 < (D.vol.restrict S).real Set.univ := by rw [hv]; have := unitBall_pos d; positivity
  have hm : MemLp (magnitude G) 2 D.vol := by
    apply (memLp_two_iff_integrable_sq_norm
      (Real.continuous_sqrt.comp_aestronglyMeasurable
        (measurable_density hg.1).aestronglyMeasurable)).mpr
    simpa only [Real.norm_eq_abs,sq_abs,Real.sq_sqrt (density_nonneg G _)] using!
      (density_integrable hg.1)
  have hu : MemLp u 2 (D.vol.restrict S) := hm.restrict _ |>.ae_eq (ae_restrict_of_ae h.ae.symm)
  have hi := square_average hu hp
  have hx : (∫ x in S, u x^2 ∂D.vol) = ∫ x in S, density G x ∂D.vol :=
    integral_congr_ae ((ae_restrict_of_ae h.ae).mono fun x hx => by dsimp only; rw [hx,sq_magnitude])
  rw [hv,hx] at hi
  refine (pow_le_pow_left₀ (h.nonneg _) (h.avg p (1/2) (by norm_num) (by norm_num)) 2).trans ?_
  rw [mul_pow,meanFactor,mul_assoc]
  exact mul_le_mul_of_nonneg_left hi (sq_nonneg _)

def peak (u : X → ℝ) := sSup (Set.range fun x => u x^2)

lemma Mean.peak (h : Mean D G C u) (ha : Atlas D 1) (hg : Admissible D G) (hc : 0 < C)
    (x : X) : u x^2 ≤ Size.peak u := by
  refine le_csSup ⟨meanFactor d C * j,?_⟩ (Set.mem_range_self x)
  rintro _ ⟨y,rfl⟩
  obtain ⟨p,rfl⟩ := ha.onto y
  refine (h.square ha hg p).trans (mul_le_mul_of_nonneg_left ?_ (factor_pos d hc).le)
  refine (setIntegral_le_integral (density_integrable hg.1)
    (Eventually.of_forall (density_nonneg G))).trans_eq ?_
  rw [← trace_gram hg.1,hg.2.1]
  simp

lemma Mean.unit_mass (h : Mean D G C u) (ha : Atlas D 1) (hg : Admissible D G) (hc : 0 < C)
    (p : Space d) :
    (∫ x in localBall D p 1, density G x ∂D.vol) ≤ unitBall d * Size.peak u := by
  obtain ⟨_,hd,_⟩ := ha.around p
  have hle : density G ≤ᵐ[D.vol.restrict (localBall D p 1)] (fun _ => Size.peak u) := by
    filter_upwards [ae_restrict_of_ae h.ae] with x hx
    rw [← sq_magnitude,← hx]
    exact h.peak ha hg hc x
  refine (integral_mono_ae (density_integrable hg.1).integrableOn
    (integrableOn_const (hd.locallyFinite _ _).ne) hle).trans_eq ?_
  rw [setIntegral_const,smul_eq_mul,ha.ball_volume p one_pos le_rfl,one_pow,mul_one]
  rfl

end Size

end HubbardRegion
