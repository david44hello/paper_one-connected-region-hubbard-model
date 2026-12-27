-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.Divide
public import HubbardRegion.Size.Geometry

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Size
open Ortho Variation Growth HubbardSurface.Sec1
variable {d : Dim} {j : ℕ} {F G H : Field d (Space d) j}
  {y : Space d} {r s t g L K δ : ℝ}

abbrev diskCut (y : Space d) (r K : ℝ) :=
  Bundle (whole d) (fun _ : Fin 1 => y) (fun _ => r) K

lemma disk_cut (h : ShellCut d K) (y : Space d) (hr : 0 ≤ r) :
    Nonempty (diskCut y r (Real.pi/2*K)) := by
  obtain ⟨φ,hφ,h₀,h₁,hl⟩ := h y r hr
  obtain ⟨χ,dχ,η,dη,hc⟩ := pair_cut (atlas_any d (r+1)) le_rfl (by linarith)
    hφ h₀ h₁ hl
  exact ⟨⟨fun _ => χ,fun _ => dχ,fun _ => η,fun _ => dη,fun _ => hc,
    fun i k h => (h (Subsingleton.elim _ _)).elim⟩⟩

variable (B : diskCut y r K)

lemma complementary (x : Space d) : (B.inner 0 x)^2 + (B.weight x)^2 = 1 := by
  simpa [Bundle.weight,Fin.sum_univ_one] using (B.pair 0).partition x

lemma gram_cut (hf : Admissible (whole d) F) :
    gram (whole d) (B.piece F 0) + gram (whole d) (B.rest F) = 1 := by
  have hp := B.piece_h1 (whole_atlas d) hf.1 0
  have hq := B.rest_h1 (whole_atlas d) hf.1
  rw [← hf.2.1]
  ext i k
  rw [Matrix.add_apply,gram,gram,gram,Matrix.of_apply,Matrix.of_apply,Matrix.of_apply,
    ← integral_add (pairing (hp i).1 (hp k).1) (pairing (hq i).1 (hq k).1)]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  simp only [Bundle.piece,Bundle.rest,weighted,RCLike.real_smul_eq_coe_smul (K := ℂ) _ (F.value _ x),inner_smul_real_left,inner_smul_real_right,
    smul_smul,← sq,← add_smul,complementary B,one_smul]

lemma far_volume (hf : Competitor (whole d) F) :
    volume.real (phase F \ Metric.ball y (r+1)) ≤ volume.real (phase (B.rest F)) := by
  apply measureReal_mono _ (measure_ne_top_of_subset (Contact.weighted_subset F B.weight B.diff) hf.2.1)
  rintro x ⟨hx,hn⟩
  have ho : ∀ i : Fin 1, x ∉ localBall (whole d) y (r+1) := by
    intro i; rwa [Slab.whole_ball]
  change 0 < density (B.rest F) x
  simpa only [Bundle.rest,weighted,(B.outside ho).1,one_smul,density] using
    (show 0 < density F x from hx)


def localMass (F : Field d (Space d) j) (y : Space d) (r : ℝ) :=
  ∫ x in Metric.ball y r, density F x

def localPhase (F : Field d (Space d) j) (y : Space d) (r : ℝ) :=
  phaseVolume (whole d) F y r

def slopeCost (d : Dim) (K : ℝ) := 2*(d.toNat:ℝ)*K^2

lemma disk_error (hf : Competitor (whole d) F) :
    (∫ x, B.bill F 0 x) ≤ slopeCost d K * (localMass F y (r+1) - localMass F y r) := by
  have h := B.pair 0
  let S := Metric.ball y (r+1) \ Metric.ball y r
  have he (x) (hx : x ∉ S) : B.bill F 0 x = 0 := by
    by_cases hi : x ∈ Metric.ball y r
    · rw [← Slab.whole_ball] at hi
      simp [Bundle.bill,gradientSq,h.left.flat (whole_atlas d) x hi,
        h.right.flat (whole_atlas d) x hi]
    have hn : x ∉ Metric.ball y (r+1) := fun hh => hx ⟨hh,hi⟩
    rw [← Slab.whole_ball] at hn
    exact (B.away F 0 hn).2.1
  have hd : Integrable (density F) volume := density_integrable hf.1.1
  have hb : Integrable (B.bill F 0) volume := B.bill_int (whole_atlas _) hf.1.1 _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero he,localMass,localMass,
    ← setIntegral_sdiff Metric.isOpen_ball.measurableSet hd.integrableOn
      (Metric.ball_subset_ball (by linarith : r ≤ r+1)),← integral_const_mul]
  refine integral_mono hb.integrableOn (hd.const_mul _).integrableOn fun x => ?_
  exact mul_le_mul_of_nonneg_right (by
    unfold slopeCost
    linarith only [Bundle.gradient_bound h.left x,Bundle.gradient_bound h.right x])
    (density_nonneg F x)

end Size

end HubbardRegion
