-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.Tight

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Size
open Ortho Variation Growth HubbardSurface.Sec1
variable {d : Dim} {j : ℕ} {F G H : Field d (Space d) j}
  {y : Space d} {r s t g L K δ : ℝ}

open HubbardSurface
open scoped ComplexOrder
variable {c C M : ℝ}

open Discrete Direct
variable {S : ℕ → Field d (Space d) j} {i : Fin j}

variable (B : diskCut (0 : Space d) r K)

lemma inside_kinetic (hf : Competitor (whole d) F) :
    kinetic (whole d) (B.piece F 0) ≤ energy (whole d) F + slopeCost d K*j := by
  have h := B.kinetic_le (whole_atlas d) hf.1
  rw [Fin.sum_univ_one,Fin.sum_univ_one] at h
  have hp : 0 ≤ kinetic (whole d) (B.rest F) := integral_nonneg (kineticDensity_nonneg _)
  have hw := disk_error B hf
  have hm : 0 ≤ localMass F 0 r := integral_nonneg (density_nonneg _)
  have hk := mul_le_mul_of_nonneg_left
    ((sub_le_self _ hm).trans (localMass_le hf 0 (r+1))) (slope_nonneg d K)
  have hv := mul_nonneg (exchangeDensity_pos d).le
    (ENNReal.toReal_nonneg (a := (whole d).vol (phase F)))
  unfold energy
  exact (le_add_of_nonneg_left hp).trans (h.trans (add_le_add
    (le_add_of_nonneg_right hv) (hw.trans hk)))

lemma inside_norm (hf : Competitor (whole d) F) (i : Fin j) :
    (∫ x, ‖(B.piece F 0).value i x‖^2) ≤ 1 := by
  have h₁ : MemLp ((B.piece F 0).value i) 2 volume :=
    (B.piece_h1 (whole_atlas d) hf.1.1 0 i).1
  have h₂ : MemLp (F.value i) 2 volume := (hf.1.1 i).1
  refine le_trans (integral_mono (h₁.integrable_norm_pow (p := 2) (by decide))
    (h₂.integrable_norm_pow (p := 2) (by decide)) ?_) (unit_mass hf.1 i).le
  intro x
  have hu := (B.pair 0).left.range x
  change ‖B.inner 0 x • F.value i x‖^2 ≤ ‖F.value i x‖^2
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hu.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hu.2

lemma inside_support (F : Field d (Space d) j) (i : Fin j) (x : Space d)
    (hx : x ∉ Metric.closedBall 0 (r+1)) : (B.piece F 0).value i x = 0 := by
  have hn : x ∉ localBall (whole d) 0 (r+1) := by
    rw [Slab.whole_ball]
    exact fun h => hx (Metric.ball_subset_closedBall h)
  simp [Bundle.piece,weighted,((B.pair 0).left.outer x hn).1]

lemma cut_compact (hf : ∀ n, Competitor (whole d) (S n))
    (he : ∀ n, energy (whole d) (S n) ≤ M) (i : Fin j) :
    ∃ (k : ℕ → ℕ) (u : Space d → Spinor), StrictMono k ∧ MemLp u 2 volume ∧
      StrongL2 volume (fun n => (B.piece (S (k n)) 0).value i) u := by
  have hi (n) := B.piece_h1 (whole_atlas d) (hf n).1.1 0
  let C := max 1 ((M + slopeCost d K*j)/(alpha d/2))
  have hg (n) (a) : (∫ x, ‖(B.piece (S n) 0).grad i a x‖^2) ≤ C := by
    refine le_trans ?_ (le_max_right _ _)
    rw [le_div_iff₀ (half_pos (alpha_pos d)),mul_comm,← integral_const_mul]
    have hb := integral_mono ((((hi n i).2 a).1.integrable_norm_pow (p := 2) (by decide)).const_mul
      (alpha d / 2)) (integrable_cost (hi n)) (fun x => coercive _ x i a)
    rw [← kinetic_eq Closure.chart_whole (hi n)] at hb
    exact hb.trans ((inside_kinetic B (hf n)).trans (add_le_add (he n) le_rfl))
  obtain ⟨k,u,_,hk,hu,hs,_⟩ := Pieces.compact_rellich (d := d)
    (isCompact_closedBall (0 : Space d) (r+1)) (fun n => (B.piece (S n) 0).value i)
    (fun n => (B.piece (S n) 0).grad i) C (fun n => hi n i)
    (fun n => Eventually.of_forall (inside_support B (S n) i))
    (fun n => ⟨(inside_norm B (hf n) i).trans (le_max_left _ _),hg n⟩)
  exact ⟨k,u,hk,hu.1,hs⟩

lemma cut_distance (hf : Competitor (whole d) F) (i : Fin j) :
    lpNorm (F.value i - (B.piece F 0).value i) 2 volume ^2 ≤ tailMass F r := by
  have h₁ : MemLp ((B.piece F 0).value i) 2 volume :=
    (B.piece_h1 (whole_atlas d) hf.1.1 0 i).1
  have h₂ : MemLp (F.value i) 2 volume := (hf.1.1 i).1
  rw [lp_square (h₂.sub h₁),tailMass,← integral_indicator Metric.isOpen_ball.measurableSet.compl]
  refine integral_mono ((h₂.sub h₁).integrable_norm_pow (p := 2) (by decide))
    ((show Integrable (density F) volume from density_integrable hf.1.1).indicator
      Metric.isOpen_ball.measurableSet.compl) fun x => ?_
  rw [Pi.sub_apply]
  by_cases hx : x ∈ Metric.ball (0 : Space d) r
  · have hn : x ∈ localBall (whole d) 0 r := by rwa [Slab.whole_ball]
    simp [Bundle.piece,weighted,(B.pair 0).left.inner x hn,hx]
  rw [Set.indicator_of_mem (Set.mem_compl hx)]
  refine le_trans ?_ (Finset.single_le_sum (f := fun k => ‖F.value k x‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  have hu := (B.pair 0).left.range x
  apply pow_le_pow_left₀ (norm_nonneg _)
  change ‖F.value i x - B.inner 0 x • F.value i x‖ ≤ _
  rw [show F.value i x - B.inner 0 x • F.value i x = (1-B.inner 0 x) • F.value i x by
    rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hu.2)]
  exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hu.1)

end Size

end HubbardRegion
