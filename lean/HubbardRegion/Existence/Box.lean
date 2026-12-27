-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Existence.Balls
public import HubbardRegion.Existence.Diagonal

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Direct

variable {d : Dim} {j : ℕ}

lemma normalized_bump (p : Space d) {r : ℝ} (hr : 0 < r) :
    ∃ f : Space d → Spinor, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      Function.support f ⊆ Metric.ball p r ∧ (∫ x, ‖f x‖ ^ 2) = 1 ∧
      ∀ x, ∃ z : ℂ, f x = z • spinUp := by
  let b : ContDiffBump p := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let q := fun x => (b x)^2
  have hq : 0 < ∫ x, q x := by
    refine (b.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (b.hasCompactSupport.comp_left (g := fun t : ℝ => t^2) (by simp)) (fun _ => sq_nonneg _) (x := p) ?_
    unfold q
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le), one_pow]
    exact one_ne_zero
  let c := (Real.sqrt (∫ x, q x))⁻¹
  let f := fun x => (c * b x) • spinUp
  refine ⟨f, (contDiff_const.mul b.contDiff).smul contDiff_const,
    (b.hasCompactSupport.mul_left).smul_right, ?_, ?_, ?_⟩
  · intro x hx
    change x ∈ Metric.ball p b.rOut
    rw [← b.support_eq]
    intro h
    exact hx (by simp [f, show b x = 0 from h])
  · have hn (x : Space d) : ‖f x‖ ^ 2 = c ^ 2 * q x := by
      simp [f, norm_smul, spinUp_norm, q, mul_pow]
    simp_rw [hn]
    rw [integral_const_mul]
    unfold c
    rw [inv_pow, Real.sq_sqrt hq.le, inv_mul_cancel₀ hq.ne']
  · intro x
    exact ⟨↑(c * b x), RCLike.real_smul_eq_coe_smul (K := ℂ) _ _⟩

lemma box_nonempty (d : Dim) (j : ℕ) (M : ℝ) (hM : 1 ≤ M) :
    ∃ F : Field d (Space d) j, boxClass d j M F := by
  obtain ⟨p,r,hr,hsub,hdis⟩ := small_balls d j
  choose f hs hc hf hn hv using fun i => normalized_bump (p i) hr
  let G : Field d (Space d) j :=
    ⟨f, fun i a x => fderiv ℝ (f i) x (axis (d := d) a)⟩
  have h1 : SobolevTuple (whole d) G := by
    intro i
    refine ⟨(hs i).continuous.memLp_of_hasCompactSupport (μ := volume) (hc i), fun a => ⟨?_, ?_⟩⟩
    · have ht := ((hs i).continuous_fderiv (by simp)).clm_apply
        (continuous_const (y := axis (d := d) a))
      exact ht.memLp_of_hasCompactSupport (μ := volume) ((hc i).fderiv_apply ℝ _)
    · exact weakPartial_of_C1 _ ((hs i).of_le (by simp))
  have hg : gram (whole d) G = 1 := by
    ext i k
    change (∫ x, ⟪f i x,f k x⟫_ℂ) = _
    rw [Matrix.one_apply]
    by_cases hik : i = k
    · subst k
      simp_rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
        ← Complex.ofReal_pow, integral_complex_ofReal, hn]
      simp
    · rw [ite_eq_right hik]
      apply integral_eq_zero_of_ae
      refine Eventually.of_forall fun x => ?_
      change ⟪f i x, f k x⟫_ℂ = 0
      by_cases hi : f i x = 0
      · rw [hi, inner_zero_left]
      have hk : f k x = 0 := by
        by_contra hk
        exact Set.disjoint_left.mp (hdis hik) (hf i hi) (hf k hk)
      rw [hk, inner_zero_right]
  have hu : phase G ⊆ ⋃ i, tsupport (f i) := by
    intro x hx
    by_contra h
    have hz (i) : G.value i x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hi => h (Set.mem_iUnion.mpr ⟨i,hi⟩))
    simp [phase, density, hz] at hx
  have hfin := (isCompact_iUnion (fun i => (hc i).isCompact)).measure_lt_top (μ := volume)
  refine ⟨G, Ortho.competitor_iff.mpr ⟨⟨h1, hg, Eventually.of_forall fun x =>
      ⟨spinUp, fun i => hv i x⟩⟩, ((measure_mono hu).trans_lt hfin).ne⟩, ?_⟩
  refine Eventually.of_forall fun x hx a => ?_
  by_contra h
  have hz (i) : G.value i x = 0 := by
    by_contra hi
    have ht := hsub i (hf i hi) a
    exact h ⟨ht.1, ht.2.trans hM⟩
  simp [phase, density, hz] at hx

theorem box_minimizer (d : Dim) (j : ℕ) (M : ℝ) (hM : 1 ≤ M)
    (hr : RellichOn (whole d) (euclidCube d M)) :
    ∃ F, boxClass d j M F ∧ energy (whole d) F = boxCost d j M :=
  attained_box hr (box_nonempty d j M hM)

end Direct

end HubbardRegion
