-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.Thin
public import HubbardRegion.Size.Mass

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

variable {K : ℕ} {c C B a e : ℝ} {ok : ℝ → Prop}

lemma cube_inside (hs : 0 < s) {b : ℝ} (hb : b ≤ s/8) (p : Space d) :
    closedCube D p b ⊆ localBall D p (s/4) := by
  apply Set.image_mono
  intro x hx
  rw [Metric.mem_ball,dist_eq_norm,← sq_lt_sq₀ (norm_nonneg _) (by positivity),
    EuclideanSpace.real_norm_sq_eq]
  have h₁ : (∑ i, ((x-p) i)^2) ≤ ∑ _i : Fin d.toNat, (s/16)^2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [PiLp.sub_apply,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by linarith only [hx i,hb]) _
  refine lt_of_le_of_lt h₁ ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hd : (d.toNat:ℝ) ≤ 3 := by cases d <;> norm_num [Dim.toNat]
  linarith only [sq_pos_of_pos hs,mul_le_mul_of_nonneg_right hd (sq_nonneg (s/16))]

lemma selected_estimate (h : Scales d c C B K N e) (hs : 0 < s)
    (hl : 4 + 4 * boundRatio d N < s) (u v : Fin N → ℝ)
    (hu : ∀ i, (e*s)^d.toNat ≤ u i ∧ c ≤ u i ∧ u i ≤ v i)
    (hv : ∑ i, v i ≤ boundRatio d N * (e*s)^d.toNat)
    (hz : s/4 * ((∑ i, v i) - ∑ i, u i) ≤ boundRatio d N * (e*s)^d.toNat) :
    ∃ f : Fin K ↪ Fin N,
      C * (∑ i, (v (f i) - u (f i))) + C * (1+∑ i, v (f i))^exponent d <
        ∑ i, (u (f i))^exponent d := by
  let a := (e*s)^d.toNat
  have ha : 0 < a := pow_pos (mul_pos h.he hs) _
  have hn (i) := ((ha.le.trans (hu i).1).trans (hu i).2.2)
  have hband (i) : a ≤ u i ∧ u i ≤ boundRatio d N * a :=
    ⟨(hu i).1, (hu i).2.2.trans ((Finset.single_le_sum (fun i _ => hn i)
      (Finset.mem_univ _)).trans hv)⟩
  obtain ⟨f,W,hW,hf⟩ := h.group a ha u hband
  have hz' := subsum f (u := fun i => v i - u i) (fun i => sub_nonneg.mpr (hu i).2.2)
  rw [Finset.sum_sub_distrib (s := Finset.univ (α := Fin N))] at hz'
  obtain ⟨h₁,h₂⟩ := h.small_shell hs hl hz
  have hh : (∑ i, v (f i)) ≤ 2*K*W + a := by
    have hl' : (∑ i, u (f i)) ≤ ∑ _i : Fin K, 2*W :=
      Finset.sum_le_sum fun i _ => (hf i).2
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hl'
    rw [Finset.sum_sub_distrib] at hz'
    linarith only [hl',hz',show (∑ i, v i) - ∑ i, u i ≤ a from h₁]
  let i : Fin K := ⟨0,h.hK⟩
  refine ⟨f,lt_of_lt_of_le (h.combine ha hW ((hu (f i)).2.1.trans (hf i).2)
    hh (Finset.sum_nonneg fun i _ => hn (f i))
    ((mul_le_mul_of_nonneg_left hz' h.hC.le).trans h₂)) ?_⟩
  calc
    _ = ∑ _i : Fin K, W^exponent d := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
      Real.rpow_le_rpow (ha.le.trans hW) (hf i).1 (exponent_pos d).le

lemma crowded (h : Scales d c C B K N e) (hg : Competitor D G)
    (hs : 0 < s) (hl : 4 + 4 * boundRatio d N < s)
    (hc : c < boundRatio d N * (e*s)^d.toNat)
    (hb : Pieces D G ok c B C) (hk : ∀ u ≤ s, 0 ≤ u → ok u)
    (y : Fin N → Space d)
    (hd : Pairwise (fun i k => Disjoint (localBall D (y i) s) (localBall D (y k) s)))
    (hm : ∀ u ≤ s, (∑ i, phaseVolume D G (y i) u) ≤ boundRatio d N * (e*s)^d.toNat)
    (hu : ∀ i, (e*s)^d.toNat ≤ phaseVolume D G (y i) (s/2) ∧
      c ≤ phaseVolume D G (y i) (s/2)) :
    ∀ p, ¬ Disjoint (localBall D p (s/4)) (support D G) := by
  intro p hp
  let w (u : ℝ) (i : Fin N) := phaseVolume D G (y i) u
  have hn (u : ℝ) (i : Fin N) : 0 ≤ w u i := ENNReal.toReal_nonneg
  have hs' : 4 ≤ s := by linarith only [hl,ratio_pos d h.hN]
  obtain ⟨t,ht,ht',hz⟩ := shell_sum hs' (fun u => ∑ i, w u i)
    (fun u => Finset.sum_nonneg (fun i _ => hn u i)) hm
  have ht₀ : 0 ≤ t := by linarith
  have ht₁ (i) := mass_le hg (y i) ht
  obtain ⟨f,hf⟩ := selected_estimate h hs hl (w t) (w (t+1))
    (fun i => ⟨(hu i).1.trans (ht₁ i),(hu i).2.trans (ht₁ i),mass_le hg _ (by linarith)⟩)
    (hm _ ht') hz
  apply hf.not_ge
  refine hb K (fun i => y (f i)) (fun _ => t) (fun _ => ⟨ht₀,hk _ ht' (by linarith)⟩)
    (fun i k hne => (hd (f.injective.ne hne)).mono
      (Set.image_mono (Metric.ball_subset_ball ht')) (Set.image_mono (Metric.ball_subset_ball ht')))
    (fun i => (hu (f i)).2.trans (ht₁ _)) ⟨p, hp.mono_left ?_⟩
  exact cube_inside hs (h.cube_size hs hc ((subsum f (hn (t+1))).trans (hm _ ht'))
    (Finset.sum_nonneg fun i _ => hn _ (f i))) p

end Size

end HubbardRegion
