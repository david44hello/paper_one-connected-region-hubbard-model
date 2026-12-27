-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.Mean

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
def UniformTrim (d : Dim) (K : ℝ) :=
  ∀ {X : Type} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X] [T2Space X]
    {D : Geometry d X}, Atlas D 1 → ∀ (p : Space d) (r : ℝ), 0 < r → r ≤ 1 →
    ∀ {j : ℕ} (F : Field d X j), SobolevTuple D F →
    ∃ G, Trims D F G (localBall D p (r/2)) (localBall D p r) (K/r)

lemma uniform_trim (d : Dim) : ∃ K, 0 < K ∧ UniformTrim d K := by
  obtain ⟨K,hK,hb⟩ := ball_bump d
  refine ⟨2*K,by positivity,?_⟩
  intro X _ _ _ _ D h p r hr hr' j F hf
  obtain ⟨f,hs,hc,ht,hf₀,hin,hd⟩ := hb p r hr
  obtain ⟨σ,hσ,hmem,hs',hd'⟩ := h.descend hr' hs hc ht
  rw [mul_div_assoc]
  refine trim_of_bump (a := f ∘ σ)
    (da := fun k y => fderiv ℝ f (σ y) (axis (d := d) k)) h
    (fun x => hf₀ _) hs' ?_ (fun k x => hd _ _) ?_ ?_ hf
  · intro k x
    exact congrArg (fun A : Space d →L[ℝ] ℝ => A (axis (d := d) k)) (hd' x).symm
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨U,hU,hsub⟩ := h.around p
    have hx' : x ∈ Metric.ball p r := Metric.ball_subset_ball (half_le_self hr.le) hx
    have hB := (Metric.ball_subset_ball hr').trans hsub
    have he := hU.inj (hB (hmem _ (Set.mem_image_of_mem _ hx'))) (hB hx') (hσ _)
    simp only [Function.comp_apply,he,hin x hx]
  · intro y hy
    exact image_eq_zero_of_notMem_tsupport (f := f) (x := σ y) (fun hx => hy ⟨_,ht hx,hσ _⟩)

lemma unitBall_pos (d : Dim) : 0 < unitBall d :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne

lemma Stable.trim_cost {H : Field d X j} {S T : Set X} {L : ℝ} (h : Stable D G Λ)
    (ht : Trims D G H S T L) (hm : MeasurableSet S) (hn : MeasurableSet T) :
    exchangeDensity d.toNat * D.vol.real (S ∩ phase G) ≤
      2 * ((d.toNat:ℝ) * L^2 + Λ) * ∫ x in T, density G x ∂D.vol := by
  have hp := exchangeDensity_pos d
  have he := measureReal_sdiff_add_inter hm h.valid.2.1
  rw [Set.inter_comm] at he
  have hv := measureReal_mono ht.inside (ne_top_of_le_ne_top h.valid.2.1
    (measure_mono Set.sdiff_subset))
  have hh := h.vary H ht.sobolev ht.contracts
  have hkin := ht.kinetic h.valid.1 hn
  have hloss := mul_le_mul_of_nonneg_left (ht.loss h.valid.1.1 hn) h.nonneg
  have h₀ : 0 ≤ ∫ x in T, density G x ∂D.vol := integral_nonneg (density_nonneg G)
  have h₁ := mul_nonneg (add_nonneg (by positivity : 0 ≤ (d.toNat:ℝ)*L^2) h.nonneg) h₀
  unfold energy at hh
  simp only [measureReal_def] at he hv ⊢
  linarith only [hh,hkin,hloss,h₁,mul_le_mul_of_nonneg_left (show (D.vol (phase H)).toReal +
    (D.vol (S ∩ phase G)).toReal ≤ (D.vol (phase G)).toReal by linarith only [hv,he]) hp.le]

def Small (d : Dim) (K C Λ c : ℝ) :=
  0 < c ∧ 2*((d.toNat:ℝ)*K^2+|Λ|)*c^2*unitBall d ≤
    exchangeDensity d.toNat / (4*C*4^d.toNat)

lemma small_exists (d : Dim) (K Λ : ℝ) (hc : 0 < C) : ∃ c, Small d K C Λ c := by
  obtain ⟨c,hh,_,ha⟩ := choose_c d (V := unitBall d) (K := K) (exchangeDensity_pos d) hc Λ
  exact ⟨c,hh.1,ha⟩

lemma small_vanish (h : Stable D G Λ) (hA : Atlas D 1) (ht : UniformTrim d K)
    (hs : Small d K C Λ c) (hc : 0 < C) (hu : Mean D G C u)
    (p : Space d) (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1)
    (hm : ∀ᵐ x ∂D.vol.restrict (localBall D p r), magnitude G x ≤ c/2*r) :
    ∀ᵐ x ∂D.vol.restrict (localBall D p (r/2)), magnitude G x = 0 := by
  obtain ⟨_,hd,_⟩ := hA.around p
  refine iterate (R := 1) hd hu.ae hu.nonneg ?_ p r hr hr' hm
  intro y t ht₁ ht₂ hsmall
  obtain ⟨H,hH⟩ := ht hA y t ht₁ ht₂ G h.valid.1.1
  have hmass := mass_small h.valid.1.1 (hd.locallyFinite _ _)
    (hA.ball_volume y ht₁ ht₂).le hsmall
  have hphase := h.trim_cost hH (hd.measurable _ _) (hd.measurable _ _)
  exact reduce_radius hd h.valid.1.1 hu.ae hc hs.1 ht₁ hsmall
    (scale_compare d.toNat ht₁ ht₂ (unitBall_pos d) hc (exchangeDensity_pos d) hs.2 hmass
      (integral_nonneg (density_nonneg G)) hphase)
    (fun y => hu.avg y (t/4) (by positivity) (by linarith))

def seedConst (d : Dim) (C c V : ℝ) := (c/2*(1/4))/(C/(1/4)^d.toNat*V)

lemma seed_pos (d : Dim) (hC : 0 < C) (hc : 0 < c) (hv : 0 < V) :
    0 < seedConst d C c V := by unfold seedConst; positivity

theorem uniform_seed (h : Stable D G Λ) (hA : Atlas D 1) (ht : UniformTrim d K)
    (hs : Small d K C Λ c) (hc : 0 < C) (hu : Mean D G C u)
    (hv : 0 < V) (hb : ∀ x, u x ≤ V) : Seed D G (seedConst d C c V) := by
  intro p hp
  obtain ⟨_,hd,_⟩ := hA.around p
  have hsup := Density.sup_lower hd hp hb hu.ae (by norm_num : (0:ℝ) < 1/4)
    (small_vanish h hA ht hs hc hu p _ (by norm_num) (by norm_num))
  rw [seedConst, div_le_iff₀ (by positivity)]
  refine hsup.trans (csSup_le ⟨u (D.cover p),D.cover p,
    Set.mem_image_of_mem _ (Metric.mem_ball_self (by norm_num)),rfl⟩ ?_)
  rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
  have hi := Density.integral_upper h.valid.1.1 hu.ae (hd.locallyFinite y (1/4))
    (Eventually.of_forall hb)
  have hin : localBall D y (1/4) ⊆ localBall D p (1/2) := by
    simpa only [show (2:ℝ)*(1/4)=1/2 by norm_num] using (show localBall D y (1/4) ⊆ localBall D p (2*(1/4)) from ball_inclusion hy)
  have hm : (D.vol (localBall D y (1/4) ∩ phase G)).toReal ≤ phaseVolume D G p (1/2) := by
    rw [Set.inter_comm]
    exact ENNReal.toReal_mono (ne_top_of_le_ne_top h.valid.2.1 (measure_mono Set.inter_subset_left))
      (measure_mono (Set.inter_subset_inter Set.Subset.rfl hin))
  have hl := hi.trans (mul_le_mul_of_nonneg_right hm hv.le)
  linarith only [hu.avg y (1/4) (by norm_num) (by norm_num),
    mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ C/(1/4)^d.toNat)]

end Size

end HubbardRegion
