-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.Iteration
public import HubbardRegion.Size.Diameter
public import HubbardRegion.Pieces.BallAverage

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Size
open Growth HubbardSurface.Sec1
variable {d : Dim} {j K N : ℕ} {c C B e M : ℝ}
  {F : Field d (Space d) j} {l : Period} {T : Field d (Torus d l) j}

lemma empty_far (hj : 1 ≤ j) (hf : Minimizes (whole d) F) (he : 0 < e) :
    Sparse (whole d) F (fun _ => True) e := by
  intro s hs _
  obtain ⟨hk,_,ha⟩ := ((theorem_1_2 d).1 j hj).1 F hf
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Space d)).mp hk.isBounded
  let q : Space d := WithLp.toLp 2 fun _ => R + s
  have hd : 0 < d.toNat := by cases d <;> decide
  let i : Fin d.toNat := ⟨0,hd⟩
  have hx : Disjoint (support (whole d) F) (localBall (whole d) q s) := by
    apply Set.disjoint_left.mpr
    rintro _ hx ⟨x,hy,rfl⟩
    have hu : ‖x‖ ≤ R := by simpa [whole,Metric.mem_closedBall] using hR hx
    have hv := (PiLp.norm_apply_le x i).trans hu
    have hw := PiLp.norm_apply_le (x-q) i
    rw [Metric.mem_ball,dist_eq_norm] at hy
    rw [Real.norm_eq_abs] at hv
    rw [PiLp.sub_apply,Real.norm_eq_abs] at hw
    have heq : q i = R + s := rfl
    linarith only [heq,hy,hw,(abs_le.mp hv).2,neg_le_abs (x i-q i)]
  refine ⟨q,?_⟩
  have hh : phase F ∩ localBall (whole d) q s =ᵐ[(whole d).vol]
      support (whole d) F ∩ localBall (whole d) q s := ha.symm.inter (ae_eq_refl _)
  rw [phaseVolume,measure_congr hh,Set.disjoint_iff_inter_eq_empty.mp hx,
    measure_empty,ENNReal.toReal_zero]
  positivity

lemma translated {q : Space d} {s : ℝ} :
    localBall (periodic d l) q s ⊆
      {y | (periodic d l).cover q - y ∈ localBall (periodic d l) 0 s} := by
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨q-x,Metric.mem_ball.mpr ?_,?_⟩
  · rwa [dist_zero_right,← dist_eq_norm,dist_comm]
  ext i
  simp [periodic]

def unitBall (d : Dim) := volume.real (Metric.ball (0 : Space d) 1)

lemma torus_average {s : ℝ} (hs : 0 < s) (hl : s ≤ l.val / 8)
    (hh : ∀ p, (e*s)^d.toNat ≤ phaseVolume (periodic d l) T p s) (he : 0 < e) :
    e^d.toNat * l.val^d.toNat ≤ unitBall d * ((periodic d l).vol (phase T)).toReal := by
  let D := periodic d l
  let : IsFiniteMeasure D.vol :=
    ⟨by rw [volume_periodic]; exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top⟩
  let : D.vol.IsAddRightInvariant := by unfold D periodic; dsimp; infer_instance
  have ha := torus_atlas d l
  have ht : Atlas D (l.val/4) := ⟨ha.cont,ha.onto,ha.shift,fun p => big_chart p l⟩
  have hv := Pieces.ball_average D.vol (D.vol.restrict (phase T)) (ball_meas ht 0 s)
    (show 0 ≤ (e*s)^d.toNat by positivity)
  have hv' : (e*s)^d.toNat * (D.vol Set.univ).toReal ≤
      (D.vol (localBall D 0 s)).toReal * ((D.vol.restrict (phase T)) Set.univ).toReal := by
    apply hv
    intro z
    obtain ⟨q,rfl⟩ := ht.onto z
    have hq := hh q
    rw [mass_restrict ht] at hq
    exact hq.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono translated))
  have hx := ht.ball_volume 0 hs (by linarith [l.property])
  rw [measureReal_def] at hx
  rw [Measure.restrict_apply_univ,hx,volume_periodic,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal l.property.le,mul_pow] at hv'
  apply le_of_mul_le_mul_left _ (pow_pos hs d.toNat)
  unfold unitBall
  unfold D at hv'
  linarith only [hv']

lemma sparse_if (he : 0 < e) (hj : 1 ≤ j) (ht : Minimizes (periodic d l) T)
    (hm : unitBall d * cost (whole d) 1 < exchangeDensity d.toNat * e^d.toNat * M)
    (hl : M*j ≤ l.val^d.toNat) (hc : cost (periodic d l) j ≤ cost (whole d) j) :
    Sparse (periodic d l) T (fun s => s ≤ l.val/8) e := by
  intro s hs hs'
  by_contra! hn
  have hu := torus_average hs hs' hn he
  have ha := exchangeDensity_pos d
  have h₁ : exchangeDensity d.toNat * ((periodic d l).vol (phase T)).toReal ≤
      (j:ℝ) * cost (whole d) 1 :=
    le_trans (le_add_of_nonneg_left (integral_nonneg (kineticDensity_nonneg T)))
      (ht.2.le.trans (hc.trans (cost_le_singletons (theorem_1_2 d).2 j)))
  have h₂ : 0 ≤ unitBall d := ENNReal.toReal_nonneg
  linarith only [mul_lt_mul_of_pos_right hm (by exact_mod_cast hj : 0 < (j:ℝ)),
    mul_le_mul_of_nonneg_left h₁ h₂,mul_le_mul_of_nonneg_left hu ha.le,
    mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ exchangeDensity d.toNat * e^d.toNat)]

end Size

end HubbardRegion
