-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Variation.Section

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Radial
open Variation Growth Contact Closure
variable {d : Dim} {X : Type} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  [T2Space X] {D : Geometry d X} [IsLocallyFiniteMeasure D.vol]
  {u : X → ℝ} {du : Fin d.toNat → X → ℝ} {s r R Λ : ℝ}

variable {m : ℝ}

lemma torus_ae {l : Period} {u : Torus d l → ℝ} {du : Fin d.toNat → Torus d l → ℝ}
    (hΛ : 0 ≤ Λ) (hu : RealSobolev (periodic d l) u du) (h0 : ∀ x, 0 ≤ u x)
    (hw : WeakBound (periodic d l) u du Λ) :
    ∀ᵐ z ∂(periodic d l).vol, ∀ r : ℝ, 0 < r → r ≤ min 1 (l.val/4) →
      u z ≤ meanConst d Λ / r^d.toNat *
        ∫ x in localBall (periodic d l) (Pieces.torusSec d l z) r, u x ∂(periodic d l).vol := by
  let : IsFiniteMeasure (periodic d l).vol :=
    ⟨by rw [volume_periodic]; exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top⟩
  have hd := torus_atlas d l
  have hl := Pieces.locallyIntegrable_comp_cover d l hu.1
  have he := mean_ae hΛ hl (fun y => h0 _)
  filter_upwards [(section_preserving d l).quasiMeasurePreserving.ae (ae_restrict_of_ae he)]
    with z hz r hr hr'
  have hh := hz r hr (hr'.trans (min_le_left _ _))
    (fun _ hs hsr => on_cover hd hu hw hl _ hs (hsr.trans_le hr'))
  rw [integral_lift hd hu.1 _ hr']
  simpa only [Function.comp_apply,Pieces.cover_torusSec] using hh

lemma weak_mean_torus (d : Dim) (l : Period) (m Λ : ℝ) (hm : 0 ≤ m) (hΛ : 0 ≤ Λ) :
    WeakMean (periodic d l) m Λ (min 1 (l.val/4)) := by
  classical
  let D := periodic d l
  let : IsFiniteMeasure D.vol :=
    ⟨by rw [volume_periodic]; exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top⟩
  let R := min 1 (l.val/4)
  have hR : 0 < R := lt_min one_pos (div_pos l.property (by norm_num))
  let k := meanConst d Λ
  have hk : 0 < k := meanConst_pos _ _
  let M := D.vol.real Set.univ + m
  have hM : 0 ≤ M := add_nonneg ENNReal.toReal_nonneg hm
  let C := k + k/R^d.toNat * M
  have hc : k ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C,hk.trans_le hc,fun u du hu h0 hm' hw => ?_⟩
  let P := fun z => ∀ r : ℝ, 0 < r → r ≤ R →
    u z ≤ k/r^d.toNat * ∫ x in localBall D (Pieces.torusSec d l z) r, u x ∂D.vol
  let v := fun z => if P z then u z else 0
  have he : v =ᵐ[D.vol] u := (torus_ae hΛ hu h0 hw).mono fun z hz => ite_eq_left (show P z from hz)
  have hn (z) : 0 ≤ v z := by unfold v; split; exact h0 _; exact le_rfl
  have hmean (z) (r : ℝ) (hr : 0 < r) (hr' : r ≤ R) :
      v z ≤ k/r^d.toNat * ∫ x in localBall D (Pieces.torusSec d l z) r, u x ∂D.vol := by
    unfold v
    split
    · rename_i hp; exact hp r hr hr'
    · exact mul_nonneg (by positivity) (integral_nonneg h0)
  have hmass : (∫ x, u x ∂D.vol) ≤ M := by
    have hi : MemLp u 2 D.vol := hu.1
    have hh := integral_mono (hi.integrable (by norm_num))
      ((integrable_const (1:ℝ)).add hi.integrable_sq) (fun x => show u x ≤ 1 + u x^2 by
        nlinarith [sq_nonneg (u x-1)])
    simp only [Pi.add_apply,integral_add (integrable_const _) hi.integrable_sq,integral_const,
      smul_eq_mul,mul_one] at hh
    exact hh.trans (add_le_add_right hm' _)
  refine ⟨v,he,fun z => ⟨hn z,?_⟩,?_⟩
  · have hl := setIntegral_le_integral ((show MemLp u 2 D.vol from hu.1).integrable (by norm_num))
      (s := localBall D (Pieces.torusSec d l z) R) (Eventually.of_forall h0)
    exact (hmean z R hR le_rfl).trans ((mul_le_mul_of_nonneg_left (hl.trans hmass)
      (by positivity : 0 ≤ k/R^d.toNat)).trans (le_add_of_nonneg_left hk.le))
  intro y r hr hr'
  have hb := same_ball (torus_atlas d l) (Pieces.cover_torusSec d l (D.cover y)) r
  have hl := hmean (D.cover y) r hr hr'
  rw [hb] at hl
  rw [integral_congr_ae (show v =ᵐ[(periodic d l).vol.restrict (localBall (periodic d l) y r)] u
    from ae_restrict_of_ae he)]
  exact hl.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc (by positivity))
    (integral_nonneg h0))

end Radial

end HubbardRegion
