-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.Transfer
public import HubbardRegion.Size.Radius

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Size
open HubbardSurface HubbardSurface.Sec1
variable {d : Dim} {j : ℕ} {O : Set (Space d)} {n : Space d → Direction}
  {F : Field d (Space d) j} {r μ : ℝ}

variable {l : Period} {s : Sample} {ρ : Operators d s} {C W : ℝ}

open Closure
variable {U : Set (Space d)} {T : Field d (Torus d l) j}

variable {δ A B : ℝ}

lemma small_whole (h : Radius d δ A B) (hc : Concentrated d δ A) (hj : 1 ≤ j)
    (hf : Minimizes (whole d) F) :
    ∃ y : Space d, ∀ x ∈ support (whole d) F, ∀ a,
        |x a-y a| ≤ spanScale d B j / 8 := by
  have hs := h.small hj hf le_rfl ((hc j hj).1 F hf) trivial
  obtain ⟨p,hp⟩ := (((theorem_1_2 d).1 j hj).1 F hf).2.1.nonempty
  refine ⟨p,fun x hx a => ?_⟩
  have hx' : x ∈ (whole d).cover '' Metric.closedBall p (2*(spanScale d B j / 32)) :=
    Classical.byContradiction fun he => hs ⟨p,hp,x,hx,he⟩
  change x ∈ id '' _ at hx'
  rw [Set.image_id,Metric.mem_closedBall,dist_eq_norm] at hx'
  have ha := PiLp.norm_apply_le (x-p) a
  rw [PiLp.sub_apply,Real.norm_eq_abs] at ha
  linarith [abs_nonneg (x a-p a)]

lemma small_torus (h : Radius d δ A B) (hc : Concentrated d δ A) (hj : 1 ≤ j)
    (hl : spanScale d B j ≤ l.val) (hcost : cost (periodic d l) j ≤ cost (whole d) j)
    (hf : Minimizes (periodic d l) T) :
    ∃ p, support (periodic d l) T ⊆ (periodic d l).cover '' Metric.closedBall p (spanScale d B j/16) := by
  have hn : A * j ≤ l.val ^ d.toNat := by
    have hp := pow_le_pow_left₀ (span_pos h.pos hj).le hl d.toNat
    rw [span_pow] at hp
    exact (mul_le_mul_of_nonneg_right h.fits (Nat.cast_nonneg _)).trans hp
  have hs := h.small hj hf hcost ((hc j hj).2 l T hf hn) (by linarith [l.property])
  obtain ⟨x,hx⟩ := (((theorem_1_2 d).1 j hj).2 l T hf).2.1.nonempty
  obtain ⟨p,rfl⟩ := (Growth.torus_atlas d l).onto x
  rw [show 2 * (spanScale d B j / 32) = spanScale d B j / 16 by ring] at hs
  exact ⟨p,fun y hy => Classical.byContradiction fun he => hs ⟨p,hx,y,hy,he⟩⟩

lemma torus_cube {p : Space d} (hl : W ≤ l.val)
    (hh : support (periodic d l) T ⊆ (periodic d l).cover '' Metric.closedBall p (W/16)) :
    InCube (d := d) (l := l) (support (periodic d l) T) (W/4) := by
  refine ⟨(periodic d l).cover p,fun x hx a => ?_⟩
  obtain ⟨y,hy,rfl⟩ := hh hx
  rw [Metric.mem_closedBall,dist_eq_norm] at hy
  have ha := PiLp.norm_apply_le (y-p) a
  rw [PiLp.sub_apply,Real.norm_eq_abs] at ha
  change dist (y a : AddCircle l.val) (p a : AddCircle l.val) ≤ _
  rw [dist_eq_norm,← AddCircle.coe_sub,(AddCircle.norm_coe_eq_abs_iff l.val l.property.ne').mpr]
  · linarith [abs_nonneg (y a-p a)]
  rw [abs_of_pos l.property]
  linarith [l.property]

lemma unroll (hj : 1 ≤ j) (hl : W ≤ l.val) (hf : Minimizes (periodic d l) T)
    {p : Space d} (hs : support (periodic d l) T ⊆ (periodic d l).cover '' Metric.closedBall p (W/16))
    (hcost : cost (periodic d l) j ≤ cost (whole d) j) :
    cost (periodic d l) j = cost (whole d) j ∧
    ∃ G : Field d (Space d) j, Minimizes (whole d) G ∧
      (periodic d l).vol (support (periodic d l) T) = volume (support (whole d) G) := by
  obtain ⟨U,hU,hb⟩ := big_chart p l
  have hsub := hs.trans (Set.image_mono (Metric.closedBall_subset_closedBall
    (show W/16 ≤ l.val/16 by linarith)))
  obtain ⟨G,hg,hc,hz⟩ := cut_copy hj hf hsub hU hb
  obtain ⟨hc',he,hv⟩ := transport hU hg hf.1 hc hz
  have hmin : Minimizes (whole d) G :=
    ⟨hc',le_antisymm (he.trans_le (hf.2.trans_le hcost)) (cost_le hc')⟩
  have ht := (theorem_1_2 d).1 j hj
  refine ⟨hf.2.symm.trans (he.symm.trans hmin.2),G,hmin,?_⟩
  exact (measure_congr ((ht.2 l T hf).2.2)).trans
    (hv.symm.trans (measure_congr ((ht.1 G hmin).2.2).symm))

end Size

end HubbardRegion
