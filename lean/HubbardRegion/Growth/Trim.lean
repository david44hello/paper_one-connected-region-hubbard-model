-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Growth.Product
public import HubbardRegion.Growth.Descend

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Growth
open Ortho Closure Variation
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X]
  {D : Geometry d X} {F G : Field d X j} {x : X}

variable [TopologicalSpace X] [OpensMeasurableSpace X] [T2Space X]
  {R r : ℝ} {p : Space d}

omit [T2Space X] in
lemma trim_of_bump (h : Atlas D R) {S T : Set X} {a : X → ℝ}
    {da : Fin d.toNat → X → ℝ} {L : ℝ}
    (ha : ∀ x, a x ∈ Set.Icc (0:ℝ) 1)
    (hs : ContDiff ℝ ∞ (a ∘ D.cover))
    (hd : ∀ k x, da k (D.cover x) = fderiv ℝ (a ∘ D.cover) x (axis (d := d) k))
    (hl : ∀ k x, ‖da k x‖ ≤ L) (hin : ∀ x ∈ S, a x = 1)
    (hout : ∀ x ∉ T, a x = 0)
    (hf : SobolevTuple D F) :
    ∃ G, Trims D F G S T (2*L) := by
  let b := fun x => 1 - a x * a x
  let db := fun k x => -(2 * a x * da k x)
  have hb (x) : b x ∈ Set.Icc (0:ℝ) 1 := by
    unfold b
    constructor <;> nlinarith [(ha x).1,(ha x).2]
  have hb' : ContDiff ℝ ∞ (b ∘ D.cover) := contDiff_const.sub (hs.mul hs)
  have he (k x) : db k (D.cover x) = fderiv ℝ (b ∘ D.cover) x (axis (d := d) k) := by
    let v := axis (d := d) k
    change -(2 * (a ∘ D.cover) x * da k (D.cover x)) =
      fderiv ℝ (fun y => 1 - (a ∘ D.cover) y * (a ∘ D.cover) y) x v
    have hdif := hs.differentiable (by simp) x
    rw [hd, fderiv_const_sub, fderiv_fun_mul hdif hdif]
    simp only [v,neg_apply,add_apply,
      smul_apply,smul_eq_mul]
    ring
  have hd' (k x) : |db k x| ≤ a x * (2*L) := by
    have hh := hl k x
    rw [Real.norm_eq_abs] at hh
    unfold db
    rw [abs_neg, abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) (ha x).1)]
    linarith only [mul_le_mul_of_nonneg_left hh (ha x).1]
  have hm := (h.down_cont hb'.continuous).aemeasurable (μ := D.vol)
  have hmb : MemLp b ∞ D.vol :=
    memLp_top_of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hb x).1]; exact (hb x).2)
  have hmd (k) : MemLp (db k) ∞ D.vol := by
    have hdc : Continuous (db k) := by
      apply h.down_cont
      simp only [Function.comp_def,he]
      exact (hb'.continuous_fderiv (by simp)).clm_apply continuous_const
    apply memLp_top_of_bound hdc.aestronglyMeasurable (2*L)
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs]
    exact (hd' k x).trans (mul_le_of_le_one_left
      (mul_nonneg (by norm_num) ((norm_nonneg _).trans (hl k x))) (ha x).2)
  refine ⟨weighted F b db, smooth_weight hf hmb hmd hb' he,
    ⟨b,hm,Eventually.of_forall fun x => ⟨hb x,fun i => rfl⟩⟩,?_,?_,?_⟩
  · intro x hx
    constructor
    · by_contra hn
      simp [phase,density,weighted,zero_off_phase F hn] at hx
    · intro hin'
      simp [phase,density,weighted,b,hin x hin'] at hx
  · intro x hx
    simp [weighted,b,db,hout x hx]
  · intro x _
    exact ⟨a x,b x,fun k => db k x,ha x,by simp [b,pow_two],fun k => hd' k x,
      fun i => rfl,fun i k => rfl⟩

end Growth

end HubbardRegion
