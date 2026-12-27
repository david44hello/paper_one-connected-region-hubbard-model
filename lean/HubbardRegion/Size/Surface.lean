-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.Shape
public import HubbardRegion.Size.Fraction
public import HubbardRegion.Size.Dilation

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Size
open HubbardSurface HubbardSurface.Sec1
variable {d : Dim} {j : ℕ} {O : Set (Space d)} {n : Space d → Direction}
  {F : Field d (Space d) j} {r μ : ℝ}

variable {c C : ℝ}

lemma Bounds.all (h : Bounds d c C) (m : ℕ) :
    kappaConst d * m + c * (m:ℝ)^exponent d ≤ cost (whole d) m := by
  by_cases hm : 1 ≤ m
  · exact h.low m hm
  rw [show m = 0 by omega,cost_zero,Nat.cast_zero,Real.zero_rpow (exponent_pos d).ne']
  simp

lemma orbital_nonneg (n : Space d → Direction) (F : Field d (Space d) j)
    (O : Set (Space d)) (i : Fin j) : 0 ≤ orbitalEnergy (whole d) O n F i := by
  have ha := alpha_pos d
  refine integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => ?_
  exact add_nonneg (sq_nonneg _) (mul_nonneg ha.le (sq_nonneg _))

lemma partial_weak (h : Bounds d c C) (hs : SmoothTexture (whole d) O n F)
    (S : Finset (Fin j)) (hm : 0 < μ) :
    μ * (S.card:ℝ) - (∑ i ∈ S, orbitalEnergy (whole d) O n F i) ≤
      fermiL1 d * μ ^ (1+d.toReal/2) * (volume O).toReal := by
  let r := Real.sqrt (kappaConst d / μ)
  have hk := kappaConst_pos d
  have hr : 0 < r := by unfold r; positivity
  have he : r^2 = kappaConst d / μ := Real.sq_sqrt (by positivity)
  have ht := (h.all S.card).trans (scaled_trial hs hr S)
  have h0 := mul_nonneg h.pos.le (Real.rpow_nonneg (Nat.cast_nonneg S.card) (exponent d))
  apply le_of_mul_le_mul_left _ (pow_pos hr 2)
  rw [← mul_assoc,chemical_scale hr μ hm he]
  linarith only [ht,h0,congrArg (fun x => x * (S.card:ℝ)) ((eq_div_iff hm.ne').mp he)]

theorem Bounds.lower (h : Bounds d c C) : SurfaceLower d := by
  refine ⟨surfaceFactor d c,surfaceFactor_pos d h.pos,?_⟩
  intro m O n G ν hs hν q v
  let E := orbitalEnergy (whole d) O n G
  constructor
  · intro μ hm
    obtain ⟨S,hS⟩ := select m ν E hν μ
    have hu := hS.trans (partial_weak h hs S hm)
    dsimp only [q,v]
    unfold E at hu
    linarith only [hu]
  obtain ⟨S,hS⟩ := select m ν E hν (kappaConst d)
  have hu := (h.all S.card).trans (partial_trial hs S)
  have ht := surface_trade h.pos (ENNReal.toReal_nonneg (a := volume O))
    (Nat.cast_nonneg S.card) (Finset.sum_nonneg (s := S) fun i _ => orbital_nonneg n G O i) hu
  unfold E at hS
  dsimp only [q,v,exponent] at *
  linarith only [ht,hS]

end Size

end HubbardRegion
