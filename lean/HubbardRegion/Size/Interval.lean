-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.Spread
public import HubbardRegion.Trial.Window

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

open Trial Discrete

lemma signed_size {L : ℕ} [NeZero L] (z : ZMod L) :
    |(windowCoord z:ℝ)| = (min z.val (L-z.val):ℕ) := by
  have hz := z.val_lt
  have h : |windowCoord z| = ((min z.val (L-z.val):ℕ):ℤ) := by
    by_cases hz' : 2*z.val < L
    · rw [windowCoord,ite_eq_left hz',min_eq_left (by omega),abs_of_nonneg (by omega)]
    rw [windowCoord,ite_eq_right hz',min_eq_right (by omega),abs_of_nonpos (by omega)]
    omega
  exact_mod_cast h

lemma circle_distance (l : Period) (s : Sample) (x y : Sites d s) (a : Fin d.toNat) :
    dist (embed (s := s) (d := d) l x a) (embed (s := s) (d := d) l y a) =
      (rate l s)⁻¹ * (min (x a - y a).val (s.L - (x a-y a).val) : ℕ) := by
  let z := x a-y a
  let w := unwrap s (x-y)
  let v := unwrap s y
  have hx : wrap d s.L (w+v) = x := by unfold w v; rw [map_add,rewrap,rewrap,sub_add_cancel]
  have hy : wrap d s.L v = y := rewrap _
  have he := congrFun (embed_wrap l s (w+v)) a
  have hf := congrFun (embed_wrap l s v) a
  rw [hx,vec_add,smul_add] at he
  rw [hy] at hf
  rw [he,hf,dist_eq_norm]
  change ‖((↑(((rate l s)⁻¹ • vec w + (rate l s)⁻¹ • vec v) a)) : AddCircle l.val) -
      (↑(((rate l s)⁻¹ • vec v) a) : AddCircle l.val)‖ = _
  rw [← AddCircle.coe_sub,PiLp.add_apply,add_sub_cancel_right]
  change ‖(↑((rate l s)⁻¹ * (windowCoord z:ℝ)) : AddCircle l.val)‖ = _
  have hp := l.property
  have hq := rate_pos l s
  have hh : 2 * min z.val (s.L - z.val) ≤ s.L := by omega
  have hb : (min z.val (s.L - z.val):ℕ) * (2:ℝ) ≤ s.L := by
    rw [mul_comm]; exact_mod_cast hh
  rw [(AddCircle.norm_coe_eq_abs_iff l.val hp.ne').mpr ?_,abs_mul,abs_of_pos (inv_pos.mpr hq),
    signed_size]
  rw [abs_of_pos hp,abs_mul,abs_of_pos (inv_pos.mpr hq),signed_size,inv_mul_le_iff₀ hq,rate]
  field_simp
  linarith

lemma small_configuration (hj : 1 ≤ j) (hw : 0 < W)
    {X : Finset (Sites d s)} (hx : X.card = j)
    (hs : testValue s (spread (d := d) (l := l) (j := j) W) X < W/4)
    (hr : rate l s ≤ 2*s.R d) :
    Clustered d s (2 * W * s.R d) X := by
  let u := (X.equivFinOfCardEq hx).symm
  let r := ⌊rate l s * (W/2)⌋₊
  let i : Fin j := ⟨0,hj⟩
  let x := (u i).val
  rw [testValue,dite_eq_left hx] at hs
  have hp := rate_pos l s
  have hle : (r:ℝ) ≤ rate l s * (W/2) := Nat.floor_le (by positivity)
  refine ⟨fun a => x a - (r:ZMod s.L),?_⟩
  intro y hy a
  obtain ⟨q,hq⟩ := u.surjective ⟨y,hy⟩
  have ht : dist (embed (s := s) (d := d) l x a) (embed (s := s) (d := d) l y a) < W/2 := by
    have h := near_spread hs i q a
    change dist (embed (s := s) (d := d) l x a) (embed (s := s) (d := d) l (u q).val a) < _ at h
    rwa [hq] at h
  rw [circle_distance,inv_mul_lt_iff₀ hp] at ht
  have hv := in_interval (x a-y a) (Nat.le_floor ht.le)
  rw [show y a - (x a - r) = r - (x a-y a) by abel]
  have hh : ((r - (x a-y a) : ZMod s.L).val:ℝ) ≤ 2*r := by exact_mod_cast hv
  exact hh.trans (by nlinarith)

end Size

end HubbardRegion
