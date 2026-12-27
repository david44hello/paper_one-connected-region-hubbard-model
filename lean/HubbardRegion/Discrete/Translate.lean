-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Discrete.Compact
public import HubbardRegion.Discrete.Mass
public import HubbardRegion.Pieces.DyadicShift

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Discrete
variable {d : Dim} {j : ℕ} {V X : Type} [AddCommGroup V] [AddCommGroup X]
  [MeasurableSpace X] {D : Geometry d X} {R : ℝ} {loc : X → V}
  {e : Fin d.toNat → V} {K : Kernel V}
variable [MeasurableAdd₂ X] [D.vol.IsAddRightInvariant]
  {u : X → Spinor} {C : ℝ} {N S : ℕ}

def scaledStep (D : Geometry d X) (R : ℝ) (u : X → Spinor) (a : Fin d.toNat) (s : ℕ) :=
  R * shiftSize D.vol u (D.cover (((s:ℝ)/R) • axis a))

def Controlled (D : Geometry d X) (R : ℝ) (N S : ℕ) (C : ℝ) (u : X → Spinor) :=
  ∀ a, blockAverage N S (fun s => scaledStep D R u a s ^ 2 / (s:ℝ)^2) ≤ C^2

lemma step_bound (h : Touch.Additive D) (hr : 0 < R) (hu : MemLp u 2 D.vol)
    (hN : 1 ≤ N) (hS : 1 ≤ S) (hc : 0 ≤ C) (hb : Controlled D R N S C u)
    (a : Fin d.toNat) (s : ℕ) :
    shiftSize D.vol u (D.cover (((s:ℝ)/R) • axis a)) ≤
      100 * C * ((s:ℝ)/R + 2^N*S/R) := by
  let A := scaledStep D R u a
  have ha (n) : 0 ≤ A n := mul_nonneg hr.le lpNorm_nonneg
  have hz : A 0 = 0 := by
    simp only [A,scaledStep,Nat.cast_zero,zero_div,zero_smul,h.zero,shiftSize]
    simp [show shift u 0 = u by ext; simp [shift]]
  let v := fun n : ℕ => D.cover (((n:ℝ)/R) • axis a)
  have hadd (i k : ℕ) : v (i+k) = v i + v k := by
    simp only [v,Nat.cast_add,add_div,add_smul,h _ _]
  have hplus (i k : ℕ) : A (i+k) ≤ A i + A k := by
    change R * shiftSize D.vol u (v (i+k)) ≤ R * shiftSize D.vol u (v i) + R * shiftSize D.vol u (v k)
    rw [hadd,← mul_add]
    exact mul_le_mul_of_nonneg_left (shift_add hu _ _) hr.le
  have hminus (i k : ℕ) : A i ≤ A (i+k) + A k := by
    change R * shiftSize D.vol u (v i) ≤ R * shiftSize D.vol u (v (i+k)) + R * shiftSize D.vol u (v k)
    rw [← mul_add]
    have ht := shift_add hu (v (i+k)) (-(v k))
    rw [shift_neg hu,show v (i+k) + -v k = v i by rw [hadd,add_neg_cancel_right]] at ht
    exact mul_le_mul_of_nonneg_left ht hr.le
  obtain ⟨m,hms,hm,hl⟩ := choose_block (S := S) hN (fun n => A n ^ 2 / (n:ℝ)^2)
  have hp : 1 ≤ m := hS.trans hms
  have hh := (div_le_iff₀ (by positivity : (0:ℝ) < m)).mp (hl.trans (hb a))
  rw [mul_comm (C^2)] at hh
  have hh' := Pieces.integer_shift_bound A ha hz hplus hminus m hp C hc hh s
  have ht : (m:ℝ) ≤ 2^N*S := by exact_mod_cast (show m ≤ 2^N*S by omega)
  have hle := hh'.trans (mul_le_mul_of_nonneg_left (add_le_add_right ht (s:ℝ)) (by positivity))
  rw [← add_div,← mul_div_assoc,le_div_iff₀ hr,mul_comm]
  exact hle

lemma fraction_bound (h : Mesh D R loc e) {g : V → Spinor}
    (hu : MemLp (scaled d R loc g) 2 D.vol) (a : Fin d.toNat) (s : ℝ)
    (hs : s ∈ Set.Icc (0:ℝ) 1) :
    shiftSize D.vol (scaled d R loc g) (D.cover ((s/R) • axis a)) ≤
      shiftSize D.vol (scaled d R loc g) (D.cover ((((1:ℕ):ℝ)/R) • axis a)) := by
  unfold shiftSize
  rw [← toReal_eLpNorm,← toReal_eLpNorm]
  apply ENNReal.toReal_mono ((shift_mem hu _).sub hu).eLpNorm_ne_top
  apply eLpNorm_mono ((shift_mem hu _).sub hu).aestronglyMeasurable
  intro x
  have hh := h.step a 1 x
  rw [one_smul] at hh
  simp only [Pi.sub_apply,shift,scaled,hh]
  rcases h.fraction a s hs x with hz|hz
  · rw [hz,sub_self,norm_zero]
    exact norm_nonneg _
  rw [hz]


lemma positive_shift (h : Mesh D R loc e) {g : V → Spinor}
    (hu : MemLp (scaled d R loc g) 2 D.vol) (hN : 1 ≤ N) (hS : 1 ≤ S)
    (hc : 0 ≤ C) (hb : Controlled D R N S C (scaled d R loc g))
    (a : Fin d.toNat) (r : ℝ) (hr : 0 ≤ r) :
    shiftSize D.vol (scaled d R loc g) (D.cover (r • axis a)) ≤
      100 * C * (r + 3 * (2^N*S/R)) := by
  have hp := h.pos
  let n := ⌊r * R⌋₊
  let t := r*R - n
  have hn : (n:ℝ) ≤ r*R := Nat.floor_le (by positivity)
  have ht : t ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hn,
    (sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one _).le)⟩
  have he : D.cover (r • axis a) =
      D.cover (((n:ℝ)/R) • axis a) + D.cover ((t/R) • axis a) := by
    rw [← h.add,← add_smul,← add_div,show (n:ℝ) + t = r*R by unfold t; ring,
      mul_div_cancel_right₀ _ hp.ne']
  rw [he]
  have hi := step_bound h.add hp hu hN hS hc hb a
  refine (shift_add hu _ _).trans ((add_le_add (hi n) ((fraction_bound h hu a t ht).trans
    (hi 1))).trans ?_)
  have hh : (1:ℝ) ≤ 2^N*S := by
    exact_mod_cast (hS.trans (Nat.le_mul_of_pos_left S (by positivity : 0 < 2^N)))
  rw [Nat.cast_one,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [(div_le_iff₀ hp).mpr hn,div_le_div_of_nonneg_right hh hp.le]

lemma axis_bound (h : Mesh D R loc e) {g : V → Spinor}
    (hu : MemLp (scaled d R loc g) 2 D.vol) (hN : 1 ≤ N) (hS : 1 ≤ S)
    (hc : 0 ≤ C) (hb : Controlled D R N S C (scaled d R loc g))
    (a : Fin d.toNat) (r : ℝ) :
    shiftSize D.vol (scaled d R loc g) (D.cover (r • axis a)) ≤
      100 * C * (|r| + 3 * (2^N*S/R)) := by
  rcases le_total 0 r with hr|hr
  · rw [abs_of_nonneg hr]
    exact positive_shift h hu hN hS hc hb a r hr
  have hh := positive_shift h hu hN hS hc hb a (-r) (neg_nonneg.mpr hr)
  have he : D.cover (-r • axis a) = -D.cover (r • axis a) := by
    rw [neg_smul, ← zero_sub, h.add.sub,h.add.zero,zero_sub]
  rwa [he,shift_neg hu, ← abs_of_nonpos hr] at hh


theorem shift_bound (h : Mesh D R loc e) {g : V → Spinor}
    (hu : MemLp (scaled d R loc g) 2 D.vol) (hN : 1 ≤ N) (hS : 1 ≤ S)
    (hc : 0 ≤ C) (hb : Controlled D R N S C (scaled d R loc g)) (v : Space d) :
    shiftSize D.vol (scaled d R loc g) (D.cover v) ≤
      (d.toNat:ℝ) * (100 * C) * (‖v‖ + 3 * (2^N*S/R)) := by
  let M := 100 * C * (‖v‖ + 3 * (2^N*S/R))
  have hv (t : Finset (Fin d.toNat)) :
      shiftSize D.vol (scaled d R loc g) (D.cover (∑ i ∈ t, v i • axis i)) ≤ t.card * M := by
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty,h.add.zero,shiftSize,Finset.card_empty,Nat.cast_zero,zero_mul]
      simp [show shift (scaled d R loc g) 0 = scaled d R loc g by ext; simp [shift]]
    | @insert i t hi ih =>
      rw [Finset.sum_insert hi,h.add,Finset.card_insert_of_notMem hi,Nat.cast_add,
        Nat.cast_one,add_mul,one_mul,add_comm ((t.card:ℝ) * M)]
      refine (shift_add hu _ _).trans (add_le_add ((axis_bound h hu hN hS hc hb i _).trans ?_) ih)
      unfold M
      exact mul_le_mul_of_nonneg_left (add_le_add_left (PiLp.norm_apply_le v i) _) (by positivity)
  have he : ∑ i, v i • axis (d := d) i = v := by
    ext b
    change (∑ a, v a • axis (d := d) a).ofLp b = v.ofLp b
    rw [WithLp.ofLp_sum,Finset.sum_apply]
    simp [axis,EuclideanSpace.single]
  simpa only [he,Finset.card_univ,Fintype.card_fin,M,mul_assoc] using hv Finset.univ

end Discrete

end HubbardRegion
