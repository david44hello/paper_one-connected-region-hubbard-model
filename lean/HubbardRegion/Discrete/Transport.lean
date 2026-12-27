-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Discrete.Modulus

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Discrete
variable {d : Dim} {j : ℕ} {V X : Type} [AddCommGroup V] [AddCommGroup X]
  [MeasurableSpace X] {D : Geometry d X} {R : ℝ} {loc : X → V}
  {e : Fin d.toNat → V} {K : Kernel V}
variable {T : Finset V} {g : V → Spinor} {a : ℝ} {N S : ℕ}

open Classical in
def pairSupport (T : Finset V) (z : V) := T ∪ T.image (fun y => y-z)

lemma off_pair {E : Type} [NormedAddCommGroup E] {u : V → E} (hu : Off T u)
    (z : V) (x : V) (hx : x ∉ pairSupport T z) : u x = 0 ∧ u (x+z) = 0 := by
  classical
  have ht : x ∉ T ∪ T.image (fun y => y-z) := hx
  refine ⟨hu x (fun h => ht (Finset.mem_union_left _ h)),hu _ ?_⟩
  intro h
  exact ht (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x+z,h,add_sub_cancel_right _ _⟩))

def Quadratic (q : V → Spinor → ℝ) := ∀ x (t : ℝ) v, q x (t • v) = t^2 * q x v

omit [AddCommGroup V] in
lemma Quadratic.zero {q : V → Spinor → ℝ} (hq : Quadratic q) (x : V) : q x 0 = 0 := by
  simpa using hq x 0 0

lemma Quadratic.off {q : V → Spinor → ℝ} (hq : Quadratic q) (hg : Off T g) (z : V) :
    Off (pairSupport T z) (fun x => q x (g (x+z) - g x)) := by
  intro x hx
  obtain ⟨hl,hr⟩ := off_pair hg z x hx
  simp [hl,hr,hq.zero]

lemma transport (h : Mesh D R loc e) (hg : Off T g) (k : Fin d.toNat) (s : ℕ)
    {q : V → Spinor → ℝ} (hq : Quadratic q) :
    (∫ x, q (loc x) (delta D (scaled d R loc g) ((s:ℝ)/R) k x) ∂D.vol) =
      R^2 * ((∑' z, q z (g (z+s • e k) - g z)) / (s:ℝ)^2) := by
  have hr := h.pos
  have hf := hq.off hg (s • e k)
  rw [tsum_eq_sum hf,← h.scaled_integral hf,← integral_div,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [delta,scaled,scaled,h.step,← smul_sub,hq,hq,
    Real.sq_sqrt (by positivity : 0 ≤ R^d.toNat),smul_eq_mul,inv_div,div_pow]
  ring

lemma quad_norm (V : Type) : Quadratic (fun _ : V => fun v => ‖v‖^2) :=
  fun _ t v => by simp [norm_smul,mul_pow,sq_abs]

lemma increment_transport (h : Mesh D R loc e) (hg : Off T g) (k : Fin d.toNat) (s : ℕ) :
    increment D (scaled d R loc g) ((s:ℝ)/R) k =
      R^2 * ((∑' z, ‖g (z+s • e k) - g z‖^2) / (s:ℝ)^2) :=
  transport h hg k s (quad_norm V)

lemma averaged_le (h : Mesh D R loc e) (hg : Off T g)
    {c : V → V → ℝ} (hc : ∀ x y, a * ‖g y - g x‖^2 ≤ c x y)
    (hf : ∀ z, Summable (fun x => c x (x+z))) (N S : ℕ) :
    a * averaged D R N S (scaled d R loc g) ≤
      R^2 * ∑ k, blockAverage N S (fun s => (∑' x, c x (x+s • e k)) / (s:ℝ)^2) := by
  rw [averaged,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← block_scale,← block_scale]
  apply block_mono
  intro s _
  rw [increment_transport h hg,mul_left_comm a,← mul_div_assoc,← tsum_mul_left]
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (sq_nonneg _)) (sq_nonneg _)
  have hs : Summable (fun x => ‖g (x+s • e k) - g x‖^2) :=
    summable_of_ne_finset_zero ((quad_norm V).off hg (s • e k))
  exact (hs.mul_left a).tsum_le_tsum (fun x => hc _ _) (hf _)

end Discrete

end HubbardRegion
