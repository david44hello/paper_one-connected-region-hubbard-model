-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Orbital.Slide
public import HubbardRegion.Mixture.Slice

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Relocate
open HubbardSurface Discrete Mixture
variable {d : Dim} {s : Sample} {Q : Box d.toNat} {B : ℕ} {M : ℝ}

def chart (d : Dim) (s : Sample) (Q : Box d.toNat) (B : ℕ) :
    Chart (Sites d s) (Lattice d) where
  place x i := ((x i - (Q.lo i : ZMod s.L) + (B : ZMod s.L)).val : ℤ)
  back y i := (y i : ZMod s.L) - B + Q.lo i
  inverse x := by
    funext i
    simp

def boxImage (d : Dim) (s : Sample) (Q : Box d.toNat) : Finset (Sites d s) :=
  Q.sites.image fun x i => (x i : ZMod s.L)

lemma place_box (hL : ∀ i, Q.side i + 2 * B ≤ s.L) {x : Sites d s}
    (hx : x ∈ boxImage d s Q) (i : Fin d.toNat) :
    (B:ℤ) ≤ (chart d s Q B).place x i ∧
    (chart d s Q B).place x i < (Q.side i:ℤ) + B := by
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
  have hi := Finset.mem_Ico.mp ((Fintype.mem_piFinset.mp hz) i)
  have hl := hL i
  change (B:ℤ) ≤ (((z i : ZMod s.L) - Q.lo i + B).val : ℤ) ∧
    (((z i : ZMod s.L) - Q.lo i + B).val : ℤ) < (Q.side i:ℤ) + B
  rw [← Int.cast_natCast (R := ZMod s.L) B,← Int.cast_sub,← Int.cast_add,ZMod.val_intCast,
    Int.emod_eq_of_lt (by omega) (by omega)]
  omega

lemma place_step (hL : ∀ i, Q.side i + 2 * B ≤ s.L) {x : Sites d s}
    (hx : x ∈ boxImage d s Q) (i : Fin d.toNat) {t : ℤ} (ht : -(B:ℤ) ≤ t ∧ t ≤ B) :
    (chart d s Q B).place (x + Pi.single i (t : ZMod s.L)) =
      (chart d s Q B).place x + Pi.single i t := by
  funext k
  by_cases hki : k = i
  · subst k
    have hi := place_box hL hx i
    have hl := hL i
    let y := (chart d s Q B).place x i
    have hy : (y:ZMod s.L) = x i - (Q.lo i:ZMod s.L) + B := by
      simp [y,chart]
    simp only [chart,Pi.add_apply,Pi.single_eq_same]
    change ((x i + (t:ZMod s.L) - (Q.lo i:ZMod s.L) + (B:ZMod s.L)).val:ℤ) = y + t
    have he : x i + (t:ZMod s.L) - (Q.lo i:ZMod s.L) + (B:ZMod s.L) = ((y+t:ℤ):ZMod s.L) := by
      rw [Int.cast_add,hy]
      abel
    rw [he,ZMod.val_intCast,Int.emod_eq_of_lt (by dsimp [y]; omega) (by dsimp [y]; omega)]
  simp [chart,Pi.single_eq_of_ne hki]


lemma matches_box (hL : ∀ i, Q.side i + 2 * B ≤ s.L)
    {K : Kernel (Sites d s)} (hK : K.sites ⊆ boxImage d s Q)
    (i : Fin d.toNat) (t : ℕ) (ht : t ≤ B) :
    Matches (chart d s Q B) K (t • Pi.single i 1) (t • Pi.single i 1) := by
  constructor
  · intro x hx
    simpa [← Pi.single_smul'] using place_step hL (hK hx) i (t := t) (by omega)
  · intro x hx
    simpa [← Pi.single_smul',sub_eq_add_neg,Pi.single_neg] using
      place_step hL (hK hx) i (t := -(t:ℤ)) (by omega)

lemma gap {k : ℕ} (cut : Cut d (s.R d) k) (hk : 1 ≤ k) (hM : 1 ≤ M)
    (hr : 2 ≤ s.R d) (hQ : boxSides d Q M (s.R d)) (hl : 4*M*s.R d ≤ s.L) :
    ∀ i, (Q.side i:ℝ) + 2 * ↑(2^cut.blocks * cut.step : ℕ) ≤ 4*M*s.R d ∧
      Q.side i + 2*(2^cut.blocks * cut.step) ≤ s.L := by
  intro i
  have hm : s.R d ≤ M*s.R d := le_mul_of_one_le_left (s.R_pos d).le hM
  have hb : tol k ≤ 1/2 := by
    rw [tol]
    exact one_div_le_one_div_of_le (by norm_num) (by
      have : (1:ℝ) ≤ k := by exact_mod_cast hk
      linarith)
  have hs := (div_le_iff₀ (s.R_pos d)).mp (cut.diameter.trans hb)
  have he : (Q.side i:ℝ) ≤ 2 * (⌈M*s.R d⌉₊:ℝ) := by exact_mod_cast (hQ i).2
  have hce := Nat.ceil_lt_add_one (show 0 ≤ M*s.R d by linarith)
  have hf : (Q.side i:ℝ) + 2 * ↑(2^cut.blocks * cut.step : ℕ) ≤ 4*M*s.R d := by
    push_cast
    linarith
  exact ⟨hf, by exact_mod_cast hf.trans hl⟩


theorem on_lattice {k j : ℕ} {σ : Operators d s}
    (p : Slice d j (Sites d s) (fun i => Pi.single i 1) (s.R d) (scaledState d j s σ) k)
    (hk : 1 ≤ k) (hM : 1 ≤ M) (hr : 2 ≤ s.R d)
    (hQ : boxSides d Q M (s.R d)) (hl : 4*M*s.R d ≤ s.L)
    (hp : ∀ i, (p.kernel i).sites ⊆ boxImage d s Q) :
    Nonempty (BoxSlice d j M s σ k) := by
  let B := 2 ^ p.cut.blocks * p.cut.step
  let c := chart d s Q B
  have hg := gap p.cut hk hM hr hQ hl
  have hL : ∀ i, Q.side i + 2 * B ≤ s.L := fun i => (hg i).2
  have hm (r) (i : Fin d.toNat) (t) (ht : Valid p.cut.blocks p.cut.step t) :
      Matches c (p.kernel r) (t • Pi.single i 1) (t • Pi.single i 1) :=
    matches_box hL (hp r) i t ht.2.le
  refine ⟨⟨⟨p.cut,p.count,p.mass,p.weights,fun r => move c (p.kernel r),
    fun r => admissible_move c (p.admissible r),p.loss,p.nonneg,?_,?_,?_⟩,?_⟩⟩
  · intro r
    rw [move_count]
    exact p.trace r
  · simp only [move_count]
    exact p.short
  · have he (r) := functional (d := d) (e := fun i => Pi.single i 1)
      (e' := fun i => Pi.single i 1) (p.admissible r) (hm r) p.cut.coeff (s.R d)
    simp only [he]
    exact p.expense
  intro r y hy i
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  have hh := place_box hL (hp r hx) i
  have h0 : (0:ℤ) ≤ c.place x i := (Int.natCast_nonneg _).trans hh.1
  have h1 : (c.place x i:ℝ) < (Q.side i:ℝ) + B := by exact_mod_cast hh.2
  have h2 : (Q.side i:ℝ) + 2*(B:ℝ) ≤ 4*M*s.R d := (hg i).1
  exact ⟨by exact_mod_cast h0,by linarith [Nat.cast_nonneg (α := ℝ) B]⟩

end Relocate
end HubbardRegion
