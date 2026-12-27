-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Large.Capture

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Large
open HubbardSurface HubbardSurface.Sec1 HubbardSurface.Sec5
variable {d : Dim} {j k : ℕ} {s : Sample} {ρ : Operators d s} {W R M E ε : ℝ}

variable {Q : Box d.toNat} {σ : State Q}
open HubbardSurface.CellMeas

open Mixture Readout Orbital Relocate Discrete
variable {B : ℕ} {p : Space d}

structure Marked (d : Dim) (j : ℕ) (M W : ℝ) (s : Sample) (σ : Operators d s)
    (k : ℕ) (Q : Box d.toNat) where
  box : BoxSlice d j M s σ k
  bad : Fin box.data.count → ℝ
  range : ∀ i, bad i ∈ Set.Icc (0:ℝ) 1
  avg : mean box.data.mass bad = missing s Q W σ
  bound : ∀ i p, bad i + captured p W (s.R d) (box.data.kernel i) ≤ j

lemma miss_average {c : Cut d (s.R d) k} {r : ℝ} (p : Result d j s ρ r)
    (q : ∀ i, Refine d j s (p.state i) c ε) :
    mean (prob p q) (fun i => missLabel Q W (selected p q i)) = missing s Q W ρ := by
  have he (X) : mean (prob p q) (fun i => ‖(selected p q i).f X‖^2) = holeSetProb ρ X := by
    rw [p.law]
    simp_rw [fun i => (q i).law X]
    exact total p q (fun i k => ‖((q i).data k).f X‖^2)
  rw [missing]
  simp_rw [← he]
  simp only [mean,missLabel,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma carry {k j : ℕ} {σ : Operators d s}
    (p : Slice d j (Sites d s) (fun i => Pi.single i 1) (s.R d) (scaledState d j s σ) k)
    (hk : 1 ≤ k) (hM : 1 ≤ M) (hr : 2 ≤ s.R d)
    (hQ : boxSides d Q M (s.R d)) (hl : 4*M*s.R d ≤ s.L)
    (hp : ∀ i, (p.kernel i).sites ⊆ boxImage d s Q)
    (b : Fin p.count → ℝ) (hb : ∀ i, b i ∈ Set.Icc (0:ℝ) 1)
    (he : mean p.mass b = missing s Q W σ)
    (hu : ∀ B : ℕ, (∀ i, Q.side i + 2 * B ≤ s.L) → ∀ i z,
      b i + captured z W (s.R d) (move (chart d s Q B) (p.kernel i)) ≤ j) :
    Nonempty (Marked d j M W s σ k Q) := by
  let B := 2 ^ p.cut.blocks * p.cut.step
  let c := chart d s Q B
  have hg := Relocate.gap p.cut hk hM hr hQ hl
  have hL : ∀ i, Q.side i + 2 * B ≤ s.L := fun i => (hg i).2
  have hm (r) (i : Fin d.toNat) (t) (ht : Valid p.cut.blocks p.cut.step t) :
      Matches c (p.kernel r) (t • Pi.single i 1) (t • Pi.single i 1) :=
    matches_box hL (hp r) i t ht.2.le
  refine ⟨⟨⟨⟨p.cut,p.count,p.mass,p.weights,fun r => move c (p.kernel r),
    fun r => admissible_move c (p.admissible r),p.loss,p.nonneg,?_,?_,?_⟩,?_⟩,b,hb,he,hu B hL⟩⟩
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

lemma relax {M : ℝ} (b : Marked d j M W s ρ (k+1) Q) :
    Nonempty (Marked d j M W s ρ k Q) := by
  let A := b.box.data
  have ht : tol (k+1) ≤ tol k :=
    one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
  let c : Cut d (s.R d) k :=
    ⟨A.cut.coeff,A.cut.blocks,A.cut.step,A.cut.valid,A.cut.close.trans ht,
      (Nat.le_succ k).trans A.cut.least,A.cut.diameter.trans ht⟩
  exact ⟨⟨⟨⟨c,A.count,A.mass,A.weights,A.kernel,A.admissible,A.loss,A.nonneg,A.trace,
    A.short.trans ht,A.expense.trans (add_le_add le_rfl ht)⟩,b.box.confine⟩,b.bad,b.range,b.avg,b.bound⟩⟩

theorem marked_exists (hj : 1 ≤ j) (hM : 1 ≤ M) (hE : 0 < E) (hW : 0 < W) (k : ℕ) :
    ∃ A : ℝ, ∀ (s : Sample) (ρ : Operators d s) (Q : Box d.toNat),
      A ≤ s.R d → Boxes.TorusAt d M s → boxSides d Q M (s.R d) → InBox d s ρ Q →
      Projected d j s ρ → scaledState d j s ρ ≤ E → Nonempty (Marked d j M W s ρ k Q) := by
  have h := one_body_estimate d j
  have ha : 0 < 4*M := by linarith
  have hA : 0 < 4*M+1 := by linarith
  obtain ⟨ε,he,hb⟩ := choose_budget d (k+1) E
  obtain ⟨C,R₁,hc,ho⟩ := h (k+1) _ ε ha he
  obtain ⟨r,hr,hr',hcst⟩ := hb C
  obtain ⟨R₂,hm⟩ := measurement d j hj ha hA (by linarith : 0 ≤ E) hr
  refine ⟨max 2 (max R₁ R₂),fun s ρ Q hs hL hq hbox hρ he' => ?_⟩
  obtain ⟨h2,h1,h0⟩ := (max_le_iff.trans (and_congr_right fun _ => max_le_iff)).mp hs
  obtain ⟨p⟩ := hm s ρ h0 hL.1 (by linarith [hL.2]) hρ he'
  obtain ⟨p',hp'⟩ := p.confined hρ hbox
  obtain ⟨c,hs',href⟩ := ho s h1 hL.1
  let q := fun i => Classical.choice (href _ (p'.proj i))
  let u := samples p' q he hc hs' he' hr' hcst
  have hu (i) : (u.kernel i).sites ⊆ Relocate.boxImage d s Q :=
    hp' ((Fintype.equivFin (Index p' q)).symm i).1

  obtain ⟨b⟩ := carry (σ := ρ) u (Nat.succ_pos _) hM h2 hq hL.1 hu
    (fun i => missLabel Q W (selected p' q i)) (fun i => miss_range _ _ _) (miss_average p' q)
    (fun B hB i z => miss_plus hB hW (selected p' q i) (domain p' q i) z)
  exact relax b

end Large

end HubbardRegion
