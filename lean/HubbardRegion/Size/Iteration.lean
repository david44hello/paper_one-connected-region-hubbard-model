-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.Selection

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Size
open Growth
variable {d : Dim} {j N : ℕ} {X : Type} [MeasurableSpace X] [TopologicalSpace X]
  [OpensMeasurableSpace X] [T2Space X] {D : Geometry d X} {G : Field d X j}
  {A : Set X} {R r s t : ℝ} {p : Space d}

variable {K : ℕ} {c C B a e : ℝ} {ok : ℝ → Prop}

def Seed (D : Geometry d X) (G : Field d X j) (c : ℝ) : Prop :=
  ∀ q : Space d, D.cover q ∈ support D G → c ≤ phaseVolume D G q (1/2)

def Sparse (D : Geometry d X) (G : Field d X j) (ok : ℝ → Prop) (e : ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → ok s → ∃ q : Space d, phaseVolume D G q s < (e*s)^d.toNat

lemma room (hs : 0 < s) (hg : Competitor D G)
    (hi : ∀ y : Space d, D.cover y ∈ support D G → (e*s)^d.toNat ≤ phaseVolume D G y (s/2))
    {q : Space d} (hq : phaseVolume D G q s < (e*s)^d.toNat) :
    Disjoint (localBall D q (s/4)) (support D G) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨y,hy,rfl⟩ hx
  refine hq.not_ge ((hi y hx).trans (mass_mono hg ?_))
  rintro _ ⟨z,hz,rfl⟩
  refine ⟨z,Metric.mem_ball.mpr ?_,rfl⟩
  linarith only [Metric.mem_ball.mp hy,Metric.mem_ball.mp hz,dist_triangle z y q,hs]

lemma density_step (h : Scales d c C B K N e)
    (hA : Atlas D R) (hg : Competitor D G) (hc : IsConnected (support D G))
    (hu : Seed D G c) (hb : Pieces D G ok c B C) {good : ℝ → Prop}
    (hok : ∀ r, good r → ∀ u ≤ r, 0 ≤ u → good u ∧ ok u) (hf : Sparse D G good e)
    (hr : 1 ≤ r) (he : DiameterExceeds D (support D G) (2*r)) (ha : good r)
    (hi : ∀ u, 1 ≤ u → u+1 ≤ r → DiameterExceeds D (support D G) (2*u) → good u →
      ∀ q, D.cover q ∈ support D G → (2*e)^d.toNat * u^d.toNat ≤ phaseVolume D G q u)
    (hp : D.cover p ∈ support D G) :
    (2*e)^d.toNat * r^d.toNat ≤ phaseVolume D G p r := by
  let s := r/(4*N)
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast h.hN
  have hn' : 0 < (N:ℝ) := by linarith
  have hr' : 0 < r := by linarith
  have hs : 0 < s := by unfold s; positivity
  have heq : r = 4*N*s := by unfold s; field_simp
  have hs' : 4*s ≤ r := by linarith only [heq,mul_le_mul_of_nonneg_right hn hs.le]
  rw [show (2*e)^d.toNat * r^d.toNat = boundRatio d N * (e*s)^d.toNat by
    unfold boundRatio
    rw [← mul_pow,← mul_pow]
    congr 1
    linarith only [congrArg (fun x => e*x) heq]]
  by_contra! hbad
  have hsmall := ((hu p hp).trans (mass_le hg p (by linarith : (1:ℝ)/2 ≤ r))).trans_lt hbad
  have hl := h.large hs hsmall
  have h₄ : 4 ≤ s := by linarith only [hl,ratio_pos d h.hN]
  have hk (u) (hu : u ≤ s) (hu' : 0 ≤ u) := hok r ha u (by linarith) hu'
  have hmin (y) (hy : D.cover y ∈ support D G) :
      (e*s)^d.toNat ≤ phaseVolume D G y (s/2) := by
    have H := hi (s/2) (by linarith) (by linarith) (smaller he (by linarith))
      (hk _ (by linarith) (by linarith)).1 y hy
    rwa [← mul_pow,show (2*e)*(s/2) = e*s by ring] at H
  obtain ⟨q,hq⟩ := hf s hs (hk _ le_rfl hs.le).1
  obtain ⟨y,hy,hsub,hdis⟩ := centers hA hc hp he hs heq
  exact crowded h hg hs hl hsmall hb (fun u ht hu => (hk u ht hu).2) y hdis
    (fun u ht => (mass_sum hA hg hsub hdis ht).trans hbad.le)
    (fun i => ⟨hmin _ (hy i),(hu _ (hy i)).trans (mass_le hg _ (by linarith))⟩)
    q (room hs hg hmin hq)

theorem iterate_density (h : Scales d c C B K N e)
    (hA : Atlas D R) (hg : Competitor D G) (hc : IsConnected (support D G))
    (hu : Seed D G c) (hb : Pieces D G ok c B C) {good : ℝ → Prop}
    (hok : ∀ r, good r → ∀ u ≤ r, 0 ≤ u → good u ∧ ok u) (hf : Sparse D G good e) :
    LowerDensity D G good ((2*e)^d.toNat) := by
  have aux (n : ℕ) : ∀ r : ℝ, r ≤ n → 1 ≤ r → DiameterExceeds D (support D G) (2*r) →
      good r → ∀ p, D.cover p ∈ support D G → (2*e)^d.toNat*r^d.toNat ≤ phaseVolume D G p r := by
    induction n with
    | zero => intro r hr hl; simp at hr; linarith
    | succ n ih =>
      intro r hr hl he ha p hp
      push_cast at hr
      exact density_step h hA hg hc hu hb hok hf hl he ha
        (fun u h₁ h₂ => ih u (by linarith) h₁) hp
  exact fun p hp r hr he ha => aux ⌈r⌉₊ r (Nat.le_ceil _) hr he ha p hp

end Size

end HubbardRegion
