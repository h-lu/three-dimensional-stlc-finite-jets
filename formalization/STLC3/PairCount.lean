/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PairSubset

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Hinge Param Module

variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X : System m}
    {K : ℝ} {f : Family B D F i X {0} K} {Y : ℝ × Times n → State}
    {α β : Type} [LinearOrder α] [LinearOrder β] {P : Pairs α (Fin n)}
    {s : ℝ} {r : Fin n} {a R : ℝ} {g : Ready i X (f.dur s,0)}

lemma Used.pull {U : Set State} {f : Family B D F i X U K} (hp : f.Used P) (e : β ↪o α) : f.Used (P.pull e) := fun _ => hp _

lemma OnLine.pull (hp : f.OnLine Y s g P) (e : β ↪o α) :
    f.OnLine Y s g (P.pull e) := fun _ => hp _

theorem Normalized.weak_count (h : f.Normalized Y) (R : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ h : f.Good s,
      ∀ {α : Type} [LinearOrder α] (P : Pairs α (Fin n)) (S M : ℝ),
        P.Coefficients (f.toll s) R S M → f.Used P → f.OnLine Y s h.ready P →
        ∀ A : Finset α, (∀ k ∈ A,
          P.diag (f.hinge s h.ready) k < -(Pairs.loss (Fin 3) C * M * S)) →
          A.card ≤ 2 := by
  obtain ⟨C,hC,hw⟩ := h.weak R
  refine ⟨C,hC,?_⟩
  filter_upwards [hw] with s hs
  obtain ⟨hg,he⟩ := hs
  refine ⟨hg,?_⟩
  intro α _ P S M hc ha hl A hb
  by_contra! hn
  obtain ⟨e,hm⟩ := sample (d := 3) hn
  obtain ⟨k,hk⟩ := he (P.pull e) S M (by simp) (hc.pull e) (ha.pull e) (hl.pull e)
  exact (hb _ (hm k)).not_ge hk

theorem Normalized.uniform (h : f.Normalized Y) (r : Fin n)
    (ha : 0 < a) (hR : 0 ≤ R) (M b : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ hg : f.Good s,
      ∀ j : Fin (D+11) ↪ Fin n, f.Lower j r →
      ∀ (P : Pairs (Fin (D+11)) (Fin n)) (S : ℝ),
        P.Coefficients (f.toll s) R S (M * f.common r s) →
        f.Used P → f.OnLine Y s hg.ready P → P.Picks j a →
        S * longest j (f.dur s) < δ →
        ∃ k, b * f.common r s * S < P.diag (f.hinge s hg.ready) k := by
  classical
  let J := {j : Fin (D+11) ↪ Fin n // f.Lower j r}
  cases isEmpty_or_nonempty J with
  | inl hJ =>
    refine ⟨1,one_pos,?_⟩
    filter_upwards [f.good] with s hs
    exact ⟨hs,fun j hj => isEmptyElim (α := J) ⟨j,hj⟩⟩
  | inr hJ =>
    choose d hd hg using fun j : J => h.strict j.property (by simp) ha hR M b
    refine ⟨Finset.univ.inf' Finset.univ_nonempty d,
      (Finset.lt_inf'_iff _).mpr (fun j _ => hd j),?_⟩
    filter_upwards [f.good,eventually_all.mpr hg] with s hs he
    refine ⟨hs,?_⟩
    intro j hj P S hc hu hl hp ht
    let k : J := ⟨j,hj⟩
    obtain ⟨_,hh⟩ := he k
    exact hh P S hc hu hl hp (ht.trans_le (Finset.inf'_le d (Finset.mem_univ k)))


theorem Normalized.strict_count (h : f.Normalized Y) (r : Fin n)
    (ha : 0 < a) (hR : 0 ≤ R) (M b : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ hg : f.Good s,
      ∀ {α : Type} [LinearOrder α] (P : Pairs α (Fin n)) (S : ℝ),
        P.Coefficients (f.toll s) R S (M * f.common r s) →
        f.Used P → f.OnLine Y s hg.ready P →
        ∀ (j : α → Fin n) (A : Finset α),
        (∀ k ∈ A, (j k = P.i k ∨ j k = P.j k) ∧ a ≤ |P.localCoeff k (j k)| ∧
          (∀ z, f.scale z (j k) = f.scale z r) ∧ S * f.dur s (j k) < δ ∧
          P.diag (f.hinge s hg.ready) k ≤ b * f.common r s * S) →
        A.card ≤ 2*(D+10) := by
  obtain ⟨δ,hδ,hw⟩ := h.uniform r ha hR M b
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hw] with s hs
  obtain ⟨hg,hu⟩ := hs
  refine ⟨hg,?_⟩
  intro α _ P S hc hl he j A hb
  by_contra! hn
  obtain ⟨e,hm,hgap⟩ := sparse (d := D+10) hn
  have hp := P.pull_separate e hgap
  have hhit (k) : j (e k) = (P.pull e).i k ∨ j (e k) = (P.pull e).j k := (hb _ (hm k)).1
  let J : Fin (D+11) ↪ Fin n := ⟨fun k => j (e k),(hp.strict hhit).injective⟩
  have hpick : (P.pull e).Picks J a := hp.picks hhit fun k => (hb _ (hm k)).2.1
  have hJ : f.Lower J r := by
    apply f.lower_bound
    · intro k
      rcases hpick.hit k with h|h
      · rw [h]; exact (hl.pull e k).1
      rw [h]; exact (hl.pull e k).2
    exact fun z k => (hb _ (hm k)).2.2.1 z
  have ht : S * longest J (f.dur s) < δ := by
    have hS : 0 < S := one_pos.trans_le hc.big
    rw [mul_comm,← lt_div_iff₀ hS]
    apply (Finset.sup'_lt_iff _).mpr
    intro k _
    rw [lt_div_iff₀ hS,mul_comm]
    exact (hb _ (hm k)).2.2.2.1
  obtain ⟨k,hk⟩ := hu J hJ (P.pull e) S (hc.pull e) (hl.pull e) (he.pull e) hpick ht
  exact (hb _ (hm k)).2.2.2.2.not_gt hk

end Hierarchy.Family
end STLC3
