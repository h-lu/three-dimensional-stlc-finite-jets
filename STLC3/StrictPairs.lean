/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Seven
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c s : ℝ}
    (f : Family B D F i X univ K)

open Module
variable {f} {Z : ℝ × Times n → State}
    {α : Type} [Fintype α] [LinearOrder α] [Nonempty α]
    {j : α ↪ Fin n} {r : Fin n} {a R : ℝ}

/-- With seven exceptional directions and three endpoint conditions,
eleven pairs force at least one large diagonal. -/
theorem Realizes.strict (hr : f.Realizes P Q b c) (h : f.Normalized Z)
    (hl : f.Seven j r) (hn : 10 < Fintype.card α) (ha : 0 < a) (hR : 0 ≤ R)
    (M q : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ g : f.Prepared s,
      ∀ (A : Pairs α (Fin n)) (S : ℝ), A.Coefficients (f.toll s) R S (M * f.common r s) →
        f.Used A → f.OnColumn Z s g.regular A → A.Picks j a →
        S * longest j (f.dur s) < δ →
        ∃ k, q * f.common r s * S < A.diag (f.extended s g.regular) k := by
  obtain ⟨C,_,hu⟩ := hr.upper h R
  obtain ⟨d,hd,hh⟩ := hl
  obtain ⟨U,hU,ht⟩ := f.speed_bound
  obtain ⟨δ,hδ,hw⟩ := exc_window ha hd (Pairs.factor α R) U (Pairs.loss α C) M q
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hu,hh,ht,f.prepared,f.common_pos r] with s hs hs' ht' hg hp
  refine ⟨hg,?_⟩
  intro A S hcoef huse he hpick hS
  obtain ⟨G,hG,hlo⟩ := hs'
  have ht₀ : 0 < longest j (f.dur s) := by
    obtain ⟨k⟩ := ‹Nonempty α›
    apply lt_of_lt_of_le _ (le_longest _ _ k)
    apply (hg.live _).mp
    rcases hpick.hit k with h|h
    · rw [h]; exact (huse k).1
    · rw [h]; exact (huse k).2
  obtain ⟨hw₁,hw₂⟩ := hw (zero_le_one.trans hcoef.big) ht₀ hp hS
  have hv (k) : 0 ≤ (f.reduced s hg.regular).speed k ∧
      (f.reduced s hg.regular).speed k ≤ U * f.dur s k := (ht' k).2.2
  have hb := hpick.norm_estimate (f.reduced_standard s hg.regular) ha.le hR
    (by linarith : 0 ≤ U) hv ht₀ hcoef hw₁
  have hdim : finrank ℝ (Vary α) ≤ finrank ℝ G + 7 := by
    simpa only [Vary,finrank_euclideanSpace] using hG
  refine strict_diagonal (f.extended s hg.regular).H (f.restrict s)
    (A.combine (f.extended s hg.regular))
    ((Times.select j).comp (ContinuousLinearMap.snd ℝ ℝ (Times n))) G hdim
    (by rwa [restrict_rank]) (by positivity) (by positivity) hw₂ ?_ ?_
    (hs hg.regular A S _ hcoef huse he)
  · intro x
    change a/2 * ‖x‖ ≤ ‖Times.select j (A.combine (f.extended s hg.regular) x).2‖
    rw [combine_reduced]
    exact hb x
  intro x hx
  rw [restrict_hessian hg.regular hx]
  exact hlo _ (hg.active_pairs huse x) (restrict_horizontal hg.regular hx).2


theorem Realizes.uniform (hr : f.Realizes P Q b c) (h : f.Normalized Z) (r : Fin n)
    (ha : 0 < a) (hR : 0 ≤ R) (M q : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ hg : f.Prepared s,
      ∀ j : Fin 11 ↪ Fin n, f.Seven j r →
      ∀ (A : Pairs (Fin 11) (Fin n)) (S : ℝ),
        A.Coefficients (f.toll s) R S (M * f.common r s) →
        f.Used A → f.OnColumn Z s hg.regular A → A.Picks j a →
        S * longest j (f.dur s) < δ →
        ∃ k, q * f.common r s * S < A.diag (f.extended s hg.regular) k := by
  classical
  let J := {j : Fin 11 ↪ Fin n // f.Seven j r}
  cases isEmpty_or_nonempty J with
  | inl hJ =>
    refine ⟨1,one_pos,?_⟩
    filter_upwards [f.prepared] with s hs
    exact ⟨hs,fun j hj => isEmptyElim (α := J) ⟨j,hj⟩⟩
  | inr hJ =>
    choose d hd hg using fun j : J => hr.strict h j.property (by simp) ha hR M q
    refine ⟨Finset.univ.inf' Finset.univ_nonempty d,
      (Finset.lt_inf'_iff _).mpr (fun j _ => hd j),?_⟩
    filter_upwards [f.prepared,eventually_all.mpr hg] with s hs he
    refine ⟨hs,?_⟩
    intro j hj A S hc hu hl hp ht
    let k : J := ⟨j,hj⟩
    obtain ⟨_,hh⟩ := he k
    exact hh A S hc hu hl hp (ht.trans_le (Finset.inf'_le d (Finset.mem_univ k)))


theorem Realizes.strict_count (hr : f.Realizes P Q b c) (h : f.Normalized Z)
    (hLaw : f.PriceLaw) (r : Fin n)
    (ha : 0 < a) (hR : 0 ≤ R) (M q : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ hg : f.Prepared s,
      ∀ {α : Type} [LinearOrder α] (A : Pairs α (Fin n)) (S : ℝ),
        A.Coefficients (f.toll s) R S (M * f.common r s) →
        f.Used A → f.OnColumn Z s hg.regular A →
        ∀ (j : α → Fin n) (T : Finset α),
        (∀ k ∈ T, (j k = A.i k ∨ j k = A.j k) ∧ a ≤ |A.localCoeff k (j k)| ∧
          (∀ z, f.scale z (j k) = f.scale z r) ∧ S * f.dur s (j k) < δ ∧
          A.diag (f.extended s hg.regular) k ≤ q * f.common r s * S) →
        T.card ≤ 20 := by
  obtain ⟨δ,hδ,hw⟩ := hr.uniform h r ha hR M q
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hw] with s hs
  obtain ⟨hg,hu⟩ := hs
  refine ⟨hg,?_⟩
  intro α _ A S hc hl he j T hb
  by_contra! hn
  obtain ⟨e,hm,hgap⟩ := sparse (d := 10) hn
  have hp := A.pull_separate e hgap
  have hhit (k) : j (e k) = (A.pull e).i k ∨ j (e k) = (A.pull e).j k := (hb _ (hm k)).1
  let J : Fin 11 ↪ Fin n := ⟨fun k => j (e k),(hp.strict hhit).injective⟩
  have hpick : (A.pull e).Picks J a := hp.picks hhit fun k => (hb _ (hm k)).2.1
  have hJ : f.Seven J r := by
    apply hLaw.seven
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
  obtain ⟨k,hk⟩ := hu J hJ (A.pull e) S (hc.pull e) (hl.pull e) (he.pull e) hpick ht
  exact (hb _ (hm k)).2.2.2.2.not_gt hk

end Hierarchy.Family
end STLC3
