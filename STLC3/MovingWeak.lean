/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MovingUpper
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
variable {α : Type*} [LinearOrder α] {A : Pairs α (Fin n)}
  {Z : ℝ × Times n → State}

structure Prepared (s : ℝ) : Prop where
  regular : f.moving.Regular i X (f.center s)
  active : Active (f.dur s) (f.speed s)
  live : ∀ j, f.Live j ↔ 0 < f.dur s j
  lower : ∀ v, Active (f.dur s) v →
    F.horizontalDeriv (endpoint i X (f.start s)) (f.dur s) v = 0 →
      0 ≤ F.H (f.L s) (endpoint i X (f.start s)) (f.dur s) v v

lemma prepared : ∀ᶠ s in 𝓝[>] (0:ℝ), f.Prepared s := by
  filter_upwards [f.moving_regular,f.speed_active,f.live_iff,
    (vertical f.theta).eventually f.local_conditions,self_mem_nhdsWithin]
    with s hr ha hl hs hp
  exact ⟨hr,ha,hl,(hs hp).2.2.2.2.2.critical.second⟩

def OnColumn (Z : ℝ × Times n → State) (s : ℝ) (h : f.moving.Regular i X (f.center s))
    (A : Pairs α (Fin n)) :=
  ∀ a, ∃ t : ℝ, (f.extended s h).D (A.vector (f.extended s h) a) =
    t • f.columnK Z s (A.i a)

variable {f}

lemma OnColumn.pull {β : Type*} [LinearOrder β] {h : f.moving.Regular i X (f.center s)}
    (hp : f.OnColumn Z s h A) (e : β ↪o α) : f.OnColumn Z s h (A.pull e) :=
  fun a => hp (e a)

lemma Prepared.active_pairs [Fintype α] (h : f.Prepared s) (ha : f.Used A)
    (x : EuclideanSpace ℝ α) : Active (f.dur s) (A.combine (f.extended s h.regular) x).2 := by
  rw [combine_reduced]
  exact Pairs.active (f.reduced_standard s h.regular) h.active
    (fun a => ⟨(h.live _).mp (ha a).1,(h.live _).mp (ha a).2⟩) x

lemma Prepared.kernel [Fintype α] (h : f.Prepared s) (ha : f.Used A)
    (x : EuclideanSpace ℝ α)
    (hx : f.restrict s (A.combine (f.extended s h.regular) x) = 0) :
    0 ≤ (f.extended s h.regular).H (A.combine (f.extended s h.regular) x)
      (A.combine (f.extended s h.regular) x) := by
  rw [restrict_hessian h.regular hx]
  exact h.lower _ (h.active_pairs ha x) (restrict_horizontal h.regular hx).2

lemma restrict_rank : finrank ℝ (ℝ × Plane) = 3 := by simp [Plane]

theorem Realizes.weak (hr : f.Realizes P Q b c) (h : f.Normalized Z) (R : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ g : f.Prepared s,
      ∀ {α : Type} [Fintype α] [LinearOrder α] (A : Pairs α (Fin n)) (S M : ℝ),
        3 < Fintype.card α → A.Coefficients (f.toll s) R S M →
        f.Used A → f.OnColumn Z s g.regular A →
        ∃ a, -(Pairs.loss α C * M * S) ≤ A.diag (f.extended s g.regular) a := by
  obtain ⟨C,hC,hu⟩ := hr.upper h R
  refine ⟨C,hC,?_⟩
  filter_upwards [hu,f.prepared] with s hs hg
  refine ⟨hg,?_⟩
  intro α _ _ A S M hn hc ha hl
  exact weak_diagonal (f.extended s hg.regular).H (f.restrict s)
    (A.combine (f.extended s hg.regular)) (by rwa [restrict_rank])
    (hg.kernel ha) (hs hg.regular A S M hc ha hl)

/-- Corollary on exceptional pairs, part (1). The estimate holds
simultaneously for changing coefficients, pairings and subsets. -/
theorem Realizes.weak_count (hr : f.Realizes P Q b c) (h : f.Normalized Z) (R : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ g : f.Prepared s,
      ∀ {α : Type} [LinearOrder α] (A : Pairs α (Fin n)) (S M : ℝ),
        A.Coefficients (f.toll s) R S M → f.Used A → f.OnColumn Z s g.regular A →
        ∀ T : Finset α, (∀ k ∈ T,
          A.diag (f.extended s g.regular) k < -(Pairs.loss (Fin 4) C * M * S)) →
          T.card ≤ 3 := by
  obtain ⟨C,hC,hw⟩ := hr.weak h R
  refine ⟨C,hC,?_⟩
  filter_upwards [hw] with s hs
  obtain ⟨hg,he⟩ := hs
  refine ⟨hg,?_⟩
  intro α _ A S M hc ha hl T hb
  by_contra! hn
  obtain ⟨e,hm⟩ := sample (d := 4) hn
  obtain ⟨k,hk⟩ := he (A.pull e) S M (by simp) (hc.pull e) (ha.pull e) (hl.pull e)
  exact (hb _ (hm k)).not_ge hk

end Hierarchy.Family
end STLC3
