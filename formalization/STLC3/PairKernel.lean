/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ExcNorm
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Hinge Param

variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X : System m}
    {K : ℝ} (f : Family B D F i X {0} K)
    {α : Type*} [Fintype α] [LinearOrder α]

def horizontal (s : ℝ) := F.horizontalDeriv (endpoint i X 0) (f.dur s)
def form (s : ℝ) := F.H (f.L s) (endpoint i X 0) (f.dur s)

lemma standard (s : ℝ) (h : Ready i X (f.dur s,0)) : Standard (f.hinge s h) :=
  ⟨rfl,fun _ => rfl⟩

structure Good (s : ℝ) : Prop where
  ready : Ready i X (f.dur s,0)
  active : Active (f.dur s) (f.speed s)
  live : ∀ j, f.Live j ↔ 0 < f.dur s j
  lower : ∀ v, Active (f.dur s) v → f.horizontal s v = 0 → 0 ≤ f.form s v v

lemma good : ∀ᶠ s in 𝓝[>] (0:ℝ), f.Good s := by
  obtain ⟨_,_,hv⟩ := f.speed_bound
  filter_upwards [f.ready,f.live_iff,hv,f.initial,(vertical f.theta).eventually f.local_conditions,
    self_mem_nhdsWithin] with s hr hl hu he hs hs'
  have hc := (hs hs').2.2.2.2.2.critical
  rw [he] at hc
  refine ⟨hr,?_,hl,hc.second⟩
  intro j hj
  obtain ⟨_,_,h₁,h₂⟩ := hu j
  rw [hj,mul_zero] at h₂
  exact le_antisymm h₂ h₁

def Used {U : Set State} (f : Family B D F i X U K) (P : Pairs α (Fin n)) := ∀ a, f.Live (P.i a) ∧ f.Live (P.j a)

def OnLine (Y : ℝ × Times n → State) (s : ℝ) (h : Ready i X (f.dur s,0))
    (P : Pairs α (Fin n)) :=
  ∀ a, ∃ t : ℝ, (f.hinge s h).D (P.vector (f.hinge s h) a) = t • f.columnK Y s (P.i a)

variable {f} {Y : ℝ × Times n → State} {s : ℝ} {P : Pairs α (Fin n)}

lemma Good.active_pairs (h : f.Good s) (hp : f.Used P) (x : EuclideanSpace ℝ α) :
    Active (f.dur s) (P.combine (f.hinge s h.ready) x) :=
  Pairs.active (f.standard s h.ready) h.active
    (fun a => ⟨(h.live _).mp (hp a).1,(h.live _).mp (hp a).2⟩) x

lemma Good.kernel (h : f.Good s) (hp : f.Used P) (x : EuclideanSpace ℝ α)
    (hx : f.horizontal s (P.combine (f.hinge s h.ready) x) = 0) :
    f.form s (P.combine (f.hinge s h.ready) x) (P.combine (f.hinge s h.ready) x) ≥ 0 :=
  h.lower _ (h.active_pairs hp x) hx

/-- For the fixed source it suffices to remove the two horizontal
coordinates, so three pairs already force a good diagonal. -/
theorem Normalized.weak (h : f.Normalized Y) (R : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ g : f.Good s,
      ∀ {α : Type} [Fintype α] [LinearOrder α] (P : Pairs α (Fin n)) (S M : ℝ),
        2 < Fintype.card α → P.Coefficients (f.toll s) R S M →
        f.Used P → f.OnLine Y s g.ready P →
        ∃ a, -(Pairs.loss α C * M * S) ≤ P.diag (f.hinge s g.ready) a := by
  obtain ⟨C,hC,hu⟩ := h.upper R
  refine ⟨C,hC,?_⟩
  filter_upwards [hu,f.good] with s hs hg
  refine ⟨hg,?_⟩
  intro α _ _ P S M hn hc ha hl
  exact weak_diagonal (f.form s) (f.horizontal s) (P.combine (f.hinge s hg.ready))
    (by simpa [Plane] using hn) (hg.kernel ha) (hs hg.ready P S M hc ha hl)

end Hierarchy.Family
end STLC3
