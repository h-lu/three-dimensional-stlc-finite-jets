/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TurnReturn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Turn
variable {m k : ℕ} {X : System m} {j : Label m} {F : Frame}
  {L : Axis} {Q : ℝ → State} {V : Field} {t : ℝ → ℝ}
  {u : State} {x y : Plane} {s : ℝ}

def along (F : Frame) (x : Plane) : Axis :=
  x 0 • (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ).comp F.P +
  x 1 • (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ).comp F.P

lemma along_eq (F : Frame) (x : Plane) (u : State) : along F x u = dot x (F.P u) := rfl

lemma along_self (F : Frame) (u : State) : along F (F.P u) u = ‖F.P u‖^2 := by
  rw [along_eq,dot,sq,pow_two,pow_two]

def axis (X : System m) (j : Label m) (t : ℝ → ℝ) (s : ℝ) :=
  X.evolve (corner_cube j) (t s) 0

lemma axis_zero (X : System m) (j : Label m) (ht : t 0 = 0) :
    axis X j t 0 = 0 := by simp [axis,ht]

lemma axis_analytic (X : System m) (j : Label m) (ha : AnalyticAt ℝ t 0) (ht : t 0 = 0) :
    AnalyticAt ℝ (axis X j t) 0 :=
  X.evolve_comp_analytic (corner_cube j) ha analyticAt_const ht rfl

/-- Match the lifted point in a horizontal coordinate along the initial
velocity. Time may have either sign and may vanish identically. -/
lemma match_exists (hq : AnalyticAt ℝ Q 0) (hz : Q 0 = 0)
    (hm : F.P (X.vertex j 0) ≠ 0) :
    ∃ t, AnalyticAt ℝ t 0 ∧ t 0 = 0 ∧
      ∀ᶠ s in 𝓝 (0:ℝ), along F (F.P (X.vertex j 0)) (Q s-axis X j t s) = 0 := by
  let L := along F (F.P (X.vertex j 0))
  have hs : X.speed L j ≠ 0 := by unfold System.speed L; rw [along_self]; positivity
  obtain ⟨G⟩ := System.orbit_exists hs
  have hh : AnalyticAt ℝ (fun s => L (Q s)) 0 := (L.analyticAt _).comp hq
  have he : L (Q 0) = 0 := by simp [hz]
  have hl := hh.continuousAt.tendsto
  rw [he] at hl
  refine ⟨_,G.analytic.comp_of_eq hh he,by simp only [Function.comp_apply,he,G.zero],?_⟩
  filter_upwards [hl.eventually G.hit] with s ht
  change L (Q s-G.q (L (Q s))) = 0
  rw [map_sub,System.Orbit.q,ht,sub_self]

lemma time_cases (ha : AnalyticAt ℝ t 0) (ht : t 0 = 0) :
    (∀ᶠ s in 𝓝[>] (0:ℝ), 0 ≤ t s ∧ 0 ≤ radial t s) ∨
    ∀ᶠ s in 𝓝[>] (0:ℝ), t s ≤ 0 ∧ radial t s ≤ 0 := by
  by_cases h : ∀ᶠ s in 𝓝 (0:ℝ), t s = 0
  · have hi := h.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))
    exact .inl ((hi.and (radial_null hi)).mono fun _ h => ⟨h.1.ge,h.2.ge⟩)
  obtain ⟨k,a,hne,hl⟩ := Leading.exists_of_nonzero ha h
  have hp := hl.positive_degree hne ht
  have hk : 0 < (k:ℝ) := by exact_mod_cast hp
  rcases lt_or_gt_of_ne hne with hneg|hpos
  · right
    filter_upwards [hl.neg.pos (neg_pos.mpr hneg),(hl.euler hp).neg.pos
      (neg_pos.mpr (mul_neg_of_pos_of_neg hk hneg))] with s hs hd
    exact ⟨(neg_pos.mp hs).le,(neg_pos.mp hd).le⟩
  left
  filter_upwards [hl.pos hpos,(hl.euler hp).pos (mul_pos hk hpos)] with s hs hd
  exact ⟨hs.le,hd.le⟩

end Turn
end STLC3
