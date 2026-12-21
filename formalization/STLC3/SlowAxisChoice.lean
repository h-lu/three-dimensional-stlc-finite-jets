/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlowPosition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open Scale Tame.Preparation Tame.OnStrip SecondOrder

open Tame Tame.Radius

namespace FlowWord
variable {κ : Type} {n m : ℕ} {G : FlowWord κ n} {i j a : Fin n}
    {L : Axis} {r M N : Value tiny} {u v : ℝ → ℝ} {w : ℝ} {b e : κ}
    {W V : Field}

lemma area_test {x : State} {F : Frame} (hx : F.P x ≠ 0) :
    ∃ e : State, area F e x ≠ 0 := by
  by_contra! h
  have h₀ := h (F.point (EuclideanSpace.single 0 1) 0)
  have h₁ := h (F.point (EuclideanSpace.single 1 1) 0)
  simp [area_eq,Turn.det] at h₀ h₁
  apply hx
  ext t
  fin_cases t <;> simp [h₀,h₁]

structure Long (G : FlowWord κ n) (a : Fin n) (o : State) : Prop where
  slow : G.Slow a
  nonzero : G.F.P o ≠ 0
  axis : G.radius a ≲ₐ along tiny (fun s => area G.F o (G.J a 0 s))

namespace Slow
variable (h : G.Slow a)
include h

lemma long : ∃ o, G.Long a o := by
  have hz := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have ha : AnalyticAt ℝ (G.q a 0) 0 := strip_slice (h.state a _ hz)
  have he : ¬ ∀ᶠ s in 𝓝 (0:ℝ), G.q a 0 s = 0 := by
    intro hh
    apply h.radius_ne
    exact along_eq.mpr ((tiny_limit.eventually hh).mono fun _ e => norm_eq_zero.mpr e)
  obtain ⟨k,x,hx,hl⟩ := Leading.exists_of_nonzero ha he
  have hk := hl.positive_degree hx (h.zero _ _ hz)
  have hp : G.F.P x ≠ 0 := by
    intro hh
    have hh' := hl.clm (analyticAt_const (v := G.F.P))
    rw [hh] at hh'
    obtain ⟨_,hg⟩ := hh'.upgrade
    exact (grain_later (Nat.lt_succ_self k)).not_ge (pow_pos grain_pos _).ne'
      (((mag_lower hl hx).trans h.plane).trans (mag_scale hg))
  obtain ⟨o,ho⟩ := area_test hp
  refine ⟨o,h,?_,?_⟩
  · intro hh
    simp [area_eq,Turn.det,hh] at ho
  have hn : area G.F o ((k:ℝ) • x) ≠ 0 := by
    rw [map_smul,smul_eq_mul]
    exact mul_ne_zero (by positivity) ho
  have hg := mag_lower ((hl.euler hk).clm (analyticAt_const (v := area G.F o))) hn
  have hc : (fun s => area G.F o (G.J a 0 s)) =ᶠ[tiny]
      (fun s => area G.F o (radial (G.q a 0) s)) :=
    (h.column a hz).mono fun _ hs => congrArg _ hs
  rw [← Dominated.abs_right,← mag_real,mag_eq hc]
  exact (mag_scale hl).trans hg

lemma column_size (i : Fin n) (hu : Inside u) : mag tiny (G.J i u) ≲ₐ G.radius a := by
  have hz := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  refine (mag_triangle _ (G.J a 0)).take ?_ (h.column_shift _ hu).weak
  change mag tiny (G.J a (fun _ => 0)) ≲ₐ _
  rw [mag_eq (h.column a hz)]
  exact mag_radial (strip_slice (h.state a _ hz))

end Slow

namespace Long
variable {o : State} (H : G.Long a o)
include H

lemma tangent (i : Fin n) (hu : Inside u) :
    Skew.Tangent (area G.F o) (G.J i u) (G.radius a) := by
  refine ⟨H.slow.radius_ne,H.slow.column_size _ hu,?_⟩
  have ht := small_map (mag_const (area G.F o)) (H.slow.column_shift i hu)
  simp only [map_sub,mag_real,along_sub,Faint.abs_left] at ht
  exact H.axis.trans (ht.trans H.axis).close.2

lemma curve (i : Fin n) (hw : w ∈ Icc (0:ℝ) 1) :
    Skew.Curve (area G.F o) (G.q i (fun _ => w)) (G.J i (fun _ => w)) (G.radius a) :=
  ⟨strip_slice (H.slow.state i w hw),H.slow.zero _ _ hw,
    H.slow.size i (fixed_inside hw),H.slow.column i hw,H.tangent i (fixed_inside hw)⟩

end Long
end FlowWord
end Transport
end STLC3
