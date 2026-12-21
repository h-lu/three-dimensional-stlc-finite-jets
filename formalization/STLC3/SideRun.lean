/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.VerticalTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Leg
variable {D E : Leg}

namespace Active
variable (h : D.Active C i M T)
include h


lemma vertical_bounds (hv : D.VClass V i k) (hu : u ∈ Icc (0:ℝ) 1)
    (hl : (D.spot u).Low M) (hr : r ∈ Icc (0:ℝ) 1) :
    T ≲ₐ (D.spot r).x^k ∧ (D.spot r).z ≪ₐ (D.spot r).x^k := by
  by_cases hi : X.vertex i 0 = 0
  · have he := (hv.2 u hu).1
    obtain ⟨ht,hz⟩ := (h.point u hu).vertical_entry hi hl hv.1 he
    have hb := (h.vertical_fixed hv hu hr).upper.pow k
    have hs : (D.spot u).size V i ≲ₐ (D.spot u).x^k := by
      rw [Spot.size,hv.1,AxisChoice.size_some]
    have hd := (h.slow_rates hi hu hs he.weak hz.weak hr).2.add hz
    rw [sub_add_cancel] at hd
    exact ⟨ht.trans hb,hd.trans hb⟩
  obtain ⟨ht,_,hz⟩ := (h.point r hr).vertical_fast hi hv.1 ((hv.2 r hr).2 hi)
  exact ⟨ht,hz⟩

lemma vertical_speed (hv : D.VClass V i k) (hu : u ∈ Icc (0:ℝ) 1)
    (hl : (D.spot u).Low M) :
    0 < -C.ε*C.side i k ∧ ∀ v ∈ Icc (0:ℝ) 1, ∀ r ∈ Icc (0:ℝ) 1,
      (D.spot r).vy (C.vector i) ∼ₐ scalar tiny (C.side i k)*(D.spot v).x^k ∧
      (D.spot r).vz (C.vector i) ≲ₐ (D.spot v).x^k := by
  refine ⟨(h.point _ hu).vertical_sign hv.1 (hv.2 u hu).1
    (h.vertical_bounds hv hu hl hu).2 (hv.2 u hu).2,?_⟩
  intro v hw r hr
  obtain ⟨hy,hz⟩ := (h.point _ hr).vy_main hv.1 (hv.2 r hr).1 (h.vertical_bounds hv hu hl hr).2
  have he := (h.vertical_fixed hv hr hw).pow k
  exact ⟨hy.trans (he.mul_left _),hz.trans he.upper⟩

lemma passive (hs : D.SClass V i) (hu : u ∈ Icc (0:ℝ) 1)
    (hl : (D.spot u).Low M) (hr : r ∈ Icc (0:ℝ) 1) :
    T ≲ₐ (D.spot r).y ∧ (D.spot r).z ≲ₐ (D.spot r).y ∧
    (D.spot r).x ∼ₐ (D.spot u).x ∧ (D.spot r).y ∼ₐ (D.spot u).y ∧
    (D.spot r).z - (D.spot u).z ≪ₐ (D.spot u).y := by
  have he := (hs.2 u hu).weak
  obtain ⟨ht,hz⟩ := (h.point u hu).slow_entry hs.1 hl (same _) he
  obtain ⟨hy,hd⟩ := h.slow_rates hs.1 hu he (same _) hz hr
  have ha := hy.close.2
  exact ⟨ht.trans ha,(add_diff hd.weak hz).trans ha,h.toMotion.slow hs.1 hr hu,hy,hd⟩

end Active
end Leg
end FastSector

end STLC3
