/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Orbits
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


variable {m k n : ℕ} {X : System m} {P L : Axis} {i j : Label m} {v : State}

namespace Curve
variable {A B G : Curve P}

lemma coincident (he : A.q =ᶠ[𝓝 0] B.q) (k : ℕ) :
    Leading k (fun x => A.q x - B.q x) 0 := by
  apply (Leading.zero k).congr
  filter_upwards [he] with x hx
  rw [hx,sub_self]

lemma diff_first (he : ¬A.q =ᶠ[𝓝 0] B.q) :
    ∃ n v, v ≠ 0 ∧ Leading (n+1) (fun x => A.q x - B.q x) v := by
  obtain ⟨k,v,hv,h⟩ := Leading.exists_of_nonzero (A.analytic.fun_sub B.analytic) (by
    intro hh
    exact he (hh.mono fun _ hx => sub_eq_zero.mp hx))
  have hk := h.positive hv (by simp [A.zero,B.zero])
  cases k with
  | zero => exact (Nat.lt_irrefl 0 hk).elim
  | succ n => exact ⟨n,v,hv,h⟩

lemma diff_add {v w : State} (h : Leading k (fun x => A.q x - B.q x) v)
    (h' : Leading k (fun x => B.q x - G.q x) w) :
    Leading k (fun x => A.q x - G.q x) (v+w) := by
  simpa only [sub_add_sub_cancel] using h.add h'

lemma diff_swap (h : Leading k (fun x => A.q x - B.q x) v) :
    Leading k (fun x => B.q x - A.q x) (-v) := by
  simpa only [neg_sub] using h.neg

lemma b_eq {V : Field} (he : A.q =ᶠ[𝓝 0] B.q) : A.b V =ᶠ[𝓝 0] B.b V := by
  filter_upwards [he.eventually_nhds] with x hx
  change A.q =ᶠ[𝓝 x] B.q at hx
  simp only [b,hx.eq_of_nhds,hx.deriv_eq]

end Curve

namespace System.Orbits
variable {R : X.Orbits P} {p : X.Opposite P} {G : Curve P}

lemma PairSigns.lower (hp : R.PairSigns L) (hi : X.speed P i ≠ 0)
    (ha : Leading (n+1) (fun x => G.q x - (R.G p.i).q x) 0)
    (hb : Leading (n+1) (fun x => G.q x - (R.G p.j).q x) 0)
    (h : Leading (n+1) (fun x => (R.G i).q x - G.q x) v) (hv : v ≠ 0) :
    Sided L n (X.speed P i • ((n+1:ℝ) • v)) := by
  rcases lt_or_gt_of_ne hi with hn|hn
  · have hh := Curve.diff_swap (Curve.diff_add h ha)
    rw [add_zero] at hh
    have hs := hp ⟨p.i,i,p.pos,hn⟩ n (-v) hh (neg_ne_zero.mpr hv)
    simpa using (hs.smul (show (0:ℝ) < n+1 by positivity)).smul (neg_pos.mpr hn)
  · have hh := Curve.diff_add h hb
    rw [add_zero] at hh
    exact ((hp ⟨i,p.j,hn,p.neg⟩ n v hh hv).smul (by positivity)).smul hn

lemma infinite_estimate (hp : R.PairSigns L) (hs : R.SlowSigns p L)
    (he : (R.G p.i).q =ᶠ[𝓝 0] (R.G p.j).q) (i : Label m) :
    (R.G p.i).Estimate L (fun _ => 0) (X.vertex i) := by
  by_cases hi : X.speed P i = 0
  · by_cases hz : ∀ᶠ x in 𝓝 (0:ℝ), (R.G p.i).b (X.vertex i) x = 0
    · exact Curve.estimate_vanish hz
    obtain ⟨n,v,hv,h⟩ := Leading.exists_of_nonzero
      ((R.G p.i).b_analytic (V := X.vertex i) (X.velocity_analytic _)) hz
    have ht := hs i hi n v (Curve.coincident he _) h hv
    exact Curve.estimate_infinite h ht.1 ht.2
  · by_cases hz : (R.G i).q =ᶠ[𝓝 0] (R.G p.i).q
    · obtain ⟨A,ha⟩ := R.moves i hi
      rw [ha] at hz
      exact Curve.estimate_vanish ((Curve.b_eq (V := X.vertex i) hz.symm).trans
        (Curve.b_orbit_zero A))
    obtain ⟨n,v,hv,h⟩ := Curve.diff_first hz
    have hh := hp.lower (p := p) hi (Curve.coincident (EventuallyEq.refl _ _) _)
      (Curve.coincident he _) h hv
    exact Curve.estimate_infinite (R.b_moving hi h) hh.1 hh.2

theorem infinite_contact (h : X.Pointed P)
    (he : (R.G p.i).q =ᶠ[𝓝 0] (R.G p.j).q) : ¬X.STLC := by
  obtain ⟨L,hp,hs⟩ := R.signs p h
  exact (R.G p.i).obstruction analyticAt_const rfl (infinite_estimate hp hs he)

end System.Orbits
end STLC3
