/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Separation
public import STLC3.SlowWord
public import STLC3.CurveOrders
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


variable {m k n : ℕ} {X : System m} {P L : Axis} {i j : Label m} {v : State}

namespace System

/-- An opposite pair retains the vertex labels. -/
structure Opposite (X : System m) (P : Axis) where
  i : Label m
  j : Label m
  pos : 0 < X.speed P i
  neg : X.speed P j < 0

instance : Finite (X.Opposite P) := Finite.of_injective
  (fun p : X.Opposite P => (p.i,p.j)) (by
    rintro ⟨i,j,_,_⟩ ⟨i',j',_,_⟩ h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rfl)

/-- Only moving labels are required to use their orbit graph. -/
structure Orbits (X : System m) (P : Axis) where
  G : Label m → Curve P
  moves : ∀ i, X.speed P i ≠ 0 → ∃ A : X.Orbit P i, G i = A.curve
  stationary : ∀ i, X.speed P i = 0 → X.vertex i 0 = 0

lemma orbits_exist (p : X.Opposite P)
    (h : ∀ i, X.speed P i = 0 → X.vertex i 0 = 0) : Nonempty (X.Orbits P) := by
  obtain ⟨B⟩ := orbit_exists p.pos.ne'
  have hf (i : Label m) : ∃ G : Curve P, X.speed P i ≠ 0 → ∃ A : X.Orbit P i, G = A.curve := by
    by_cases hi : X.speed P i ≠ 0
    · obtain ⟨A⟩ := orbit_exists hi
      exact ⟨_,fun _ => ⟨A,rfl⟩⟩
    · exact ⟨B.curve,fun ha => (hi ha).elim⟩
  choose G he using hf
  exact ⟨G,he,h⟩

namespace Orbits
variable (R : X.Orbits P) (p : X.Opposite P)

def gap (x : ℝ) := (R.G p.i).q x - (R.G p.j).q x

lemma gap_analytic : AnalyticAt ℝ (R.gap p) 0 :=
  (R.G p.i).analytic.fun_sub (R.G p.j).analytic

@[simp] lemma gap_zero : R.gap p 0 = 0 := by simp [gap,Curve.zero]

lemma b_moving {G : Curve P} (hi : X.speed P i ≠ 0)
    (h : Leading (n+1) (fun x => (R.G i).q x - G.q x) v) :
    Leading n (G.b (X.vertex i)) (X.speed P i • ((n+1:ℝ) • v)) := by
  obtain ⟨A,ha⟩ := R.moves i hi
  rw [ha] at h
  exact Curve.b_orbit A h

lemma pair_cone (h : Leading (n+1) (R.gap p) v) (hv : v ≠ 0) :
    X.WordCone v ∧ X.WordCone ((-1:ℝ)^n • v) ∧ P v = 0 := by
  obtain ⟨A,ha⟩ := R.moves p.i p.pos.ne'
  obtain ⟨B,hb⟩ := R.moves p.j p.neg.ne
  unfold gap at h
  rw [ha,hb] at h
  have hh := A.contact B p.pos p.neg h hv
  simpa only [show n+1+1 = n+2 by rfl,pow_add,neg_sq,one_pow,mul_one] using hh

lemma slow_cone (hi : X.speed P i = 0) (hg : Leading n (R.gap p) 0)
    (h : Leading n ((R.G p.i).b (X.vertex i)) v) :
    X.WordCone v ∧ X.WordCone ((-1:ℝ)^n • v) ∧ P v = 0 := by
  obtain ⟨A,ha⟩ := R.moves p.i p.pos.ne'
  obtain ⟨B,hb⟩ := R.moves p.j p.neg.ne
  unfold gap at hg
  rw [ha,hb] at hg
  rw [ha] at h
  exact A.slow B p.pos p.neg (R.stationary i hi) hg h

def PairSigns (L : Axis) : Prop :=
  ∀ p : X.Opposite P, ∀ n v, Leading (n+1) (R.gap p) v → v ≠ 0 → Sided L n v

def SlowSigns (L : Axis) : Prop :=
  ∀ i, X.speed P i = 0 → ∀ n v, Leading n (R.gap p) 0 →
    Leading n ((R.G p.i).b (X.vertex i)) v → v ≠ 0 → Sided L n v

lemma separate_curve {f : ℝ → State} {A : ℕ → Prop} {r : ℕ}
    {E : Finset State → Axis}
    (hs : ∀ v, X.WordCone v → P v = 0 → v ≠ 0 → ∀ᶠ s in atTop, 0 < E s v)
    (hc : ∀ n v, A n → Leading (n+r) f v → v ≠ 0 →
      X.WordCone v ∧ X.WordCone ((-1:ℝ)^n • v) ∧ P v = 0) :
    ∀ᶠ s in atTop, ∀ n v, A n → Leading (n+r) f v → v ≠ 0 → Sided (E s) n v := by
  by_cases h : ∃ n v, A n ∧ Leading (n+r) f v ∧ v ≠ 0
  · obtain ⟨n,v,hn,hv,hne⟩ := h
    obtain ⟨hp,hm,h₀⟩ := hc n v hn hv hne
    filter_upwards [hs v hp h₀ hne,hs _ hm (by simp [h₀]) (smul_ne_zero (by simp) hne)]
      with s hs₁ hs₂ n' v' _ hv' hne'
    obtain rfl := Nat.add_right_cancel (hv.order_unique hv' hne hne')
    obtain rfl := hv.unique hv'
    exact ⟨hs₁,hs₂⟩
  · exact Eventually.of_forall (fun _ n v hn hv hne => (h ⟨n,v,hn,hv,hne⟩).elim)

theorem signs (h : X.Pointed P) : ∃ L, R.PairSigns L ∧ R.SlowSigns p L := by
  obtain ⟨E,he⟩ := h.separators
  have hp : ∀ᶠ s in atTop, R.PairSigns (E s) := by
    unfold PairSigns
    apply eventually_all.mpr
    intro q
    have hh := separate_curve (A := fun _ => True) (f := R.gap q) (r := 1)
      he (fun _ _ _ hv hn => R.pair_cone q hv hn)
    exact hh.mono (fun _ hs n v => hs n v trivial)
  have hm : ∀ᶠ s in atTop, R.SlowSigns p (E s) := by
    unfold SlowSigns
    apply eventually_all.mpr
    intro i
    by_cases hi : X.speed P i = 0
    · have hh := separate_curve (A := fun n => Leading n (R.gap p) 0)
        (f := (R.G p.i).b (X.vertex i)) (r := 0)
        he (fun _ _ hg hv _ => R.slow_cone p hi hg hv)
      exact hh.mono (fun _ hs _ => hs)
    · exact Eventually.of_forall (fun _ h' => (hi h').elim)
  obtain ⟨s,hs,ht⟩ := (hp.and hm).exists
  exact ⟨E s,hs,ht⟩

end Orbits
end System
end STLC3
