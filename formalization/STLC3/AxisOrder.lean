/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Foot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame RayHeight

variable {m : ℕ} {X : System m} {F : Frame} {i j : Label m}
variable {x y z a b t : ℝ} {p q u v w : State}

namespace Cut
variable {V W : Field}

open Tame.Radius
variable {L B : Axis} {f g : ℝ → ℝ} {s r θ ε δ η γ c d : ℝ} {n k l : ℕ}

def ordinate (F : Frame) (θ : ℝ) : Axis := Y F + θ • F.Z

lemma ordinate_eq (F : Frame) (θ : ℝ) (v : State) :
    ordinate F θ v = Y F v + θ * F.Z v := rfl

def seat (F : Frame) (a θ : ℝ) : (ℝ × ℝ) →L[ℝ] State :=
  (includeRay F a).comp
    (((ContinuousLinearMap.fst ℝ ℝ ℝ)-θ • (ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ))

lemma seat_eq (F : Frame) (a θ : ℝ) (v : ℝ × ℝ) :
    seat F a θ v = point F a (v.1-θ*v.2,v.2) := rfl

@[simp] lemma seat_T (F : Frame) (a θ : ℝ) (v : ℝ × ℝ) :
    T F a (seat F a θ v) = 0 := point_T ..

@[simp] lemma seat_Z (F : Frame) (a θ : ℝ) (v : ℝ × ℝ) :
    F.Z (seat F a θ v) = v.2 := point_Z ..

@[simp] lemma seat_Y (F : Frame) (a θ : ℝ) (v : ℝ × ℝ) :
    ordinate F θ (seat F a θ v) = v.1 := by
  rw [ordinate_eq,seat_eq,point_Y,point_Z,sub_add_cancel]

lemma seat_restore (θ : ℝ) (hv : T F a v = 0) :
    seat F a θ (ordinate F θ v,F.Z v) = v := by
  rw [seat_eq,ordinate_eq,add_sub_cancel_right]
  exact restore hv

lemma orbit_order (h : Distinct X (T F a)) (hi : 0 < X.speed (T F a) i)
    (hj : X.speed (T F a) j < 0) (D : Transit X (T F a) i) (W : Transit X (T F a) j) :
    ∃ k : ℕ, ∃ θ : ℝ, ∃ v : State, 0 < k ∧ T F a v = 0 ∧ ordinate F θ v ≠ 0 ∧
      Leading k (fun s => W.orbit.q s - D.orbit.q s) v := by
  obtain ⟨k,v,hv,he⟩ := Leading.exists_of_nonzero
    (W.orbit.q_analytic.fun_sub D.orbit.q_analytic) (fun hz =>
      h i j hi hj D.orbit W.orbit (hz.mono fun _ e => (sub_eq_zero.mp e).symm))
  have hk := he.positive hv (by simp)
  have ht : T F a v = 0 := by
    refine ((he.map (T F a)).congr ?_).unique (Leading.zero k)
    filter_upwards [W.orbit.hit,D.orbit.hit] with s hw hd
    change T F a (W.orbit.q s) = s at hw
    change T F a (D.orbit.q s) = s at hd
    simp only [map_sub,hw,hd,sub_self]
  by_cases hy : Y F v = 0
  · refine ⟨k,1,v,hk,ht,?_,he⟩
    rw [ordinate_eq,hy,zero_add,one_mul]
    exact fun hz => hv (eq_zero ht hy hz)
  exact ⟨k,0,v,hk,ht,by simp only [ordinate_eq,zero_mul,add_zero,hy,ne_eq,not_false_eq_true],he⟩

namespace Transit
variable (D : Transit X L i) (W : Transit X L j)

def castBack (s : ℝ) := D.foot (W.orbit.q s)

@[simp] lemma castBack_zero : D.castBack W 0 = 0 := by simp [castBack]

lemma castBack_analytic : AnalyticAt ℝ (D.castBack W) 0 :=
  D.foot_regular.comp_of_eq W.orbit.q_analytic W.orbit.q_zero

lemma castBack_limit : Tendsto (D.castBack W) (𝓝 0) (𝓝 0) := by
  simpa using (D.castBack_analytic W).continuousAt.tendsto

def across (B : Axis) (s : ℝ) := B (D.castBack W s)

def Rises (B : Axis) := Zoom (D.across W B)

lemma rises_of_lead (hv : L v = 0) (hb : 0 < B v)
    (he : Leading k (fun s => W.orbit.q s - D.orbit.q s) v) :
    D.Rises W B := by
  have hl : Leading k (D.across W B) (B v) := (D.foot_lead W hv he).map B
  obtain ⟨g,hg,hg'⟩ := analytic_germ hl.analytic
  exact zoom_iff (one.congr (hg one Radius.regular.point).scalar (hg'.symm.filter_mono
    nhdsWithin_le_nhds)) (by simpa [across] using
      hl.analytic.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))) (hl.pos hb)

end Transit

/-- For either ordering of the transverse speeds, one of the two
projections of the other axis approaches on the positive side. -/
lemma rises_either (h : Distinct X (T F a)) (hi : 0 < X.speed (T F a) i)
    (hj : X.speed (T F a) j < 0) (D : Transit X (T F a) i) (W : Transit X (T F a) j) :
    ∃ θ : ℝ, D.Rises W (ordinate F θ) ∨ W.Rises D (ordinate F θ) := by
  obtain ⟨k,θ,v,_,ht,hv,he⟩ := orbit_order h hi hj D W
  refine ⟨θ,?_⟩
  rcases hv.lt_or_gt with h'|h'
  · right
    exact W.rises_of_lead D (v := -v) (by simp [ht]) (by simpa using neg_pos.mpr h')
      (he.neg.congr (Eventually.of_forall fun _ => neg_sub ..))
  exact .inl (D.rises_of_lead W ht h' he)

end Cut
end System
end STLC3
