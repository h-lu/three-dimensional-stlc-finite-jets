/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.UnitGeometry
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

variable {L : Axis}


open Tame.Radius
variable {f : ℝ → ℝ} {g : Displacement} {S : Shape f}

variable {s r b' : ℝ}


open Study
variable {A : Study} {H : Study.ContactSequence A} {n k : ℕ}

lemma Generic.unit_det (h : Generic F X a)
    (hi : X.speed (T F a) i ≠ 0) (hj : X.speed (T F a) j ≠ 0) :
    Preserves F a (determinant F (eastField X (T F a) i) (westField X (T F a) j)) :=
  (h.det i j).congr ((unit_forms hi hj F).mono fun _ hh => hh.1)

lemma Generic.unit_mag (h : Generic F X a)
    (hi : X.speed (T F a) i ≠ 0) (hj : X.speed (T F a) j ≠ 0) :
    Preserves F a (magnitude F (joined X (T F a) i j)) :=
  (h.minor i j).congr (((unit_forms hi hj F).and (unit_pair hi hj).minor).mono
    fun _ hh => hh.1.2.trans hh.2)

lemma area_bound {k : ℕ} (hr : 0 < r) (h : r*(|Y F v|+|Y F w|) ≤ 1)
    (hv : |normal F b v| ≤ r^(k+1)) (hw : |normal F b w| ≤ r^(k+1)) :
    |area (Y F) F.Z v w| ≤ r^k := by
  have he : area (Y F) F.Z v w = Y F v * normal F b w - normal F b v * Y F w := by
    rw [area,normal_apply,normal_apply]
    ring
  rw [he]
  apply (abs_sub ..).trans
  rw [abs_mul,abs_mul]
  calc
    _ ≤ |Y F v| *r^(k+1)+r^(k+1)*|Y F w| := by gcongr
    _ = r^k*(r*(|Y F v|+|Y F w|)) := by ring
    _ ≤ _ := mul_le_of_le_one_right (pow_pos hr _).le h

lemma area_small (F : Frame) (a : ℝ) (hf : Puiseux f)
    (hv : AnalyticAt ℝ V 0) (hw : AnalyticAt ℝ W 0) :
    ∀ᶠ r in 𝓝[>] (0:ℝ),
      r*(|Y F (V (graph F a f r))|+|Y F (W (graph F a f r))|) ≤ 1 := by
  have hl := graph_limit F a hf
  have hx := (((Y F).analyticAt _).comp hv).continuousAt.tendsto.comp hl
  have hy := (((Y F).analyticAt _).comp hw).continuousAt.tendsto.comp hl
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hu := hr.mul (hx.abs.add hy.abs)
  rw [zero_mul] at hu
  exact hu.eventually_le_const one_pos

theorem FlatPair.det_zero (h : FlatPair F a H (V+W) (lie V W))
    (ha : A.Valid X) (hc : A.Divided) (hu : UnitPair (T F a) V W)
    (hp : Preserves F a (determinant F V W)) :
    ∀ᶠ q in 𝓝 0, determinant F V W q = 0 := by
  by_contra he
  obtain ⟨k,hk⟩ := floor H ha hc (det_analytic F hu.first hu.last) hp he
  obtain ⟨n,hn,h₁⟩ := ((h (k+1)).and_eventually hk).exists
  have hf := H.puiseuxU n
  have hl := area_small F a hf (hu.first.add hu.last) (lie_analytic hu.first hu.last)
  obtain ⟨r,⟨hv,hw⟩,hr,hh,hb,hd⟩ := (hn.and_eventually
    (eventually_mem_nhdsWithin.and (h₁.and (hl.and ((graph_limit F a hf).eventually hu.det))))).exists
  rw [hd] at hh
  exact (not_lt_of_ge (area_bound (k := k) hr hb hv hw)) hh


end Cut
end System
end STLC3
