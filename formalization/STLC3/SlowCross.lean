/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlowGround
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Coupled
open Tame Tame.Radius MonotoneChart Turn ArcFlow
variable {m n k l j : ℕ} {F : Frame} {X : System m} {u v : Input m}
    {x y z e r q : State} {V W : Field} {a b d c s t : ℝ}
    {Q R U : ℝ → State} {f g h p : ℝ → ℝ} {N : ℝ → Axis}

variable {S : Ground F}

lemma area_lead (F : Frame) (h : Leading n Q q) (g : Leading l R r) :
    Leading (n+l) (fun s => area F (Q s) (R s)) (area F q r) := by
  obtain ⟨A,hA,rfl,ha⟩ := h
  obtain ⟨B,hB,rfl,hb⟩ := g
  refine ⟨fun s => area F (A s) (B s),det_analytic ((F.P.analyticAt _).comp hA)
    ((F.P.analyticAt _).comp hB),rfl,?_⟩
  filter_upwards [ha,hb] with s ha hb
  rw [ha,hb,MonotoneChart.area,MonotoneChart.area,map_smul,map_smul,det_scale,det_mul,smul_eq_mul,pow_add,mul_assoc]

lemma cross_residual (S : Ground F) (V : Field) (f : ℝ → ℝ)
    (h : Leading l (residual S.Q V f) r) :
    Leading (S.n+l) (S.cross V) (area F S.axis r) := by
  apply (area_lead F S.radial_lead h).congr
  exact Eventually.of_forall fun s => by
    simp only [Ground.cross,ArcFlow.residual,MonotoneChart.area,map_sub,map_smul,det_sub,det_mul,det_self,mul_zero,sub_zero]

lemma cross_order (h : Leading n f a) (g : Leading l f b) (ha : a ≠ 0) : l ≤ n := by
  by_contra! hn
  exact ha (h.unique (g.mono hn))

lemma cross_compare (h : Leading n f a) (h' : Leading l g b) (ha : a ≠ 0) (hb : b ≠ 0)
    (hs : ∀ᶠ s in 𝓝[>] (0:ℝ), f s*g s < 0) : a*b < 0 := by
  have hh := h.scaled.mul h'.scaled
  refine lt_of_le_of_ne (le_of_tendsto hh ?_) (mul_ne_zero ha hb)
  filter_upwards [hs,self_mem_nhdsWithin] with s hh hp
  simp only [smul_eq_mul]
  rw [mul_mul_mul_comm]
  exact mul_nonpos_of_nonneg_of_nonpos (by have := (show 0 < s from hp); positivity) hh.le


namespace Leg
variable (B : Leg S X u) (D : Leg S X v)

lemma cross : Leading (S.n+B.l) (S.cross (X.velocity u)) (area F S.axis B.r) :=
  cross_residual S _ B.a B.lead

lemma order : B.k ≤ B.l := by
  have he := area_lead F S.radial_lead B.full
  exact Nat.le_of_add_le_add_left (cross_order B.cross he B.across)

lemma opposite (hs : ∀ᶠ s in 𝓝[>] (0:ℝ), S.cross (X.velocity u) s *
    S.cross (X.velocity v) s < 0) :
    area F S.axis B.r * area F S.axis D.r < 0 :=
  cross_compare B.cross D.cross B.across D.across hs

end Leg
end Coupled
end STLC3
