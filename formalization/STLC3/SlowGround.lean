/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FastReduction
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

/-- A raised analytic arc with a tangent normal and a positive
price. We keep the original analytic parameter throughout. -/
structure Ground (F : Frame) where
  Q : ℝ → State
  N : ℝ → Axis
  price : ℝ → ℝ
  n : ℕ
  q : State
  pos : 0 < n
  leading : Leading n Q q
  nonzero : F.P q ≠ 0
  regular : AnalyticAt ℝ N 0
  unit : N 0 (F.point 0 1) = 1
  tangent : ∀ᶠ t in 𝓝[>] (0:ℝ), N t (radial Q t) = 0
  known : one.known price
  positive : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < price t

namespace Ground
variable (S : Ground F)

def axis := (S.n:ℝ) • S.q
lemma proj : F.P S.axis ≠ 0 := by
  rw [axis,map_smul]
  exact smul_ne_zero (by exact_mod_cast S.pos.ne' : (S.n:ℝ) ≠ 0) S.nonzero
lemma arc : AnalyticAt ℝ S.Q 0 := S.leading.analytic
lemma zero : S.Q 0 = 0 := S.leading.at_zero S.pos
lemma near : Tendsto S.Q (𝓝 0) (𝓝 0) := by simpa [S.zero] using S.arc.continuousAt.tendsto
lemma radial_lead : Leading S.n (radial S.Q) S.axis := S.leading.euler S.pos

def cross (V : Field) (s : ℝ) := area F (radial S.Q s) (V (S.Q s))
def drop (V : Field) (s : ℝ) := -S.N s (V (S.Q s))
def Negative (V : Field) := ∃ c : ℝ, 0 < c ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
  c*S.price s ≤ S.drop V s

lemma drop_analytic (hV : AnalyticAt ℝ V 0) : AnalyticAt ℝ (S.drop V) 0 :=
  (analytic_eval S.regular (hV.comp_of_eq S.arc S.zero)).fun_neg

end Ground
variable {S : Ground F}

/-- k is the order of the full speed. The residual after
subtraction of an analytic tangent multiple has order l. -/
structure Leg (S : Ground F) (X : System m) (u : Input m) where
  cube : InCube u
  rest : X.velocity u 0 = 0
  negative : S.Negative (X.velocity u)
  k : ℕ
  e : State
  full : Leading k (fun s => X.velocity u (S.Q s)) e
  moving : F.P e ≠ 0
  l : ℕ
  a : ℝ → ℝ
  r : State
  regular : AnalyticAt ℝ a 0
  lead : Leading l (residual S.Q (X.velocity u) a) r
  across : Apart F S.axis r

namespace Leg
variable (B : Leg S X u)

lemma full_order : S.n ≤ B.k := by
  have he : Leading S.n (fun s => S.Q s-(0:State)) S.q := by simpa using S.leading
  have hd := he.difference (b := fun _ => 0) (X.velocity_analytic u) S.arc
    analyticAt_const S.zero rfl
  simp only [B.rest,sub_zero] at hd
  by_contra! hn
  exact B.moving (by rw [B.full.unique (hd.mono hn),map_zero])

lemma pos : 0 < B.k := S.pos.trans_le B.full_order

include B in
lemma drop_pos : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < S.drop (X.velocity u) s := by
  obtain ⟨c,hc,he⟩ := B.negative
  filter_upwards [S.positive,he] with s hs hd
  exact (mul_pos hc hs).trans_le hd

end Leg
end Coupled
end STLC3
