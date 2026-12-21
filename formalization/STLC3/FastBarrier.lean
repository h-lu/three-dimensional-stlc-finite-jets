/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FastAlong
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace ArcFlow.Protected
variable {F : Frame} {α : ℝ} {q : ℝ → State} {p : ℝ → ℝ} {M R : System.Move}

lemma restrict (h : Protected F α q p M) (hh : ∀ {t x y}, 0 ≤ t → R (t,x,y) → M (t,x,y)) :
    Protected F α q p R := by
  obtain ⟨r,hr,he⟩ := h
  refine ⟨r,hr,fun d hd => ?_⟩
  filter_upwards [he d hd] with z hz t ht y hy
  exact hz t ht y (hh ht.1 hy)

lemma reduce {k : ℕ} (h : Protected F α q p (M.many k)) (hh : ∀ z, R z → M z) :
    Protected F α q p (R.many k) :=
  h.restrict fun _ hr => System.Move.many_mono hh k _ hr

end ArcFlow.Protected

namespace MonotoneChart
open Tame Tame.Radius RayHeight Singular Division
namespace Channel
variable {m : ℕ} {F : Frame} {X : System m} {i : Label m} (D : Channel F X i)
  {v : Input m} (hv : InCube v) {u : Input m} {t s r x z a b c e C L M : ℝ}
  {k n : ℕ} {p : Pair} {w : Space} {Q P : ℝ → State} {A B H T U Z : ℝ → ℝ}

variable {D hv} {δ : ℝ} {S : Space → ℝ}
open Position

open Tame.Preparation
namespace Short
variable {δ' γ : ℝ}

variable {P : Model D v} {U : Sample A H}

variable {hz : X.velocity v 0 = 0} {G : Comparison.Row} {J : Space → State}

open STLC3.System System.Cut
variable {R N : Move} {α μ : ℝ} {q : ℝ → State} {f : ℝ → ℝ}

/-- Exclusion in a fixed box, with the menu chosen before the
graph germs, comparison scale, price and time threshold. -/
def Stops (D : Channel F X i) (v : Input m) (k : ℕ) (R : Move) :=
  ∀ {α C c : ℝ} {A H T f : ℝ → ℝ} {q : ℝ → State}, 0 ≤ α → D.Contest v C A H →
    LocalScale k A → Dial T → 0 < c →
    (∀ᶠ s in 𝓝[>] (0:ℝ), D.target A H (T s) = q s ∧ c*f s ≤ D.margin v A H (T s)) →
    ¬ ArcFlow.Protected F α q f (R.many 3)

lemma Stops.mono (h : Stops D v k R) (hh : ∀ z, R z → N z) : Stops D v k N :=
  fun ha hc hl ht hd he hp => h ha hc hl ht hd he (hp.reduce hh)

theorem stop (hv : InCube v) (hz : X.velocity v 0 = 0) (hs : D.Straight)
    (ho : D.AxisOrder v k) (μ : ℝ) : ∃ R, Pieces X F.Z μ R ∧ Stops D v k R := by
  obtain ⟨P⟩ := model D v
  obtain ⟨R,hR,hh⟩ := Comparison.Field.menu (duo i hv hz) P.field F.Z μ
  refine ⟨R,hR,?_⟩
  intro α C c A H T f q ha hc hl ht hd he
  obtain ⟨U⟩ := sample hc
  have hm := hh (A := U.trial) (valid P U hc ho hl hz) (embedding hv hz hs P U hc)
  exact hm.conflict (along P U hc ht hd he) ha

end Short
end Channel
end MonotoneChart
end STLC3
