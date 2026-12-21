/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RelativeRadius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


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

/-- Tame representatives for the field and the two graph germs.
Only the former is used to select the control menu. -/
structure Model (D : Channel F X i) (v : Input m) where
  value : Space → Space
  tame : Func value
  eq : ∀ᶠ w in 𝓝 (0:Space), value w = (D.longitudinal v w,D.pair v w)

theorem model (D : Channel F X i) (v : Input m) : Nonempty (Model D v) := by
  obtain ⟨V,hV,he⟩ := analytic_germ ((D.longitudinal_an v).prod (D.pair_an v))
  exact ⟨V,hV,he.symm⟩

structure Sample (A H : ℝ → ℝ) where
  pos : ℝ → ℝ
  level : ℝ → ℝ
  first : Func pos
  last : Func level
  eq : ∀ᶠ t in 𝓝[>] (0:ℝ), pos t = A t ∧ level t = H t

theorem sample (h : D.Contest v C A H) : Nonempty (Sample A H) := by
  obtain ⟨a,ha,ha'⟩ := one_model h.known
  obtain ⟨b,hb,hb'⟩ := one_model h.finite.known
  exact ⟨a,b,ha,hb,ha'.symm.and hb'.symm⟩

def width (A : ℝ → ℝ) (t : ℝ) := |A t|+t

lemma width_pos (A : ℝ → ℝ) (ht : 0 < t) : 0 < width A t := add_pos_of_nonneg_of_pos (abs_nonneg _) ht
lemma width_le (A : ℝ → ℝ) (t : ℝ) : t ≤ width A t := le_add_of_nonneg_left (abs_nonneg _)
lemma width_abs (A : ℝ → ℝ) (ht : 0 < t) : |A t| ≤ width A t := le_add_of_nonneg_right ht.le
lemma width_limit (ht : Tendsto A (𝓝[>] 0) (𝓝 0)) : Tendsto (width A) (𝓝[>] 0) (𝓝 0) := by
  simpa [width] using! ht.abs.add (tendsto_id.mono_left nhdsWithin_le_nhds)

abbrev Argument := Comparison.Point Pair × ℝ

def coordinates (b t : ℝ) (w : Space) : Space := (b*w.2.2,t*(1+w.1),t*w.2.1)
def argument (p : Argument) := coordinates p.1.1.1.1 p.1.1.1.2 (p.1.1.2,p.1.2,p.2)

lemma argument_tame : Func argument := by
  have hp := Func.fst (E := Comparison.Point Pair) (F := ℝ)
  have hq := Func.fst.comp hp
  have hr := Func.fst.comp hq
  exact ((Func.fst.comp hr).mul Func.snd).prod
    (((Func.snd.comp hr).mul ((Func.const 1).add (Func.snd.comp hq))).prod
    ((Func.snd.comp hr).mul (Func.snd.comp hp)))

def Model.field (P : Model D v) : Comparison.Field Pair where
  a z := (P.value (argument z)).1/z.1.1.1.1
  f z := (P.value (argument z)).2.1/z.1.1.1.2
  g z := (P.value (argument z)).2.2/z.1.1.1.2
  fee _ := 0
  horizontal := (Func.fst.comp (P.tame.comp argument_tame)).div
    (Func.fst.comp (Func.fst.comp (Func.fst.comp Func.fst)))
  time := (Func.fst.comp (Func.snd.comp (P.tame.comp argument_tame))).div
    (Func.snd.comp (Func.fst.comp (Func.fst.comp Func.fst)))
  height := (Func.snd.comp (Func.snd.comp (P.tame.comp argument_tame))).div
    (Func.snd.comp (Func.fst.comp (Func.fst.comp Func.fst)))
  fixed := Func.const 0

def Sample.trial (U : Sample A H) : Comparison.Trial Pair where
  p t := (width U.pos t,t)
  A z := U.pos (z.2*(1+z.1)) / width U.pos z.2
  H z := (1+z.1)*U.level (z.2*(1+z.1))
  parameter := (U.first.abs.add Func.id).prod Func.id
  position := (U.first.comp (Func.snd.mul ((Func.const 1).add Func.fst))).div
    ((U.first.abs.add Func.id).comp Func.snd)
  height := ((Func.const 1).add Func.fst).mul (U.last.comp (Func.snd.mul ((Func.const 1).add Func.fst)))

def row (P : Model D v) (U : Sample A H) (t : ℝ) := U.trial.row P.field t

end Short
end Channel
end MonotoneChart
end STLC3
