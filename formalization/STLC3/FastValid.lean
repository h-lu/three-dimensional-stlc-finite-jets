/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FastPack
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

variable {P : Model D v} {U : Sample A H}

variable {W : ℝ × Space → Space} {g : ℝ → ℝ}

theorem region (P : Model D v) (U : Sample A H) (h : D.Contest v C A H)
    (ho : D.AxisOrder v k) (ha : LocalScale k A) (hz : X.velocity v 0 = 0) :
    Comparison.Region tiny (row P U) := by
  have hw := relative_pack P U h
  obtain ⟨L,hL,hl⟩ := relative_bound hw
  obtain ⟨M,_,hm⟩ := place_uniform ho ha h.zero hz hL
  obtain ⟨hp,ht⟩ := relative_place h hw
  let V := fun z : ℝ × Space => place A z.1 (relative P U z)
  have hb : ∀ᶠ z in box tiny Space, |D.longitudinal v (V z)| ≤ M*width A z.1 ∧
      |D.across v (V z)| ≤ M*z.1 ∧ |D.climb v (V z)| ≤ M*z.1 := by
    filter_upwards [hl,tendsto_fst.eventually (hm.filter_mono tiny_le)] with z hi hh
    exact hh _ hi
  have he : ∀ᶠ z in box tiny Space,
      Scaled D v A z.1 (row P U z.1) (relative P U z) := by
    filter_upwards [ht.eventually P.eq,tendsto_fst.eventually
      (U.eq.filter_mono tiny_le)] with z hv hs
    exact scaled hs.1 hv
  have hn : ∀ᶠ t in tiny, 0 < width A t := tiny_pos.mono fun _ => width_pos _
  have h₁ := pack_quotient (D.longitudinal_an v) hp ht hn (hb.mono fun _ h => h.1)
  have h₂ := pack_quotient (D.across_an v) hp ht tiny_pos (hb.mono fun _ h => h.2.1)
  have h₃ := pack_quotient (D.climb_an v) hp ht tiny_pos (hb.mono fun _ h => h.2.2)
  exact ⟨height_pack P U h,position_pack P U h,h₁.congr (he.mono fun _ h => h.1.symm),
    h₂.congr (he.mono fun _ h => h.2.1.symm),h₃.congr (he.mono fun _ h => h.2.2.symm)⟩

theorem valid (P : Model D v) (U : Sample A H) (h : D.Contest v C A H)
    (ho : D.AxisOrder v k) (ha : LocalScale k A) (hz : X.velocity v 0 = 0) :
    Comparison.Valid tiny (U.trial.row P.field) (fee D v A H) :=
  ⟨region P U h ho ha hz,fee_pos h,(signs P U h).mono fun _ h => h.1,
    (signs P U h).mono fun _ h => h.2⟩

end Short
end Channel
end MonotoneChart
end STLC3
