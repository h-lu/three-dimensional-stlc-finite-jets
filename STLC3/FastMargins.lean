/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FastGraph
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

lemma report_limit (h : D.Contest v C A H) :
    Tendsto (report A H) (𝓝[>] (0:ℝ)) (𝓝 0) :=
  h.zero.prodMk_nhds ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds h.finite.height_limit)

lemma margin_known (h : D.Contest v C A H) : one.known (D.margin v A H) := by
  have ht : one.Tuple (report A H) :=
    (one.tuple_scalar h.known).prod ((one.tuple_scalar identity).prod
      (one.tuple_scalar (one.mul identity h.finite.known)))
  exact one.sub (one.mul h.finite.speed_finite.known (ht.call (report_limit h) (D.across_an v)))
    (ht.call (report_limit h) (D.climb_an v))

def place (A : ℝ → ℝ) (t : ℝ) := coordinates (width A t) t

lemma graph_place (P : Model D v) (U : Sample A H) :
    ∀ᶠ z in box tiny ℝ,
      place A z.1 (z.2,(row P U z.1).graph z.2) = report A H (dilate z) := by
  filter_upwards [position P U,tendsto_fst.eventually tiny_pos] with z hh ht
  simp only [place,coordinates,Comparison.Row.graph,hh.1,hh.2,report,
    mul_div_cancel₀ _ (width_pos A ht).ne',Singular.height,dilate,mul_assoc]

def Scaled (D : Channel F X i) (v : Input m) (A : ℝ → ℝ) (t : ℝ) (G : Comparison.Row)
    (w : Space) :=
  G.a w.1 w.2 = D.longitudinal v (place A t w)/width A t ∧
  G.f w.1 w.2 = D.across v (place A t w)/t ∧
  G.g w.1 w.2 = D.climb v (place A t w)/t

lemma scaled (h : U.pos t = A t)
    (he : P.value (place A t w) = (D.longitudinal v (place A t w),D.pair v (place A t w))) :
    Scaled D v A t (row P U t) w := by
  have hw : width U.pos t = width A t := by rw [width,h,width]
  change (P.value (coordinates (width U.pos t) t w)).1 / width U.pos t = _ ∧
    (P.value (coordinates (width U.pos t) t w)).2.1/t = _ ∧
    (P.value (coordinates (width U.pos t) t w)).2.2/t = _
  unfold place at he ⊢
  rw [hw,he]
  exact ⟨rfl,rfl,rfl⟩

lemma margins (P : Model D v) (U : Sample A H) (h : D.Contest v C A H) :
    ∀ᶠ z in box tiny ℝ,
      (row P U z.1).L z.2 = D.drive v A H (dilate z)/width A z.1 ∧
      (row P U z.1).d z.2 = D.margin v A H (dilate z)/z.1 := by
  filter_upwards [derivative P U h,graph_place P U,tendsto_fst.eventually
    (U.eq.filter_mono tiny_le),((report_limit h).comp dilate_limit).eventually P.eq,
    tendsto_fst.eventually tiny_pos,dilate_limit.eventually self_mem_nhdsWithin]
    with z hd he hu hp ht hs
  have hw := scaled (P := P) (U := U) (w := (z.2,(row P U z.1).graph z.2))
    hu.1 (by rw [he]; exact hp)
  unfold Scaled at hw
  rw [he] at hw
  dsimp only [Comparison.Row.graph] at hw
  change 0 < dilate z at hs
  rw [Comparison.Row.L,Comparison.Row.drive,Comparison.Row.d,Comparison.Row.margin,hd.1,hd.2,
    hw.1,hw.2.1,hw.2.2,drive,margin,defect,radial,smul_eq_mul,mul_div_cancel_left₀ _ hs.ne']
  dsimp only [report]
  have hb := width_pos A ht
  constructor <;> field_simp


def fee (D : Channel F X i) (v : Input m) (A H : ℝ → ℝ) (t : ℝ) :=
  (D.margin v A H t/2)/t

lemma fee_pos (h : D.Contest v C A H) :
    ∀ᶠ t in tiny, 0 < fee D v A H t := by
  filter_upwards [h.drop.filter_mono tiny_le,tiny_pos] with t ht hp
  exact div_pos (half_pos ht) hp

lemma signs (P : Model D v) (U : Sample A H) (h : D.Contest v C A H) :
    ∀ᶠ z in box tiny ℝ, 0 ≤ (row P U z.1).L z.2 ∧
      fee D v A H z.1 ≤ (row P U z.1).d z.2 := by
  filter_upwards [margins P U h,dilate_limit.eventually h.forward,dilate_limit.eventually h.drop,
    (radius_stable (margin_known h)).comparable,tendsto_fst.eventually tiny_pos,
    tendsto_fst.eventually (h.drop.filter_mono tiny_le)] with z he hf hg hs ht hm
  rw [he.1,he.2]
  simp only [Function.comp_apply,dilate_zero,abs_of_pos hm,abs_of_pos hg] at hs
  exact ⟨(div_pos hf (width_pos _ ht)).le,div_le_div_of_nonneg_right hs.1 ht.le⟩

end Short
end Channel
end MonotoneChart
end STLC3
