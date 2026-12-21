/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FastUniform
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

def relative (P : Model D v) (U : Sample A H) (z : ℝ × Space) : Space :=
  (z.2.1,z.2.2 + (row P U z.1).graph z.2.1)

lemma relative_pack (P : Model D v) (U : Sample A H) (h : D.Contest v C A H) :
    Pack tiny (relative P U) := by
  have hx := pack_fst tiny ℝ Pair
  have ht := pack_input hx (Eventually.of_forall fun _ => rfl)
  exact hx.prod ((pack_snd tiny ℝ Pair).add ((pack_comp (height_pack P U h) hx ht).prod
    (pack_comp (position_pack P U h) hx ht)))

lemma relative_bound (hw : Pack tiny W) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ z in box tiny Space, ‖W z‖ ≤ L := by
  obtain ⟨w,ht⟩ := hw.limit
  exact ⟨‖w‖+1,by positivity,ht.norm.eventually_le_const (lt_add_one _)⟩

lemma relative_place (h : D.Contest v C A H) (hw : Pack tiny W) :
    Pack tiny (fun z => place A z.1 (W z)) ∧
    Tendsto (fun z => place A z.1 (W z)) (box tiny Space) (𝓝 0) := by
  have ht := (width_limit h.zero).mono_left tiny_le
  have ha := pack_param Space ht
  have hb := pack_param Space tiny_limit
  have h₁ := hw.linear (ContinuousLinearMap.fst ℝ ℝ Pair)
  have h₂ := hw.linear (ContinuousLinearMap.snd ℝ ℝ Pair)
  have h₃ := h₂.linear (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have h₄ := h₂.linear (ContinuousLinearMap.snd ℝ ℝ ℝ)
  refine ⟨(ha.mul h₄).prod ((hb.mul ((pack_const tiny Space 1).add h₁)).prod (hb.mul h₃)),?_⟩
  obtain ⟨L,_,hL⟩ := relative_bound hw
  exact tendsto_def.mpr fun S hS => by
    filter_upwards [hL,tendsto_fst.eventually ((place_near h.zero L
      (eventually_mem_set.mpr hS)).filter_mono tiny_le)] with z hw hz
    exact (hz _ hw).1

lemma pack_quotient {f : Space → ℝ} (ha : AnalyticAt ℝ f 0)
    (hp : Pack tiny W) (ht : Tendsto W (box tiny Space) (𝓝 0))
    (hg : ∀ᶠ t in tiny, 0 < g t)
    (hb : ∀ᶠ z in box tiny Space, |f (W z)| ≤ M*g z.1) :
    Pack tiny (fun z => f (W z)/g z.1) := by
  have hh : Bulk tiny (fun z => f (W z)/g z.1) :=
    ⟨fun t => (g t)⁻¹,_,hp.bind ht ha,Eventually.of_forall fun _ => by simp [div_eq_mul_inv,mul_comm]⟩
  apply hh.normalize (C := M)
  filter_upwards [hb,tendsto_fst.eventually hg] with z hb hg
  rw [abs_div,abs_of_pos hg]
  exact (div_le_iff₀ hg).mpr hb

end Short
end Channel
end MonotoneChart
end STLC3
