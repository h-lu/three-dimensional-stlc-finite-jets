/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TubeTangent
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

variable {B : Leg S X u} {D : Leg S X v}

variable {p₀ p₁ p₂ p₃ : State} {w : Space}

namespace Tube
variable {G : Tube B} {C : Graph G}

open Tame.Preparation
variable (P : Model F X B.cube v) (U : Sample C)

open Comparison.Duo
variable {z₀ : Box} {r₀ ζ M : ℝ}

lemma up_limit : Tendsto (up P U) (box tiny ℝ) (𝓝 (F.point 0 1)) := by
  have ht := (G.K_an (F.point 0 1)).continuousAt.tendsto
  rw [G.K_zero] at ht
  exact ht.comp ((marks P U).comp box_zero)

lemma drives (ho : Ordered B D) :
    ∀ᶠ z in box tiny ℝ, 0 < (row P U z.1).L z.2 := by
  have ht := (C.index_limit.mono_right nhdsWithin_le_nhds).prodMk_nhds (up_limit P U)
  filter_upwards [ht.eventually ho.reversed,C.index_limit.eventually self_mem_nhdsWithin,
    resolve P U ho] with z hv hp he
  obtain ⟨a,ha⟩ := he
  exact sign_of_vol (hv hp) ha

lemma tested :
    ∀ᶠ z in box tiny ℝ, S.N (C.index z) (up P U z) ∈ Ioo 0 2 := by
  have ht := S.regular.continuousAt.tendsto.comp (C.index_limit.mono_right nhdsWithin_le_nhds)
  have hc : Continuous (fun p : Axis × State => p.1 p.2) := continuous_fst.clm_apply continuous_snd
  have he := (hc.tendsto _).comp (ht.prodMk_nhds (up_limit P U))
  dsimp only [Function.comp_apply] at he
  rw [S.unit] at he
  exact he.eventually (Ioo_mem_nhds zero_lt_one one_lt_two)

lemma projected (ho : Ordered B D) :
    ∀ᶠ z in box tiny ℝ,
      (row P U z.1).d z.2*z.1^B.l*S.N (C.index z) (up P U z) =
      S.drop (X.velocity v) (C.index z) +
        (row P U z.1).L z.2*S.drop (X.velocity u) (C.index z) := by
  filter_upwards [resolve P U ho,C.index_limit.eventually S.tangent] with z h ht
  obtain ⟨a,ha⟩ := h
  have he := congrArg (S.N (C.index z)) ha
  simp only [map_sub,map_smul,smul_eq_mul,ht,mul_zero] at he
  unfold Ground.drop
  linarith only [he]

def fee (B : Leg S X u) (c s : ℝ) := c*S.price s/(4*s^B.l)

lemma margin (ho : Ordered B D) (hc : 0 < c)
    (hd : ∀ᶠ s in 𝓝[>] (0:ℝ), c*S.price s ≤ S.drop (X.velocity v) s) :
    ∀ᶠ z in box tiny ℝ, fee B c z.1 ≤ (row P U z.1).d z.2 := by
  filter_upwards [tested P U,drives P U ho,projected P U ho,C.index_limit.eventually hd,
    C.index_limit.eventually B.drop_pos,C.prices,tendsto_fst.eventually tiny_pos,
    tendsto_fst.eventually (S.positive.filter_mono tiny_le)] with z hn hl he hw hv hp hs hy
  have h₀ := (mul_le_mul_of_nonneg_left hp.2.1 hc.le).trans hw
  have h₁ := h₀.trans (le_add_of_nonneg_right (mul_pos hl hv).le)
  rw [← he] at h₁
  have h₂ := pos_of_mul_pos_left ((show 0 < c*(S.price z.1/2) by positivity).trans_le h₁)
    hn.1.le
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left hn.2.le h₂.le)
  rw [fee,div_le_iff₀ (by positivity)]
  linarith only [h₃]

theorem valid (ho : Ordered B D) (hc : 0 < c)
    (hd : ∀ᶠ s in 𝓝[>] (0:ℝ), c*S.price s ≤ S.drop (X.velocity v) s) :
    Comparison.Valid tiny (row P U) (fee B c) := by
  refine ⟨region P U ho,?_,(drives P U ho).mono fun _ h => h.le,margin P U ho hc hd⟩
  filter_upwards [tiny_pos,S.positive.filter_mono tiny_le] with s hs hp
  unfold fee
  positivity

theorem along (hc : 0 < c) :
    Comparison.Along tiny (fun s => arc (G.map s) (row P U s))
      (fun s => s^B.l*fee B c s) S.Q S.price := by
  have hu : Tendsto (fun s => s*2) (tiny : Filter ℝ) (𝓝 0) := by
    simpa using tiny_limit.mul_const 2
  refine Comparison.Along.of_parameter (show 0 < 8/c by positivity) hu ?_
  filter_upwards [C.prices,box_zero.eventually (at_graph P U),tendsto_fst.eventually tiny_pos,
    C.index_limit.eventually self_mem_nhdsWithin] with z hp he hs hi
  refine ⟨C.index z,⟨hi,hp.1⟩,he.symm,hp.2.2.trans_eq ?_⟩
  unfold fee
  field_simp
  ring

end Tube
end Coupled
end STLC3
