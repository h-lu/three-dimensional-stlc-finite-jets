/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.JoinMarker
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

variable {m : ℕ} {X : System m} {M N : Move}
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]

namespace Pack
variable {P : Pack E} {j : Label m}

variable {B : Pack H} {x y z x' y' z' : State} {ε η δ t r w : ℝ}

def vertex (X : System m) (j : Label m) : Pack ℝ where
  box := Icc 0 1
  compact := isCompact_Icc
  tame := ((Func.const 0).le Func.id).and (Func.id.le (Func.const 1))
  eval := fun z => X.evolve (corner_cube j) (z.1.1*z.1.2) z.2
  analytic := by
    intro p _
    have hf := analytic_fst (show (ℝ × ℝ) × State from ((0,p),0))
    exact X.evolve_comp_analytic _ (((analytic_fst _).comp hf).fun_mul
      ((analytic_snd _).comp hf)) (analytic_snd _) (zero_mul _) rfl
  base := by
    intro p _
    filter_upwards [X.evolve_zero_time] with x hx
    rw [zero_mul]
    exact hx _

lemma Stable.mono (h : P.Stable t δ) (he : ε ≤ δ) : P.Stable t ε :=
  fun p hp x y hx hy => h p hp x y (hx.trans he) (hy.trans he)

lemma eventually_stable (P : Pack E) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ), P.Stable t δ := by
  obtain ⟨δ,hδ,he⟩ := P.stable
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  exact he.mono fun _ h => h.mono hε.2.le

lemma Stable.follow (h : P.Stable t δ) {p : E} (hp : p ∈ P.box)
    (hx : ‖x‖ ≤ δ/2) (he : ε ≤ δ/2) (hh : ‖x'-x‖ ≤ ε)
    (hy : ‖P.eval ((t,p),x)-y‖ ≤ η) : ‖P.eval ((t,p),x')-y‖ ≤ 2*ε+η := by
  have ha : ‖x'‖ ≤ δ := by linarith only [norm_le_norm_sub_add x' x,hx,he,hh]
  have hb := h p hp x' x ha (by linarith only [hx,norm_nonneg x])
  exact (norm_sub_le_norm_sub_add_norm_sub _ (P.eval ((t,p),x)) _).trans
    (add_le_add (hb.trans (mul_le_mul_of_nonneg_left hh zero_le_two)) hy)

end Pack

namespace Cut
variable {B : Pack E} {F : Frame}

structure ReplayRadius (X : System m) (F : Frame) (B : Pack E) (t δ : ℝ) : Prop where
  size : 0 < δ
  time : 0 < t
  axis : ‖Y F‖*δ ≤ 1
  stable : B.Stable t δ
  vertex : ∀ j, (Pack.vertex X j).Stable t δ

lemma replay_radius (X : System m) (F : Frame) (B : Pack E) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ δ, ReplayRadius X F B t δ := by
  have hh := (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0)
    from tendsto_id'.mpr nhdsWithin_le_nhds).const_mul ‖Y F‖
  rw [mul_zero] at hh
  obtain ⟨δ,hd,ha,hs,ht⟩ := (eventually_mem_nhdsWithin.and
    ((hh.eventually_le_const one_pos).and (B.eventually_stable.and
      (eventually_all.mpr fun j => (Pack.vertex X j).eventually_stable)))).exists
  filter_upwards [hs,eventually_all.mpr ht,self_mem_nhdsWithin] with t hs ht h
  exact ⟨δ,hd,h,ha,hs,ht⟩

end Cut
end System
end STLC3
