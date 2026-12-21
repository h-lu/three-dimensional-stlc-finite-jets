/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ChartHeight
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

open Tame.Radius
variable {L B : Axis} {f g : ℝ → ℝ} {s r θ ε δ η γ c d : ℝ} {n k l : ℕ}

variable {α C : ℝ} {P : State → ℝ → Prop} {u' v' : ℝ → ℝ} {p' q' : ℝ → State}


/-- Comparison and tolerance rules satisfied by all points along the
two paths before splitting them into individual vertex segments. -/
structure Thin (F : Frame) (α : ℝ) (P : State → ℝ → Prop) : Prop where
  shift : ∀ {p q ε η}, P p ε → ε + ‖p-q‖ ≤ η → P q η
  height : ∃ C : ℝ, 0 ≤ C ∧ ∀ {p q ε η}, P p ε → P q η →
    |F.Z p - F.Z q| ≤ α*‖p-q‖ + C*(ε+η)

lemma thin_of_corridor {A : Study} {M N : Move} {d : ℕ}
    (h : A.Corridor M N f g c d t b δ) (hc : c*‖A.frame.P‖ ≤ α) :
    Thin A.frame α (A.Touch M N f g t b) := by
  constructor
  · intro p q ε η hp he
    exact ⟨(hp.1.shift le_rfl).enlarge he,(hp.2.shift le_rfl).enlarge he⟩
  refine ⟨_,A.frame.penaltyNorm_nonneg h.pos.le,?_⟩
  intro p q ε η hp hq
  apply (h.exchange hp hq).trans
  exact add_le_add_left (calc
    _ = c*‖A.frame.P (p-q)‖ := by rw [map_sub]
    _ ≤ c*(‖A.frame.P‖ * ‖p-q‖) :=
      mul_le_mul_of_nonneg_left (A.frame.P.le_opNorm _) h.pos.le
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)) _

lemma Thin.enlarge (h : Thin F α P) (hp : P p ε) (hε : ε ≤ η) : P p η :=
  h.shift hp (by simpa using hε)

lemma Thin.weaken (h : Thin F α P) (hl : α ≤ c) : Thin F c P := by
  obtain ⟨C,hC,he⟩ := h.height
  refine ⟨h.shift,C,hC,?_⟩
  intro p q ε η hp hq
  exact (he hp hq).trans (add_le_add_left (mul_le_mul_of_nonneg_right hl (norm_nonneg _)) _)


namespace Transit
variable (D : Transit X (T F a) i) (W : Transit X (T F a) j)


def retouch (θ : ℝ) (g : ℝ → ℝ) (p : State) :=
  D.line θ g (D.baseY θ p) (T F a p)

lemma matched (h : Thin F α P) (hd : D.Resolves θ α) (hf : Flat f)
    (hp : Tendsto p' (𝓝[>] 0) (𝓝 0))
    (hy : Tendsto (fun y => D.baseY θ (p' y)) (𝓝[>] 0) (𝓝[>] 0)) (n : ℕ) :
    ∀ᶠ y in 𝓝[>] (0:ℝ), P (p' y) (y^(n+1)) →
      P (D.retouch θ f (p' y)) (y^(n+1)) →
      ‖p' y-D.retouch θ f (p' y)‖ ≤ y^n ∧
        |D.baseZ (p' y)-f (D.baseY θ (p' y))| ≤ y^n := by
  obtain ⟨C,hC,he⟩ := h.height
  obtain ⟨K,hK,hk⟩ := hd
  have hx : Tendsto (fun y => T F a (p' y)) (𝓝[>] 0) (𝓝 0) := by
    simpa using! ((T F a).continuous.tendsto _).comp hp
  have ht := ((hy.mono_right nhdsWithin_le_nhds).prodMk_nhds hx).prodMk_nhds
    ((D.baseZ_limit.comp hp).prodMk_nhds (hf.curve.limit.comp hy))
  filter_upwards [ht.eventually hk,hp.eventually (D.unchart θ),cost_power n (2*K*C)]
    with y hk hu hb hp hq
  have hh : ‖p' y-D.retouch θ f (p' y)‖ + |D.baseZ (p' y)-f (D.baseY θ (p' y))| ≤
      K*(C*(y^(n+1)+y^(n+1))) := by
    have hv : D.slice θ ((D.baseY θ (p' y),T F a (p' y)),D.baseZ (p' y)) = p' y := hu
    simp only [Function.comp_apply,hv] at hk
    exact hk _ (he hp hq)
  have hl := hh.trans (show K*(C*(y^(n+1)+y^(n+1))) ≤ y^n by linarith only [hb])
  exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans hl,
    (le_add_of_nonneg_left (norm_nonneg _)).trans hl⟩

lemma move_near (h : Thin F α P) (hp : Tendsto p' (𝓝[>] 0) (𝓝 0))
    (hq : Tendsto q' (𝓝[>] 0) (𝓝 0)) (hx : Tendsto g (𝓝[>] 0) (𝓝 0)) (n : ℕ) :
    ∀ᶠ y in 𝓝[>] (0:ℝ), ‖p' y-q' y‖ ≤ y^(n+1) →
      P (D.flow (q' y,g y)) (y^(n+1)) → P (D.flow (p' y,g y)) (y^n) := by
  obtain ⟨K,U,hU,hK⟩ := D.analytic_flow.contDiffAt.exists_lipschitzOnWith
  filter_upwards [(hp.prodMk_nhds hx).eventually hU,(hq.prodMk_nhds hx).eventually hU,
    cost_power n (1+K)] with y hu hv hm he hh
  apply h.shift hh
  have hk := lipschitzOnWith_iff_norm_sub_le.mp hK hu hv
  rw [norm_sub_rev]
  simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,
    max_eq_left (norm_nonneg _)] at hk
  linarith only [hk,mul_le_mul_of_nonneg_left he K.coe_nonneg,hm]


end Transit

end Cut
end System
end STLC3
