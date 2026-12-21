/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ReplayJoin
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

variable {β A B' u v ρ w' : ℝ}

variable {rev : Bool} {G : ℝ → ℝ} {N : ℕ} {j' : ℕ} {r' : ℝ → State}

variable {z' : ℕ → ℝ → State} {w : State} {H : ℕ → ℝ}

variable {west : Bool} {s' t' : ℝ}

variable {p₀ q₀ : ℝ → ℝ → State} {τ ξ r₀ s₀ : ℝ → ℝ} {d' : ℕ}

variable {D M : ℕ} {σ ω R G' : ℝ → ℝ}


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Pack E}
    {p₁ q₁ z₁ : State} {w₁ w₂ : ℝ}


variable {A' : Study} {U V' : Move} {d₁ : ℕ}

lemma next_power (C : ℝ) (n : ℕ) :
    ∀ᶠ y in 𝓝[>] (0:ℝ), C*y^(n+1) ≤ y^n := by
  have ht := (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0)
    from tendsto_id'.mpr nhdsWithin_le_nhds).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_le_const one_pos,self_mem_nhdsWithin] with y he hy
  rw [pow_succ,mul_comm (y^n),← mul_assoc]
  exact mul_le_of_le_one_left (pow_pos hy _).le he

/-- Projection coincidences and section visits at the same
radius give a full state comparison after losing one power. -/
structure Agreement (A : Study) (f : ℝ → ℝ) (P : State → ℝ → Prop) (n : ℕ) : Prop where
  high : 0 < n
  flat : Tendsto (fun r => f r/r) (𝓝[>] (0:ℝ)) (𝓝 0)
  near : ∀ᶠ r in 𝓝[>] (0:ℝ),
    (∀ p q, P p (r^(n+2)) → P q (r^(n+2)) → A.frame.P p = A.frame.P q → ‖p-q‖ ≤ r^(n+1)) ∧
    ∀ p, P p (r^(n+2)) → A.frame.P p = r • A.dir → ‖p-A.atRay r (f r)‖ ≤ r^(n+1)

lemma agreement (h : A'.Corridor U V' f g c d₁ t b δ)
    (hn : 0 < n) (hf : Tendsto (fun r => f r/r) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hg : ∀ᶠ r in 𝓝[>] (0:ℝ), f r-g r < r^(n+2)) :
    Agreement A' f (A'.Touch U V' f g t b) n := by
  let D := A'.frame.penaltyNorm c
  let K := A'.frame.invNorm
  have hd : 0 ≤ D := A'.frame.penaltyNorm_nonneg h.pos.le
  have hk : 0 ≤ K := A'.frame.invNorm_nonneg
  refine ⟨hn,hf,?_⟩
  filter_upwards [hg,next_power (K*(2*D)) (n+1),next_power (K*(1+D)) (n+1),
    Ioo_mem_nhdsGT h.rad] with r hg h₁ h₂ hr
  constructor
  · intro p q hp hq he
    have hh := h.match_bound hp hq
    rw [he,sub_self,norm_zero,mul_zero,zero_add] at hh
    refine hh.trans (le_trans (le_of_eq ?_) h₁)
    unfold K D
    ring
  intro p hp he
  have hh := h.sectionheight hp ⟨hr.1.le,hr.2.le⟩
  dsimp only at hh
  rw [he,sub_self,norm_zero,mul_zero,zero_add] at hh
  have hl : |A'.frame.Z p - f r| ≤ (1+D)*r^(n+2) := by
    unfold D
    rw [abs_le,add_mul,one_mul]
    constructor <;> linarith only [hh.1,hh.2,hg,pow_pos hr.1 (n+2)]
  refine (A'.frame.coord_bound p _).trans ?_
  rw [Study.plane,Study.height,he,sub_self,norm_zero,zero_add]
  rw [mul_assoc K] at h₂
  exact (mul_le_mul_of_nonneg_left hl hk).trans h₂

lemma ray_tangent (ha : A'.dir = direction a)
    (hf : Tendsto (fun r => f r/r) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    Tangent A'.frame a id (fun r => A'.atRay r (f r)) := by
  have ht := (includeRay A'.frame a).continuous.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := (1:ℝ))).prodMk_nhds hf)
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hh : A'.atRay y (f y) = includeRay A'.frame a (y,f y) := by
    rw [include_eq,point,Study.atRay,ha]
  simp only [Function.comp_apply,id_eq,hh,← map_smul,Prod.smul_mk,smul_eq_mul,
    inv_mul_cancel₀ (show 0 < y from hy).ne',div_eq_inv_mul]

lemma Agreement.tangent (h : Agreement A' f P n) (ha : A'.dir = direction a)
    (hr : Tendsto R (𝓝[>] (0:ℝ)) (𝓝[>] 0))
    (hp : ∀ᶠ r in 𝓝[>] (0:ℝ), P (p' r) (R r^(n+2)) ∧ A'.frame.P (p' r) = R r • A'.dir) :
    Tangent A'.frame a R p' := by
  have hh := (ray_tangent ha h.flat).comp hr
  have ht : Tendsto (fun r => (R r)⁻¹ • (p' r-A'.atRay (R r) (f (R r))))
      (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      _ (((powers h.high).mono_right nhdsWithin_le_nhds).comp hr)
    filter_upwards [hr.eventually h.near,hr.eventually self_mem_nhdsWithin,hp] with r he hy hp
    have hy' : 0 < R r := hy
    rw [norm_smul,norm_inv,Real.norm_of_nonneg hy'.le,← div_eq_inv_mul,div_le_iff₀ hy']
    exact (he.2 _ hp.1 hp.2).trans_eq (pow_succ _ _)
  simpa only [Tangent,Function.comp_def,id_eq,smul_sub,sub_add_cancel,zero_add] using ht.add hh

end Cut
end System
end STLC3
