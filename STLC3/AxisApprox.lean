/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ReturnAxis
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

namespace Transit
variable (D : Transit X (T F a) i) (W : Transit X (T F a) j)

def surface (θ : ℝ) (z : (ℝ × ℝ) × ℝ) :=
  D.flow (seat F a θ z.1,z.2)

def line (θ : ℝ) (f : ℝ → ℝ) (y x : ℝ) := D.surface θ ((y,f y),x)

lemma surface_regular (θ : ℝ) : AnalyticAt ℝ (D.surface θ) 0 :=
  D.analytic_flow.comp_of_eq
    ((((seat F a θ).analyticAt _).comp (analytic_fst _)).prod (analytic_snd _)) (by simp)

@[simp] lemma surface_zero (θ : ℝ) : D.surface θ 0 = 0 := by
  unfold surface
  simp only [Prod.fst_zero,Prod.snd_zero,map_zero]
  exact D.origin

lemma surface_limit (θ : ℝ) : Tendsto (D.surface θ) (𝓝 0) (𝓝 0) := by
  simpa using (D.surface_regular θ).continuousAt.tendsto

lemma across_strip (hr : D.Rises W (ordinate F θ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), c*D.across W (ordinate F θ) s < s := by
  obtain ⟨C,hC,he⟩ := linear_at_zero (D.across_analytic W (ordinate F θ))
    (D.across_zero W (ordinate F θ))
  refine ⟨(2*C)⁻¹,by positivity,?_⟩
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,hr.pos,self_mem_nhdsWithin] with s he hr hs
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hr,abs_of_pos hs] at he
  rw [inv_mul_lt_iff₀ (by positivity)]
  linarith only [he,mul_pos hC hs]

lemma surface_error (hr : D.Rises W (ordinate F θ)) (hf : Flat f)
    (hh : ∀ᶠ s in 𝓝[>] (0:ℝ), |D.difference W θ f s| ≤ (D.across W (ordinate F θ) s)^(k+1))
    (hx : Tendsto g (𝓝[>] 0) (𝓝 0)) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ‖D.flow (D.castBack W s,g s) -
      D.line θ f (D.across W (ordinate F θ) s) (g s)‖ < (D.across W (ordinate F θ) s)^k := by
  obtain ⟨C,U,hU,hC⟩ := (D.surface_regular θ).contDiffAt.exists_lipschitzOnWith
  let y := D.across W (ordinate F θ)
  let z := fun s => F.Z (D.castBack W s)
  have hz : Tendsto z (𝓝[>] 0) (𝓝 0) := by
    simpa using! ((F.Z.continuous.tendsto 0).comp (D.castBack_limit W)).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have h₁ := (hr.small.prodMk_nhds hz).prodMk_nhds hx
  have h₂ := (hr.small.prodMk_nhds (hf.curve.limit.comp hr.tends)).prodMk_nhds hx
  filter_upwards [h₁.eventually hU,h₂.eventually hU,hr.tends.eventually (cost_power k (C+1)),
    hh,(D.castBack_seat W θ).filter_mono nhdsWithin_le_nhds,hr.pos] with s h₁ h₂ hc hh he hp
  have hm := lipschitzOnWith_iff_norm_sub_le.mp hC h₁ h₂
  have he' : D.surface θ ((y s,z s),g s) = D.flow (D.castBack W s,g s) := by
    exact congrArg (fun q => D.flow (q,g s)) he
  change ‖D.surface θ ((y s,z s),g s) - D.line θ f (y s) (g s)‖ ≤
    C * ‖((y s,z s),g s) - ((y s,f (y s)),g s)‖ at hm
  rw [he',show ‖((y s,z s),g s) - ((y s,f (y s)),g s)‖ =
    |D.difference W θ f s| by simp [Prod.norm_def,y,z,difference,Real.norm_eq_abs]] at hm
  exact hm.trans_lt ((mul_le_mul_of_nonneg_left hh C.coe_nonneg).trans_lt
    ((mul_lt_mul_of_pos_right (lt_add_one (C:ℝ)) (pow_pos hp _)).trans_le hc))

/-- An interval of high-order tangency predicts actual two-letter
endpoints all along a fixed relative part of the first field's line. -/
theorem axis_approx (ho : Opposed X (T F a) i j) (hr : D.Rises W (ordinate F θ)) (l k : ℕ) :
    ∃ c : ℝ, ∃ n : ℕ, 0 < c ∧ 0 < n ∧ ∀ f, Flat f → D.IntervalError W θ f l n →
      ∀ t : ℝ, 0 < t → ∀ᶠ y in 𝓝[>] (0:ℝ), ∀ x : ℝ, |x| ≤ c*y →
        ∃ q ∈ twoPaths X t, ‖q-D.line θ f y x‖ < y^k := by
  obtain ⟨n,hn,he⟩ := D.spread_axis W hr l (k+1)
  obtain ⟨c,hc,hc'⟩ := D.across_strip W hr
  refine ⟨c,n,hc,hn,?_⟩
  intro f hf hq t ht
  apply Zoom.covers hr
  apply uniform_choice
  · intro g hg
    have hv : Tendsto g (𝓝[>] 0) (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simp only [Real.norm_eq_abs]
      apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) hg
      simpa using hr.small.const_mul c
    have hi : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    filter_upwards [(hi.prodMk_nhds hv).eventually (D.two_reach W ho ht),
      D.surface_error W hr hf (he f hf hq) hv,hg,hc',self_mem_nhdsWithin] with s hh he hg hc hs
    exact ⟨_,hh hs ((le_abs_self _).trans_lt (hg.trans_lt hc)),he⟩
  filter_upwards [hr.pos] with s hs
  exact ⟨0,by rw [abs_zero]; exact (mul_pos hc hs).le⟩

end Transit

end Cut
end System
end STLC3
