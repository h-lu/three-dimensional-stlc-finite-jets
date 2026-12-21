/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FrozenScale
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy
open Times SecondOrder

variable {B D n m : ℕ} {X : System m} {F : Frame} {i : Fin n → Label m}
    {v : Times n} {ι : Type*} [Fintype ι] {j : ι ↪ Fin n} {r : ℝ}

abbrev Vary (ι : Type*) := EuclideanSpace ℝ ι
abbrev Scales (D : ℕ) := ℝ × Times D

variable {θ : Vary ι → Times n} {u : Vary ι → Scales D}
    {q : Vary ι → State} {g : Vary ι → (Plane →L[ℝ] ℝ)} {t : Vary ι → Times n}
    {Q : Vary ι →L[ℝ] State} {P : Vary ι →L[ℝ] (Plane →L[ℝ] ℝ)}
    {A : Vary ι →L[ℝ] Times n} {U : Vary ι →L[ℝ] Scales D}

def billing (B : ℕ) (θ : Vary ι → Times n) (v : Times n) (z : Scales D × Vary ι) :=
  z.1.1 * charge (prices B (θ z.2) z.1.2) v

lemma analytic_bill (hθ : AnalyticAt ℝ θ 0) (B : ℕ) (v : Times n) (z : Scales D) :
    AnalyticAt ℝ (billing B θ v) (z,0) := by
  have hp := price_analytic (hθ.comp (x := (z,(0:Vary ι))) (f := Prod.snd) (analytic_snd _))
    ((analytic_snd _).comp (analytic_fst _)) B
  have he (p : Times n) : charge p v = chargeMap v p := by
    simp only [chargeMap_apply,charge,mul_comm]
  unfold billing
  simp only [he]
  exact ((analytic_fst _).comp (analytic_fst _)).fun_mul (((chargeMap v).analyticAt _).comp hp)

/-- With the common scale parameters fixed, the selected coordinates
have the same coefficient r under independent variations. -/
def Isolated (B : ℕ) (j : ι ↪ Fin n) (θ : Vary ι → Times n) (u : Scales D) (r : ℝ) :=
  ∀ y v, billing B θ v (u,y) = billing B θ v (u,0) + r * inner ℝ y (Times.select j v)

variable (h : ∀ᶠ y in 𝓝 (0:Vary ι),
    Critical F i X (u y).1 (prices B (θ y) (u y).2) (q y) (g y) (t y))
    (hθ : AnalyticAt ℝ θ 0) (hi : Isolated B j θ (u 0) r)
    (hu : HasFDerivAt u U 0) (hq : HasFDerivAt q Q 0)
    (hg : HasFDerivAt g P 0) (ht : HasFDerivAt t A 0)

include h hθ hi hu hq hg ht

theorem flex_hessian {w : Vary ι} (hw : Q w = 0) (hp : P w = 0) (hs : U w = 0)
    (hv : Active (t 0) v) :
    F.H (g 0) (endpoint i X (q 0)) (t 0) (A w) v = -r * inner ℝ w (Times.select j v) := by
  have hx : Q.prod P w = 0 := by rw [ContinuousLinearMap.prod_apply,hw,hp]; rfl
  have he := frozen (hq.prodMk hg) ht h.self_of_nhds.scalar hx v
  have hd : HasDerivAt (fun s : ℝ => billing B θ v (u 0,s • w))
      (r * inner ℝ w (Times.select j v)) 0 := by
    simp only [show ∀ s : ℝ, billing B θ v (u 0,s • w) = _ from fun s => hi (s • w) v,real_inner_smul_left]
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const
      (inner ℝ w (Times.select j v))).const_mul r).const_add (billing B θ v (u 0,0))
  have hc := (frozen_derivative hu hs (analytic_bill hθ B v (u 0)).differentiableAt hd).neg
  rw [← neg_mul] at hc
  apply he.unique
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [(along_tendsto (0:Vary ι) w).eventually h,
    (along_tendsto (0:Vary ι) w).eventually (hv.near ht.continuousAt)] with s hy hy'
  exact eq_neg_of_add_eq_zero_left (hy.first v hy')


open Module

theorem flex_point (hr : 0 < r) {C : ℝ} (hC : 0 < C)
    (ha : ∀ w, ‖Times.select j (A w)‖ ≤ C * ‖w‖) :
    ∃ G : Submodule ℝ (Vary ι), Fintype.card ι ≤ finrank ℝ G + (D+8) ∧
      ∀ v, Active (t 0) v → F.horizontalDeriv (endpoint i X (q 0)) (t 0) v = 0 →
        r * ‖G.starProjection (Times.select j v)‖^2 ≤
          C * F.H (g 0) (endpoint i X (q 0)) (t 0) v v := by
  let Y := F.horizontalDeriv (endpoint i X (q 0)) (t 0)
  let G := restricted Q P (Y.comp A) U
  let K := kernelSpace (t 0) Y
  have h₀ := h.self_of_nhds
  refine ⟨G,by simpa [Vary] using rank_restricted Q P (Y.comp A) U,?_⟩
  have hb := projected_lower (F.H (g 0) (endpoint i X (q 0)) (t 0))
    A (Times.select j) K G hr hC (F.H_symm (g 0) h₀.time)
    (fun u hu => h₀.second u hu.1 hu.2)
    (fun w hw => ⟨active_diff ht (h.mono (fun _ hy => hy.pos)) w,
      (mem_restricted.mp hw).2.2.1⟩)
    (fun _ hw _ hv => flex_hessian h hθ hi hu hq hg ht (mem_restricted.mp hw).1
      (mem_restricted.mp hw).2.1 (mem_restricted.mp hw).2.2.2 hv.1)
    (fun w _ => ha w)
  exact fun v hv hy => hb v ⟨hv,hy⟩

end Hierarchy
end STLC3
