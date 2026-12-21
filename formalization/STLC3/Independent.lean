/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PriceLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c s : ℝ}
    (f : Family B D F i X univ K)

open Module
variable {ι : Type*} [Fintype ι] {j : ι ↪ Fin n} {r : Fin n}

lemma actual_critical :
    ∀ᶠ z in 𝓝 (f.theta,(0:ℝ)), 0 < z.2 →
      Critical F i X 1 (f.actual z) (f.source z) (f.normal z) (f.times z) := by
  filter_upwards [f.local_conditions] with z hz hs
  have h := (hz hs).2.2.2.2.2.critical
  refine ⟨h.pos,h.analytic,?_,h.second⟩
  intro v hv
  have he := h.first v hv
  simpa only [one_mul,charge,actual,Finset.mul_sum,mul_assoc] using he

variable {f}
lemma PriceLaw.independent (h : f.PriceLaw) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ θ in 𝓝 f.theta, ∀ j,
      f.actual (θ,s) j = f.common j s * (f.coeff j * θ j) := by
  obtain ⟨u,L,_,_,he⟩ := h
  filter_upwards [(vertical f.theta).eventually (he.and f.actual_eq).eventually_nhds,
    f.germ.line,self_mem_nhdsWithin] with s hs hl hp
  have ht : Tendsto (fun θ => (θ,s)) (𝓝 f.theta) (𝓝 (f.theta,s)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually hs] with θ hθ k
  have hu := hs.self_of_nhds.1 hp
  have hh := hθ.1 hp
  have hx : f.layer (θ,s) = f.layer (f.theta,s) := hh.1.trans hu.1.symm
  have hd : 0 < floorPrice n (f.layer (f.theta,s)) := hl.1.1.floor_pos _
  have hw : f.basicPrice (θ,s) = f.basicPrice (f.theta,s) := by
    apply mul_right_cancel₀ hd.ne'
    rw [← hx,hh.2,hx,hu.2]
  rw [hθ.2 hp k,common,scale,hx,hw,scale]

lemma PriceLaw.adjusted (h : f.PriceLaw) (j : ι ↪ Fin n) (r : Fin n)
    (he : ∀ z k, f.scale z (j k) = f.scale z r) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ y in 𝓝 (0:Vary ι),
      f.actual (f.vary j y,s) = adjust j (f.toll s) (f.common r s) y := by
  have ht := (f.analytic_vary j).continuousAt.tendsto
  rw [vary_zero] at ht
  filter_upwards [h.independent] with s hs
  filter_upwards [ht.eventually hs] with y hy
  funext k
  by_cases hk : k ∈ Set.range j
  · obtain ⟨a,rfl⟩ := hk
    have hh : f.common (j a) s = f.common r s := he _ _
    rw [hy,adjust_selected,toll,hs.self_of_nhds,vary,adjust_selected,hh]
    have hc := (f.coeff_pos (j a)).ne'
    simp only [Pi.zero_apply,zero_add,one_mul]
    field_simp
  rw [hy,adjust_other _ _ _ _ hk,toll,hs.self_of_nhds,vary,adjust_other _ _ _ _ hk]
  simp

lemma PriceLaw.critical (h : f.PriceLaw) (j : ι ↪ Fin n) (r : Fin n)
    (he : ∀ z k, f.scale z (j k) = f.scale z r) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < (1:ℝ) ∧ 0 < f.common r s ∧ ∀ᶠ y in 𝓝 (0:Vary ι),
      Critical F i X 1 (adjust j (f.toll s) (f.common r s) y)
        (f.source (f.vary j y,s)) (f.normal (f.vary j y,s)) (f.times (f.vary j y,s)) := by
  filter_upwards [h.adjusted j r he,(vertical f.theta).eventually
    f.actual_critical.eventually_nhds,f.common_pos r,self_mem_nhdsWithin]
    with s hs hl hc hp
  have ht := (f.analytic_vary j).continuousAt.tendsto
  rw [vary_zero] at ht
  have hg : Tendsto (fun y => (f.vary j y,s)) (𝓝 0) (𝓝 (f.theta,s)) :=
    ht.prodMk_nhds tendsto_const_nhds
  refine ⟨one_pos,hc,?_⟩
  filter_upwards [hs,hg.eventually hl] with y hy hz
  rw [← hy]
  exact hz hp

end Hierarchy.Family
end STLC3
