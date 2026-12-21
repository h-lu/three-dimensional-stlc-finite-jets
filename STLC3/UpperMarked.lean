/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RapidChoice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame RayHeight

variable {m : ℕ} {X : System m} {F : Frame} {e : Plane} {a : ℝ}

namespace Study

variable {A : Study} {r p q z w u v t h d R C : ℝ} {x y : State}

variable {b : ℝ} {f g : ℝ → ℝ}

open Tame.Radius

lemma small_height (hf : Puiseux f) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p ∈ Icc 0 ε, |f p| ≤ r :=
  ray_local (hf.limit.abs.eventually_le_const (by simpa using hr)) (by simpa [hf.zero] using hr.le)

/-- Outward gains yield a family of exact steps whose total time and
added mass are small compared to their relative radial change. -/
theorem Upper.rapid (hu : A.Upper f) (h : A.Range X R C b r) (hf : Puiseux f) :
    Ray.Rapid X A.frame.Z (A.cone R) (A.frame.ray A.dir f) := by
  obtain ⟨q,d,j,hq,hd,hj,he⟩ := hu.select h.toValid hf
  have ht : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hq₀ : Tendsto q (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero' (he.mono (fun _ hh => hh.1.1.le)) (he.mono fun _ hh => hh.1.2.le) ht
  have hj₀ : Tendsto j (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero' (he.mono (fun _ hh => hh.2.2.1.le)) (he.mono fun _ hh => hh.2.2.2.1) ht
  obtain ⟨hs,hs₀⟩ := secant_quotient hf hq hd
    (tendsto_nhdsWithin_iff.mpr ⟨hq₀,he.mono fun _ hh => hh.1.1⟩) (he.mono fun _ hh => hh.2.1)
  have hm := one.add (one.mul (one.const (A.timeCost C)) identity) hs
  have hm₀ := (ht.const_mul (A.timeCost C)).add hs₀
  rw [mul_zero,add_zero] at hm₀
  apply Ray.rapid_known hq hm hj hq₀ hm₀ hj₀
  filter_upwards [he,Ioo_mem_nhdsGT h.radius,small_height hf h.radius] with ε he hε hh
  obtain ⟨hr,hd,hj,_,hg⟩ := he
  let p := (1-d ε)*q ε
  have hp : p ∈ Icc 0 (q ε) := inner_mem hr.1 ⟨hd.1.le,hd.2⟩
  have hp' : p ∈ Icc 0 ε := ⟨hp.1,hp.2.trans hr.2.le⟩
  have hq' : q ε ∈ Icc 0 ε := ⟨hr.1.le,hr.2.le⟩
  have htime : ε*d ε ∈ Icc 0 r := ⟨mul_nonneg hε.1.le hd.1.le,
    (mul_le_of_le_one_right hε.1.le hd.2).trans hε.2.le⟩
  obtain ⟨T,D,hroute,hl,hb⟩ := h.route htime ⟨hp'.1,hp'.2.trans hε.2.le⟩
    ⟨hr.1.le,hr.2.le.trans hε.2.le⟩ (hh p hp') (hh (q ε) hq')
    (fun h₀ => by rw [h₀,hf.zero]) (fun h₀ => (hr.1.ne' h₀).elim) hj.le hg
  refine ⟨hr.1,hj,d ε,hd,T,D,?_,hl.le,?_⟩
  · change X.Route A.frame.Z (A.cone R) (A.frame.ray A.dir f p) _ T D 0
    simpa only [Frame.ray,atRay,abs_of_nonneg hp.1,abs_of_nonneg hr.1.le] using! hroute
  dsimp only [id]
  rw [add_mul,div_mul_cancel₀ _ hd.1.ne',mul_assoc]
  exact hb.trans (add_le_add le_rfl (le_abs_self _))

theorem Upper.marked (hu : A.Upper f) (h : A.Valid X) (hf : Puiseux f) :
    ∃ R, Ray.Marked X A.frame.Z R (A.frame.ray A.dir f) := by
  obtain ⟨R,C,b,r,hr⟩ := h.range
  exact ⟨_,(hu.rapid hr hf).marked (A.frame.ray_continuous A.dir hf)
    (A.frame.ray_zero A.dir hf)⟩

theorem Lower.marked (hu : A.Lower f) (h : A.Valid X) (hf : Puiseux f) :
    ∃ R, Ray.Marked X.opposite (-A.frame.Z) R (A.frame.ray A.dir f) := by
  obtain ⟨R,hr⟩ := Upper.marked hu h.flip hf.neg
  rw [flip_height] at hr
  exact ⟨R,by simpa only [flip,Frame.flip_ray] using hr⟩

theorem Upper.not_lower (hu : A.Upper f) (h : A.Valid X) (hf : Puiseux f)
    (ho : A.frame.Oriented X) (hX : X.drift 0 = 0) (hfail : ¬ X.PowerBall) :
    ¬A.Lower f := by
  intro hl
  obtain ⟨_,h₁⟩ := hu.marked h hf
  obtain ⟨_,h₂⟩ := hl.marked h hf
  exact h₁.disjoint h₂ ho hX hfail
end Study
end System
end STLC3
