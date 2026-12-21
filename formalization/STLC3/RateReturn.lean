/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SmallError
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

variable {m : ℕ} {X : System m} {F : Frame} {e : Plane} {a : ℝ}

namespace Study

variable {A : Study} {r p q z w u v t h d R C : ℝ} {x y : State}

variable {b : ℝ} {f g : ℝ → ℝ}

open Tame.Radius
variable {j k β : ℚ} {ε η : ℝ} {U D : ℝ → ℝ}

/-- A Puiseux upper and lower path cannot both approximate a
neutral height to smaller order than an attainable mass scale. -/
theorem HasRate.no_close (hh : A.HasRate f k) (ha : A.Valid X) (hf : Puiseux f)
    (hn : A.Neutral f) (ho : A.frame.Oriented X) (hX : X.drift 0 = 0)
    (hfail : ¬ X.PowerBall) (hj : 0 < j) (hkj : k < j)
    (hU : Puiseux U) (hD : Puiseux D) (hu : A.Upper U) (hd : A.Lower D)
    (hu' : Tendsto (fun x => (U x-f x)/x^(j:ℝ)) (𝓝[>] 0) (𝓝 0))
    (hd' : Tendsto (fun x => (D x-f x)/x^(j:ℝ)) (𝓝[>] 0) (𝓝 0)) : False := by
  obtain ⟨R,C,n,_,hn',he⟩ := hh.chains ha hf hn ho hX hfail hj hkj
  obtain ⟨S,hs⟩ := hu.marked ha hU
  obtain ⟨V,hv⟩ := hd.marked ha hD
  let R' := max (max R 0) (max S V)
  have hr : R ≤ R' := (le_max_left ..).trans (le_max_left ..)
  have h₁ : S ≤ R' := (le_max_left ..).trans (le_max_right ..)
  have h₂ : V ≤ R' := (le_max_right ..).trans (le_max_right ..)
  have h₃ : 0 ≤ R' := (le_max_right ..).trans (le_max_left ..)
  obtain ⟨η,hη,hret⟩ := Ray.no_small ho hX hfail h₃
  have hη' : 0 < η/4 := by positivity
  have hw := ((hs.widen h₁).small.interval.and (hv.widen h₂).small.interval).and
    ((small_error A hf hU hj hη' hu').and (small_error A hf hD hj hη' hd'))
  have hm : Tiny (fun ε p => ∃ x ∈ Icc p (4*p), ∃ T D,
      X.Route A.frame.Z R (A.frame.ray A.dir f (2*p)) (A.frame.ray A.dir f x) T D 0 ∧
      p^(j:ℝ)*ε ≤ D ∧ T+D ≤ C*ε + f x - f (2*p)) := ⟨n,hn',he⟩
  obtain ⟨l,_,ht⟩ := (hw.and (Tiny.limit hf.known hf.limit).interval).and hm
  have hg := one.mul (one.root_pos (one.pow identity l)
    (eventually_mem_nhdsWithin.mono fun _ h => pow_pos h l) j) identity
  apply hret (C := C+4) hg
  filter_upwards [ht,self_mem_nhdsWithin] with ε hh hε
  change 0 < ε at hε
  let p := ε^l
  have hp : 0 < p := pow_pos hε l
  obtain ⟨⟨⟨⟨ha,hb⟩,h₄,h₅⟩,h₆⟩,x,hx,T,d,hw,hd,ht⟩ := hh p (right_mem_Ioc.mpr hp)
  have hz : 2*p ∈ Icc p (4*p) := ⟨by linarith,by linarith⟩
  let δ := η/4*(p^(j:ℝ)*ε)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨t,a,hl,htl⟩ := ha _ hz _ hδ
  obtain ⟨t',a',hr',htr⟩ := hb _ hx _ hδ
  have hright : X.Route A.frame.Z R' (A.frame.ray A.dir D x) 0 t' a' δ := by
    simpa only [opposite_opposite,neg_neg] using hr'.reflect
  have he₁ := h₄ _ hz
  rw [norm_sub_rev] at he₁
  have hcomp := ((((hl.join (Route.error he₁)).join (hw.widen hr)).join
    (Route.error (h₅ _ hx))).join hright).compensated
  have hm : p^(j:ℝ)*ε ≤ a+0+d+0+a' := by linarith only [hd,hl.mass_nonneg,hr'.mass_nonneg]
  refine ⟨mul_pos (Real.rpow_pos_of_pos hp _) hε,_,_,_,hcomp,?_,hm,?_⟩
  · linarith only [htl,htr,ht,(abs_le.mp (h₆ _ hx)).2,(abs_le.mp (h₆ _ hz)).1]
  · dsimp only [δ]
    linarith only [mul_le_mul_of_nonneg_left hm hη.le]

end Study
end System
end STLC3
