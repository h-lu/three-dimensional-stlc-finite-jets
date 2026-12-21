/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TileBound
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

namespace Transit
variable (D : Transit X (T F a) i) (W : Transit X (T F a) j)


theorem interval_error (h : Thin F α P) (hd : D.Resolves θ α) (hw : W.Resolves θ α)
    (hf : Flat f) (hg : Flat g)
    (he : D.Overlap W θ f g P t l k (precision (n+l)+3)) :
    D.IntervalError W θ f (l+1) n := by
  obtain ⟨η,hη,hs⟩ := he
  obtain ⟨ρ,hρ,hb⟩ := D.tile_bound W h hd hw hf hg hη.1 hη.2 (n+l)
  intro δ hδ
  have ht : Tendsto (fun y : ℝ => ρ*y) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun y : ℝ => y) (𝓝[>] 0) (𝓝 0)
      from nhdsWithin_le_nhds).const_mul ρ
  filter_upwards [hs ρ hρ,hb,ht.eventually_le_const hδ,
    power_shrink (show l < n+l+4 by omega) (show (0:ℝ)<1/2 by norm_num),
    power_shrink (show l < l+1 by omega) (show (0:ℝ)<1/2 by norm_num),
    Ioo_mem_nhdsGT one_pos] with y hs hb ht h₁ h₂ hy
  obtain ⟨u,v,hv,he⟩ := hs
  let d := kick (n+l) y
  have hp : 0 < d := pow_pos hy.1 _
  have hv' : y^(l+1) ≤ v-d-u := by unfold d kick; linarith only [h₁,h₂,hv]
  have hu : u ≤ v-d := sub_nonneg.mp ((pow_pos hy.1 _).le.trans hv')
  have hm : v-d ≤ v := sub_le_self _ hp.le
  have hh (x : ℝ) (hx : x ∈ Icc u v) : x ∈ Icc (-δ) δ :=
    abs_le.mp ((he _ hx).1.trans ht)
  refine ⟨u,hh u (left_mem_Icc.mpr (hu.trans hm)),v-d,hh _ ⟨hu,hm⟩,hv',?_⟩
  intro x hx
  have hx' : x ∈ Icc u v := ⟨hx.1.le,hx.2.le.trans hm⟩
  have hx'' : x + d ∈ Icc u v :=
    ⟨hx.1.le.trans (le_add_of_nonneg_right hp.le),(lt_sub_iff_add_lt.mp hx.2).le⟩
  exact (hb x (he x hx').1 (he x hx').2.1 (he _ hx'').2.1).trans
    (pow_le_pow_of_le_one hy.1.le hy.2.le (Nat.le_add_right _ _))

theorem no_overlap_of_rises (ho : Opposed X (T F a) i j) (hr : D.Rises W (ordinate F θ))
    (hd : D.Resolves θ α) (hw : W.Resolves θ α) (l k : ℕ) :
    ∃ n : ℕ, 0 < n ∧ ∀ P, Thin F α P → ∀ f g, Flat f → Flat g →
      ∀ t : ℝ, 0 < t → ¬D.Overlap W θ f g P t l k n := by
  obtain ⟨c,n,hc,_,ha⟩ := D.axis_approx W ho hr (l+1) k
  refine ⟨precision (n+l)+3,by omega,?_⟩
  intro P h f g hf hg t ht he
  have hi := D.interval_error W h hd hw hf hg he
  obtain ⟨η,_,hs⟩ := he
  obtain ⟨y,⟨u,v,hu,he⟩,ha,hy⟩ :=
    ((hs c hc).and ((ha f hf hi t ht).and eventually_mem_nhdsWithin)).exists
  have hu' := he u (left_mem_Icc.mpr (sub_nonneg.mp ((pow_pos (show 0 < y from hy) _).le.trans hu)))
  obtain ⟨q,hq,hq'⟩ := ha _ hu'.1
  exact (hu'.2.2.1 q hq).not_gt hq'

/-- Two opposite fast fields with different axes. The tilt and comparison
slope are fixed before either of the power bounds and before the arcs. -/
theorem no_overlap (h : Distinct X (T F a))
    (hi : 0 < X.speed (T F a) i) (hj : X.speed (T F a) j < 0) :
    ∃ θ α : ℝ, 0 < α ∧ ∀ l k : ℕ, ∃ n : ℕ, 0 < n ∧
      ∀ P, Thin F α P → ∀ f g, Flat f → Flat g → ∀ t : ℝ, 0 < t →
      ¬D.Overlap W θ f g P t l k n := by
  obtain ⟨θ,he⟩ := rises_either h hi hj D W
  obtain ⟨α,hα,hd,hw⟩ := D.resolves_pair W θ
  refine ⟨θ,α,hα,?_⟩
  intro l k
  rcases he with hr | hr
  · exact D.no_overlap_of_rises W (.inr ⟨hi,hj⟩) hr hd hw l k
  obtain ⟨n,hn,hb⟩ := W.no_overlap_of_rises D (.inl ⟨hj,hi⟩) hr hw hd l k
  exact ⟨n,hn,fun P hp f g hf hg t ht he => hb P hp g f hg hf t ht (D.overlap_symm W he)⟩


end Transit

end Cut
end System
end STLC3
