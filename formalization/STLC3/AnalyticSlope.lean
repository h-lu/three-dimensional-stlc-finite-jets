/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ParallelField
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

variable {L : Axis}


open Tame.Radius
variable {f : ℝ → ℝ} {g : Displacement} {S : Shape f}

variable {s r b' : ℝ}


open Study
variable {A : Study} {H : Study.ContactSequence A} {n k : ℕ}

include S in
lemma Shape.slope_known : one.known (deriv f) := by
  obtain ⟨B⟩ := secant_exists S
  obtain ⟨v,hv,he⟩ := analytic_germ B.regular
  have hr := (root_func S.pos) one Radius.regular.point
  have h := hv one (hr.prod (one.tuple_const (0:ℝ × ℝ)))
  have ht : Tendsto (fun s : ℝ => (s,(0:ℝ),(0:ℝ))) (𝓝[>] 0) (𝓝 0) :=
    (show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from
      nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  apply one.congr h.scalar
  filter_upwards [(root_near S.pos).eventually B.slope,(root_near S.pos).eventually
    (ht.eventually he),self_mem_nhdsWithin] with r hs he hr
  rw [root_pow S.pos (le_of_lt hr)] at hs
  change v (root S.d |r|,0,0) = _
  rw [abs_of_pos hr,← he,hs]

lemma slope_bound (H : ContactSequence A) {G : ℝ × ℝ → ℝ} (hg : AnalyticAt ℝ G 0) :
    ∃ C : ℝ, 0 ≤ C ∧ H.SlopeBound G 0 C := by
  obtain ⟨K,U,hU,hl⟩ := hg.contDiffAt.exists_lipschitzOnWith
  obtain ⟨δ,hδ,he⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨K,K.coe_nonneg,?_⟩
  filter_upwards [H.strip_small 0 (half_pos hδ),Ioo_mem_nhdsGT (lt_min hδ one_pos)]
    with r hs hr u hu v hv
  have hh (z : ℝ) (hz : z ∈ H.strip 0 r) : (r,z) ∈ U := by
    apply he
    rw [mem_ball,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hr.1]
    exact max_lt (lt_min_iff.mp hr.2).1 ((hs z hz).trans_lt (half_lt_self hδ))
  apply (mul_le_of_le_one_left (abs_nonneg _) (lt_min_iff.mp hr.2).2.le).trans
  simpa [Prod.norm_def,Real.norm_eq_abs] using lipschitzOnWith_iff_norm_sub_le.mp hl (hh _ hu) (hh _ hv)

theorem slope_floor (H : ContactSequence A) (ha : A.Valid X) (hc : A.Divided)
    {G : ℝ × ℝ → ℝ} (hg : AnalyticAt ℝ G 0) :
    ∃ k : ℕ, ∀ᶠ n in atTop, ∀ᶠ r in 𝓝[>] (0:ℝ),
      r^k < |deriv (H.U n) r-G (r,H.U n r)| := by
  obtain ⟨J,hj,he⟩ := analytic_germ hg
  have hJ : AnalyticAt ℝ J 0 := hg.congr he
  obtain ⟨C,hC,hl⟩ := slope_bound H hJ
  by_contra hh
  apply H.regODE ha hc hj hC hl
  apply H.approximates_of_frequent ha hc
  intro k
  apply ((not_eventually.mp (not_exists.mp hh k)).and_eventually
    ((H.grows ha hc).eventually (eventually_gt_atTop (k:ℝ)))).mono
  rintro n ⟨hn,hk⟩
  have hf := H.puiseuxU n
  refine ⟨H.U n,hf.known,ContactSequence.near_U hk,?_⟩
  obtain ⟨D⟩ := shape_exists hf (H.ratio_U n)
  have h := hj one (Radius.regular.point.prod (one.tuple_scalar hf.known))
  rcases one.dichotomy (one.abs (one.sub (Shape.slope_known (S := D)) h.scalar))
    (one.pow Radius.regular.point.scalar k) with h'|h'
  · exact h'
  have ht : Tendsto (fun r => (r,H.U n r)) (𝓝[>] 0) (𝓝 0) :=
    (show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from
      nhdsWithin_le_nhds).prodMk_nhds hf.limit
  apply False.elim
  apply hn
  filter_upwards [h',ht.eventually he] with r hr he
  rw [he]
  exact hr


end Cut
end System
end STLC3
