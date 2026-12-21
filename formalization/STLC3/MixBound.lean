/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TwoLetter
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

open Study.ContactSequence

variable {C R ε η δ b₀ : ℝ} {M : Move}

lemma axis_bound (L : Axis) (h : ‖p‖ ≤ C) : |L p| ≤ ‖L‖*C := by
  rw [← Real.norm_eq_abs]
  exact (L.le_opNorm p).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))

lemma normal_bound (F : Frame) (h : |b| ≤ 1) : ‖normal F b‖ ≤ ‖F.Z‖ + ‖Y F‖ := by
  apply (norm_sub_le ..).trans
  rw [norm_smul,Real.norm_eq_abs]
  exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) h)

lemma linearize {N : Axis} (hp : L p = 0) (ht : 0 < t) (hη : 0 < η)
    (he : ‖q-p-t • v‖ ≤ C*t^2) (hn : ‖N‖ ≤ R)
    (hh : (R+η*‖L‖)*C*t^2 - ε*t ≤ N (q-p)+η*|L q|) :
    -ε ≤ N v + η*|L v| := by
  have hv := (axis_bound N he).trans (mul_le_mul_of_nonneg_right hn
    ((norm_nonneg _).trans he))
  have hw := axis_bound L he
  rw [map_sub,map_smul,smul_eq_mul] at hv
  rw [map_sub,map_sub,hp,sub_zero,map_smul,smul_eq_mul] at hw
  have h := (abs_sub_abs_le_abs_sub (L q) (t*L v)).trans hw
  rw [abs_mul,abs_of_pos ht] at h
  have h' := (le_abs_self _).trans hv
  apply le_of_mul_le_mul_left _ ht
  linarith only [hh,h',mul_le_mul_of_nonneg_left h hη.le]

def MixBound (X : System m) (N L : Axis) (p : State) (η ε : ℝ) :=
  ∀ i j, ∀ e ∈ Icc (0:ℝ) 1, -ε ≤
    N (blend e (X.vertex i p) (X.vertex j p)) + η*|L (blend e (X.vertex i p) (X.vertex j p))|

theorem mix_bound (H : ContactSequence A) (ha : A.Valid X) (hc : A.Divided)
    (hd : A.dir = direction a) (ho : A.frame.Oriented X)
    (hX : X.drift 0 = 0) (hfail : ¬X.PowerBall) (hη : 0 < η) (k : ℕ) :
    ∀ᶠ n in atTop, ∀ᶠ r in 𝓝[>] (0:ℝ),
      MixBound X (normal A.frame (deriv (H.U n) r)) (T A.frame a)
        (graph A.frame a (H.U n) r) η (r^k) := by
  let F := A.frame
  let B := X.region
  obtain ⟨M,hm,hq⟩ := two_letter X F.Z B
  let C := ‖Y F‖*B.M + 1
  let R := (‖F.Z‖ + ‖Y F‖ + η*‖T F a‖)*(B.K*B.M)
  have hC : 0 < C := by unfold C; have := B.Mpos; positivity
  filter_upwards [H.gap_small ha hc (2*(k+2))] with n hn
  obtain ⟨b,⟨δ,hδ,he⟩,hb⟩ := (((H.upper n).compare (H.lower n) ha
    (H.puiseuxU n) (H.puiseuxD n) ho hX hfail hm
    (show 0 < η/(1+‖horizontal‖) by positivity)).and self_mem_nhdsWithin).exists
  have ht := ((powers (show 0 < k+2 by omega)).mono_right nhdsWithin_le_nhds).prodMk_nhds
    (graph_limit F a (H.puiseuxU n))
  have hf := (slope_U H n).abs
  rw [abs_zero] at hf
  filter_upwards [ht.eventually (hq b hb),hf.eventually_le_const one_pos,
    offset_cost (F := F) (a := a) (taylor_upper H n) hC hδ hn R η,
    Ioo_mem_nhdsGT hδ] with r hq hf hs hr
  intro i j e hv
  obtain ⟨y,hm',hy,hy'⟩ := hq (pow_pos hr.1 _) i j e hv
  have h₁ := axis_bound (Y F) hy
  change |Y F (y-graph F a (H.U n) r)| ≤ ‖Y F‖ * (B.M*r^(k+2)) at h₁
  rw [map_sub,graph,point_Y] at h₁
  have h₂ : |Y F y-r| ≤ C*r^(k+2) := by
    unfold C
    linarith only [h₁,pow_pos hr.1 (k+2)]
  obtain ⟨h₃,h₄⟩ := hs y h₂
  have hz : A.atRay r (H.U n r) = graph F a (H.U n) r := by
    rw [Study.atRay,hd]
    rfl
  have hm'' := he r hr (Y F y) h₃ y (by rw [hz]; exact hm')
  have h₅ := h₄ (penalty hd hη hm'')
  exact linearize (point_T F a _) (pow_pos hr.1 _) hη hy' (normal_bound F hf) h₅


end Cut
end System
end STLC3
