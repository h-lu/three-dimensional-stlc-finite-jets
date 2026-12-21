/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.BoundarySpeed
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
variable {j k β : ℚ} {ε η : ℝ}

namespace ContactSequence
variable {H : ContactSequence A} {i l n : ℕ} {c : ℝ}

variable {T : RayArgs → ℝ}

def residual (H : ContactSequence A) (T : RayArgs → ℝ) (n : ℕ) (ε q d : ℝ) :=
  T (((ε,d),q),H.P n q) - H.Q n q d

def RegularThreshold (T : RayArgs → ℝ) (ε q : ℝ) :=
  (∀ d ∈ Ioc (0:ℝ) 1, ∀ z w,
    |T (((ε,d),q),z)-T (((ε,d),q),w)| ≤ 1/4*|z-w|) ∧
  ∃ M : ℝ, ∀ d ∈ Ioc (0:ℝ) 1, ∀ z, |T (((ε,d),q),z)| ≤ M

def Matches (H : ContactSequence A) (T : RayArgs → ℝ) (n : ℕ) (j : ℚ) (ε q : ℝ) :=
  (∀ d ∈ Ioc (0:ℝ) 1, -q^(j:ℝ) ≤ H.residual T n ε q d) ∧
    ∃ d ∈ Ioc (0:ℝ) 1, H.residual T n ε q d ≤ q^(j:ℝ)

structure Envelope (H : ContactSequence A) (T : RayArgs → ℝ) : Prop where
  func : Func T
  regular : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ q in 𝓝[>] (0:ℝ), RegularThreshold T ε q
  approx : ∀ n j, j < H.k n → ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ q in 𝓝[>] (0:ℝ), H.Matches T n j ε q

lemma residual_func (H : ContactSequence A) (ht : Func T) (n : ℕ) :
    Func (fun p : (ℝ × ℝ) × ℝ => H.residual T n p.1.1 p.1.2 p.2) := by
  have a := Func.fst (E := ℝ × ℝ) (F := ℝ)
  have ε := Func.fst.comp a
  have q := Func.snd.comp a
  have d := Func.snd (E := ℝ × ℝ) (F := ℝ)
  exact (ht.comp (((ε.prod d).prod q).prod ((H.P_func n).comp q))).sub
    ((H.Q_func n).comp (q.prod d))

lemma shift_residual (H : ContactSequence A) (hj : j < H.k n) (a : ℝ) :
    ∀ᶠ q in 𝓝[>] (0:ℝ), ∀ ε : ℝ, RegularThreshold T ε q → ∀ d ∈ Ioc (0:ℝ) 1,
      |T (((ε,d),q),shift (H.P n) (H.k n) a q) -
        (shift (H.P n) (H.k n) a q - shift (H.P n) (H.k n) a ((1-d)*q))/d -
        H.residual T n ε q d| ≤ q^(j:ℝ) := by
  obtain ⟨K,hK,h⟩ := psi_bound (H.gt n).le
  filter_upwards [power_lt (by exact_mod_cast hj : (j:ℝ) < H.k n) ((1/4+K)*|a|),
    self_mem_nhdsWithin] with q he hq ε hh d hd
  change 0 < q at hq
  rw [H.Q_shift n hq.le hd,residual,show ∀ x y z w : ℝ, x-(y+z)-(w-y) = (x-w)-z by
    intros; ring]
  apply (abs_sub _ _).trans
  have hp := Real.rpow_pos_of_pos hq (H.k n:ℝ)
  apply (add_le_add (hh.1 d hd _ _) le_rfl).trans
  rw [shift,add_sub_cancel_left,abs_mul a,abs_of_pos hp,abs_mul,abs_mul,abs_of_pos hp]
  linarith only [he,mul_le_mul_of_nonneg_right (h _ hd) (mul_nonneg (abs_nonneg a) hp.le)]

lemma envelope (H : ContactSequence A) (ha : A.Valid X) (hc : A.Divided) :
    ∃ T : RayArgs → ℝ, H.Envelope T := by
  obtain ⟨R,C,b,r,h⟩ := ha.range
  have hu : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ q in 𝓝[>] (0:ℝ), ∀ d ∈ Ioc (0:ℝ) 1,
      A.MarginRange X R C b r ε q d := by
    filter_upwards [Ioo_mem_nhdsGT h.radius,h.small_slope (by norm_num : (0:ℝ)<1/16)] with ε hε hs
    filter_upwards [Ioo_mem_nhdsGT h.radius] with q hq d hd
    exact ⟨h,⟨hε.1,hε.2.le⟩,hs,⟨hq.1,hq.2.le⟩,hd⟩
  have hr : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ q in 𝓝[>] (0:ℝ), RegularThreshold (A.threshold r) ε q := by
    filter_upwards [hu] with ε hu
    filter_upwards [hu] with q hq
    exact ⟨fun d hd => (hq d hd).lipschitz,_,fun d hd => (hq d hd).bound⟩
  refine ⟨_,ha.threshold_func r,hr,?_⟩
  intro n j hj
  filter_upwards [hu,hr,single_blocked ((hc.rev (H.puiseuxD n)).mp (H.lower n)),
    (H.upper n).all_radii ha (H.puiseuxU n),self_mem_nhdsWithin] with ε hu hr hl hh hε
  filter_upwards [hu,hr,hh,Ioo_mem_nhdsGT hε,small_height (H.puiseuxD n) h.radius,
    small_height (H.puiseuxU n) h.radius,H.shift_residual (T := A.threshold r) hj (H.c n-1),
    H.shift_residual (T := A.threshold r) hj (H.c n+1)] with q hu hr hh hq hd hv he₁ he₂
  have hone := right_mem_Icc.mpr hq.1.le
  constructor
  · intro d hm
    have hp := inner_mem hq.1 (show d ∈ Icc (0:ℝ) 1 from ⟨hm.1.le,hm.2⟩)
    have hn := not_lt.mp (mt ((hu d hm).test (hd _ hone) (hd _ hp)).mpr
      (hl q hq d hm _ (Between.left ..)).not_gt)
    unfold D at hn
    linarith only [hn,(abs_le.mp (he₁ _ hr _ hm)).2]
  obtain ⟨d,hm,hg⟩ := hh
  refine ⟨d,hm,?_⟩
  have hp := inner_mem hq.1 (show d ∈ Icc (0:ℝ) 1 from ⟨hm.1.le,hm.2⟩)
  have hn := ((hu d hm).test (hv _ hone) (hv _ hp)).mp hg
  unfold U at hn
  linarith only [hn,(abs_le.mp (he₂ _ hr _ hm)).1]

end ContactSequence

end Study
end System
end STLC3
