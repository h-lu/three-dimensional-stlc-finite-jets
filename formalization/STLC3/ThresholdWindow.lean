/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MovingLevel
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
variable {δ : ℚ}

/-- Optimize the threshold, subtracting the earlier secant, over a
shrinking interval of possible relative steps. -/
def candidates (H : ContactSequence A) (T : RayArgs → ℝ) (l : ℕ) (δ : ℚ)
    (ε a q z : ℝ) : Set ℝ :=
  {v | ∃ d ∈ Ioc (0:ℝ) 1, |d-a| ≤ q^(δ:ℝ) ∧ v = T (((ε,d),q),z) - H.Q l q d}

def optimize (H : ContactSequence A) (T : RayArgs → ℝ) (l : ℕ) (δ : ℚ) (x : RayArgs) :=
  sInf (H.candidates T l δ x.1.1.1 x.1.1.2 x.1.2 x.2)

lemma optimize_func (H : ContactSequence A) (ht : Func T) (l : ℕ) (δ : ℚ) :
    Func (H.optimize T l δ) := by
  have w := Func.fst (E := RayArgs × ℝ) (F := ℝ)
  have z := Func.snd.comp (Func.fst.comp w)
  have e := Func.fst.comp (Func.fst.comp w)
  have a := Func.snd.comp (Func.fst.comp e)
  have ε := Func.fst.comp (Func.fst.comp e)
  have q := Func.snd.comp e
  have v := Func.snd.comp w
  have d := Func.snd (E := RayArgs × ℝ) (F := ℝ)
  have hd := ((Func.const 0).lt d).and (d.le (Func.const 1))
  have he := (d.sub a).abs.le ((power_func δ).comp q)
  have hs := (ht.comp (((ε.prod d).prod q).prod z)).sub ((H.Q_func l).comp (q.prod d))
  exact (hd.and (he.and (v.eq hs))).ex.inf

lemma candidates_nonempty (H : ContactSequence A) (ha : a ∈ Icc (0:ℝ) 1) (hq : 0 < q)
    (l : ℕ) (δ : ℚ) (T : RayArgs → ℝ) (ε z : ℝ) :
    (H.candidates T l δ ε a q z).Nonempty := by
  have hp := Real.rpow_pos_of_pos hq (δ:ℝ)
  rcases ha.1.eq_or_lt with rfl|h
  · refine ⟨_,min 1 (q^(δ:ℝ)),⟨lt_min one_pos hp,min_le_left ..⟩,?_,rfl⟩
    rw [sub_zero,abs_of_pos (lt_min one_pos hp)]
    exact min_le_right ..
  exact ⟨_,a,⟨h,ha.2⟩,by simpa using hp.le,rfl⟩

lemma candidates_bdd (H : ContactSequence A) (ht : RegularThreshold T ε q)
    (l : ℕ) (δ : ℚ) (a z : ℝ) : BddBelow (H.candidates T l δ ε a q z) := by
  obtain ⟨K,hK⟩ := ht.2
  obtain ⟨C,_,hC⟩ := H.Q_bounded l q
  refine ⟨-K-C,?_⟩
  rintro _ ⟨d,hd,_,rfl⟩
  exact sub_le_sub (abs_le.mp (hK _ hd z)).1 (abs_le.mp (hC _ hd)).2

lemma optimize_le (H : ContactSequence A) (ht : RegularThreshold T ε q) (l : ℕ)
    (ha : a ∈ Icc (0:ℝ) 1) (hq : 0 < q) (δ : ℚ) (z w : ℝ) :
    H.optimize T l δ (((ε,a),q),z) - 1/4*|z-w| ≤ H.optimize T l δ (((ε,a),q),w) := by
  apply le_csInf (H.candidates_nonempty ha hq l δ T ε w)
  rintro _ ⟨d,hd,hδ,rfl⟩
  have hh : H.optimize T l δ (((ε,a),q),z) ≤ T (((ε,d),q),z) - H.Q l q d :=
    csInf_le (H.candidates_bdd ht l δ a z) ⟨d,hd,hδ,rfl⟩
  linarith only [hh,(abs_le.mp (ht.1 d hd z w)).2]

lemma optimize_lip (H : ContactSequence A) (l : ℕ) (δ : ℚ)
    (hr : ∀ᶠ q in 𝓝[>] (0:ℝ), RegularThreshold T ε q) (ha : a ∈ Icc (0:ℝ) 1) :
    smallLip (H.optimize T l δ) (ε,a) := by
  refine ⟨1,one_pos,?_⟩
  filter_upwards [hr,self_mem_nhdsWithin] with q ht hq z _ w _
  have hv := H.optimize_le ht l ha hq δ w z
  rw [abs_sub_comm] at hv
  apply abs_sub_le_iff.mpr
  constructor <;> linarith only [hv,H.optimize_le ht l ha hq δ z w]

end ContactSequence

end Study
end System
end STLC3
