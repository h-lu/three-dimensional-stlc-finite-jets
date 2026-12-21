/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TestChange
import Mathlib.Tactic.Linarith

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

def cone (A : Study) (R : ℝ) := max R (A.frame.invNorm*(A.price⁻¹+1))

def timeCost (A : Study) (C : ℝ) := (2 + 2*‖A.frame.Z‖)*C

lemma Range.time_pos (h : A.Range X R C b r) : 0 < A.timeCost C :=
  mul_pos (by positivity) h.coeff

lemma Range.cone_nonneg (h : A.Range X R C b r) : 0 ≤ A.cone R :=
  le_trans (mul_nonneg A.frame.invNorm_nonneg (add_nonneg
    (inv_nonneg.mpr h.pos.le) zero_le_one)) (le_max_right _ _)

lemma Range.mono (h : A.Range X R C b r) (ht : t ∈ Icc 0 r)
    (hu : u ∈ Icc 0 t) (hp : p ∈ Icc 0 r) (hq : q ∈ Icc 0 r) (hz : |z| ≤ r) (hw : |w| ≤ r) :
    A.value u p q z w ≤ A.value t p q z w :=
  csSup_le_csSup ⟨_,h.upper ht hp hq hz hw⟩ ⟨_,h.toValid.empty hu.1 p q z w⟩
    (A.gains_mono hu.2 _ _ _ _)

/-- Turn two independent motions and a strict value test into one
exact route, including the final correction and both source times. -/
theorem Range.route (h : A.Range X R C b r) (ht : t ∈ Icc 0 r) (hp : p ∈ Icc 0 r)
    (hq : q ∈ Icc 0 r) (hz : |z| ≤ r) (hw : |w| ≤ r) (hp₀ : p = 0 → z = 0)
    (hq₀ : q = 0 → w = 0) (hd : 0 ≤ d) (hj : d < A.value t p q z w) :
    ∃ T D, X.Route A.frame.Z (A.cone R) (A.atRay p z) (A.atRay q w) T D 0 ∧
      d < D ∧ T + D ≤ A.timeCost C*t + (w-z) := by
  obtain ⟨s,hs,x,y,hx,hy,hg⟩ := h.witness ht hp hq hz hw hj
  have hs' : s ∈ Icc 0 r := ⟨hs.1,hs.2.trans ht.2⟩
  have hs'' : s ∈ Icc 0 b := ⟨hs.1,hs'.2.trans h.le⟩
  obtain ⟨T,D,h₁,h₁'⟩ := h.leftBound.sound hs'' (h.size hp hz) hx (fun he => by
    rw [hp₀ he,he,at_zero])
  obtain ⟨S,E,h₂,h₂'⟩ := h.rightBound.sound hs'' (h.size hq hw) hy (fun he => by
    rw [hq₀ he,he,at_zero])
  have hu := h.estimate hs' hp hq hz hw hx hy
  have hr : R ≤ A.cone R := le_max_left _ _
  have hv : X.Route A.frame.Z (A.cone R) y (A.atRay q w) S E 0 := by
    simpa only [opposite_opposite,neg_neg] using (h₂.widen hr).reflect
  obtain ⟨hh,he⟩ := Frame.gain_jump h.pos (hd.trans_lt hg)
  have hl : X.Route A.frame.Z (A.cone R) x y 0 (A.frame.Z (y-x)) 0 :=
    Route.jump (he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hh.le)) hh.le
  have h₃ := ((h₁.widen hr).join hl).join hv
  simp only [add_zero,map_sub] at h₃
  refine ⟨_,_,h₃,?_,?_⟩
  · unfold Frame.gain at hg
    linarith only [h₁.mass_nonneg,h₂.mass_nonneg,hg,
      mul_nonneg h.pos.le (norm_nonneg (A.frame.P x-A.frame.P y))]
  have h₄ := mul_le_mul_of_nonneg_left hs.2 h.time_pos.le
  unfold timeCost at *
  linarith only [h₄,hu,h₁',h₂']

lemma Range.no_zero (h : A.Range X R C b r)
    (ho : A.frame.Oriented X) (hX : X.drift 0 = 0) (hf : ¬ X.PowerBall) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), A.value t 0 0 0 0 ≤ 0 := by
  have hg : Radius.one.known (fun t => A.value t 0 0 0 0) :=
    (h.toValid.func Radius.one (Radius.regular.point.prod (Radius.one.tuple_const ((0,0),(0,0))))).scalar
  rcases Radius.one.dichotomy hg (Radius.one.const 0) with he|he
  · exact he
  exfalso
  apply Ray.no_positive_cost ho hX hf h.cone_nonneg (Radius.one.div hg (Radius.one.const 2))
    h.time_pos
  filter_upwards [he,Ioo_mem_nhdsGT h.radius] with t ht hp
  have hz := left_mem_Icc.mpr h.radius.le
  obtain ⟨T,D,hh,hd,hh'⟩ := h.route ⟨hp.1.le,hp.2.le⟩ hz hz (by simpa using h.radius.le)
    (by simpa using h.radius.le) (fun _ => rfl) (fun _ => rfl) (half_pos ht).le
    (half_lt_self ht)
  simp only [at_zero] at hh
  rw [sub_zero,add_zero] at hh'
  exact ⟨half_pos ht,fun ε hε => ⟨T,D,(hh.enlarge hε.le).compensated,hd.le,hh'⟩⟩

end Study
end System
end STLC3
