/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SectorFan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace FastSector
open MonotoneChart Turn Crossing
variable {m : ℕ} {X : System m} {F : Frame} {i j : Label m}
    {u v w : Plane} {q : State} {p r : State → ℝ} {c : ℝ}

variable {U V : Direction F X} {a b : FastLabel F X}

variable {S : Set State}

namespace Fan
variable (H : Fan F X) {j₀ : Bool} {M : Set (FastLabel F X)}


def Dominates (S : Set State) (u : Bool) :=
  ∀ q ∈ S, |(H.dir (!u)).line q| < |(H.dir u).line q|

def Nearest (S : Set State) (M : Set (FastLabel F X)) (u : Bool) (a : FastLabel F X) :=
  a ∈ M ∧ ∀ b ∈ M, ∀ q ∈ S, |H.y u a q| < 2*|H.y u b q|

def sign (u : Bool) : ℝ := if u then -1 else 1

def Signed (p : State → ℝ) (S : Set State) (σ : Bool) :=
  ∀ q ∈ S, 0 < sign σ * p q

lemma sign_ne (u : Bool) : sign u ≠ 0 := by cases u <;> simp [sign]

lemma sign_abs (u : Bool) : |sign u| = 1 := by cases u <;> simp [sign]

lemma fixed (hc : IsPreconnected S) (hs : S.Nonempty)
    (h : ∀ q ∈ S, p q ≠ 0 ∧ ContinuousAt p q) : ∃ σ, Signed p S σ := by
  obtain ⟨x,hx⟩ := hs
  have hh : ContinuousOn p S := fun q hq => (h q hq).2.continuousWithinAt
  rcases lt_or_gt_of_ne (h x hx).1 with hn|hp
  · refine ⟨true,fun q hq => ?_⟩
    simp only [sign,ite_true,neg_one_mul,neg_pos]
    by_contra! he
    obtain ⟨y,hy,hz⟩ := hc.intermediate_value hx hq hh (show (0:ℝ) ∈ Icc _ _ from ⟨hn.le,he⟩)
    exact (h y hy).1 hz
  refine ⟨false,fun q hq => ?_⟩
  simp only [sign,Bool.false_eq_true,ite_false,one_mul]
  by_contra! he
  obtain ⟨y,hy,hz⟩ := hc.intermediate_value hq hx hh (show (0:ℝ) ∈ Icc _ _ from ⟨he,hp.le⟩)
  exact (h y hy).1 hz

variable {H}
namespace Good
variable (h : H.Good S) (hc : IsPreconnected S) (hs : S.Nonempty)
include h hc hs

lemma sector : ∃ u, H.Dominates S u := by
  obtain ⟨x,hx⟩ := hs
  have ct (u) : ContinuousOn (fun z => |(H.dir u).line z|) S :=
    (H.dir u).line.continuous.abs.continuousOn
  rcases lt_or_gt_of_ne (h.separate hx) with hl|hr
  · refine ⟨true,fun y hy => ?_⟩
    by_contra! he
    obtain ⟨z,hz,heq⟩ := hc.intermediate_value₂ hx hy (ct false) (ct true) hl.le he
    exact h.separate hz heq
  refine ⟨false,fun y hy => ?_⟩
  by_contra! he
  obtain ⟨z,hz,heq⟩ := hc.intermediate_value₂ hy hx (ct false) (ct true) he hr.le
  exact h.separate hz heq

lemma nearest (u : Bool) (hm : M.Nonempty) : ∃ a, H.Nearest S M u a := by
  classical
  obtain ⟨x,hx⟩ := hs
  have hf := M.toFinite
  obtain ⟨a,ha,hh⟩ := Finset.exists_min_image hf.toFinset
    (fun a => |H.y u a x|) (hf.toFinset_nonempty.mpr hm)
  refine ⟨a,hf.mem_toFinset.mp ha,fun b hb y hy => ?_⟩
  have ct (b) : ContinuousOn (fun z => |H.y u b z|) S :=
    fun z hz => (h.transverse u b hz).2.abs.continuousWithinAt
  have he : |H.y u a x| ≤ 2*|H.y u b x| :=
    (hh b (hf.mem_toFinset.mpr hb)).trans (by linarith [abs_nonneg (H.y u b x)])
  by_contra! hn
  obtain ⟨z,hz,heq⟩ := hc.intermediate_value₂ hx hy (ct a)
    (continuousOn_const.mul (ct b)) he hn
  exact h.compare u a b hz heq

end Good
end Fan
end FastSector
end STLC3
