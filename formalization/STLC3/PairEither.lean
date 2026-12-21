/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PairRemainder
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

lemma slope_U (H : ContactSequence A) (n : ℕ) :
    Tendsto (deriv (H.U n)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨D⟩ := shape_exists (H.puiseuxU n) (H.ratio_U n)
  exact D.slope_limit

lemma pair_test (H : ContactSequence A) (ha : A.Valid X) (hc : A.Divided)
    (hd : A.dir = direction a) (ho : A.frame.Oriented X)
    (hX : X.drift 0 = 0) (hfail : ¬X.PowerBall)
    (hi : 0 < X.speed (T A.frame a) i) (hj : X.speed (T A.frame a) j < 0)
    (k : ℕ) :
    ∀ᶠ n in atTop, ∀ᶠ r in 𝓝[>] (0:ℝ),
      residue A.frame a (H.U n) (joined X (T A.frame a) i j) r ≤ r^(2*k+3) →
      |residue A.frame a (H.U n) (joined X (T A.frame a) i j) r| ≤ r^k ∧
      |residue A.frame a (H.U n) (bracket X (T A.frame a) i j) r| ≤ 4*r^k := by
  obtain ⟨M,g,h,hm,hg,hh,hg',hh'⟩ := pair hi hj A.frame.Z
  filter_upwards [H.gap_small ha hc (3*k+7)] with n he
  obtain ⟨S⟩ := shape_exists (H.puiseuxU n) (H.ratio_U n)
  obtain ⟨B⟩ := secant_exists S
  have hu := ordered ha hd ho hX hfail (H.puiseuxU n) (H.puiseuxD n) (H.upper n) (H.lower n) hm
  have ht := joined_tangent hi.ne' hj.ne
  let G : Probe A.frame a (H.U n) _ _ g := ⟨S,B,hg,ht⟩
  let J : Probe A.frame a (H.U n) _ _ h := ⟨S,B,hh,ht⟩
  filter_upwards [G.bound hg' hu k he,J.bound hh' hu k he,
    coefficient A.frame a (H.puiseuxU n) S.slope_limit hg.regular k,
    Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/5)] with r hp hn hc hr
  have hz (V : Field) : residue A.frame a (H.U n) (-V) r =
      -residue A.frame a (H.U n) V r := by rw [residue,residue,Pi.neg_apply,map_neg]
  rw [hz] at hn
  exact pair_algebra hr hc hp hn

def Positive (F : Frame) (a : ℝ) (H : ContactSequence A) (V : Field) :=
  ∃ d : ℕ, ∀ᶠ n in atTop, ∀ᶠ r in 𝓝[>] (0:ℝ), r^d < residue F a (H.U n) V r

def FlatPair (F : Frame) (a : ℝ) (H : ContactSequence A) (V W : Field) :=
  ∀ k : ℕ, ∃ᶠ n in atTop, ∃ᶠ r in 𝓝[>] (0:ℝ),
    |residue F a (H.U n) V r| ≤ r^k ∧ |residue F a (H.U n) W r| ≤ r^k

theorem pair_either (H : ContactSequence A) (ha : A.Valid X) (hc : A.Divided)
    (hd : A.dir = direction a) (ho : A.frame.Oriented X)
    (hX : X.drift 0 = 0) (hfail : ¬X.PowerBall)
    (hi : 0 < X.speed (T A.frame a) i) (hj : X.speed (T A.frame a) j < 0) :
    Positive A.frame a H (joined X (T A.frame a) i j) ∨
      FlatPair A.frame a H (joined X (T A.frame a) i j) (bracket X (T A.frame a) i j) := by
  by_cases hp : Positive A.frame a H (joined X (T A.frame a) i j)
  · exact Or.inl hp
  right
  intro k
  have hh := not_eventually.mp (not_exists.mp hp (2*(k+1)+3))
  apply (hh.and_eventually (pair_test H ha hc hd ho hX hfail hi hj (k+1))).mono
  intro n hn
  apply ((not_eventually.mp hn.1).and_eventually (hn.2.and
    (Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/5)))).mono
  rintro r ⟨hr,he,h⟩
  obtain ⟨h₁,h₂⟩ := he (le_of_not_gt hr)
  rw [pow_succ] at h₁ h₂
  have hm := mul_lt_mul_of_pos_left h.2 (pow_pos h.1 k)
  have ht := pow_pos h.1 k
  constructor <;> linarith


end Cut
end System
end STLC3
