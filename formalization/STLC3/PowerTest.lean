/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlowTravel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Scale
variable {R : Type} [_root_.Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {x y z u v w a b c : R}


lemma pow_iff {n : ℕ} (hn : 0 < n) : x^n ≲ₐ y^n ↔ x ≲ₐ y :=
  ⟨fun h => h.root hn,fun h => h.pow n⟩

lemma div_upper (hy : y ≠ 0) : x/y ≲ₐ 1 ↔ x ≲ₐ y := by
  constructor
  · intro h
    simpa only [div_mul_cancel₀ _ hy,one_mul] using h.mul_right y
  intro h
  rw [div_eq_mul_inv]
  simpa only [mul_inv_cancel₀ hy] using h.mul_right y⁻¹

lemma div_lower (hy : y ≠ 0) : 1 ≲ₐ x/y ↔ y ≲ₐ x := by
  constructor
  · intro h
    simpa only [div_mul_cancel₀ _ hy,one_mul] using h.mul_right y
  intro h
  rw [div_eq_mul_inv]
  simpa only [mul_inv_cancel₀ hy] using h.mul_right y⁻¹

lemma less_power (h : x ≪ₐ 1) {n k : ℕ} (hn : k < n) : x^n ≪ₐ x^k := by
  rw [show n = k+(n-k) by omega,pow_add]
  simpa only [one_pow,mul_one] using (h.pow (Nat.sub_pos_of_lt hn)).mul_left (x^k)

end Scale

namespace Hierarchy.Family
open Times Positions IntervalChain
variable {B D n m a : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {t : ℕ}

namespace Node
variable (h : f.Node a I)

open FastSector Tame.Preparation Scale
variable {s : ℝ} {p l r L M : ℕ} {H : Fan F X}

variable {V : View H} {u v w : ℝ → ℝ} {Q P : ℝ → State}
open RayHeight

open FastSector
variable {ν : Power} {σ : ℝ}

variable {C : Finset Power}


structure Matches (V : View H) (ν : Power) (Q : ℝ → State) : Prop where
  upper : (V.width Q)^ν.d ≲ₐ (V.rad Q)^ν.n
  lower : (V.rad Q)^ν.n ≲ₐ (V.width Q)^ν.d

def Resonant (h : f.Node a I) (V : View H) (ν : Power) (l r : ℕ) :=
  ∀ Q, h.Inside l r Q → Matches V ν Q

namespace Window
variable {h} (W : h.Window V l r)
include W

lemma powers (hq : h.Inside l r Q) (ν : Power) :
    (ratio V ν Q ≲ₐ 1 ↔ (V.width Q)^ν.d ≲ₐ (V.rad Q)^ν.n) ∧
    (1 ≲ₐ ratio V ν Q ↔ (V.rad Q)^ν.n ≲ₐ (V.width Q)^ν.d) := by
  let b := fun s => (root ν.d (V.x (Q s)))^ν.n
  have hb : 0 < along tiny b :=
    along_pos.mpr ((W.positive hq).mono fun _ h => pow_pos (root_pos _ h.1) _)
  have he : (along tiny b)^ν.d = (V.rad Q)^ν.n := by
    rw [View.rad,← along_pow,← along_pow,along_eq]
    filter_upwards [W.positive hq] with s hs
    change ((root ν.d (V.x (Q s)))^ν.n)^ν.d = (V.x (Q s))^ν.n
    rw [← pow_mul,mul_comm,pow_mul,root_pow ν.pos hs.1.le]
  rw [show ratio V ν Q = V.width Q / along tiny b from rfl,div_upper hb.ne',
    div_lower hb.ne',← he,pow_iff ν.pos,pow_iff ν.pos]
  exact ⟨Iff.rfl,Iff.rfl⟩

end Window

namespace Stable
variable {h} (S : h.Stable V C l r)
include S

lemma powers_agree (hc : ν ∈ C) (hp : h.Inside l r P) (hq : h.Inside l r Q) :
    ((V.width P)^ν.d ≲ₐ (V.rad P)^ν.n ↔ (V.width Q)^ν.d ≲ₐ (V.rad Q)^ν.n) ∧
    ((V.rad P)^ν.n ≲ₐ (V.width P)^ν.d ↔ (V.rad Q)^ν.n ≲ₐ (V.width Q)^ν.d) := by
  obtain ⟨h₁,h₂⟩ := rank_eq.mp (S.agree ν hc _ _ hp hq)
  obtain ⟨ha,hb⟩ := S.toWindow.powers hp ν
  obtain ⟨hu,hv⟩ := S.toWindow.powers hq ν
  exact ⟨ha.symm.trans (h₁.trans hu),hb.symm.trans (h₂.trans hv)⟩

lemma resonant (hc : ν ∈ C) (hp : h.Inside l r P) (hm : Matches V ν P) :
    h.Resonant V ν l r := by
  intro Q hq
  obtain ⟨h₁,h₂⟩ := S.powers_agree hc hp hq
  exact ⟨h₁.mp hm.upper,h₂.mp hm.lower⟩

end Stable
end Node
end Hierarchy.Family
end STLC3
