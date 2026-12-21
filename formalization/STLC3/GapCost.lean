/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LongerGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace IntervalChain
variable {ι : Type} [LinearOrder ι] {u v w : ι} {s : Set ι} {n m i j : ℕ}
    {P Q : ι → ι → Prop}

variable {κ : Type} {l : ι → κ} {D : Set κ} {x y z a b : ι}


variable {R : Type} [_root_.Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {w₀ : κ → R} {δ : R} {E : κ}

open Scale
variable {K L M H J : R} {Q₀ : ι → R} {c : κ → R} {p q : ι} {r t : R}

namespace Tape
variable {B : Tape ι κ R}


variable {M₀ : ι → R}



lemma tol_pos (R : Type) [_root_.Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (n : ℕ) : 0 < tolerance R n := by unfold tolerance; positivity

lemma tol_cost (h : r ≪ₐ t) (ht : 0 < t) (n : ℕ) :
    r ≤ tolerance R n * t := by
  have h₁ := h.bound (32*(n+1)^2) ht.le
  push_cast at h₁
  unfold tolerance
  rw [one_div,le_inv_mul_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans h₁

lemma cost {A B U V e : R} (hr : 0 < r) (ht : 0 < t) (hB : |B| ≤ t)
    (hv : V ≤ U+e) (he : e ≪ₐ r+t) (hA' : A-U ≪ₐ r+t) (hB' : B-V ≪ₐ r+t)
    (hd : t-r ≪ₐ r+t) (n : ℕ) :
    B/t ≤ A/r + tolerance R n := by
  have hc : r+t ≲ₐ r+r+(t-r) := by ring_nf; exact same _
  have hu := (hc.absorb hd).trans ((same r).add (same r))
  have hg : B/t ≲ₐ (1:R) :=
    below (abs_nonneg (B/t)) (by
      rw [abs_div,abs_of_pos ht,div_le_iff₀ ht,one_mul]
      exact hB) |> Dominated.abs_left.mp
  have hh' := hg.mul_faint hd.reverse
  rw [one_mul] at hh'
  have hF := ((hh'.add hB').add hA'.reverse).add he
  have hh := tol_cost (hF.trans hu) hr n
  have h₀ : B/t*t = B := div_mul_cancel₀ _ ht.ne'
  rw [mul_sub,h₀] at hh
  apply le_of_mul_le_mul_right _ hr
  rw [add_mul,div_mul_cancel₀ _ hr.ne']
  linarith

lemma tol_small (R : Type) [_root_.Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (n : ℕ) : (n:R)*(n*(3*tolerance R n)) < 1 := by
  unfold tolerance
  have hn := Nat.cast_nonneg (α := R) n
  field_simp
  nlinarith [sq_nonneg (n:R)]

namespace Stretch
variable (S : B.Stretch a b D c Q₀ M₀ n δ u p q v)
include S

lemma qscale (hx : x ∈ Icc p q) (hd : B.l x ∈ D) : Q₀ x ≲ₐ M₀ x :=
  ⟨10,by
    rw [Nat.cast_ofNat,abs_of_pos (S.win.posQ (S.inside hx)),abs_of_pos (S.posM hx hd)]
    exact S.lower hx hd⟩

lemma transport (he : B.VariationEstimate)
    (hx : x ∈ Icc p q) (hy : y ∈ Icc p q) (hg : Gap B.l D x y) (hn : B.l x ≠ B.l y)
    (k : ℕ) : B.component c M₀ y (B.l y) ≤ B.component c M₀ x (B.l x) + tolerance R k := by
  have h₁ := S.inside hx
  have h₂ := S.inside hy
  have hp := S.posM hx hg.2.1
  have hq := S.posM hy hg.2.2.1
  have h₃ := (S.qscale hx hg.2.1).trans (Scale.first hp.le hq.le)
  have h₄ := (S.qscale hy hg.2.2.1).trans (Scale.last hp.le hq.le)
  obtain ⟨e,he',hw⟩ := S.win.skipgap h₁ h₂ hg (Or.inl hn)
    (S.modest.subset (S.inner hx).1 (S.inner hy).2) (left_mem_Icc.mpr hg.1.le)
    (right_mem_Icc.mpr hg.1.le) hg.1.le
  exact cost hp hq (S.mag.le _ hg.2.2.1 y) hw (he'.trans h₄)
    ((S.win.seen h₁ hg.2.1).trans h₃) ((S.win.seen h₂ hg.2.2.1).trans h₄)
    (S.across he hx hy hg hn) k

lemma pivot (hz : z ∈ Icc p q) (hd : B.l z ∈ D) (hx : x ∈ Icc p q) (hi : B.l x ∈ D) :
    |B.component c M₀ z (B.l x) - B.component c M₀ x (B.l x)| ≤ δ :=
  S.line.2 z (S.inner hz) x (S.inner hx) (S.posM hz hd) (S.posM hx hi)
    (S.lower hz hd) (S.lower hx hi) _ hi

lemma increase (hδ : δ = tolerance R n) (he : B.VariationEstimate)
    (hz : z ∈ Icc p q) (hd : B.l z ∈ D)
    (hx : x ∈ Icc p q) (hy : y ∈ Icc p q) (hg : Gap B.l D x y) :
    B.component c M₀ z (B.l y) ≤ B.component c M₀ z (B.l x) + 3*δ := by
  by_cases hn : B.l x = B.l y
  · rw [hn,hδ]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (tol_pos R n).le)
  have h₁ := (abs_le.mp (S.pivot hz hd hx hg.2.1)).1
  have h₂ := (abs_le.mp (S.pivot hz hd hy hg.2.2.1)).2
  linarith [S.transport he hx hy hg hn n]

/-- An E-to-E complete block contradicts the unit direction. -/
theorem conflict [Fintype κ] (hc : n = Fintype.card κ)
    (hδ : δ = tolerance R n) (he : B.VariationEstimate)
    (hb : B.block p q) : False := by
  have hd : B.l p ∈ D := hb.1.symm ▸ S.win.main
  have hp := S.posM (left_mem_Icc.mpr S.le) hd
  have h₀ : B.component c M₀ p B.E = 0 := by simp [component,column,S.win.reg.zero]
  have h₁ := Contains.bound hb S.win.reg.letters S.win.main h₀
    (show (0:R) ≤ 3*δ by rw [hδ]; have := tol_pos R n; positivity)
    (fun _ hx _ hy hg => S.increase hδ he (left_mem_Icc.mpr S.le) hd hx hy hg)
  obtain ⟨i,hi,hm⟩ := S.mag.reach p
  have h₂ : (1:R) ≤ n*|B.component c M₀ p i| := by
    rw [component,abs_div,abs_of_pos hp,← mul_div_assoc,le_div_iff₀ hp,one_mul]
    exact hm
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left (h₁ i hi) (by positivity))
  rw [← hc,hδ] at h₃
  exact (tol_small R n).not_ge h₃

end Stretch
end Tape
end IntervalChain
end STLC3
