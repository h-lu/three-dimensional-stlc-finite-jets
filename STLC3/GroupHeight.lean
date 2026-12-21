/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.AxisOff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Scale
variable {K : Type} [_root_.Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {x y z a b c : K}

lemma weighted_three (h : x ≲ₐ |y| + (|z|+|c|))
    (hy : a*y ≲ₐ b) (hz : a*z ≲ₐ b) (hc : a*c ≲ₐ b) : a*x ≲ₐ b := by
  have he := h.mul_left a
  rw [mul_add,mul_add] at he
  exact he.take (by simpa only [Dominated,abs_mul,abs_abs] using hy)
    (Dominated.add (by simpa only [Dominated,abs_mul,abs_abs] using hz)
      (by simpa only [Dominated,abs_mul,abs_abs] using hc))

lemma weighted_three_small (h : x ≲ₐ |y| + (|z|+|c|))
    (hy : a*y ≪ₐ b) (hz : a*z ≪ₐ b) (hc : a*c ≪ₐ b) : a*x ≪ₐ b := by
  have he := h.mul_left a
  rw [mul_add,mul_add] at he
  exact he.take_faint (by simpa only [Faint,abs_mul,abs_abs] using hy)
    (Faint.add (by simpa only [Faint,abs_mul,abs_abs] using hz)
      (by simpa only [Faint,abs_mul,abs_abs] using hc))

lemma add_diff (h : x-y ≲ₐ z) (g : y ≲ₐ z) : x ≲ₐ z := by
  simpa only [sub_add_cancel] using h.add g

end Scale

namespace Transport.FlowWord
open Scale Tame Tame.Radius Tame.Preparation Tame.OnStrip SecondOrder
variable {κ : Type} {n m : ℕ} {G : FlowWord κ n} {e b : κ}
    {o : κ → Option ℕ} {i j a : Fin n} {u v : ℝ → ℝ}
    {w : ℝ} {L : Axis} {R S M H : Value tiny} {W : Field}

structure Sizes (G : FlowWord κ n) (o : κ → Option ℕ) (R S : Value tiny) : Prop where
  horizontal : G.Extent G.F.X₁ R
  lateral : G.Extent G.F.Y₁ S
  drift : ∀ i, G.duration i * AxisChoice.size (o (G.l i)) R ≪ₐ S

namespace Fast
variable (h : G.Fast e o) (p : G.Sizes o R S)
include h p

lemma aspect : S ≲ₐ R := by
  obtain ⟨i,w,hw,he⟩ := p.lateral.attained
  rw [← he,Dominated.abs_left]
  exact (h.coord_bound i (fixed_inside hw) _).trans (p.horizontal.upper _ _ (fixed_inside hw))

lemma velocity_bound (i : Fin n) (hu : Inside u) (ht : Vanishes G.F (G.Y b) L (o b)) :
    G.fieldAt i u L (G.Y b) ≲ₐ |AxisChoice.size (o b) R| + (|G.y i u| + |G.z i u|) := by
  simpa only [pow_zero,one_mul,ad_zero] using
    h.transverse i hu ht (p.horizontal.upper _ _ hu) p.horizontal.small.weak 0

lemma height_bound : ∃ δ : Value tiny, δ ≪ₐ G.charge ∧
    ∀ i u, Inside u → G.z i u ≲ₐ S + |δ| := by
  obtain ⟨a,ha⟩ := h.occurs e
  obtain ⟨δ,hδ,he⟩ := h.height a _ left_in ha
  have hl := first p.lateral.pos.le (abs_nonneg δ)
  have hm : Solid (S + |δ|) := p.lateral.solid.trans hl
  have hz : G.z a 0 ≲ₐ S + |δ| := he.take
    (Dominated.abs_left.mpr ((p.lateral.upper _ _ left_in).trans hl))
    (last p.lateral.pos.le (abs_nonneg _))
  obtain ⟨i,w,hw,hi⟩ := h.highest a G.F.Z
  let Z := G.z i (fun _ => w)
  suffices hb : Z ≲ₐ S + |δ| from
    ⟨δ,hδ,fun j _ hu => real_strip ((h.trace G.F.Z).analytic j) hm
      (fun t ht => (hi j t ht).trans hb) hu⟩
  by_contra hn
  have ht := hl.trans (smaller hn).weak
  have hd : Z - G.z a 0 ≪ₐ Z := by
    apply h.travel G.F.Z (hm.trans (smaller hn).weak) _ i a (fixed_inside hw) left_in
    intro j t h₁
    exact weighted_three_small (h.velocity_bound p j (fixed_inside h₁)
      (h.order (G.l j)).components.2)
      ((p.drift j).trans ht)
      (((h.length j).bounded _).trans ((p.lateral.upper _ _ (fixed_inside h₁)).trans ht))
      (((h.length j).bounded _).trans (hi j t h₁))
  exact hn (hd.reverse.close.2.trans hz)

end Fast
end Transport.FlowWord

end STLC3
