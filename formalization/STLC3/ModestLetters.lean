/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.IntervalSides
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



lemma Regular.zbound (h : B.Regular) {i : κ} (hi : B.l x = i)
    (hs : B.size x ≤ H) (hz : B.ξ ≲ₐ K*H) (ha : B.a i x ≲ₐ K)
    (hp : B.P x ≲ₐ K*H) : B.Z i x ≲ₐ K*H := by
  have hv := (h.value x).take (Dominated.abs_left.mpr hp) hz
  have hy := ha.mul (via hs)
  rw [speed,hi] at hv
  simpa only [sub_add_cancel] using hv.add hy

namespace Window
variable (W : B.Window a b D c Q₀) {i₀ : κ}
include W

lemma control (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hp : p ∈ Icc x y)
    (he : B.l p = B.E) (ht : B.ξ ≪ₐ B.A x y^2*Q₀ y) :
    ∀ t ∈ Icc x y, B.P t ≲ₐ B.A x y*Q₀ y := by
  have hxy := hp.1.trans hp.2
  have hA := W.reg.mass _ _ hxy
  intro t ht'
  have hg := W.reg.position hxy (W.posQ hy).le
    (fun z hz => W.size_le hy ⟨hx.1.trans hz.1,hz.2⟩) hp he ht'
  have hn : B.A x y^2 ≲ₐ B.A x y := by
    rw [sq]
    exact (same _).mul_bound hA.2.2.weak
  exact hg.take (ht.weak.trans (hn.mul_right _)) (same _)

lemma remove (hs : B.EndpointEstimate)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (hi : B.l x = i₀) (hj : B.l y = i₀) (hd : i₀ ∉ D)
    (hp : p ∈ Icc x y) (hq : q ∈ Icc x y) (hb : B.Retained D Q₀ p q)
    (hg : B.ξ ≪ₐ B.speed x^2*Q₀ y)
    (h : Side (B.Y i₀) (fun t => B.σ*Q₀ t) x y) :
    B.Y i₀ y ≲ₐ B.σ*Q₀ y := by
  have hxy := hp.1.trans hp.2
  have h₁ := left_mem_Icc.mpr hxy
  have h₂ := right_mem_Icc.mpr hxy
  have ha {z : ι} (hz : z ∈ Icc x y) := W.reg.outside hp hq (hb.2.2 _ hd) hz
  rw [speed,hi] at hg
  have ht := hg.trans ((sq_mono (ha h₁)).mul_right _)
  have hA : 0 < B.A x y := by
    refine (W.reg.mass _ _ hxy).1.lt_of_ne ?_
    intro he
    rw [← he,zero_pow (by decide : 2 ≠ 0),zero_mul] at ht
    exact W.reg.pos.ne' ht.weak.zero
  have he := W.control hx hy hp hb.1.1 ht
  have hh : B.ξ ≲ₐ B.A x y*Q₀ y := by
    rw [sq] at ht
    exact ht.weak.trans (((same _).mul_bound (W.reg.mass _ _ hxy).2.2.weak).mul_right _)
  have hu (t) (ht : t ∈ Icc x y) := W.size_le hy (x := t) ⟨hx.1.trans ht.1,ht.2⟩
  refine hs i₀ x y (Q₀ y) hxy hA (W.posQ hy) ht hu he
    (W.reg.zbound hi (hu _ h₁) hh (ha h₁) (he _ h₁))
    (W.reg.zbound hj (hu _ h₂) hh (ha h₂) (he _ h₂)) (h.raise ?_)
  intro t ht
  have h₃ := Icc_subset_Icc hx.1 hy.2 ht
  exact (below (W.posQ h₃).le (W.inc h₃ hy ht.2)).mul_left _

lemma exceptional (hs : B.EndpointEstimate)
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b)
    (h₁ : B.Retained D Q₀ x y) (h₂ : B.Retained D Q₀ p q)
    (hx : u ≤ x) (hy : y ≤ p) (hq : q ≤ v)
    (hd : ∀ i, Side (B.Y i) (fun z => B.σ*Q₀ z) u v) :
    B.Modest D Q₀ q v := by
  obtain ⟨_,hxy,_⟩ := h₁.1.visit B.E
  obtain ⟨_,hpq,_⟩ := h₂.1.visit B.E
  have hxp := (hxy.1.trans hxy.2).trans hy
  have hpq := hpq.1.trans hpq.2
  intro t ht hD
  have htt : t ∈ Icc a b := ⟨hu.1.trans (hx.trans (hxp.trans (hpq.trans ht.1))),
    ht.2.trans hv.2⟩
  have hm := W.marked t htt hD
  obtain ⟨z,hz,he,hg⟩ := W.reg.tiny_at h₁.1 (H := Q₀ t)
    (fun r hr => W.size_le htt
      ⟨hu.1.trans (hx.trans hr.1),hr.2.trans (hy.trans (hpq.trans ht.1))⟩) hm
  have huz := hx.trans hz.1
  have hzp := hz.2.trans hy
  exact W.remove hs ⟨hu.1.trans huz,(hzp.trans hpq).trans (hq.trans hv.2)⟩ htt
    he rfl hD ⟨hzp,hpq.trans ht.1⟩ ⟨hzp.trans hpq,ht.1⟩ h₂ hg
    ((hd _).subset huz ht.2)

theorem modest [Fintype κ] (hs : B.EndpointEstimate) (hn : 0 < n) (hd : B.SideEstimate n)
    (hb : Blocks (Icc a b) (n^Fintype.card κ*(m+2)) (B.Retained D Q₀)) :
    ∃ u ∈ Icc a b, ∃ v ∈ Icc a b, u ≤ v ∧ B.Modest D Q₀ u v ∧
      Blocks (Icc u v) m (B.Retained D Q₀) := by
  classical
  have hh := hd a b Q₀ W.le W.inc W.front W.tiny (fun _ hx => W.price hx)
  have hr := Hits.all_letters (Finset.univ : Finset κ).toList hn hh
    (fun _ _ _ _ _ ha hb h => h.subset ha hb)
  rw [Finset.length_toList,Finset.card_univ] at hr
  obtain ⟨u,hu,v,hv,_,he,Y,hy,hy'⟩ := hb.hit (by omega : 0 < m+2) hr
  have h₀ : 0 < m+2 := by omega
  have h₁ : 1 < m+2 := by omega
  have ht := W.exceptional hs hu hv (hy' 0 h₀) (hy' 1 h₁)
    (hy _ h₀).1.1 (Y.gap _ _ one_pos h₁) (hy _ h₁).2.2 (fun i => he i (by simp))
  refine ⟨Y.b 1,Icc_subset_Icc hu.1 hv.2 (hy _ h₁).2,v,hv,(hy _ h₁).2.2,ht,
    Y.portion 2 m (by omega),?_,fun _ _ => hy' _ (by omega)⟩
  intro j hj
  have hj' : 2+j < m+2 := by omega
  have ha := Y.gap 1 (2+j) (by omega) hj'
  exact ⟨⟨ha,(hy _ hj').1.2⟩,⟨ha.trans (Y.le _ hj'),(hy _ hj').2.2⟩⟩

end Window
end Tape
end IntervalChain
end STLC3
