/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ShiftSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame

variable {α : Type*} {l : Filter α}

variable {K : Base l} {t z w : α → ℝ}

/-- Each distance to a centre over the base has a scale in that base. -/
def Immediate (K : Base l) (t : α → ℝ) :=
  ∀ ⦃c⦄, K.known c → ∃ (s : α → ℝ) (b : ℝ), K.known s ∧ (∀ᶠ x in l, 0 < s x) ∧
    b ≠ 0 ∧ Tendsto (fun x => (t x - c x)/s x) l (𝓝 b)

/-- An affine coordinate over the base, infinitesimal along the filter. -/
def Window (K : Base l) (t z : α → ℝ) :=
  Tendsto z l (𝓝 0) ∧ ∃ c s, K.known c ∧ K.known s ∧ (∀ᶠ x in l, 0 < s x) ∧
    ∀ᶠ x in l, t x = c x + s x * z x

lemma Immediate.start (h : Immediate K t) : ∃ z, Window K t z := by
  obtain ⟨s,b,hs,hp,_,ht⟩ := h (K.const 0)
  refine ⟨fun x => (t x - 0)/s x - b,?_,_,s,K.mul hs (K.const b),hs,hp,?_⟩
  · simpa only [sub_self] using ht.sub (tendsto_const_nhds (x := b))
  filter_upwards [hp] with x hx
  field_simp
  ring

namespace Window

lemma immediate (h : Window K t z) (ht : Immediate K t) : Immediate K z := by
  obtain ⟨_,a,r,ha,hr,hp,he⟩ := h
  intro c hc
  obtain ⟨s,b,hs,hq,hb,hs'⟩ := ht (K.add ha (K.mul hr hc))
  refine ⟨_,b,K.div hs hr,(hp.and hq).mono fun _ hx => div_pos hx.2 hx.1,hb,hs'.congr' ?_⟩
  filter_upwards [hp,hq,he] with x hx hy hz
  rw [hz]
  field_simp
  ring

lemma change (h : Window K t z) {c s : α → ℝ} {b : ℝ} (hc : K.known c) (hs : K.known s)
    (hp : ∀ᶠ x in l, 0 < s x) (ht : Tendsto (fun x => (z x-c x)/s x) l (𝓝 b)) :
    Window K t (fun x => (z x-c x)/s x - b) := by
  obtain ⟨_,a,r,ha,hr,hq,he⟩ := h
  refine ⟨?_,_,_,K.add ha (K.mul hr (K.add hc (K.mul hs (K.const b)))),K.mul hr hs,
    (hp.and hq).mono fun _ hx => mul_pos hx.2 hx.1,?_⟩
  · simpa only [sub_self] using ht.sub (tendsto_const_nhds (x := b))
  filter_upwards [hp,he] with x hx hy
  rw [hy]
  field_simp
  ring

lemma linear {c s : α → ℝ} (hz : Tendsto z l (𝓝 0)) (hw : Tendsto w l (𝓝 0))
    (hc : K.known c) (hs : K.known s) (hb : ∀ᶠ x in l, |s x| ≤ 1)
    (he : ∀ᶠ x in l, z x = c x + s x * w x) : Form K w z := by
  obtain ⟨a,ha⟩ := K.limit hs hb
  have ht : Tendsto c l (𝓝 0) := by
    have h := hz.sub (ha.mul hw)
    rw [mul_zero,sub_zero] at h
    exact h.congr' (he.mono fun _ hx => by rw [hx,add_sub_cancel_right])
  exact ((Form.scalar hw hc ht).add ((Form.scalar hw hs ha).mul (Form.coord K hw))).congr (he.mono fun _ hx => hx.symm)

lemma refine (hz : Window K t z) (hw : Window K t w) : Form K w z ∨ Form K z w := by
  obtain ⟨hz,a,r,ha,hr,hp,he⟩ := hz
  obtain ⟨hw,b,s,hb,hs,hq,hf⟩ := hw
  rcases K.dichotomy hs hr with h|h
  · left
    refine linear hz hw (K.div (K.sub hb ha) hr) (K.div hs hr) ?_ ?_
    · filter_upwards [hp,hq,h] with x hx hy hh
      rwa [abs_of_pos (div_pos hy hx),div_le_one hx]
    filter_upwards [hp,he,hf] with x hx hy hh
    rw [div_mul_eq_mul_div,← add_div,eq_div_iff hx.ne']
    linear_combination hh - hy
  right
  refine linear hw hz (K.div (K.sub ha hb) hs) (K.div hr hs) ?_ ?_
  · filter_upwards [hp,hq,h] with x hx hy hh
    rw [abs_of_pos (div_pos hx hy),div_le_one hy]
    exact hh.le
  filter_upwards [hq,he,hf] with x hx hy hh
  rw [div_mul_eq_mul_div,← add_div,eq_div_iff hx.ne']
  linear_combination hy - hh

end Window

def Immediate.atlas (h : Immediate K t) : Atlas K {z // Window K t z} ℝ where
  start := ⟨_,h.start.choose_spec⟩
  chart := Subtype.val
  small i := i.property.1
  refine i j := by
    rcases i.property.refine j.property with he|he
    · exact ⟨j,he,Form.coord K j.property.1⟩
    exact ⟨i,Form.coord K i.property.1,he⟩

end Tame
end STLC3
