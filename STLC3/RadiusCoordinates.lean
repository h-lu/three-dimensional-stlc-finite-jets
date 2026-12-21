/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SmallRadius

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame

variable {α : Type*} {l : Filter α}

namespace Radius

variable {K : Base l}

open RayHeight

variable {m : α × ℝ → ℝ} {p : ℚ}

lemma weight (h : Weight (lifted K) Prod.snd p m) :
    ∃ a, K.known a ∧ (∀ᶠ x in l, 0 < a x) ∧
      ∀ᶠ z in near l, m z = a z.1 * z.2 ^ (p:ℝ) := by
  obtain ⟨_,b,hb,hp,he⟩ := h
  obtain ⟨a,ha,hh⟩ := scalar hb
  refine ⟨a,ha,?_,?_⟩
  · filter_upwards [eventually_curry_iff.mp (hp.and hh)] with x hx
    obtain ⟨r,hr,hr'⟩ := hx.exists
    exact hr.trans_eq hr'
  filter_upwards [he,hh] with z hz hz'
  rw [hz,hz']

variable (i : Pair (lifted K) (Prod.snd : α × ℝ → ℝ))

lemma left : ∃ a, K.known a ∧ ∀ᶠ z in near l, i.s z = a z.1 * root i.d z.2 := by
  rcases i.left.2 with h|h
  · exact ⟨_,K.const 0,h.mono fun _ hx => by simp [hx]⟩
  obtain ⟨a,ha,_,hh⟩ := weight h
  exact ⟨a,ha,hh.mono fun _ hx => by simpa [root] using hx⟩

lemma right : ∀ᶠ z in near l, i.u z = 0 := by
  rcases i.right.2 with h|h
  · exact h
  obtain ⟨a,_,ha,he⟩ := weight h
  have hh := i.right.1.eventually_lt_const (by exact one_pos : (0:ℝ) < 1)
  let := K.proper
  obtain ⟨x,hx,hx'⟩ := (ha.and (eventually_curry_iff.mp (he.and hh))).exists
  have ht := (root_near i.hd).inv_tendsto_nhdsGT_zero.const_mul_atTop hx
  obtain ⟨r,⟨hr,hr'⟩,hr'',hr₀⟩ := (hx'.and ((ht.eventually (eventually_ge_atTop 1)).and
    eventually_mem_nhdsWithin)).exists
  change 0 < r at hr₀
  change 1 ≤ a x * (r ^ (i.d:ℝ)⁻¹)⁻¹ at hr''
  rw [hr] at hr'
  simp only [Rat.cast_inv,Rat.cast_neg,Rat.cast_natCast,neg_div,one_div,
    Real.rpow_neg hr₀.le] at hr'
  exact (hr'.not_ge hr'').elim

lemma chart : ∃ a, K.known a ∧
    ∀ᶠ z in near l, i.chart z = (a z.1 * root i.d z.2,0) := by
  obtain ⟨a,ha,hs⟩ := left i
  exact ⟨a,ha,(hs.and (right i)).mono fun _ hx => Prod.ext hx.1 hx.2⟩

end Radius
end Tame
end STLC3
