/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.NewScale

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame

variable {α : Type*} {l : Filter α}

variable {K : Base l} {t a b m n : α → ℝ} {p q : ℚ}

/-- One side of a pair of small coordinates. Zero allows the absence of
any small monomial on that side. -/
def Side (K : Base l) (t : α → ℝ) (p : ℚ) (a : α → ℝ) :=
  Tendsto a l (𝓝 0) ∧ ((∀ᶠ x in l, a x = 0) ∨ Weight K t p a)

namespace Side

lemma zero (K : Base l) (t : α → ℝ) (p : ℚ) : Side K t p (fun _ => 0) :=
  ⟨tendsto_const_nhds,Or.inl (Eventually.of_forall fun _ => rfl)⟩

lemma root (h : Side K t p a) {k : ℕ} (hk : 0 < k) :
    ∃ b, Side K t (p/(k:ℚ)) b ∧ ∀ᶠ x in l, b x^k = a x := by
  rcases h with ⟨ht,h|h⟩
  · exact ⟨_,zero _ _ _,h.mono fun _ hx => by simp [hx,hk.ne']⟩
  · have he : 0 < (k:ℝ)⁻¹ := by positivity
    refine ⟨_,⟨?_,Or.inr (h.root k)⟩,h.pos.mono fun _ hx =>
      Real.rpow_inv_natCast_pow hx.le hk.ne'⟩
    simpa only [Real.zero_rpow he.ne'] using ht.rpow_const (p := (k:ℝ)⁻¹) (Or.inr he.le)

lemma form (ha : Weight K t p a) (hb : Weight K t p b) (ht : Tendsto b l (𝓝 0))
    (he : ∀ᶠ x in l, a x / b x ≤ 1) : Form K b a := by
  have hh := ha.quotient hb
  obtain ⟨c,hc⟩ := K.limit hh (C := 1) (he.and (ha.div hb).pos |>.mono fun _ hx => by
    rw [abs_of_pos hx.2]; exact hx.1)
  exact ((Form.scalar ht hh hc).mul (Form.coord K ht)).congr
    (hb.pos.mono fun _ hx => div_mul_cancel₀ _ hx.ne')

lemma merge (ha : Side K t p a) (hb : Side K t p b) :
    ∃ u, Side K t p u ∧ Form K u a ∧ Form K u b := by
  rcases ha.2 with h₀|ha'
  · exact ⟨b,hb,(Form.const K hb.1 0).congr (h₀.mono fun _ hx => hx.symm),Form.coord K hb.1⟩
  rcases hb.2 with h₀|hb'
  · exact ⟨a,ha,Form.coord K ha.1,(Form.const K ha.1 0).congr (h₀.mono fun _ hx => hx.symm)⟩
  rcases K.dichotomy (ha'.quotient hb') (K.const 1) with h|h
  · exact ⟨b,hb,form ha' hb' hb.1 h,Form.coord K hb.1⟩
  refine ⟨a,ha,Form.coord K ha.1,form hb' ha' ha.1 ?_⟩
  filter_upwards [ha'.pos,hb'.pos,h] with x hx hy hz
  rw [one_lt_div hy] at hz
  exact (div_le_one hx).mpr hz.le

lemma combine {d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (ha : Side K t (p/d) a) (hb : Side K t (p/e) b) :
    ∃ u, Side K t (p/((d*e:ℕ):ℚ)) u ∧ Form K u a ∧ Form K u b := by
  obtain ⟨a',ha',hg⟩ := ha.root he
  obtain ⟨b',hb',hh⟩ := hb.root hd
  rw [div_div] at ha' hb'
  rw [mul_comm (e:ℚ)] at hb'
  rw [Nat.cast_mul]
  obtain ⟨u,hu,hs,ht⟩ := ha'.merge hb'
  exact ⟨u,hu,(hs.pow e).congr hg,(ht.pow d).congr hh⟩

end Side
end Tame
end STLC3
