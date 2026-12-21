/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PairDivision
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame

variable {α : Type*} {l : Filter α}

variable {K : Base l} {t a b m n : α → ℝ} {p q : ℚ}

variable {f g u v : α → ℝ}

namespace NewScale

lemma recover (h : NewScale K t) (ha : Weight K t p a) (hb : Weight K t q b)
    (hp : p ≠ q) (hf : h.scale.Factor f) (hg : h.scale.Factor g)
    (hn : h.scale.Factor (fun x => (f x + a x*g x)*(f x - b x*g x))) :
    h.scale.Factor (fun x => f x + a x * g x) := by
  rcases h.cases_factor hg with hz|⟨r,hr⟩
  · exact hf.congr (hz.mono fun _ hx => by simp [hx])
  have ht := (Term.weight ha).mul hr
  rcases h.cases_factor hf with hz|⟨s,hs⟩
  · exact (ht.factor h).congr (hz.mono fun _ hx => by simp [hx])
  by_cases he : s = p+r
  · have hd : s ≠ q+r := by rw [he]; exact fun h => hp (add_right_cancel h)
    have hq := (Term.weight hb).mul hr
    rcases hs.diff h hq hd with hh|hh <;>
      exact (hn.div (hh.factor h)).congr (hh.ne.mono fun _ hx => mul_div_cancel_right₀ _ hx)
  exact hs.add h ht he

lemma two (h : NewScale K t) (ha : Weight K t p a) (hb : Weight K t q b)
    (hp : p ≠ q) (hp' : p ≠ 0) (hq' : q ≠ 0) (hw : K.known (fun x => a x*b x))
    (hf : Form K (fun x => (a x,b x)) f) : h.scale.Factor f := by
  have hs : ∀ ⦃u⦄, Form K (fun x => a x-b x) u → h.scale.Factor u := by
    intro u hu
    rcases (Term.weight ha).diff h (Term.weight hb) hp with ht|ht
    · exact h.single ht hp' hu
    exact h.single ht hq' hu
  have hl : Tendsto (fun x => a x*b x) l (𝓝 0) := by
    have ht : Tendsto a l (𝓝 0) := hf.1.fst_nhds
    have ht' : Tendsto b l (𝓝 0) := hf.1.snd_nhds
    simpa using ht.mul ht'
  obtain ⟨A,B,hA,hB,he⟩ := hf.quadratic hw
  have hd := Form.coord K hA.1
  have hn := ((hA.pow 2).add ((hd.mul hA).mul hB)).sub ((Form.scalar hA.1 hw hl).mul (hB.pow 2))
  refine (h.recover ha hb hp (hs hA) (hs hB) ((hs hn).congr ?_)).congr
    (he.mono fun _ hx => hx.symm)
  exact Eventually.of_forall fun _ => by ring

lemma side (h : NewScale K t) (ha : Side K t p a) (hp : p ≠ 0) (hf : Form K a f) :
    h.scale.Factor f := by
  rcases ha.2 with he|he
  · exact h.factor_base (hf.zero he)
  exact h.single (Term.weight he) hp hf

theorem normal (h : NewScale K t) : h.scale.Normal := by
  rintro f ⟨i,hf⟩
  have hd := i.hd
  have hp : 0 < 1/(i.d:ℚ) := by positivity
  have hq : -1/(i.d:ℚ) < 0 := by rw [neg_div]; exact neg_neg_of_pos hp
  rcases i.left.2 with he|ha
  · exact h.side i.right hq.ne (hf.subst
      (((Form.const K i.right.1 0).congr (he.mono fun _ hx => hx.symm)).prod
        (Form.coord K i.right.1)))
  rcases i.right.2 with he|hb
  · exact h.side i.left hp.ne' (hf.subst ((Form.coord K i.left.1).prod
      ((Form.const K i.left.1 0).congr (he.mono fun _ hx => hx.symm))))
  have hw := ha.mul hb
  rw [neg_div,add_neg_cancel] at hw
  exact h.two ha hb (hq.trans hp).ne' hp.ne' hq.ne hw.known hf

theorem extend (h : NewScale K t) : ∃ L : Base l, L.Contains K ∧ L.known t :=
  ⟨Scale.Normal.extension h.normal,fun _ hf => h.factor_base hf,
    (Term.weight (Weight.self K h.1)).factor h⟩

end NewScale
end Tame
end STLC3
