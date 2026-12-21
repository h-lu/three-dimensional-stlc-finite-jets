/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SingleScale
import Mathlib.Tactic.FieldSimp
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

namespace Term

lemma unit (h : NewScale K t) (hf : (Pair.atlas K t).Expr f) {r : ℝ} (hr : r ≠ 0)
    (ht : Tendsto f l (𝓝 r)) : Term K t 0 f :=
  ⟨_,_,Weight.base h.1 (K.const 1) (Eventually.of_forall fun _ => one_pos),hf,⟨_,hr,ht⟩,
    Eventually.of_forall fun _ => (one_mul _).symm⟩

lemma neg (h : NewScale K t) (hf : Term K t p f) : Term K t p (fun x => -f x) := by
  have hc := unit h ((Pair.atlas K t).const (-1:ℝ)) (by norm_num : (-1:ℝ) ≠ 0)
    tendsto_const_nhds
  simpa using hc.mul hf

lemma absorb (h : NewScale K t) (hf : Term K t p f) (hg : Term K t q g)
    (ht : Tendsto (fun x => g x/f x) l (𝓝 0)) : Term K t p (fun x => f x-g x) := by
  have he := ((hg.div hf).factor h).expr ht
  have hl := (tendsto_const_nhds (x := (1:ℝ))).sub ht
  rw [sub_zero] at hl
  have hu := unit h (((Pair.atlas K t).const 1).sub he) one_ne_zero hl
  have hh := hf.mul hu
  rw [add_zero] at hh
  refine hh.congr ?_
  filter_upwards [hf.ne] with x hx
  rw [mul_sub,mul_one,mul_div_cancel₀ _ hx]

lemma diff (h : NewScale K t) (hf : Term K t p f) (hg : Term K t q g) (hp : p ≠ q) :
    Term K t p (fun x => f x - g x) ∨ Term K t q (fun x => f x - g x) := by
  rcases hf.compare h hg hp with ht|ht
  · exact Or.inr (((hg.absorb h hf ht).neg h).congr
      (Eventually.of_forall fun _ => neg_sub _ _))
  exact Or.inl (hf.absorb h hg ht)

lemma add (h : NewScale K t) (hf : Term K t p f) (hg : Term K t q g) (hp : p ≠ q) :
    h.scale.Factor (fun x => f x + g x) := by
  rcases hf.diff h (hg.neg h) hp with hh|hh <;> simpa using hh.factor h

end Term

lemma NewScale.cases_factor (h : NewScale K t) (hf : h.scale.Factor f) :
    (∀ᶠ x in l, f x = 0) ∨ ∃ p, Term K t p f := by
  rcases hf with he|⟨m,u,⟨p,hp⟩,hu,hc,he⟩
  · exact Or.inl he
  exact Or.inr ⟨p,m,u,hp,hu,hc,he⟩

end Tame
end STLC3
