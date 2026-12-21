/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PowerAtlas

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame

variable {α : Type*} {l : Filter α}

variable {K : Base l} {t a b m n : α → ℝ} {p q : ℚ}

variable {f g u v : α → ℝ}

def NewScale.scale (h : NewScale K t) : Scale (Pair.atlas K t) where
  monomial m := ∃ q, Weight K t q m
  one := ⟨0,Weight.base h.1 (K.const 1) (Eventually.of_forall fun _ => one_pos)⟩
  pos := by rintro _ ⟨_,hw⟩; exact hw.pos
  mul := by rintro _ _ ⟨_,hw⟩ ⟨_,hv⟩; exact ⟨_,hw.mul hv⟩
  inv := by rintro _ ⟨_,hw⟩; exact ⟨_,hw.inv⟩
  root := by rintro _ d _ ⟨_,hw⟩; exact ⟨_,hw.root d⟩
  limit := by rintro _ ⟨_,hw⟩; exact h.limit hw
  bounded := by
    rintro a b ⟨p,hp⟩ ht
    by_cases he : p = 0
    · subst p
      exact (Pair.atlas K t).scalar hp.known ht
    rcases h.extreme hp he with h₀|h₀
    · exact Pair.small_expr hp he h₀
    let := K.proper
    exact (not_tendsto_atTop_of_tendsto_nhds ht h₀).elim
  congr := by rintro _ _ ⟨_,hw⟩ he; exact ⟨_,hw.congr he⟩

def Term (K : Base l) (t : α → ℝ) (q : ℚ) (f : α → ℝ) :=
  ∃ m u : α → ℝ, Weight K t q m ∧ (Pair.atlas K t).Expr u ∧
    (∃ c : ℝ, c ≠ 0 ∧ Tendsto u l (𝓝 c)) ∧ ∀ᶠ x in l, f x = m x * u x

namespace Term

lemma factor (h : NewScale K t) (hf : Term K t p f) : h.scale.Factor f := by
  obtain ⟨m,u,hm,hu,hc,he⟩ := hf
  exact Or.inr ⟨m,u,⟨p,hm⟩,hu,hc,he⟩

lemma ne (hf : Term K t p f) : ∀ᶠ x in l, f x ≠ 0 := by
  obtain ⟨m,u,hm,_,⟨_,hc,ht⟩,he⟩ := hf
  filter_upwards [hm.pos,ht.eventually_ne hc,he] with x hx hy hz
  rw [hz]
  exact mul_ne_zero hx.ne' hy

lemma congr (hf : Term K t p f) (he : f =ᶠ[l] g) : Term K t p g := by
  obtain ⟨m,u,hm,hu,hc,hf⟩ := hf
  exact ⟨m,u,hm,hu,hc,(he.and hf).mono fun _ hx => hx.1.symm.trans hx.2⟩

lemma weight (hw : Weight K t p f) : Term K t p f :=
  ⟨f,_,hw,(Pair.atlas K t).const 1,⟨_,one_ne_zero,tendsto_const_nhds⟩,
    Eventually.of_forall fun _ => (mul_one _).symm⟩

lemma base (h : NewScale K t) (hf : K.known f) :
    (∀ᶠ x in l, f x = 0) ∨ Term K t 0 f := by
  rcases K.sign hf with he|he|he
  · exact Or.inl he
  · exact Or.inr ⟨_,_,Weight.base h.1 (K.neg hf) (he.mono fun _ hx => neg_pos.mpr hx),
      (Pair.atlas K t).const (-1:ℝ),⟨_,by norm_num,tendsto_const_nhds⟩,
      Eventually.of_forall fun _ => by simp⟩
  exact Or.inr (weight (Weight.base h.1 hf he))

lemma mul (hf : Term K t p f) (hg : Term K t q g) : Term K t (p+q) (fun x => f x*g x) := by
  obtain ⟨m,u,hm,hu,⟨a,ha,ht⟩,he⟩ := hf
  obtain ⟨n,v,hn,hv,⟨b,hb,hs⟩,hf⟩ := hg
  refine ⟨_,_,hm.mul hn,hu.mul hv,⟨_,mul_ne_zero ha hb,ht.mul hs⟩,?_⟩
  filter_upwards [he,hf] with x hx hy
  rw [hx,hy,mul_mul_mul_comm]

lemma pow (hf : Term K t p f) (n : ℕ) : Term K t (p*n) (fun x => f x^n) := by
  obtain ⟨m,u,hm,hu,⟨a,ha,ht⟩,he⟩ := hf
  exact ⟨_,_,hm.pow n,hu.pow n,⟨_,pow_ne_zero _ ha,ht.pow n⟩,
    he.mono fun _ hx => by simp only [hx,mul_pow]⟩

lemma div (hf : Term K t p f) (hg : Term K t q g) : Term K t (p-q) (fun x => f x/g x) := by
  obtain ⟨m,u,hm,hu,⟨a,ha,ht⟩,he⟩ := hf
  obtain ⟨n,v,hn,hv,⟨b,hb,hs⟩,hf⟩ := hg
  refine ⟨_,_,hm.div hn,hu.mul (hv.inv hs hb),
    ⟨_,mul_ne_zero ha (inv_ne_zero hb),ht.mul (hs.inv₀ hb)⟩,?_⟩
  filter_upwards [he,hf] with x hx hy
  rw [hx,hy,← div_eq_mul_inv,mul_div_mul_comm]

lemma compare (h : NewScale K t) (hf : Term K t p f) (hg : Term K t q g) (hp : p ≠ q) :
    Tendsto (fun x => f x / g x) l (𝓝 0) ∨ Tendsto (fun x => g x / f x) l (𝓝 0) := by
  obtain ⟨m,u,hm,_,⟨a,ha,ht⟩,he⟩ := hf
  obtain ⟨n,v,hn,_,⟨b,hb,hs⟩,hf⟩ := hg
  rcases h.ratio hm hn hp with hz|hz
  · left
    have hl := hz.mul (ht.div hs hb)
    rw [zero_mul] at hl
    apply hl.congr'
    filter_upwards [he,hf] with x hx hy
    rw [hx,hy,mul_div_mul_comm,Pi.div_apply]
  right
  have hl := hz.mul (hs.div ht ha)
  rw [zero_mul] at hl
  apply hl.congr'
  filter_upwards [he,hf] with x hx hy
  rw [hx,hy,mul_div_mul_comm,Pi.div_apply]

end Term

lemma NewScale.factor_base (h : NewScale K t) (hf : K.known f) : h.scale.Factor f :=
  (Term.base h hf).elim Or.inl fun hh => hh.factor h

end Tame
end STLC3
