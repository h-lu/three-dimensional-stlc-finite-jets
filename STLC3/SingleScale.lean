/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PowerSum

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame

variable {α : Type*} {l : Filter α}

variable {K : Base l} {t a b m n : α → ℝ} {p q : ℚ}

variable {f g u v : α → ℝ}

open Polynomial Sturm Companion

lemma Form.zero {z : α → ℝ} (hf : Form K z f) (hz : ∀ᶠ x in l, z x = 0) : K.known f := by
  obtain ⟨_,P,_,_,_,p,a,F,hp,ht,hf,he⟩ := hf
  have h₀ : Tendsto (fun _ : α => (0:ℝ)) l (𝓝 0) := tendsto_const_nhds
  apply K.congr ((hp.prod (K.tuple_const 0)).call (ht.prodMk_nhds h₀) hf)
  filter_upwards [he,hz] with x hx hy
  rw [hx,hy]

namespace NewScale

lemma polynomial (h : NewScale K t) (hf : Term K t p f) (hp : p ≠ 0)
    {d : ℕ} {c : α → Coeff d} (hc : ∀ i, K.known (fun x => c x i)) :
    h.scale.Factor (fun x => poly (c x) (f x)) := by
  let e := fun i : Fin (d+1) => p * (i.val:ℚ)
  let w := fun (i : Fin (d+1)) x => (monicPoly (c x)).coeff i * (f x)^i.val
  have he : Function.Injective e := by
    intro i j hij
    apply Fin.ext
    exact_mod_cast mul_left_cancel₀ hp hij
  have hw (i) : (∀ᶠ x in l, w i x = 0) ∨ Term K t (e i) (w i) := by
    rcases Term.base h (known_monic hc i) with hz|ht
    · exact Or.inl (hz.mono fun _ hx => by simp [w,hx])
    right
    simpa only [zero_add] using ht.mul (hf.pow i.val)
  apply (h.sum he hw).congr
  apply Eventually.of_forall
  intro x
  dsimp only [w]
  rw [← monic_eval,Fin.sum_univ_eq_sum_range
    (fun i => (monicPoly (c x)).coeff i * f x^i)]
  conv => rhs; rw [(monicPoly (c x)).as_sum_range_C_mul_X_pow' (by simp : _ < d+1)]
  simp only [eval_finsetSum,eval_mul,eval_pow,eval_C,eval_X]

theorem single (h : NewScale K t) {z : α → ℝ} (hz : Term K t p z) (hp : p ≠ 0)
    (hf : Form K z f) : h.scale.Factor f := by
  rcases hf.prepared with h₀|⟨d,c,m,u,hc,hm,hu,⟨r,hr,ht⟩,he⟩
  · exact Or.inl h₀
  obtain ⟨i,hi⟩ := (hz.factor h).expr hf.1
  have hu' : (Pair.atlas K t).Expr u := ⟨i,hu.subst hi⟩
  exact (((h.factor_base hm).mul (Scale.Factor.unit _ hu' hr ht)).mul
    (h.polynomial hz hp hc)).congr (he.mono fun _ hx => hx.symm)

end NewScale
end Tame
end STLC3
