/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FilterScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame

variable {α : Type*} {l : Filter α}

variable {K : Base l} {I : Type*} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {A : Atlas K I V} {f g m n u v : α → ℝ}

namespace Scale

variable {S : Scale A}

lemma Factor.expr {c : ℝ} (h : S.Factor f) (hf : Tendsto f l (𝓝 c)) : A.Expr f := by
  rcases h with h|⟨m,u,hm,hu,⟨a,ha,ht⟩,h⟩
  · exact (A.const (0:ℝ)).congr (EventuallyEq.symm h)
  have ht' : Tendsto m l (𝓝 (c/a)) := by
    apply (hf.div ht ha).congr'
    filter_upwards [h,ht.eventually_ne ha] with x hx hn
    rw [Pi.div_apply,hx,mul_div_cancel_right₀ _ hn]
  exact ((S.bounded hm ht').mul hu).congr (EventuallyEq.symm h)

lemma Factor.root {d : ℕ} (h : S.Factor f) (hd : 0 < d) (hp : ∀ᶠ x in l, 0 < f x) :
    S.Factor (fun x => f x ^ (d:ℝ)⁻¹) := by
  let := K.proper
  rcases h with h|⟨m,u,hm,hu,⟨a,ha,ht⟩,h⟩
  · obtain ⟨_,h₁,h₂⟩ := (hp.and h).exists
    exact (h₁.ne h₂.symm).elim
  have hu' : ∀ᶠ x in l, 0 < u x := by
    filter_upwards [hp,h,S.pos hm] with x hx he hn
    rw [he] at hx
    exact pos_of_mul_pos_right hx hn.le
  have ha' : 0 < a := lt_of_le_of_ne (le_of_tendsto_of_tendsto
    tendsto_const_nhds ht (hu'.mono fun _ h => h.le)) ha.symm
  refine Or.inr ⟨_,_,S.root hd hm,hu.rpow ht ha' (d:ℝ)⁻¹,⟨_,(Real.rpow_pos_of_pos ha' _).ne',
    (Real.continuousAt_rpow_const _ _ (Or.inl ha)).tendsto.comp ht⟩,?_⟩
  filter_upwards [h,S.pos hm,hu'] with x he hm' hx
  rw [he,Real.mul_rpow hm'.le hx.le]

lemma Normal.add_aux (h : S.Normal) (hm : S.monomial m) (hu : A.Expr u)
    (hv : A.Expr v) (hr : A.Expr (fun x => n x / m x)) :
    S.Factor (fun x => m x * u x + n x * v x) := by
  apply ((Factor.monomial hm).mul (h (hu.add (hr.mul hv)))).congr
  filter_upwards [S.pos hm] with x hx
  rw [mul_add,← mul_assoc,mul_div_cancel₀ _ hx.ne']

lemma Normal.add (h : S.Normal) (hf : S.Factor f) (hg : S.Factor g) :
    S.Factor (fun x => f x + g x) := by
  have hf₀ := hf
  rcases hf with he|⟨m,u,hm,hu,_,he⟩
  · exact hg.congr (he.mono fun _ hx => by simp [hx])
  rcases hg with hh|⟨n,v,hn,hv,_,hh⟩
  · exact hf₀.congr (hh.mono fun _ hx => by simp [hx])
  rcases S.ratio hm hn with hr|hr
  · exact (h.add_aux hn hv hu hr).congr ((he.and hh).mono fun _ hx => by
      simp [hx,add_comm])
  exact (h.add_aux hm hu hv hr).congr ((he.and hh).mono fun _ hx => by simp [hx])

def Normal.extension (h : S.Normal) : Base l where
  proper := K.proper
  known := S.Factor
  congr := Factor.congr
  const _ := h (A.const _)
  add := h.add
  mul := Factor.mul
  inv := Factor.inv
  root hd hf hp := hf.root hd hp
  analytic hp ht hf := h ((Atlas.Expr.pi (fun i => (hp i).expr
    ((continuous_apply i).continuousAt.tendsto.comp ht))).bind ht hf)
  sign := Factor.sign

end Scale
end Tame
end STLC3
