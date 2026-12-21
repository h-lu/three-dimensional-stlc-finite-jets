/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.EndpointFront
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame

variable {m : ℕ} {X : System m} {F : Frame} {R : ℝ} {S U : ℝ → Set State}

theorem Ray.no_positive_cost (ho : F.Oriented X) (hX : X.drift 0 = 0) (hf : ¬X.PowerBall)
    (hR : 0 ≤ R) {g : ℝ → ℝ} (hg : Radius.one.known g) {C : ℝ} (hc : 0 < C)
    (hh : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < g s ∧ ∀ ε : ℝ, 0 < ε →
      ∃ τ d, X.Compensated F.Z R τ d ε ∧ g s ≤ d ∧ τ+d ≤ C*s) : False := by
  have ht : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have ht : ∀ᶠ s in 𝓝[>] (0:ℝ), ‖g s‖ ≤ C*s := by
      filter_upwards [hh] with s hs
      obtain ⟨τ,d,hr,hl,hu⟩ := hs.2 1 one_pos
      rw [Real.norm_of_nonneg hs.1.le]
      linarith [hr.1]
    apply squeeze_zero_norm' ht
    simpa using (show ContinuousAt (fun t => C*t) (0:ℝ) by fun_prop).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨n,hn,u,hu,_,he⟩ := Radius.root_analytic hg ht
  have hm := (Radius.powers hn).eventually hh
  obtain ⟨k,hk⟩ := Param.power_floor hu ((hm.and he).mono fun _ hx => hx.1.1.trans_eq hx.2)
  refine no_roundtrip ho hX hf hR (k := k) (C := C) ?_
  filter_upwards [hm,he,hk,Ioo_mem_nhdsGT one_pos] with s hs he' hk' hp ε hε
  obtain ⟨τ,d,hr,hg',hu'⟩ := hs.2 ε hε
  exact ⟨τ,d,hr,(hk'.trans_eq he'.symm).trans hg',hu'.trans
    (mul_le_mul_of_nonneg_left (pow_le_of_le_one hp.1.le hp.2.le hn.ne') hc.le)⟩

namespace Front

lemma choose_pair (h : Fibres S) (h' : Fibres U) {P : State × State → Prop} (hp : Rel P)
    (hh : ∃ᶠ t in 𝓝[>] (0:ℝ), ∃ x ∈ S t, ∃ y ∈ U t, P (x,y)) :
    ∃ q : ℝ → State × State, Radius.one.Tuple q ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), (q t).1 ∈ S t ∧ (q t).2 ∈ U t ∧ P (q t) := by
  obtain ⟨A,hA,ha⟩ := h
  obtain ⟨B,hB,hb⟩ := h'
  have t := Func.fst (E := ℝ) (F := State × State)
  have z := Func.snd (E := ℝ) (F := State × State)
  have ht := (hA.comp (t.prod (Func.fst.comp z))).and
    ((hB.comp (t.prod (Func.snd.comp z))).and (hp.comp z))
  obtain ⟨q,hq,he⟩ := ht.select Radius.regular.point
    ((hh.and_eventually (ha.and hb)).mono fun t h => by
      obtain ⟨⟨x,hx,y,hy,hp⟩,h₁,h₂⟩ := h
      exact ⟨(x,y),(h₁ _).mp hx,(h₂ _).mp hy,hp⟩)
  refine ⟨q,hq,?_⟩
  filter_upwards [he,ha,hb] with t he ha hb
  exact ⟨(ha _).mpr he.1,(hb _).mpr he.2.1,he.2.2⟩

end Front
end System
end STLC3
