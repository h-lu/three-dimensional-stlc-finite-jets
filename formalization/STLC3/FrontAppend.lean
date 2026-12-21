/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FrontComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame

variable {m : ℕ} {X : System m} {F : Frame} {R : ℝ} {S U : ℝ → Set State}

namespace Front

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : ℝ × E → Prop} {f : E × State → State} {L : State →L[ℝ] ℝ}

def image (S : ℝ → Set State) (P : ℝ × E → Prop) (f : E × State → State)
    (t : ℝ) : Set State := {b | ∃ z : E × State, z.2 ∈ S t ∧ P (t,z.1) ∧ f z = b}

lemma tame_image (h : Fibres S) (hp : Rel P)
    (hf : AnalyticAt ℝ f 0) {B : ℝ} (hb : 0 < B)
    (hs : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z : E × State, z.2 ∈ S t → P (t,z.1) → ‖z‖ ≤ B*t) :
    Fibres (image S P f) := by
  obtain ⟨A,hA,ha⟩ := h
  obtain ⟨g,hg,he⟩ := analytic_germ hf
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff_ball.mp he
  have w := Func.fst (E := ℝ × State) (F := E × State)
  have z := Func.snd (E := ℝ × State) (F := E × State)
  have t := Func.fst.comp w
  have hh' := (hA.comp (t.prod (Func.snd.comp z))).and
    ((hp.comp (t.prod (Func.fst.comp z))).and ((hg.comp z).eq (Func.snd.comp w)))
  refine ⟨_,hh'.ex,?_⟩
  filter_upwards [ha,hs,Ioo_mem_nhdsGT (div_pos hr hb)] with T ha hs ht a
  apply exists_congr
  intro z
  have heq (hx : z.2 ∈ S T) (hy : P (T,z.1)) : f z = g z :=
    hh z (by rw [mem_ball,dist_zero_right]; exact
      (hs z hx hy).trans_lt ((mul_comm _ _).trans_lt ((lt_div_iff₀ hb).mp ht.2)))
  constructor
  · rintro ⟨hx,hy,hz⟩
    exact ⟨(ha _).mp hx,hy,(heq hx hy).symm.trans hz⟩
  rintro ⟨hx,hy,hz⟩
  have hx' := (ha _).mpr hx
  exact ⟨hx',hy,(heq hx' hy).trans hz⟩

theorem append (h : X.Front L R S) (hp : Rel P) (hf : AnalyticAt ℝ f 0) (hf₀ : f 0 = 0)
    {D : ℝ} (hd : 0 < D)
    (hb : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ w, P (t,w) → ‖w‖ ≤ D*t)
    (hr : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z : E × State, z.2 ∈ S t → P (t,z.1) →
      ∃ τ d, X.Route L R z.2 (f z) τ d 0 ∧ τ+d ≤ D*t) :
    X.Front L R (image S P f) := by
  obtain ⟨C,hc,hs⟩ := h.budget
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z : E × State, z.2 ∈ S t → P (t,z.1) →
      ‖z‖ ≤ (C+D)*t := by
    filter_upwards [hs,hb,self_mem_nhdsWithin] with t ht ht' hpos z hx hy
    change 0 < t at hpos
    rw [Prod.norm_def,add_mul]
    exact max_le ((ht' z.1 hy).trans (le_add_of_nonneg_left (mul_pos hc hpos).le))
      ((ht _ hx).1.trans (le_add_of_nonneg_right (mul_pos hd hpos).le))
  obtain ⟨K,hk,hh⟩ := linear_at_zero hf hf₀
  obtain ⟨r,hr',he⟩ := Metric.eventually_nhds_iff_ball.mp hh
  refine ⟨tame_image h.tame hp hf (add_pos hc hd) ht,(K+1)*(C+D),by positivity,?_⟩
  filter_upwards [hs,ht,hr,Ioo_mem_nhdsGT (div_pos hr' (add_pos hc hd))]
    with t hs ht hr hpos a ha
  obtain ⟨z,hx,hy,rfl⟩ := ha
  have hn := ht z hx hy
  have hpos' := mul_pos (add_pos hc hd) hpos.1
  have hlim := he z (by
    rw [mem_ball,dist_zero_right]
    exact hn.trans_lt ((mul_comm _ _).trans_lt ((lt_div_iff₀ (add_pos hc hd)).mp hpos.2)))
  refine ⟨?_,?_⟩
  · exact hlim.trans ((mul_le_mul_of_nonneg_left hn hk.le).trans (by linarith only [hpos']))
  intro ε hε
  obtain ⟨s,d,hs',hsd⟩ := (hs _ hx).2 ε hε
  obtain ⟨u,e,hu,hu'⟩ := hr z hx hy
  exact ⟨s+u,d+e,by simpa using hs'.join hu,
    by linarith only [hsd,hu',mul_pos hk hpos']⟩

end Front
end System
end STLC3
