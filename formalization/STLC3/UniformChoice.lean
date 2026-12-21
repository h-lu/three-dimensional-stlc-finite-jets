/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.AnalyticTests
public import STLC3.FibreEnds
public import STLC3.FreeCenter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame
open Radius Preparation
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : ℝ × E → Prop} {R : (ℝ × E) × ℝ → Prop}


/-- A test point where every successful constant up to 1/s, when
doubled, works for every admissible point in the same fibre. -/
def Critical (P : ℝ × E → Prop) (R : (ℝ × E) × ℝ → Prop) (z : ℝ × E) :=
  P z ∧ ∀ c : ℝ, 1 ≤ c → c ≤ 1/z.1 → R (z,c) → ∀ y, P (z.1,y) → R ((z.1,y),2*c)

lemma critical_rel (hp : Rel P) (hr : Rel R) : Rel (Critical P R) := by
  have ha : Rel (fun z : ((ℝ × E) × ℝ) × E =>
      P (z.1.1.1,z.2) → R ((z.1.1.1,z.2),2*z.1.2)) := by
    have ht : Func (fun z : ((ℝ × E) × ℝ) × E => (z.1.1.1,z.2)) :=
      ((Func.fst.comp Func.fst).comp Func.fst).prod Func.snd
    exact (hp.comp ht).imp (hr.comp (ht.prod ((Func.const 2).mul (Func.snd.comp Func.fst))))
  have hb : Rel (fun z : (ℝ × E) × ℝ =>
      1 ≤ z.2 → z.2 ≤ 1/z.1.1 → R z → ∀ y, P (z.1.1,y) → R ((z.1.1,y),2*z.2)) :=
    ((Func.const 1).le Func.snd).imp
      ((Func.snd.le ((Func.const 1).div (Func.fst.comp Func.fst))).imp (hr.imp ha.univ))
  exact hp.and hb.univ

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] [NormedAddCommGroup E] in
lemma critical_exists {s : ℝ} (hn : ∃ x, P (s,x))
    (hm : ∀ x, P (s,x) → ∀ a b, 1 ≤ a → a ≤ b → R ((s,x),a) → R ((s,x),b)) :
    ∃ x, Critical P R (s,x) := by
  let B := {d : ℝ | 1 ≤ d ∧ d ≤ 2*(1/s) ∧ ∃ y, P (s,y) ∧ ¬R ((s,y),d)}
  by_cases hb : B.Nonempty
  · have hu : BddAbove B := ⟨_,fun _ h => h.2.1⟩
    obtain ⟨a,ha⟩ := id hb
    have hs : 1 ≤ sSup B := ha.1.trans (le_csSup hu ha)
    obtain ⟨d,⟨hd,_,y,hy,hy'⟩,he⟩ := exists_lt_of_lt_csSup hb
      (show sSup B/2 < sSup B by linarith)
    refine ⟨y,hy,?_⟩
    intro c hc hc' hr z hz
    have ht : d < c := lt_of_not_ge fun h => hy' (hm y hy c d hc h hr)
    by_contra hn'
    have hk : 2*c ∈ B := ⟨by linarith,by dsimp at hc'; linarith,z,hz,hn'⟩
    linarith [le_csSup hu hk]
  obtain ⟨x,hx⟩ := hn
  refine ⟨x,hx,?_⟩
  intro c hc hc' _ z hz
  by_contra hh
  exact hb ⟨2*c,by linarith,by dsimp at hc'; linarith,z,hz,hh⟩

/-- The same real constant works on the entire fibre, even when
the constants obtained on individual definable selections differ. -/
theorem uniform_choice (hp : Rel P) (hr : Rel R)
    (hm : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x, P (s,x) →
      ∀ a b, 1 ≤ a → a ≤ b → R ((s,x),a) → R ((s,x),b))
    (h : ∀ f : ℝ → E, one.Tuple f → (∀ᶠ s in 𝓝[>] (0:ℝ), P (s,f s)) →
      ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ s in tiny, R ((s,f s),C)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x, P (s,x) → R ((s,x),C) := by
  by_cases hn : ∃ᶠ s in 𝓝[>] (0:ℝ), ∃ x, P (s,x)
  · have he : ∃ᶠ s in 𝓝[>] (0:ℝ), ∃ x, Critical P R (s,x) :=
      (hn.and_eventually hm).mono fun _ hs => critical_exists hs.1 hs.2
    obtain ⟨f,hf,hc⟩ := (critical_rel hp hr).select regular.point he
    obtain ⟨C,hC,hf'⟩ := h f hf (hc.mono fun _ ht => ht.1)
    have hx := (hr one ((regular.point.prod hf).prod (one.tuple_const C))).holds tiny_le hf'
    refine ⟨2*C,by linarith,?_⟩
    have h₀ : 0 < C := by linarith
    filter_upwards [hc,hx,self_mem_nhdsWithin,
      (eventually_lt_nhds (one_div_pos.mpr h₀)).filter_mono nhdsWithin_le_nhds]
      with s hs hxs hsp hsc
    have hpos : 0 < s := hsp
    exact hs.2 C hC ((le_div_iff₀ hpos).mpr (by
      rw [mul_comm]; exact ((lt_div_iff₀ h₀).mp hsc).le)) hxs
  refine ⟨1,le_rfl,?_⟩
  filter_upwards [not_frequently.mp hn] with s hs
  exact fun x hx => (hs ⟨x,hx⟩).elim

end Tame
end STLC3
