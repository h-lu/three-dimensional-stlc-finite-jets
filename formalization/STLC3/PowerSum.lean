/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PowerTerm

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
variable {ι : Type} [Fintype ι] {e : ι → ℚ} {w : ι → α → ℝ}

lemma dominant (h : NewScale K t) (he : Function.Injective e)
    (hw : ∀ i, (∀ᶠ x in l, w i x = 0) ∨ Term K t (e i) (w i)) :
    (∀ᶠ x in l, ∀ i, w i x = 0) ∨ ∃ j, Term K t (e j) (w j) ∧
      ∀ i, i ≠ j → Tendsto (fun x => w i x / w j x) l (𝓝 0) := by
  let := K.proper
  by_cases hh : ∀ i, ∀ᶠ x in l, w i x = 0
  · exact Or.inl (eventually_all.mpr hh)
  obtain ⟨k,hk⟩ := not_forall.mp hh
  let : Nonempty ι := ⟨k⟩
  let U := Ultrafilter.of l
  have hu : (U : Filter α) ≤ l := Ultrafilter.of_le _
  have hmax : ∀ᶠ x in U, ∃ j, ∀ i, |w i x| ≤ |w j x| := by
    apply Eventually.of_forall
    intro x
    obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ
      (fun i => |w i x|) Finset.univ_nonempty
    exact ⟨j,fun i => hj _ (Finset.mem_univ _)⟩
  obtain ⟨j,hj⟩ := Ultrafilter.eventually_exists_iff.mp hmax
  have hj' : Term K t (e j) (w j) := by
    refine (hw j).resolve_left ?_
    intro h₀
    obtain ⟨x,hx,hx',hx''⟩ := (hj.and ((h₀.and ((hw k).resolve_left hk).ne).filter_mono hu)).exists
    exact hx'' (by simpa [hx'] using hx k)
  refine Or.inr ⟨j,hj',?_⟩
  intro i hi
  rcases hw i with hz|hh
  · exact tendsto_const_nhds.congr' (hz.mono fun _ hx => by simp [hx])
  rcases hh.compare h hj' (he.ne hi) with ht|ht
  · exact ht
  have hl := ht.abs.eventually_lt_const (by simp : |(0:ℝ)| < 1)
  obtain ⟨x,hx,hx',hx''⟩ := (hj.and ((hl.and hh.ne).filter_mono hu)).exists
  change |w j x / w i x| < 1 at hx'
  rw [abs_div,div_lt_one (abs_pos.mpr hx'')] at hx'
  exact (hx'.not_ge (hx i)).elim

theorem sum (h : NewScale K t) (he : Function.Injective e)
    (hw : ∀ i, (∀ᶠ x in l, w i x = 0) ∨ Term K t (e i) (w i)) :
    h.scale.Factor (fun x => ∑ i, w i x) := by
  classical
  rcases h.dominant he hw with h₀|⟨j,hj,hh⟩
  · exact Or.inl (h₀.mono fun _ hx => by simp [hx])
  let r := fun i x => w i x / w j x
  have ht (i : ι) : Tendsto (r i) l (𝓝 (if i = j then 1 else 0)) := by
    split
    · subst i
      exact tendsto_const_nhds.congr' (hj.ne.mono fun _ hx => (div_self hx).symm)
    exact hh i ‹_›
  have hs : Tendsto (fun x => ∑ i, r i x) l (𝓝 1) := by
    simpa using tendsto_finsetSum Finset.univ (fun i _ => ht i)
  have hf (i : ι) : h.scale.Factor (w i) :=
    (hw i).elim Or.inl fun hi => hi.factor h
  have hr := Atlas.Expr.sum Finset.univ (f := r)
    (fun i => ((hf i).div (hj.factor h)).expr (ht i))
  refine ((hj.factor h).mul (Scale.Factor.unit _ hr one_ne_zero hs)).congr ?_
  filter_upwards [hj.ne] with x hx
  unfold r
  rw [← Finset.sum_div,mul_div_cancel₀ _ hx]

end NewScale
end Tame
end STLC3
