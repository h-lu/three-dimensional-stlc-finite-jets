/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.BracketSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
variable {κ : Type} {E V W : Field} {x y : State} {d k : ℕ} {s t : ℝ}

open AnalyticGerm

lemma generators {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [IsNoetherian R M] (g : ℕ → M) :
    ∃ d : ℕ, ∃ c : Fin (d+1) → R, g (d+1) = ∑ j, c j • g j.val := by
  classical
  obtain ⟨s,hs,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (range g)).mp
    (IsNoetherian.noetherian (R := R) _)
  choose k hk using fun x : s => hs x.property
  obtain ⟨n,hn⟩ := Finite.bddAbove_range k
  have hm : g (n+1) ∈ Submodule.span R (range fun i : Fin (n+1) => g i.val) := by
    have hi : g (n+1) ∈ Submodule.span R (range g) :=
      Submodule.subset_span (mem_range_self _)
    rw [he] at hi
    refine Submodule.span_mono ?_ hi
    intro x hx
    let j : s := ⟨x,hx⟩
    exact ⟨⟨k j,Nat.lt_succ_of_le (hn (mem_range_self j))⟩,hk j⟩
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hm
  exact ⟨n,c,hc.symm⟩

theorem vector_truncate [Finite κ] (V : ℕ → κ → Field)
    (h : ∀ k i, AnalyticAt ℝ (V k i) 0) :
    ∃ (d : ℕ) (c : Fin (d+1) → State → ℝ), (∀ j, AnalyticAt ℝ (c j) 0) ∧
      ∀ᶠ x in 𝓝 (0:State), ∀ i, V (d+1) i x = ∑ j, c j x • V j.val i x := by
  let := noetherian State
  let L (j : Fin 3) : State →L[ℝ] ℝ := PiLp.proj 2 (fun _ => ℝ) j
  have ha (k : ℕ) (i : κ) (j : Fin 3) : AnalyticAt ℝ (fun x => L j (V k i x)) 0 :=
    ((L j).analyticAt _).comp (h k i)
  let g (k : ℕ) : κ → Fin 3 → A State := fun i j => mk (ha k i j)
  obtain ⟨d,c,hc⟩ := generators (R := A State) g
  have hh (i : κ) (j : Fin 3) :
      ∀ᶠ x in 𝓝 (0:State), L j (V (d+1) i x) = ∑ k, rep (c k) x * L j (V k.val i x) := by
    have ht := congrFun (congrFun hc i) j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at ht
    apply (mk_eq (hf := ha _ _ _) (hg := Finset.analyticAt_fun_sum Finset.univ
      (fun k _ => (analytic (c k)).fun_mul (ha k.val i j)))).mp
    rw [mk_sum (fun k => (analytic (c k)).fun_mul (ha k.val i j))]
    refine ht.trans (Finset.sum_congr rfl ?_)
    intro k _
    change c k * g k.val i j = mk (analytic (c k)) * g k.val i j
    rw [mk_rep]
  refine ⟨d,fun i => rep (c i),fun _ => analytic _,eventually_all.mpr fun i => ?_⟩
  filter_upwards [eventually_all.mpr (hh i)] with x hx
  ext j
  change L j _ = L j _
  rw [map_sum]
  simpa only [map_smul,smul_eq_mul] using hx j

def Closure (E V : Field) (d : ℕ) (c : Fin (d+1) → State → ℝ) (x : State) :=
  ad E V (d+3) x = ∑ j, c j x • ad E V (j.val+2) x

/-- A single cutoff works before choosing a word, reference field,
scale, or ordered pair. The finite module includes all pairs at once. -/
theorem common_order [Finite κ] (V : κ → Field) (h : ∀ i, AnalyticAt ℝ (V i) 0) :
    ∃ (d : ℕ) (c : Fin (d+1) → State → ℝ), (∀ j, AnalyticAt ℝ (c j) 0) ∧
      ∀ᶠ x in 𝓝 (0:State), ∀ i j, Closure (V i) (V j) d c x := by
  obtain ⟨d,c,hc,he⟩ := vector_truncate (κ := κ × κ)
    (fun k j => ad (V j.1) (V j.2) (k+2)) (fun k j => ad_analytic (h j.1) (h j.2) _)
  exact ⟨d,c,hc,he.mono fun _ hx i j => hx (i,j)⟩

end Transport
end STLC3
