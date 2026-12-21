/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MaxContact
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


variable {m k n : ℕ} {X : System m} {P L : Axis} {i j : Label m} {v : State}

namespace System.Orbits
variable {R : X.Orbits P} {p : X.Opposite P} {G : Curve P} {c : State}

lemma MaxContact.moving_estimate (h : R.MaxContact p k) (hp : R.PairSigns L)
    (hg : Leading (k+1) (fun x => G.q x - (R.G p.i).q x) c)
    (hc : ∀ i, X.speed P i ≠ 0 → ∀ v, R.Coeff p k i v →
      0 < L (X.speed P i • ((k+1:ℝ) • (v-c))))
    (hi : X.speed P i ≠ 0) : G.Estimate L (Curve.moment k) (X.vertex i) := by
  have hv : AnalyticAt ℝ (X.vertex i) 0 := X.velocity_analytic _
  by_cases ht : ∃ u, R.Coeff p k i u
  · obtain ⟨u,hu⟩ := ht
    have hd := Curve.diff_add hu (Curve.diff_swap hg)
    rw [← sub_eq_add_neg] at hd
    have hs := Sided.of_even (h.even hp) (hc i hi u hu)
    exact Curve.estimate_strict hv (R.b_moving hi hd) le_rfl hs.1 hs.2
  · have hne : ¬(R.G i).q =ᶠ[𝓝 0] G.q := by
      intro he
      exact ht ⟨_,Curve.diff_add (Curve.coincident he _) hg⟩
    obtain ⟨n,u,hu,hd⟩ := Curve.diff_first hne
    have hn : n < k := by
      by_contra! hn
      obtain ⟨v,hv'⟩ := hd.lower (Nat.succ_le_succ hn)
      exact ht ⟨_,Curve.diff_add hv' hg⟩
    have ha := hg.mono (Nat.succ_lt_succ hn)
    have hb := Curve.diff_add ha (show Leading (n+1)
      (fun x => (R.G p.i).q x - (R.G p.j).q x) 0 from h.agree hn)
    rw [zero_add] at hb
    have hs := hp.lower (p := p) hi ha hb hd hu
    exact Curve.estimate_strict hv (R.b_moving hi hd) hn.le hs.1 hs.2

lemma MaxContact.slow_estimate (h : R.MaxContact p k) (hs : R.SlowSigns p L)
    (hg : Leading (k+1) (fun x => G.q x - (R.G p.i).q x) c)
    (hi : X.speed P i = 0) : G.Estimate L (Curve.moment k) (X.vertex i) := by
  have hv : AnalyticAt ℝ (X.vertex i) 0 := X.velocity_analytic _
  have hd := Curve.b_same hg hv hi
  by_cases hz : Leading k ((R.G p.i).b (X.vertex i)) 0
  · apply Curve.estimate_small hv hi
    simpa using hd.add hz
  have hn : ¬∀ᶠ x in 𝓝 (0:ℝ), (R.G p.i).b (X.vertex i) x = 0 :=
    fun he => hz ((Leading.zero k).congr (EventuallyEq.symm he))
  obtain ⟨e,u,hu,he⟩ := Leading.exists_of_nonzero ((R.G p.i).b_analytic hv) hn
  have he' : e ≤ k := le_of_not_gt fun hh => hz (he.mono hh)
  have ht := hs i hi e u (h.agree he') he hu
  have hd' : Leading e (fun x => G.b (X.vertex i) x - (R.G p.i).b (X.vertex i) x) 0 := by
    rcases he'.eq_or_lt with rfl|h'
    · exact hd
    · exact hd.mono h'
  apply Curve.estimate_strict hv _ he' ht.1 ht.2
  simpa using hd'.add he

theorem MaxContact.not_stlc (h : R.MaxContact p k) (ht : X.Pointed P) : ¬X.STLC := by
  obtain ⟨L,hp,hs⟩ := R.signs p ht
  obtain ⟨G,c,hg,hc⟩ := h.shift hp
  apply G.obstruction (L := L) (Curve.moment_analytic k) (Curve.moment_zero k)
  intro i
  by_cases hi : X.speed P i = 0
  · exact h.slow_estimate hs hg hi
  · exact h.moving_estimate hp hg hc hi

/-- Full contact dichotomy in Appendix A. It includes the case where
all slow fields are tangent to the same curve as the moving fields. -/
theorem not_pointed (R : X.Orbits P) (p₀ : X.Opposite P) (hst : X.STLC) : ¬X.Pointed P := by
  intro ht
  by_cases h : ∃ p : X.Opposite P, (R.G p.i).q =ᶠ[𝓝 0] (R.G p.j).q
  · obtain ⟨p,he⟩ := h
    exact infinite_contact (p := p) ht he hst
  · obtain ⟨p,k,hp⟩ := maximum (R := R) p₀ (fun p he => h ⟨p,he⟩)
    exact hp.not_stlc ht hst

end System.Orbits
end STLC3
