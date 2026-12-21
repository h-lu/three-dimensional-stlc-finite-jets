/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.InfiniteContact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


variable {m k n : ℕ} {X : System m} {P L : Axis} {i j : Label m} {v : State}

namespace System.Orbits
variable {R : X.Orbits P} {p : X.Opposite P}

structure MaxContact (R : X.Orbits P) (p : X.Opposite P) (k : ℕ) : Prop where
  reached : ∃ v, Leading (k+1) (R.gap p) v
  upper : ∀ q, ¬Leading (k+1) (R.gap q) 0

theorem maximum (p₀ : X.Opposite P)
    (h : ∀ p : X.Opposite P, ¬(R.G p.i).q =ᶠ[𝓝 0] (R.G p.j).q) :
    ∃ p k, R.MaxContact p k := by
  classical
  let _ := Fintype.ofFinite (X.Opposite P)
  choose d v hv he using fun p => Curve.diff_first (h p)
  obtain ⟨p,_,hp⟩ := Finset.exists_max_image Finset.univ d ⟨p₀,Finset.mem_univ _⟩
  refine ⟨p,d p,⟨v p,he p⟩,?_⟩
  intro q hq
  have hd : d q + 1 ≤ d p + 1 := Nat.succ_le_succ (hp q (Finset.mem_univ _))
  have hh : Leading (d q+1) (R.gap q) 0 := by
    rcases hd.eq_or_lt with hh|hh
    · rwa [hh]
    · exact hq.mono hh
  exact hv q ((he q).unique hh)

def Coeff (R : X.Orbits P) (p : X.Opposite P) (k : ℕ) (i : Label m) (v : State) :=
  Leading (k+1) (fun x => (R.G i).q x - (R.G p.i).q x) v

def coeffSet (R : X.Orbits P) (p : X.Opposite P) (k : ℕ) (s : ℝ → Prop) : Set State :=
  {v | ∃ i, s (X.speed P i) ∧ R.Coeff p k i v}

lemma coeff_finite (R : X.Orbits P) (p : X.Opposite P) (k : ℕ) (s : ℝ → Prop) :
    (R.coeffSet p k s).Finite := by
  let A := fun i : Label m => {v | R.Coeff p k i v}
  have h (i) : (A i).Subsingleton := fun _ hu _ hv =>
    Leading.unique hu hv
  exact (Set.finite_iUnion (fun i => (h i).finite)).subset fun _ ⟨i,_,hi⟩ => mem_iUnion.mpr ⟨i,hi⟩

lemma Coeff.transverse (h : R.Coeff p k i v) : P v = 0 := Curve.transversal h

lemma Coeff.diff {w : State} (h : R.Coeff p k i v) (h' : R.Coeff p k j w) :
    Leading (k+1) (fun x => (R.G i).q x - (R.G j).q x) (v-w) := by
  rw [sub_eq_add_neg]
  exact Curve.diff_add h (Curve.diff_swap h')

lemma MaxContact.positive (h : R.MaxContact p k) (hp : R.PairSigns L)
    {u v : State} (hu : u ∈ R.coeffSet p k (0 < ·)) (hv : v ∈ R.coeffSet p k (· < 0)) :
    L v < L u := by
  obtain ⟨i,hi,hi'⟩ := hu
  obtain ⟨j,hj,hj'⟩ := hv
  let q : X.Opposite P := ⟨i,j,hi,hj⟩
  have hd : Leading (k+1) (R.gap q) (u-v) := hi'.diff hj'
  have hn : u-v ≠ 0 := fun he => h.upper q (he ▸ hd)
  have hs := (hp q k _ hd hn).1
  rwa [map_sub, sub_pos] at hs

lemma MaxContact.even (h : R.MaxContact p k) (hp : R.PairSigns L) : Even k := by
  obtain ⟨v,hv⟩ := h.reached
  exact (hp p k v hv (fun he => h.upper p (he ▸ hv))).even

/-- Strictly between all opposite top coefficients. Choosing the midpoint
in state space keeps the shift in ker P without any extension theorem. -/
theorem MaxContact.between (h : R.MaxContact p k) (hp : R.PairSigns L) :
    ∃ c : State, P c = 0 ∧
      (∀ u ∈ R.coeffSet p k (0 < ·), L c < L u) ∧
      (∀ v ∈ R.coeffSet p k (· < 0), L v < L c) := by
  have ha := R.coeff_finite p k (0 < ·)
  have hb := R.coeff_finite p k (· < 0)
  have h₁ : (R.coeffSet p k (0 < ·)).Nonempty :=
    ⟨0,p.i,p.pos,Curve.coincident (EventuallyEq.refl _ _) _⟩
  obtain ⟨z,hz⟩ := h.reached
  have h₂ : (R.coeffSet p k (· < 0)).Nonempty :=
    ⟨-z,p.j,p.neg,Curve.diff_swap hz⟩
  obtain ⟨u,hu,hmin⟩ := Finset.exists_min_image _ L (ha.toFinset_nonempty.mpr h₁)
  obtain ⟨v,hv,hmax⟩ := Finset.exists_max_image _ L (hb.toFinset_nonempty.mpr h₂)
  have hu' := ha.mem_toFinset.mp hu
  have hv' := hb.mem_toFinset.mp hv
  have hlt := h.positive hp hu' hv'
  have hPu : P u = 0 := by obtain ⟨_,_,hh⟩ := hu'; exact hh.transverse
  have hPv : P v = 0 := by obtain ⟨_,_,hh⟩ := hv'; exact hh.transverse
  refine ⟨(1/2:ℝ) • (u+v),by simp [hPu,hPv],?_,?_⟩
  · intro w hw
    rw [map_smul,map_add,smul_eq_mul]
    linarith [hmin w (ha.mem_toFinset.mpr hw)]
  · intro w hw
    rw [map_smul,map_add,smul_eq_mul]
    linarith [hmax w (hb.mem_toFinset.mpr hw)]


/-- Order k is background information for a contact of order k+1. -/
lemma MaxContact.agree (h : R.MaxContact p k) {e : ℕ} (he : e ≤ k) :
    Leading e (R.gap p) 0 := by
  obtain ⟨_,hh⟩ := h.reached
  exact hh.mono (Nat.lt_succ_of_le he)

lemma MaxContact.shift (h : R.MaxContact p k) (hp : R.PairSigns L) :
    ∃ (G : Curve P) (c : State), Leading (k+1) (fun x => G.q x - (R.G p.i).q x) c ∧
      ∀ i, X.speed P i ≠ 0 → ∀ v, R.Coeff p k i v →
        0 < L (X.speed P i • ((k+1:ℝ) • (v-c))) := by
  obtain ⟨c,hc,hpos,hneg⟩ := h.between hp
  let H := R.G p.i
  let G : Curve P :=
    { q := fun x => H.q x + x^(k+1) • c
      zero := by simp [H.zero]
      analytic := H.analytic.fun_add ((analyticAt_id.fun_pow _).fun_smul analyticAt_const)
      hit := by
        filter_upwards [H.hit] with x hx
        simp [hx,hc] }
  refine ⟨G,c,⟨fun _ => c,analyticAt_const,rfl,?_⟩,?_⟩
  · exact Eventually.of_forall (fun x => add_sub_cancel_left _ _)
  · intro i hi v hv
    rw [map_smul,map_smul,map_sub,smul_eq_mul,smul_eq_mul]
    rcases lt_or_gt_of_ne hi with hn|hn
    · exact mul_pos_of_neg_of_neg hn (mul_neg_of_pos_of_neg (by positivity)
        (sub_neg.mpr (hneg v ⟨i,hn,hv⟩)))
    · exact mul_pos hn (mul_pos (by positivity) (sub_pos.mpr (hpos v ⟨i,hn,hv⟩)))

end System.Orbits
end STLC3
