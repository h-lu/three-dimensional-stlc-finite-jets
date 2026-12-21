/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.NarrowChain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame RayHeight

variable {m : ℕ} {X : System m} {F : Frame} {i j : Label m}
variable {x y z a b t : ℝ} {p q u v w : State}

namespace Cut
variable {V W : Field}

open Tame.Radius
variable {L B : Axis} {f g : ℝ → ℝ} {s r θ ε δ η γ c d : ℝ} {n k l : ℕ}

variable {α C : ℝ} {P : State → ℝ → Prop} {u' v' : ℝ → ℝ} {p' q' : ℝ → State}

variable {β A B' u v ρ w' : ℝ}

variable {rev : Bool} {G : ℝ → ℝ} {N : ℕ} {j' : ℕ} {r' : ℝ → State}

variable {z' : ℕ → ℝ → State} {w : State} {H : ℕ → ℝ}


variable {west : Bool}

/-- The Boolean is true on the negative transverse side. -/
def Wide (L : Axis) (p : ℝ → State) (west : Bool) (c : ℝ) :=
  ∀ᶠ y in 𝓝[>] (0:ℝ), c*y < turn west (L (p y))

lemma wide_of_not_level (hp : one.Tuple p') (h : ¬Level L p' 1 0) :
    ∃ west : Bool, ∃ c : ℝ, 0 < c ∧ Wide L p' west c := by
  by_contra! he
  have hh (u : ℝ) (hu : 0 < u) :
      ∀ᶠ y in 𝓝[>] (0:ℝ), -u*y ≤ L (p' y) ∧ L (p' y) ≤ u*y := by
    have hk := one.mul (one.const u) identity
    have h₁ := (one.dichotomy (hp L) hk).resolve_right (he false u hu)
    have h₂ := (one.dichotomy (one.neg (hp L)) hk).resolve_right (he true u hu)
    filter_upwards [h₁,h₂] with y h₁ h₂
    exact ⟨by simpa only [neg_mul,id_eq] using neg_le.mp h₂,h₁⟩
  apply h
  apply Rate.one_iff.mpr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hh _ (half_pos hε),self_mem_nhdsWithin] with y hh hy
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hy,div_lt_iff₀ hy]
  rw [neg_mul] at hh
  exact (abs_le.mpr hh).trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) hy)

lemma Wide.not_level (h : Wide L p' west c) (hc : 0 < c) : ¬Level L p' 1 0 := by
  intro he
  have ht := (Rate.one_iff.mp (show Rate _ _ _ from he)).abs
  rw [abs_zero] at ht
  obtain ⟨y,hh,hv,hy⟩ := (h.and ((ht.eventually_lt_const hc).and eventually_mem_nhdsWithin)).exists
  rw [abs_div,abs_of_pos hy,div_lt_iff₀ hy] at hv
  have he : turn west (L (p' y)) ≤ |L (p' y)| := by
    cases west
    · exact le_abs_self _
    exact neg_le_abs _
  exact hh.not_ge (he.trans hv.le)

lemma Wide.positive (h : Wide L q' false c) (hc : 0 < c) (hp : Level L p' 1 0) :
    (∀ᶠ y in 𝓝[>] (0:ℝ), L (p' y) < L (q' y)) ∧ Extent L p' q' 1 0 c := by
  have hh (u : ℝ) (hu : 0 < u) : ∀ᶠ y in 𝓝[>] (0:ℝ), L (p' y) < u*y := by
    filter_upwards [(Rate.one_iff.mp (show Rate _ _ _ from hp)).eventually_lt_const hu,
      self_mem_nhdsWithin] with y hy hr
    exact (div_lt_iff₀ hr).mp hy
  constructor
  · exact ((hh _ hc).and h).mono fun _ hh => hh.1.trans hh.2
  intro u v hu hv
  filter_upwards [hh _ hu,h,self_mem_nhdsWithin] with y he hh hy x hx
  simp only [Inside,mem_Ioo,Real.rpow_one] at hx
  exact Icc_subset_uIcc ⟨(he.trans hx.1).le,
    (hx.2.trans ((mul_lt_mul_of_pos_right hv hy).trans hh)).le⟩

lemma Wide.negative (h : Wide L q' true c) (hc : 0 < c) (hp : Level L p' 1 0) :
    (∀ᶠ y in 𝓝[>] (0:ℝ), L (q' y) < L (p' y)) ∧ Extent L p' q' 1 (-c) 0 := by
  have hh (u : ℝ) (hu : u < 0) : ∀ᶠ y in 𝓝[>] (0:ℝ), u*y < L (p' y) := by
    filter_upwards [(Rate.one_iff.mp (show Rate _ _ _ from hp)).eventually_const_lt hu,
      self_mem_nhdsWithin] with y hy hr
    exact (lt_div_iff₀ hr).mp hy
  have hv : ∀ᶠ y in 𝓝[>] (0:ℝ), L (q' y) < -c*y := by
    filter_upwards [h] with y hy
    change c*y < - L (q' y) at hy
    linarith only [hy]
  constructor
  · exact (hv.and (hh _ (neg_lt_zero.mpr hc))).mono fun _ hh => hh.1.trans hh.2
  intro u v hu hv'
  filter_upwards [hh _ hv',hv,self_mem_nhdsWithin] with y he hh hy x hx
  simp only [Inside,mem_Ioo,Real.rpow_one] at hx
  rw [uIcc_comm]
  exact Icc_subset_uIcc ⟨((hh.trans (mul_lt_mul_of_pos_right hu hy)).trans hx.1).le,
    (hx.2.trans he).le⟩

def Departure (X : System m) (F : Frame) (a : ℝ)
    (P : State → ℝ → Prop) (t : ℝ) (k n : ℕ) (rev west : Bool) :=
  ∃ i : Label m, ∃ c : ℝ, 0 < c ∧
    0 < turn west (turn rev (X.speed (T F a) i)) ∧
    Sweep X F a i P t k n 1 (if west then -c else 0) (if west then 0 else c)

lemma Edge.departure (h : Edge X (T F a) P t k n rev G p' q') (hp : Node p') (hq : Node q')
    (ht : Tangent F a id p') (hG : ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < G y)
    (hc : 0 < c) (hw : Wide (T F a) q' west c) :
    Departure X F a P t k n rev west := by
  rcases h with hs|⟨i,hi⟩
  · exact (hw.not_level hc (Level.at_one ((hs.distance ht hG).1.tangent ht))).elim
  refine ⟨i,c,hc,?_⟩
  cases west
  · obtain ⟨he,hq'⟩ := hw.positive hc (Level.at_one ht)
    exact ⟨hi.rising hp hq he,hi.sweep rfl hp.small hq.small ht hp.known hq'⟩
  obtain ⟨he,hq'⟩ := hw.negative hc (Level.at_one ht)
  exact ⟨neg_pos.mpr (hi.falling hp hq he),hi.sweep rfl hp.small hq.small ht hp.known hq'⟩



lemma Departure.not_arrival (h : Departure X F a P t k n false west)
    (hl : 0 < l) (hs : NoSweep X F a P t (l+1) k n) :
    ¬ Departure X F a P t k n true west := by
  rintro ⟨j,d,hd,hj,hv⟩
  obtain ⟨i,c,hc,hi,hu⟩ := h
  have hl' : (1:ℝ) < ((l+1 : ℕ):ℝ) := by exact_mod_cast Nat.succ_lt_succ hl
  cases west
  · have ho : Transit.Opposed X (T F a) i j := .inr ⟨hi,neg_pos.mp hj⟩
    have hw : Window (l+1) 1 0 (min c d) :=
      ⟨le_rfl,hl',lt_min hc hd,fun _ => ⟨le_rfl,(lt_min hc hd).le⟩⟩
    exact hs.opposed ho hw (hu.restrict le_rfl (min_le_left _ _)) (hv.restrict le_rfl (min_le_right _ _))
  have ho : Transit.Opposed X (T F a) i j := .inl ⟨neg_pos.mp hi,by simpa [turn] using hj⟩
  have he := max_lt (neg_lt_zero.mpr hc) (neg_lt_zero.mpr hd)
  have hw : Window (l+1) 1 (max (-c) (-d)) 0 :=
    ⟨le_rfl,hl',he,fun _ => ⟨he.le,le_rfl⟩⟩
  exact hs.opposed ho hw (hu.restrict (le_max_left _ _) le_rfl) (hv.restrict (le_max_right _ _) le_rfl)

/-- The first wide endpoint, approached along a fast edge. No limit
assumption is made on its transverse displacement divided by y. -/
theorem Course.first_wide (h : Course X F a P t l k n rev N z')
    (hs : NoSweep X F a P t (l+1) k n) :
    ∃ j < N, (∀ r ≤ j, Tangent F a id (z' r)) ∧
      ∃ west : Bool, ∃ c : ℝ, 0 < c ∧ Wide (T F a) (z' (j+1)) west c ∧
        Departure X F a P t k n rev west := by
  classical
  have he := h.not_narrow hs
  push Not at he
  have hb := Nat.find_spec he
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find he ≠ 0 by
    intro h₀
    exact hb.2 (by rw [h₀]; exact Level.at_one h.start))
  have ht : ∀ r ≤ j, Tangent F a id (z' r) := by
    intro r hr
    apply h.tangents (by omega)
    intro d hd
    by_contra hn
    exact Nat.find_min he (show d < Nat.find he by omega) ⟨by omega,hn⟩
  rw [hj] at hb
  obtain ⟨west,c,hc,hw⟩ := wide_of_not_level (h.node _ hb.1).known hb.2
  exact ⟨j,hb.1,ht,west,c,hc,hw,(h.edge j hb.1).departure (h.node j (by omega))
    (h.node _ hb.1) (ht _ le_rfl) h.pos hc hw⟩

end Cut
end System
end STLC3
