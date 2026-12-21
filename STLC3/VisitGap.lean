/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PanelSide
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

variable {west : Bool} {s' t' : ℝ}

variable {p₀ q₀ : ℝ → ℝ → State} {τ ξ r₀ s₀ : ℝ → ℝ} {d' : ℕ}

/-- If the change between any two visits within a slot is small,
a large total change forces one excursion of comparable size.
This needs no bound on the number of visits. -/
lemma gap_of_slots {S : Set ℝ} (hs : IsCompact S) (hu : (0:ℝ) ∈ S) (hv : (N:ℝ) ∈ S)
    (he : 0 ≤ ε)
    (hb : ∀ j : ℕ, j < N → ∀ u ∈ S ∩ Icc (j:ℝ) (j+1),
      ∀ v ∈ S ∩ Icc (j:ℝ) (j+1), u ≤ v → f v - f u ≤ ε)
    (hf : 2*N*ε < f N - f 0) :
    ∃ u ∈ S, ∃ v ∈ S, u < v ∧ (∀ s ∈ Ioo u v, s ∉ S) ∧ ε < f v-f u := by
  by_contra! hn
  have hh (j : ℕ) (hj : j ≤ N) :
      ∃ u ∈ S, u ≤ j ∧ (∀ s ∈ S, s ≤ j → s ≤ u) ∧ f u-f 0 ≤ 2*j*ε := by
    induction j with
    | zero => exact ⟨0,hu,by simp,fun _ _ h => by simpa using h,by simp⟩
    | succ j ih =>
      obtain ⟨x,hx,hx',hm,hb'⟩ := ih (by omega)
      rw [Nat.cast_succ]
      let U := S ∩ Icc (j:ℝ) (j+1)
      have hU : IsCompact U := hs.inter_right isClosed_Icc
      by_cases hu' : U.Nonempty
      · obtain ⟨u,hu,hu'⟩ := hU.exists_isLeast hu'
        obtain ⟨v,hv,hv'⟩ := hU.exists_isGreatest ⟨_,hu⟩
        refine ⟨v,hv.1,hv.2.2,?_,?_⟩
        · intro s hs hh
          rcases le_total j (α := ℝ) s with h|h
          · exact hv' ⟨hs,h,hh⟩
          exact h.trans hv.2.1
        have hxu : f u-f x ≤ ε := by
          rcases (hx'.trans hu.2.1).eq_or_lt with h|h
          · rwa [h,sub_self]
          refine hn x hx u hu.1 h ?_
          intro s h hs
          rcases le_total s (j:ℝ) with h'|h'
          · exact h.1.not_ge (hm s hs h')
          exact h.2.not_ge (hu' ⟨hs,h',h.2.le.trans hu.2.2⟩)
        have huv := hb j hj u hu v hv (hu' hv)
        linarith only [hxu,huv,hb']
      refine ⟨x,hx,hx'.trans (lt_add_one _).le,?_,by linarith only [he,hb']⟩
      intro s hs hh
      exact hm s hs (le_of_not_ge fun h => hu' ⟨s,hs,h,hh⟩)
  obtain ⟨u,_,hu,hm,h⟩ := hh N le_rfl
  exact hf.not_ge (by rwa [le_antisymm hu (hm _ hv le_rfl)] at h)

lemma visits_compact (hc : ContinuousOn p' (Icc (0:ℝ) N))
    (ha : ∀ s ∈ Icc (0:ℝ) N, F.P (p' s) ≠ 0) (a : ℝ) :
    IsCompact {s | s ∈ Icc (0:ℝ) N ∧ Visit F a (p' s)} := by
  have ht := isClosed_Icc.isClosed_eq ((T F a).continuous.comp_continuousOn hc)
    (continuousOn_const (c := (0:ℝ)))
  have hy := isClosed_Icc.isClosed_le (continuousOn_const (c := (0:ℝ)))
    ((Y F).continuous.comp_continuousOn hc)
  have he : {s | s ∈ Icc (0:ℝ) N ∧ Visit F a (p' s)} =
      {s ∈ Icc (0:ℝ) N | T F a (p' s) = 0} ∩ {s ∈ Icc (0:ℝ) N | 0 ≤ Y F (p' s)} := by
    ext s
    constructor
    · exact fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2.le⟩
    rintro ⟨⟨hs,ht⟩,_,hy⟩
    refine ⟨hs,ht,lt_of_le_of_ne hy ?_⟩
    intro hh
    exact ha s hs (by rw [horizontal_iff.mp ht,← hh,zero_smul])
  rw [he]
  exact isCompact_Icc.of_isClosed_subset (ht.inter hy) fun _ h => h.1.1


def capped (F : Frame) (r : ℝ) (rev : Bool) (x : State) :=
  turn rev (min r (Y F x))

lemma cap_advance (hr : 0 ≤ ε) (hf : ε < capped F r rev q - capped F r rev p) :
    headAt rev (Y F p) (Y F q) < r ∧
    ε < tailAt rev (Y F p) (Y F q) - headAt rev (Y F p) (Y F q) := by
  have hh {x y : ℝ} (h : ε < min r y - min r x) : x < r ∧ ε < y-x := by
    have hx : x < r := by
      by_contra! hx
      rw [min_eq_left hx] at h
      linarith only [hr,h,min_le_left r y]
    rw [min_eq_right hx.le] at h
    exact ⟨hx,h.trans_le (sub_le_sub (min_le_right _ _) le_rfl)⟩
  cases rev
  · exact hh hf
  change ε < -min r (Y F q) - -min r (Y F p) at hf
  exact hh (x := Y F q) (y := Y F p) (by linarith only [hf])

/-- All algebraic endpoint conditions used for the selection. -/
def Advances (F : Frame) (a : ℝ) (p : ℝ → State) (N : ℕ) (rev : Bool)
    (r ε u v : ℝ) :=
  Boundaries N u v ∧ u < v ∧ Visit F a (p u) ∧ Visit F a (p v) ∧
  (∀ s ∈ Ioo u v, ¬ Visit F a (p s)) ∧
  Y F (p (headAt rev u v)) < r ∧ ε < Y F (p (tailAt rev u v)) - Y F (p (headAt rev u v))

lemma Advances.excursion (h : Advances F a p' N rev r ε u v)
    (hc : ContinuousOn p' (Icc (0:ℝ) N))
    (ha : ∀ s ∈ Icc (0:ℝ) N, F.P (p' s) ≠ 0) : Excursion F a p' u v :=
  ⟨h.2.1,hc.mono (Icc_subset_Icc h.1.1 h.1.2.2),
    fun _ hs => ha _ (Icc_subset_Icc h.1.1 h.1.2.2 hs),
    h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩

lemma advances_of_slots (hc : ContinuousOn p' (Icc (0:ℝ) N))
    (ha : ∀ s ∈ Icc (0:ℝ) N, F.P (p' s) ≠ 0)
    (hu : Visit F a (p' 0)) (hv : Visit F a (p' N)) (he : 0 ≤ ε)
    (hb : ∀ j : ℕ, j < N → ∀ u ∈ Icc (j:ℝ) (j+1), ∀ v ∈ Icc (j:ℝ) (j+1),
      u ≤ v → Visit F a (p' u) → Visit F a (p' v) →
      capped F r rev (p' v) - capped F r rev (p' u) ≤ ε)
    (hf : 2*N*ε < capped F r rev (p' N) - capped F r rev (p' 0)) :
    ∃ u v, Advances F a p' N rev r ε u v := by
  have hn : (0:ℝ) ≤ N := by positivity
  obtain ⟨u,hu,v,hv,hl,ho,hg⟩ := gap_of_slots (f := fun s => capped F r rev (p' s))
    (visits_compact hc ha a) ⟨left_mem_Icc.mpr hn,hu⟩ ⟨right_mem_Icc.mpr hn,hv⟩ he
    (fun j hj u hu v hv h => hb j hj u hu.2 v hv.2 h hu.1.2 hv.1.2) hf
  refine ⟨u,v,⟨hu.1.1,hl.le,hv.1.2⟩,hl,hu.2,hv.2,?_,?_⟩
  · exact fun w hw hh => ho w hw ⟨⟨hu.1.1.trans hw.1.le,hw.2.le.trans hv.1.2⟩,hh⟩
  have hh := cap_advance he hg
  cases rev <;> exact hh


lemma advances_test (hp : KnownCurve p₀) (hξ : one.known ξ) (F : Frame) (a : ℝ)
    (N : ℕ) (rev : Bool) :
    VectorTest one (fun y (z : ℝ × ℝ) => Advances F a (p₀ y) N rev y (ξ y) z.1 z.2) := by
  have hoff : VectorTest one (fun y (z : ℝ × ℝ) =>
      ∀ s ∈ Ioo z.1 z.2, ¬ Visit F a (p₀ y s)) := by
    apply VectorTest.forall_last
    intro β g K e he hK z hz
    have hs := hz.right.scalar
    have ht := (K.lt hz.left.left.scalar hs).map₂ (K.lt hs hz.left.right.scalar) And
    exact ht.map₂ ((visit_test (hp K he hK hs) F a).map Not) (fun A B => A → B)
  intro β g K e he hK z hz
  have hu := hz.left.scalar
  have hv := hz.right.scalar
  have hh : K.known (fun i => headAt rev (z i).1 (z i).2) := by cases rev; exact hu; exact hv
  have ht : K.known (fun i => tailAt rev (z i).1 (z i).2) := by cases rev; exact hv; exact hu
  have ha := hp K he hK hh (Y F)
  have hb := hp K he hK ht (Y F)
  have hm := (K.lt ha (hK identity)).map₂ (K.lt (hK hξ) (K.sub hb ha)) And
  have hn := (K.le (K.const 0) hu).map₂ ((K.le hu hv).map₂ (K.le hv (K.const N)) And) And
  exact hn.map₂ ((K.lt hu hv).map₂ ((visit_test (hp K he hK hu) F a).map₂
    ((visit_test (hp K he hK hv) F a).map₂ ((hoff K he hK hz).map₂ hm And) And) And) And) And

lemma select_advance (hp : KnownCurve p₀) (hξ : one.known ξ)
    (he : ∃ᶠ y in 𝓝[>] (0:ℝ), ∃ u v, Advances F a (p₀ y) N rev y (ξ y) u v) :
    ∃ u v, one.known u ∧ one.known v ∧
      ∀ᶠ y in 𝓝[>] (0:ℝ), Advances F a (p₀ y) N rev y (ξ y) (u y) (v y) := by
  obtain ⟨z,hz,he⟩ := (advances_test hp hξ F a N rev).choose (he.mono fun _ h => by
    obtain ⟨u,v,h⟩ := h
    exact ⟨(u,v),h⟩)
  exact ⟨_,_,hz.left.scalar,hz.right.scalar,he⟩

end Cut
end System
end STLC3
