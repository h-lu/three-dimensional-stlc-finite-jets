/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PackStable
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

variable {D M : ℕ} {σ ω R G' : ℝ → ℝ}


/-- A marked segment occupies a true forward subinterval. -/
def LongLeg (X : System m) (L : Axis) (t y : ℝ) (p : ℝ → State) (u v : ℝ) :=
  ∃ s ∈ Icc u v, ∃ w ∈ Icc s v, ∃ i, X.speed L i ≠ 0 ∧
    ∃ d ∈ Icc (y^2) t, leg X i (p s,d) = p w

lemma LongLeg.mono (h : LongLeg X L t y p' u v) (hu : s ≤ u) (hv : v ≤ r) :
    LongLeg X L t y p' s r := by
  obtain ⟨x,hx,z,hz,h⟩ := h
  exact ⟨x,Icc_subset_Icc hu hv hx,z,Icc_subset_Icc_right hv hz,h⟩

def ShortOrMarked (X : System m) (L : Axis) (t y : ℝ) (p : ℝ → State)
    (u v ε : ℝ) := ‖p v-p u‖ ≤ ε*y ∨ LongLeg X L t y p u v

lemma ShortOrMarked.join (hu : u ≤ s) (hv : s ≤ v)
    (hh : ShortOrMarked X L t y p' u s (ε/2))
    (hq : ‖p' s - p' u‖ ≤ ε/2*y → ShortOrMarked X L t y p' s v (ε/2)) :
    ShortOrMarked X L t y p' u v ε := by
  rcases hh with hh|hh
  · rcases hq hh with h|h
    · exact .inl ((norm_sub_le_norm_sub_add_norm_sub _ (p' s) _).trans
        ((add_le_add h hh).trans_eq (by ring)))
    exact .inr (h.mono hu le_rfl)
  exact .inr (hh.mono le_rfl hv)

structure Brief (X : System m) (L : Axis) (N : ℕ)
    (p : ℝ → ℝ → State) (τ ξ : ℝ → ℝ) : Prop where
  small : Confined N p
  parts : Parts X L N p τ ξ
  nonneg : ∀ᶠ y in 𝓝[>] (0:ℝ), 0 ≤ τ y
  time : Tendsto τ (𝓝[>] (0:ℝ)) (𝓝 0)
  err : Tendsto (fun y => ξ y / y) (𝓝[>] (0:ℝ)) (𝓝 0)

namespace Brief
variable (h : Brief X L N p₀ τ ξ)
include h

lemma slot (ht : 0 < t) (_hc : 0 < C) (he : 0 < ε) (hj : j' < N) :
    ∀ᶠ y in 𝓝[>] (0:ℝ), ∀ u ∈ Icc (j':ℝ) (j'+1), ∀ v ∈ Icc u (j'+1),
      ‖p₀ y u‖ ≤ C*y → ShortOrMarked X L t y (p₀ y) u v ε := by
  rcases h.parts j' hj with hs|⟨i,hi,hf⟩
  · have hh := (h.time.mul_const C).add h.err
    rw [zero_mul,zero_add] at hh
    filter_upwards [hs,hh.eventually_le_const he,h.nonneg,self_mem_nhdsWithin]
      with y hs hh hn hy u hu v hv hp
    left
    change τ y*C + ξ y/y ≤ ε at hh
    have hh : ξ y ≤ (ε-τ y*C)*y := (div_le_iff₀ hy).mp (by linarith only [hh])
    have hb := hs u hu v ⟨hu.1.trans hv.1,hv.2⟩
    exact hb.trans (by linarith only [hh,mul_le_mul_of_nonneg_left hp hn])
  obtain ⟨B,hB,hb⟩ := leg_bound X i
  filter_upwards [hf,h.time.eventually_le_const ht,h.small.local_time h.time hb,
      Ioo_mem_nhdsGT (div_pos he hB)] with y hf ht hh hy u hu v hv _
  obtain ⟨d,hd,he,_⟩ := hf u hu v hv
  rcases le_total (y^2) d with hm|hm
  · exact .inr ⟨u,left_mem_Icc.mpr hv.1,v,right_mem_Icc.mpr hv.1,i,hi,d,
      ⟨hm,hd.2.trans ht⟩,he⟩
  left
  have hl : ‖leg X i (p₀ y u,d)-p₀ y u‖ ≤ B*|d| := hh u (slot_in hj hu) d hd
  rw [he,abs_of_nonneg hd.1] at hl
  have hy' := (lt_div_iff₀ hB).mp hy.2
  exact hl.trans ((mul_le_mul_of_nonneg_left hm hB.le).trans
    (by linarith only [mul_le_mul_of_nonneg_right hy'.le hy.1.le]))


lemma initial (ht : 0 < t) (j : ℕ) (hj : j ≤ N) (hc : 0 < C) (he : 0 < ε) :
    ∀ᶠ y in 𝓝[>] (0:ℝ), ∀ u v, Boundaries j u v → ‖p₀ y u‖ ≤ C*y →
      ShortOrMarked X L t y (p₀ y) u v ε := by
  induction j generalizing C ε with
  | zero =>
    filter_upwards [self_mem_nhdsWithin] with y hy u v hb _
    have hh : v ≤ 0 := by simpa using hb.2.2
    left
    rw [le_antisymm hb.2.1 (hh.trans hb.1),sub_self,norm_zero]
    exact (mul_pos he hy).le
  | succ j ih =>
    filter_upwards [ih (by omega) hc (half_pos he),h.slot ht (add_pos hc (half_pos he))
      (half_pos he) hj,self_mem_nhdsWithin] with y hi hh hy u v hb hu
    let s := clip u v j
    have hs : s ∈ Icc u v := clip_mem hb.2.1 _
    apply ShortOrMarked.join (s := s) hs.1 hs.2
    · rcases le_total u (j:ℝ) with h'|h'
      · exact hi u s ⟨hb.1,hs.1,max_le h' (min_le_right _ _)⟩ hu
      left
      rw [show s = u from clip_low h',sub_self,norm_zero]
      exact (mul_pos (half_pos he) hy).le
    intro hs'
    rcases le_total (j:ℝ) v with h'|h'
    · have hv : v ≤ (j:ℝ)+1 := by simpa using hb.2.2
      apply hh s ⟨le_max_of_le_right (le_min h' le_rfl),hs.2.trans hv⟩ v ⟨hs.2,hv⟩
      exact (norm_le_norm_sub_add _ (p₀ y u)).trans ((add_le_add hs' hu).trans_eq (by ring))
    left
    rw [show s = v from clip_high h' hb.2.1,sub_self,norm_zero]
    exact (mul_pos (half_pos he) hy).le

theorem interval (ht : 0 < t) (hc : 0 < C) (he : 0 < ε) :
    ∀ᶠ y in 𝓝[>] (0:ℝ), ∀ u v, Boundaries N u v → ‖p₀ y u‖ ≤ C*y →
      ShortOrMarked X L t y (p₀ y) u v ε := h.initial ht N le_rfl hc he

end Brief

end Cut
end System
end STLC3
