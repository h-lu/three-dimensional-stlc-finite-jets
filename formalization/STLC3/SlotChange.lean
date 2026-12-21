/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.VisitGap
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

lemma Confined.local_time (hp : Confined N p₀)
    (ht : Tendsto τ (𝓝[>] (0:ℝ)) (𝓝 0))
    {Q : Transit.Param → Prop} (hq : ∀ᶠ z in 𝓝 (0:Transit.Param), Q z) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) N, ∀ w ∈ Icc 0 (τ r), Q (p₀ r s,w) := by
  obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhds_iff.mp hq
  filter_upwards [hp _ (half_pos hδ),ht.eventually_lt_const hδ] with r hu hv
  intro s hs w hw
  apply hh
  rw [mem_ball,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg hw.1]
  exact max_lt ((hu s hs).trans_lt (half_lt_self hδ)) (hw.2.trans_lt hv)

lemma Confined.no_change (hp : Confined N p₀)
    (ht : Tendsto τ (𝓝[>] (0:ℝ)) (𝓝 0)) (hi : X.speed L i ≠ 0) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) N, ∀ w ∈ Icc 0 (τ r),
      L (leg X i (p₀ r s,w)) = L (p₀ r s) → leg X i (p₀ r s,w) = p₀ r s := by
  obtain ⟨C,_,hc⟩ := transit_length hi
  obtain ⟨D,_,hd⟩ := leg_bound X i
  filter_upwards [hp.local_time ht (hc.and hd)] with r hr
  intro s hs w hw he
  obtain ⟨hl,hb⟩ := hr s hs w hw
  have hh : w ≤ C*|L (leg X i (p₀ r s,w)) - L (p₀ r s)| := (hl hw.1).2
  rw [he,sub_self,abs_zero,mul_zero] at hh
  have hw' : w = 0 := le_antisymm hh hw.1
  have hq : ‖leg X i (p₀ r s,w)-p₀ r s‖ ≤ D*|w| := hb
  rw [hw',abs_zero,mul_zero] at hq
  rw [hw']
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hq)

def VisitBound (F : Frame) (a C r : ℝ) (N : ℕ) (p : ℝ → State) :=
  ∀ s ∈ Icc (0:ℝ) N, Visit F a (p s) → Y F (p s) < r → ‖p s‖ ≤ C*r

lemma slot_in (hj : j' < N) (hs : s ∈ Icc (j':ℝ) (j'+1)) :
    s ∈ Icc (0:ℝ) N := by
  have hh : (j':ℝ)+1 ≤ N := by exact_mod_cast hj
  exact ⟨(Nat.cast_nonneg _).trans hs.1,hs.2.trans hh⟩

lemma SlowPiece.radius (h : SlowPiece p' (j':ℝ) (j'+1) t ε)
    (hj : j' < N) (hb : VisitBound F a C r N p') (ht : 0 ≤ t)
    (hu : u ∈ Icc (j':ℝ) (j'+1)) (hv : v ∈ Icc (j':ℝ) (j'+1))
    (hx : Visit F a (p' u)) (hy : Y F (p' u) < r) :
    Y F (p' v) - Y F (p' u) ≤ ‖Y F‖*(t*(C*r)+ε) := by
  rw [← map_sub]
  exact (le_abs_self _).trans (((Y F).le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((h u hu v hv).trans (add_le_add (mul_le_mul_of_nonneg_left
      (hb _ (slot_in hj hu) hx hy) ht) le_rfl)) (norm_nonneg _)))

lemma Parts.slot_change (hp : Parts X (T F a) N p₀ τ ξ)
    (hc : Confined N p₀) (ht : Tendsto τ (𝓝[>] (0:ℝ)) (𝓝 0))
    (hn : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 ≤ τ r ∧ 0 ≤ G r)
    (hb : ∀ᶠ r in 𝓝[>] (0:ℝ), VisitBound F a C r N (p₀ r))
    (he : ∀ᶠ r in 𝓝[>] (0:ℝ), ‖Y F‖*(τ r*(C*r)+ξ r) ≤ G r) (rev : Bool) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ j : ℕ, j < N → ∀ u ∈ Icc (j:ℝ) (j+1),
      ∀ v ∈ Icc (j:ℝ) (j+1), u ≤ v → Visit F a (p₀ r u) → Visit F a (p₀ r v) →
        capped F r rev (p₀ r v) - capped F r rev (p₀ r u) ≤ G r := by
  simp_rw [← Finset.mem_range]
  apply (eventually_all_finset _).mpr
  intro j hj
  rw [Finset.mem_range] at hj
  rcases hp j hj with hs|⟨i,hi,hf⟩
  · filter_upwards [hs,hb,he,hn] with r hs hb he hn
    intro u hu v hv _ hx hy
    by_contra! hh
    have hg := cap_advance hn.2 hh
    cases rev
    · exact hg.2.not_ge ((hs.radius hj hb hn.1 hu hv hx hg.1).trans he)
    exact hg.2.not_ge ((hs.radius hj hb hn.1 hv hu hy hg.1).trans he)
  filter_upwards [hf,hc.no_change ht hi,hn] with r hf hh hn
  intro u hu v hv huv hx hy
  obtain ⟨w,hw,he,_⟩ := hf u hu v ⟨huv,hv.2⟩
  have hz := hh u (slot_in hj hu) w hw (by rw [he,hy.1,hx.1])
  rw [← he,hz,sub_self]
  exact hn.2

end Cut
end System
end STLC3
