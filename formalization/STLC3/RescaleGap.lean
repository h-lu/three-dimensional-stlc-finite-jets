/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Track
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


/-- A change of radius can increase the reference radius by at
most the actual change on the selected arc. -/
structure RescaleGap (D : ℕ) (σ G H : ℝ → ℝ) : Prop where
  zoom : Zoom σ
  floor : ∀ᶠ r in 𝓝[>] (0:ℝ), r^D ≤ G r
  gain : ∃ c : ℝ, 0 < c ∧ ∀ᶠ y in 𝓝[>] (0:ℝ), c*G (σ y) ≤ H y ∧ y ≤ σ y + H y

namespace RescaleGap
variable (h : RescaleGap D σ G G')
include h

lemma pos : ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < G' y := by
  obtain ⟨c,hc,he⟩ := h.gain
  filter_upwards [he,h.zoom.tends.eventually h.floor,h.zoom.pos] with y he hf hr
  exact (mul_pos hc ((pow_pos hr D).trans_le hf)).trans_le he.1

lemma power : ∀ᶠ y in 𝓝[>] (0:ℝ), y^(D+2) ≤ G' y := by
  obtain ⟨c,hc,he⟩ := h.gain
  have ht := ((powers (d := 2) (by decide)).mono_right nhdsWithin_le_nhds).const_mul ((2:ℝ)^D)
  rw [mul_zero] at ht
  have hh := (powers (Nat.succ_pos D)).mono_right nhdsWithin_le_nhds
  filter_upwards [he,h.zoom.tends.eventually h.floor,h.zoom.pos,ht.eventually_le_const hc,
    hh.eventually_le_const (show (0:ℝ) < 1/2 by norm_num),self_mem_nhdsWithin]
    with y he hf hr hy hh hp
  have hy' : 0 < y := hp
  rcases le_total y (2*σ y) with hm|hm
  · calc
      y^(D+2) = y^D*y^2 := pow_add .. 
      _ ≤ (2*σ y)^D*y^2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy'.le hm _) (sq_nonneg _)
      _ = (2^D*y^2)*(σ y)^D := by rw [mul_pow]; ring
      _ ≤ c*G (σ y) := mul_le_mul hy hf (pow_pos hr _).le hc.le
      _ ≤ G' y := he.1
  rw [pow_succ]
  exact (mul_le_mul_of_nonneg_right hh hy'.le).trans (by linarith only [he.2,hm])

lemma smaller (hf : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 ≤ f r)
    (ht : Tendsto (fun r => f r/G r) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    Tendsto (fun y => f (σ y)/G' y) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨c,hc,he⟩ := h.gain
  have hh := (ht.comp h.zoom.tends).div_const c
  rw [zero_div] at hh
  apply squeeze_zero' _ _ hh
  · exact ((h.zoom.tends.eventually hf).and h.pos).mono fun _ h => div_nonneg h.1 h.2.le
  filter_upwards [he,h.zoom.tends.eventually hf,h.zoom.tends.eventually h.floor,h.zoom.pos]
    with y he hf hs hp
  simp only [Function.comp_apply,div_div]
  exact div_le_div_of_nonneg_left hf (mul_pos ((pow_pos hp D).trans_le hs) hc)
    (by rw [mul_comm]; exact he.1)

lemma pace (hp : Pace τ ξ G)
    (he : ∀ᶠ y in 𝓝[>] (0:ℝ), ξ (σ y) ≤ y^2) :
    Pace (fun y => τ (σ y)) (fun y => ξ (σ y)) G' := by
  have hn := h.zoom.tends.eventually hp.nonneg
  have ht := hp.small.comp h.zoom.tends
  refine ⟨hn,ht,?_,?_,h.smaller (hp.nonneg.mono fun _ h => h.2) hp.high⟩
  · apply squeeze_zero' _ _ (show Tendsto (fun y : ℝ => y) (𝓝[>] 0) (𝓝 0)
      from tendsto_id'.mpr nhdsWithin_le_nhds)
    · exact (hn.and eventually_mem_nhdsWithin).mono fun _ h => div_nonneg h.1.2 (le_of_lt h.2)
    filter_upwards [he,self_mem_nhdsWithin] with y hy hh
    rw [div_le_iff₀ hh,← sq]
    exact hy
  have h₀ := h.smaller (f := fun r => τ r*r) ((hp.nonneg.and eventually_mem_nhdsWithin).mono
    fun _ h => mul_nonneg h.1.1 (le_of_lt h.2)) hp.slow
  have hh := h₀.add ht
  rw [zero_add] at hh
  apply squeeze_zero' _ _ hh
  · filter_upwards [hn,h.pos,self_mem_nhdsWithin] with y hn hp hy
    exact div_nonneg (mul_nonneg hn.1 (le_of_lt hy)) hp.le
  obtain ⟨c,_,hc⟩ := h.gain
  filter_upwards [hn,h.pos,hc] with y hn hp hc
  simp only [Function.comp_apply]
  rw [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne',← mul_add]
  exact mul_le_mul_of_nonneg_left hc.2 hn.1

end RescaleGap

end Cut
end System
end STLC3
