/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CoveredTrack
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


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Pack E}
    {p₁ q₁ z₁ : State} {w₁ w₂ : ℝ}


variable {A' : Study} {U V' : Move} {d₁ : ℕ}

lemma ray_linear (ha : A'.dir = direction a)
    (hf : Tendsto (fun r => f r/r) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    ∃ C, 0 < C ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), ‖A'.atRay r (f r)‖ ≤ C*r := by
  have ht := (ray_tangent ha hf).norm
  refine ⟨‖point A'.frame a (1,0)‖+1,by positivity,?_⟩
  filter_upwards [ht.eventually_le_const (lt_add_one _),self_mem_nhdsWithin] with r hh hr
  rw [id_eq,norm_smul,norm_inv,Real.norm_of_nonneg (le_of_lt hr),← div_eq_inv_mul,
    div_le_iff₀ hr] at hh
  exact hh

lemma mark_tolerance (F : Frame) : ∃ ε : ℝ, 0 < ε ∧ ‖Y F‖*(3*ε) ≤ 1 := by
  have hn := norm_nonneg (Y F)
  have hd : 0 < 3*(‖Y F‖+1) := by positivity
  refine ⟨_,one_div_pos.mpr hd,?_⟩
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hd]
  linarith

def Cheap (A : Study) (X : System m) (B : Pack E) (t y z ε : ℝ) :=
  ∃ i, (∀ b : ℝ, A.frame.P (X.vertex i 0) ≠ b • A.dir) ∧
      ∃ e ∈ B.witnesses, B.cost A X i (((t,y),z),e) ≤ ε

theorem Ready.cheap (hp : Ready X (T A'.frame a) P B t δ n N p₀)
    (hq : Ready X (T A'.frame a) P B t δ n M q₀)
    (hs : ReplayRadius X A'.frame (B.seq B) t δ) (ha : A'.dir = direction a)
    (he : Agreement A' f P n)
    (hc : ∀ᶠ y in 𝓝[>] (0:ℝ), Connects A'.frame a M N (q₀ y) (p₀ y) y) :
    ∀ᶠ y in 𝓝[>] (0:ℝ), Cheap A' X (B.seq B) t y (f y) (y^n) := by
  obtain ⟨C,hC,hb⟩ := ray_linear ha he.flat
  obtain ⟨ε,hε,hw⟩ := mark_tolerance A'.frame
  have h₁ := (powers he.high).mono_right nhdsWithin_le_nhds
  have h₂ := ((powers (Nat.succ_pos n)).mono_right nhdsWithin_le_nhds).const_mul 33
  rw [mul_zero] at h₂
  have hl := h₁.eventually_le_const (lt_min hε one_pos)
  filter_upwards [hc,hp.1,hq.1,he.near,hb,hl, h₂.eventually_le_const (half_pos hs.size),
    next_power (replayCost A'.frame) n, hq.2 (C+1) (by positivity) ε hε,
    hp.2 (C+1+2*ε) (by positivity) ε hε,self_mem_nhdsWithin]
      with y hc hp hq he hb hl h₂ hh hq' hp' hy
  have hy' : 0 < y := hy
  have hyε : y^(n+1) ≤ ε*y := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (hl.trans (min_le_left _ _)) hy'.le
  have hm : Matched A'.frame M N (q₀ y) (p₀ y) (y^(n+1)) :=
    fun u hu v hv => he.1 _ _ (hq.2 _ hu) (hp.2 _ hv)
  have hv {p : ℝ → State} {L : ℕ} {s : ℝ} (hs : EndVisit A'.frame a y L p s)
      (ht : P (p s) (y^(n+2))) : ‖p s - A'.atRay y (f y)‖ ≤ y^(n+1) :=
    he.2 _ ht (by rw [ha,← hs.2.2]; exact horizontal_iff.mp hs.2.1.1)
  have hs' (s) (h : EndVisit A'.frame a y M (q₀ y) s) : ‖q₀ y s‖ ≤ (C+1)*y := by
    have hh := hv h (hq.2 _ h.1)
    have hy₁ : y^(n+1) ≤ y := by
      rw [pow_succ]
      exact mul_le_of_le_one_left hy'.le (hl.trans (min_le_right _ _))
    exact (norm_le_norm_sub_add _ (A'.atRay y (f y))).trans
      ((add_le_add (hh.trans hy₁) hb).trans_eq (by ring))
  obtain ⟨u,v,hu,hv',hj⟩ := hc.mark hy' hε hw hyε hp.1 hq.1 hm hs' hq' hp'
  obtain ⟨i,hi,e,he,hc⟩ := hj.cost ha hs h₂ (hq.1.small _ hu.1)
    (by rw [norm_sub_rev]; exact hv hu (hq.2 _ hu.1)) (hv hv' (hp.2 _ hv'.1))
  exact ⟨i,hi,e,he,hc.trans hh⟩


lemma ReplayRadius.shrink (h : ReplayRadius X F B t δ) (he : 0 < ε) (hh : ε ≤ δ) :
    ReplayRadius X F B t ε :=
  ⟨he,h.time,(mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans h.axis,h.stable.mono hh,
    fun j => (h.vertex j).mono hh⟩

/-- The same scale is used for the two tests, even when the original
parametrizations and slot counts differ. -/
theorem tracks_cheap (hp : Track X A'.frame a false N D p₀ τ ξ G)
    (hq : Track X A'.frame a true M D q₀ σ ω G')
    (hu : Covered X A'.frame a P B t k n N p₀ ξ)
    (hv : Covered X A'.frame a P B t k n M q₀ ω)
    (ha : A'.dir = direction a) (he : Agreement A' f P n)
    (hs : NoSweep X A'.frame a P t (D+2+1) k (n+2))
    (hb : B.Stable t δ) (hr : ReplayRadius X A'.frame (B.seq B) t δ) :
    ∀ᶠ y in 𝓝[>] (0:ℝ), Cheap A' X (B.seq B) t y (f y) (y^n) := by
  obtain ⟨u,v,huz,hvz,hw⟩ := connects hp hq (hu.visits ha he hp.small)
    (hv.visits ha he hq.small) hs
  have hp' := hp.ready hu hr.time hr.size hb huz (hw.mono fun _ h => by
    obtain ⟨x,s,t,y,_,h,_,_,h₁,h₂,_⟩ := h
    exact ⟨y,h.tail false,h₁,h₂⟩)
  have hq' := hq.ready hv hr.time hr.size hb hvz (hw.mono fun _ h => by
    obtain ⟨x,s,t,y,h,_,h₁,h₂,_⟩ := h
    exact ⟨x,h.head false,h₁,h₂⟩)
  exact hp'.cheap hq' hr ha he hw

/-- Quantify over the whole path and its error scales, with no
preassigned subdivision or time law. -/
def HasTrack (X : System m) (F : Frame) (a : ℝ) (rev : Bool) (P : State → ℝ → Prop)
    (B : Pack E) (t : ℝ) (D k n : ℕ) :=
  ∃ N p τ ξ G, Track X F a rev N D p τ ξ G ∧ Covered X F a P B t k n N p ξ

lemma HasTrack.cheap
    (hp : HasTrack X A'.frame a false P B t D k n)
    (hq : HasTrack X A'.frame a true P B t D k n)
    (ha : A'.dir = direction a) (he : Agreement A' f P n)
    (hs : NoSweep X A'.frame a P t (D+2+1) k (n+2))
    (hb : B.Stable t δ) (hr : ReplayRadius X A'.frame (B.seq B) t δ) :
    ∀ᶠ y in 𝓝[>] (0:ℝ), Cheap A' X (B.seq B) t y (f y) (y^n) := by
  obtain ⟨_,_,_,_,_,hp,hu⟩ := hp
  obtain ⟨_,_,_,_,_,hq,hv⟩ := hq
  exact tracks_cheap hp hq hu hv ha he hs hb hr

end Cut
end System
end STLC3
