/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.OffsetCost
public import STLC3.Blocks
import Mathlib.Tactic.Module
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

variable {L : Axis}


open Tame.Radius
variable {f : ℝ → ℝ} {g : Displacement} {S : Shape f}

variable {s r b' : ℝ}


open Study
variable {A : Study} {H : Study.ContactSequence A} {n k : ℕ}

open Study.ContactSequence

variable {C R ε η δ b₀ : ℝ} {M : Move}

variable {B : X.Region} {d : ℝ} {w' : Schedule m}

lemma uses_ordinary (h : WordRadius B δ) (he : (Move.ordinary X).LocalEq M d)
    (hw : w'.Positive ()) (ht : w'.time () ≤ b) (hb : b ≤ min δ d)
    (hx : ‖p‖ + B.M*w'.time () ≤ min δ d) :
    M.many w'.length (b,p,X.run w' () p) := by
  induction w' generalizing p with
  | nil => exact rfl
  | cons v l ih =>
    obtain ⟨hv,hl⟩ := Word.positive_cons.mp hw
    rw [Word.time_cons] at ht hx
    let y := X.evolve (corner_cube v.1) (v.2 ()) p
    have hs : v.2 () ≤ b := (le_add_of_nonneg_right hl.time_nonneg).trans ht
    have hy : ‖y‖ ≤ ‖p‖ + B.M * v.2 () := by
      have hp : Word.Positive [v] () := by simpa [Word.Positive] using hv
      have he' : Word.time [v] () = v.2 () := by simp
      have h₁ : Word.time [v] () ≤ δ := he'.trans_le
        (hs.trans (hb.trans (min_le_left _ _)))
      have h₂ : ‖p‖ + B.M*Word.time [v] () ≤ δ := by
        rw [he']
        exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right hl.time_nonneg) B.Mpos.le)).trans (hx.trans (min_le_left ..))
      have hh := h.run_bound hp h₁ h₂
      rw [he'] at hh
      exact hh
    have hp := (le_add_of_nonneg_right (mul_nonneg B.Mpos.le
      (add_nonneg hv hl.time_nonneg)) (a := ‖p‖)).trans (hx.trans (min_le_right ..))
    have hm := (he ⟨hv.trans hs,hb.trans (min_le_right ..)⟩ hp).mp
      (show Move.ordinary X (b,p,y) from ⟨v.1,v.2 (),⟨hv,hs⟩,rfl⟩)
    exact ⟨y,hm,ih hl ((le_add_of_nonneg_left hv).trans ht) (by
      linarith only [hy,hx])⟩

def blend (e : ℝ) (u v : State) := e • u + (1-e) • v

lemma two_letter (X : System m) (Z : Axis) (B : X.Region) :
    ∃ M : Move, M.Valid X Z ∧ ∀ b : ℝ, 0 < b →
      ∀ᶠ z in 𝓝 (0:ℝ × State), 0 < z.1 → ∀ i j, ∀ e ∈ Icc (0:ℝ) 1, ∃ y : State,
        M.upto (b,z.2,y) ∧ ‖y-z.2‖ ≤ B.M*z.1 ∧
        ‖y-z.2-z.1 • blend e (X.vertex i z.2) (X.vertex j z.2)‖ ≤ B.K*B.M*z.1^2 := by
  obtain ⟨M,d,hd,hm,he⟩ := Move.ordinary_valid X Z
  obtain ⟨δ,hδ⟩ := wordRadius_exists B
  have hr := lt_min hδ.pos hd
  refine ⟨_,hm.many 2,?_⟩
  intro b hb
  have h : ContinuousAt (fun z : ℝ × State => ‖z.2‖ + B.M*z.1) 0 := by fun_prop
  have h₁ : Tendsto (fun z : ℝ × State => ‖z.2‖ + B.M*z.1) (𝓝 0) (𝓝 0) := by
    simpa using h.tendsto
  have h₂ : Tendsto (@Prod.fst ℝ State) (𝓝 0) (𝓝 0) := continuousAt_fst.tendsto
  filter_upwards [h₁.eventually_le_const hr,h₂.eventually_le_const (lt_min hb hr)]
    with z hx hz ht i j e hε
  let w : Schedule m := [(i,fun _ => z.1*e),(j,fun _ => z.1*(1-e))]
  have hw : w.Positive () := by
    simp [w,Word.Positive,mul_nonneg ht.le hε.1,mul_nonneg ht.le (sub_nonneg.mpr hε.2)]
  have hs : w.time () = z.1 := by simp [w]; ring
  have hu := uses_ordinary hδ he hw hs.le (le_min_iff.mp hz).2 (p := z.2) (by rwa [hs])
  have hδ' := (le_min_iff.mp hz).2.trans (min_le_left ..)
  have hh := hx.trans (min_le_left ..)
  have hf := hδ.frozen hw (hs.trans_le hδ') (a := z.2) (by rwa [hs])
  have hw' : w.frozen X z.2 = z.1 • blend e (X.vertex i z.2) (X.vertex j z.2) := by
    simp [w,Word.frozen,blend,smul_add,smul_smul]
  rw [hs,hw'] at hf
  refine ⟨_,⟨z.1,⟨ht.le,(le_min_iff.mp hz).1⟩,hu⟩,?_,hf⟩
  obtain ⟨q,hq,hy,_⟩ := hδ.valid hw (hs.trans_le hδ') (a := z.2) (by rwa [hs])
  have h₃ := hq.displacement B ((w.play ()).admissible _)
    (by rw [hs]; exact hh.trans_lt hδ.rad) (right_mem_Icc.mpr hw.time_nonneg)
  rwa [hy,hs] at h₃


end Cut
end System
end STLC3
