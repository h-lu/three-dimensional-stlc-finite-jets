/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlopePower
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

variable {m : ℕ} {X : System m} {F : Frame} {e : Plane} {a : ℝ}

namespace Study

variable {A : Study} {r p q z w u v t h d R C : ℝ} {x y : State}

variable {b : ℝ} {f g : ℝ → ℝ}

open Tame.Radius
variable {j k β : ℚ} {ε η : ℝ}

namespace ContactSequence
variable {H : ContactSequence A} {i l n d : ℕ} {c : ℝ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : (E × ℝ) × ℝ → ℝ} {K : ℝ}

lemma strip_model (H : ContactSequence A) (n : ℕ) :
    ∃ I : ℝ → Set ℝ, Rel (fun p : ℝ × ℝ => p.2 ∈ I p.1) ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ), I r = H.strip n r := by
  obtain ⟨f,hf,_,he⟩ := (H.puiseux (n+1)).tame
  let I := fun r => {z : ℝ | |z-f r| ≤ if 0 < r then r^(H.mid n:ℝ) else 0}
  refine ⟨I,(Func.snd.sub (hf.comp Func.fst)).abs.le
    ((rational_func _).comp Func.fst),?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with r hh hr
  change 0 < r at hr
  ext z
  simp only [I,mem_ofPred_eq,mem_strip,ite_eq_left hr,hh _ (right_mem_Icc.mpr hr.le)]

/-- On a strip chosen independently of all fixed parameters, the same
linear part gives a power-saving error for every pair of heights. -/
theorem Bounded.linear (h : H.Bounded) (hb : Func B) (hk : 0 ≤ K) :
    ∃ n : ℕ, ∃ δ : ℚ, 0 < δ ∧ ∀ x : E,
      (∃ b : ℝ, 0 < b ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),
        SecantBound (fun z => B ((x,r),z)) (Icc (-b) b) K) →
      ∃ c : ℝ, |c| ≤ K ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ u ∈ H.strip n r, ∀ v ∈ H.strip n r,
        |B ((x,r),u)-B ((x,r),v)-c*(u-v)| ≤ r^(δ:ℝ)*|u-v| := by
  have p := Func.fst (E := (E × ℝ) × ℝ) (F := ℝ)
  have x := Func.fst.comp (Func.fst.comp p)
  have a := Func.snd.comp (Func.fst.comp p)
  have r := Func.snd.comp p
  have hp := (rises_rel hb).comp (((x.prod r).prod a).prod Func.snd)
  obtain ⟨n,hn⟩ := h.fixed hp
  obtain ⟨I,hi,he⟩ := H.strip_model n
  have hI : ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ a b, a < b ∧ I r = Icc a b := by
    filter_upwards [he,self_mem_nhdsWithin] with r he hr
    rw [he,strip]
    exact ⟨_,_,by linarith only [Real.rpow_pos_of_pos hr (H.mid n:ℝ)],rfl⟩
  obtain ⟨δ,hδ,hh⟩ := slope_power hb hi hI hk
  refine ⟨n,δ,hδ,?_⟩
  rintro x ⟨b,hb,hc⟩
  obtain ⟨c,hc,hl⟩ := hh x (by
    filter_upwards [hc,H.strip_small n hb,he] with r hc hs he
    rw [he]
    exact hc.mono (fun u hu => abs_le.mp (hs u hu))) (by
      intro c
      filter_upwards [hn (x,c),he] with r hr he
      rw [he]
      exact hr)
  refine ⟨c,hc,?_⟩
  filter_upwards [hl,he] with r hl he
  rwa [← he]

end ContactSequence

end Study
end System
end STLC3
