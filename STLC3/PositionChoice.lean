/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PositionVertical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Position
open Tame Tame.Radius Singular RayHeight
variable {l u a b x y z t v w C M : ℝ} {f g h : ℝ → ℝ}

variable {k : Kernel} {L U A H B : ℝ → ℝ} {χ : ℝ × ℝ → ℝ}

variable {α β : ℝ → ℝ}

/-- A test includes its own small-time threshold through the germ conditions. -/
structure Trial (k : Kernel) (L U : ℝ → ℝ) (C : ℝ) where
  p : ℝ → ℝ
  h : ℝ → ℝ
  test : Test k L U C p h

variable (S : Strip k L U C M) (D : Ultrafilter (Trial k L U C))

def Covered (D : Ultrafilter (Trial k L U C)) :=
  ∃ α β χ, Chart k L U C α β χ ∧ ∀ᶠ w : Trial k L U C in D, Joins k α β χ w.p w.h

include S

lemma Strip.fixed_cover (hB : Func B)
    (hm : ∀ᶠ t in 𝓝[>] (0:ℝ), B t ∈ Icc (L t) (U t))
    (he : ∀ᶠ w : Trial k L U C in D, Follow k w.p w.h B) : Covered D :=
  ⟨_,_,_,S.constant hB hm,he.mono fun w h => h.joins w.test⟩

lemma Strip.partner_cover (hχ : Func χ)
    (hJ : ∀ᶠ w : Trial k L U C in D, Partner k L U χ w.p w.h) : Covered D := by
  obtain ⟨s,hs,he⟩ := S.vertical hχ
  rcases Ultrafilter.eventually_or.mp
    (hJ.mono fun w hw => he w.p w.h w.test hw) with h|h
  · obtain ⟨a,ha⟩ := Ultrafilter.eventually_exists_iff.mp h
    obtain ⟨w,hw,hj⟩ := (ha.and hJ).exists
    exact S.fixed_cover D (hχ.comp (Func.id.prod (hs _ a.property))) (hj.allowed hw)
      ((ha.and hJ).mono fun _ hh => hh.2.follow hh.1)
  obtain ⟨a,ha⟩ := Ultrafilter.eventually_exists_iff.mp h
  obtain ⟨b,hb⟩ := Ultrafilter.eventually_exists_iff.mp ha
  obtain ⟨w,hw⟩ := hb.exists
  exact ⟨_,_,_,S.inside_chart hχ (hs _ a.property) (hs _ b.property) hw,
    (hb.and hJ).mono fun _ h => h.1.joins h.2⟩

lemma Strip.cover : Covered D := by
  obtain ⟨s,hs,he⟩ := S.horizontal
  rcases Ultrafilter.eventually_or.mp (Eventually.of_forall (f := (D : Filter _))
    fun w : Trial k L U C => he w.p w.h w.test) with h|h
  · exact S.fixed_cover D S.lower
      (S.valid.mono fun _ R => left_mem_Icc.mpr R.width.le) h
  rcases Ultrafilter.eventually_or.mp h with h|h
  · exact S.fixed_cover D S.upper
      (S.valid.mono fun _ R => right_mem_Icc.mpr R.width.le) h
  obtain ⟨ψ,hψ⟩ := Ultrafilter.eventually_exists_iff.mp h
  exact S.partner_cover D (hs _ ψ.property) hψ

/-- §9.2. The positions are chosen before the two tested Puiseux germs.
The strict comparison holds on the entire interval, including both endpoints. -/
theorem Strip.positions :
    ∃ s : Finset (ℝ → ℝ), (∀ B ∈ s, Eligible L U B) ∧
      ∀ A H, Test k L U C A H → ∃ B ∈ s, Wins k A H B := by
  classical
  have hc (D : Ultrafilter (Trial k L U C)) :
      ∃ B : {B // Eligible L U B}, ∀ᶠ w : Trial k L U C in D, Wins k w.p w.h B.val := by
    obtain ⟨α,β,χ,hχ,hJ⟩ := S.cover D
    obtain ⟨B,hB,hB'⟩ := hχ.choose S
    exact ⟨⟨B,hB⟩,hJ.mono fun w h => hB' w.p w.h w.test h⟩
  obtain ⟨s,hs⟩ := finite_witness hc
  refine ⟨s.image Subtype.val,?_,fun A H T => ?_⟩
  · intro B hB
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hB
    exact w.property
  obtain ⟨B,hB,hw⟩ := hs ⟨A,H,T⟩
  exact ⟨_,Finset.mem_image_of_mem Subtype.val hB,hw⟩

end Position
end STLC3
