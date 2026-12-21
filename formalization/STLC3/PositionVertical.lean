/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PositionBand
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

def Inside (k : Kernel) (L U : ℝ → ℝ) (C : ℝ) (χ : ℝ × ℝ → ℝ)
    (α β H : ℝ → ℝ) :=
  ∀ᶠ t in 𝓝[>] (0:ℝ), Zone (fun p => Valid k L U χ p ∧ Smooth k χ p) C α β (t,H t)

theorem Strip.vertical (S : Strip k L U C M) (hχ : Func χ) :
    ∃ s : Finset (ℝ → ℝ), (∀ α ∈ s, Func α) ∧
      ∀ A H, Test k L U C A H → Partner k L U χ A H →
        (∃ α : ↥s, H =ᶠ[𝓝[>] 0] α.val) ∨
          ∃ α β : ↥s, Inside k L U C χ α β H := by
  have hv := valid_rel S.tame S.lower S.upper hχ
  have hq := smooth_rel S.tame hχ
  obtain ⟨s,hs,he⟩ := height_menu hv hq (smooth_near S.tame hχ) C
  refine ⟨s,hs,fun A H T J => ?_⟩
  have hh := (T.side.and J).mono fun t ht => he t (H t) ht.1.2.1 ht.2.2
  rcases frequently_or_distrib.mp hh.frequently with h|h
  · obtain ⟨α,ha⟩ := frequently_exists.mp h
    exact Or.inl ⟨α,(Func.snd.eq ((hs _ α.property).comp Func.fst)).frequent
      (regular.point.prod (one.tuple_scalar T.high.known)) ha⟩
  obtain ⟨α,h⟩ := frequently_exists.mp h
  obtain ⟨β,h⟩ := frequently_exists.mp h
  exact Or.inr ⟨α,β,(zone_rel (hv.and hq) (hs _ α.property) (hs _ β.property) C).frequent
    (regular.point.prod (one.tuple_scalar T.high.known)) h⟩

lemma Strip.inside_chart (S : Strip k L U C M) (hχ : Func χ) (ha : Func α) (hb : Func β)
    (he : Inside k L U C χ α β H) : Chart k L U C α β (fill χ α β) := by
  refine ⟨ha,hb,hχ.fill ha hb,?_⟩
  filter_upwards [S.valid,he] with t R ht
  exact R.branch hχ ha hb (ht.2.2.1.1.trans ht.2.2.1.2) (Icc_subset_Icc ht.1 ht.2.1) ht.2.2.2

lemma Inside.joins (he : Inside k L U C χ α β H) (J : Partner k L U χ A H) :
    Joins k α β (fill χ α β) A H := by
  filter_upwards [he,J] with t ht hj
  have hp : H t ∈ Ioo (α t) (β t) := ht.2.2.1
  exact ⟨Ioo_subset_Icc_self hp,Or.inl hp.2,by dsimp only; rw [fill_open χ hp]; exact hj.1⟩

lemma Strip.constant (S : Strip k L U C M) (hB : Func B)
    (hm : ∀ᶠ t in 𝓝[>] (0:ℝ), B t ∈ Icc (L t) (U t)) :
    Chart k L U C (fun _ => -C) (fun _ => C) (fun p => B p.1) :=
  ⟨Func.const _,Func.const _,hB.comp Func.fst,
    (S.valid.and hm).mono fun _ h => h.1.fixed h.2⟩

lemma Follow.joins (he : Follow k A H B) (T : Test k L U C A H) :
    Joins k (fun _ => -C) (fun _ => C) (fun p => B p.1) A H :=
  (T.side.and he).mono fun _ h => ⟨h.1.2.1,Or.inr fun _ _ => rfl,h.2⟩

lemma Partner.follow (J : Partner k L U χ A H) (he : H =ᶠ[𝓝[>] 0] α) :
    Follow k A H (fun t => χ (t,α t)) := by
  filter_upwards [J,he] with t ht hh
  rw [← hh]
  exact ht.1

lemma Partner.allowed (J : Partner k L U χ A H) (he : H =ᶠ[𝓝[>] 0] α) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), χ (t,α t) ∈ Icc (L t) (U t) := by
  filter_upwards [J,he] with t ht hh
  rw [← hh]
  exact ht.2.1

end Position
end STLC3
