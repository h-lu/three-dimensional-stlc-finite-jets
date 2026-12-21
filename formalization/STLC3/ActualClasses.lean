/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ActualActive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Hierarchy.Family
open Times Positions Transport Scale FastSector Tame.Preparation Tame.OnStrip
variable {B D n m a N : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {l r : ℕ}
    {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    {H : Fan F X} {κ : Type} {u v : ℝ → ℝ} {s t : ℝ}

namespace Node
variable {h : f.Node a I} {V : View H} {C : Lens V} {ν : Power}
variable {w : PlaneWeight} {ρ : ℝ} {t A₀ L : ℕ} {p : Fin B} {d : Label m}
open Taylor Transport.FlowWord
open MonotoneChart PlaneWeight
variable {j' y : Fin n}
variable {Ξ : Finset Power} 

namespace SeparatedPowers
variable (P : h.SeparatedPowers V Ξ l r) (W : h.Window V l r)
    (A : f.Scene b α μ R k) (hc : f.Common) (hr : AxisChoice.Ready F X) (hp : C.flip = V.sy)
include P W

include hp

omit P in
lemma of_vertical (hj : h.Present l r j)
    (hh : ∀ Q, h.Inside l r Q → V.Vertical (i j) Q) :
    ∃ n, (f.leg C j).VClass V (i j) n := by
  have hq := hj.slice W.bound (left_mem_Icc.mpr (zero_le_one (α := ℝ)))
  obtain ⟨n,ho⟩ := V.vertical_finite (W.width_pos hq).ne' (hh _ hq)
  refine ⟨n,ho,?_⟩
  intro ρ hρ
  change (f.spot C j ρ).y ≪ₐ (f.spot C j ρ).x^n ∧
    (X.vertex (i j) 0 ≠ 0 → (f.spot C j ρ).y ≪ₐ (f.spot C j ρ).x*(f.spot C j ρ).x^n)
  rw [Record.x,Record.y f hp]
  have he := hj.slice W.bound hρ
  rcases hh _ he with ⟨_,hv⟩|⟨hi,hv⟩
  · rw [V.size_fin ho] at hv
    exact ⟨hv.trans ((V.rad_small he.limit).bounded _).weak,fun _ => hv⟩
  rw [V.size_fin ho] at hv
  exact ⟨hv,fun hi' => (hi' hi).elim⟩

lemma classified (hj : h.Present l r j) :
    (f.leg C j).HClass V (i j) ∨ (∃ n, (f.leg C j).VClass V (i j) n) ∨
    (f.leg C j).SClass V (i j) := by
  rcases P.classes _ (hj.label W.bound) with hh|hv|hs
  · exact .inl (of_horizontal W hp hj hh)
  · exact .inr (.inl (of_vertical W hp hj hv))
  exact .inr (.inr (of_slow W hp hj hs))

include A hc hr

lemma enter (hj : h.Present l r j) (he : i j = V.ref.val) (hρ : ρ ∈ Icc (0:ℝ) 1) :
    (f.spot C j ρ).Low f.baseCharge := by
  have ha := (P.active W A hc hr hp hj).point _ hρ
  have hh := P.reference W hp hj he
  exact (ha.low_fast hh.1 (hh.2 _ hρ)).2

lemma propagate (hj : h.Present l r j) (hρ : ρ ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (hl : (f.spot C j ρ).Low f.baseCharge) (he : 0 ≤ -C.ε*(s-ρ)) :
    (f.spot C j s).Low f.baseCharge := by
  have ha := P.active W A hc hr hp hj
  rcases P.classified W hp hj with hh|⟨n,hv⟩|hd
  · exact ((ha.point _ hs).low_fast hh.1 (hh.2 _ hs)).2
  · exact ha.vertical_low hv hρ hl hs he
  exact SmallTail.of_bound (ha.passive hd hρ hl hs).2.1 _

end SeparatedPowers
end Node
end Hierarchy.Family

end STLC3
