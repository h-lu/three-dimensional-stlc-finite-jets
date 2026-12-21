/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ModeResonance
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
variable {A : f.Scene b α μ R k} {j' y : Fin n}

namespace Blowup
variable {Z : h.Blowup A C w l r t L p}
variable {c e c' e' : ℕ} {z : Fin n}

variable {ι : Type} {T : Set ℝ} {x : ℝ}
open Mode


namespace Single
variable (S : Z.Single c e T d) {d' : Label m}
include S

variable (ht : GroupLimit X D B) (he : c + 3 ≤ e)
include ht he

lemma reference (hj : h.Present c e j) (hρ : ρ ∈ Icc (0:ℝ) 1) :
    (Z.point j ρ).2.1 + w.ratio w.y*(Z.point j ρ).1*(Z.point j ρ).2.2 = 0 := by
  have hi := Z.window.ref_mem
  have hp : 0 < V.δ w V.ref.val := by rw [V.reference_index w Z.ready]; exact w.positive
  have hv := (S.tests ht he hi hp j hj).hit hρ
  have hr := (Z.model V.ref.val hi).ref_data Z.ready
  rw [Z.mode_eq hi] at hv
  exact hv.reference (hr.1.trans_ne C.ε_ne) hr.2.1 hr.2.2

lemma carrier (hj : h.Present c e j) (hρ : ρ ∈ Icc (0:ℝ) 1) :
    (Z.mode C.carrier).F * (Z.point j ρ).2.2 =
      (Z.mode C.carrier).G.eval (Z.point j ρ).1 := by
  obtain ⟨_,_,hp,_⟩ := V.carrier_index w Z.window.ratio Z.carrier
  exact ((S.tests ht he Z.member hp j hj).hit hρ).carrier (S.reference ht he hj hρ)

lemma vanishing : (Z.mode C.carrier).G = 0 := by
  obtain ⟨_,ho,_,hw⟩ := V.carrier_index w Z.window.ratio Z.carrier
  have hr := (Z.model C.carrier Z.member).carrier_data Z.ready ho hw
  apply nonresonant (ν := w.ratio w.y) (m := w.ratio L)
  · rw [Z.mode_eq Z.member]
    exact hr.2
  have hu := S.upper
  let g : Fin B := ⟨c,by omega⟩
  obtain ⟨j,hj,ha⟩ := Z.group_active ht (g := g) S.lower (by change c < _; omega)
  have hq := hj.extend (l := c) (r := e) le_rfl (by change c+1 ≤ _; omega)
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  exact (S.reg.rs _).zero (S.mem _ hq _ h₀)
    ((S.same _ hq ha).law.resonance (fun _ => S.reference ht he hq)
      (fun _ => S.carrier ht he hq) h₀)

lemma reduced (hj : h.Present c e j) (hρ : ρ ∈ Icc (0:ℝ) 1) :
    (Z.point j ρ).2.1 = 0 ∧ (Z.point j ρ).2.2 = 0 := by
  obtain ⟨_,ho,_,hw⟩ := V.carrier_index w Z.window.ratio Z.carrier
  have hf : (Z.mode C.carrier).F ≠ 0 := by
    rw [Z.mode_eq Z.member]
    exact ((Z.model C.carrier Z.member).carrier_data Z.ready ho hw).1
  have hx := S.reference ht he hj hρ
  have hy := S.carrier ht he hj hρ
  rw [S.vanishing ht he,Polynomial.eval_zero] at hy
  have hh := (mul_eq_zero.mp hy).resolve_left hf
  rw [hh,mul_zero,add_zero] at hx
  exact ⟨hx,hh⟩

end Single
end Blowup
end Node
end Hierarchy.Family

end STLC3
