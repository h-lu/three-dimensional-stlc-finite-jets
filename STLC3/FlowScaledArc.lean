/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FlowOrigin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}


variable {P : Pattern C} {S D E : Spot} {N a b : Value tiny}

namespace Lens.Model
open PlaneWeight
variable {w : PlaneWeight} {L : ℕ} (A : C.Model w 0 L i)
    {p q : Space} {a b : ℝ}


local notation "Ψ" => world (w := w) (L := L) (C := C)
local notation "δ₀" => V.δ w i

structure Solution (p : Space) (B : BoxTime → Space) : Prop where
  analytic : AnalyticAt ℝ B ((0,p),0)
  initial : ∀ᶠ y in 𝓝 ((0:ℝ),p), B (y,0) = y.2
  motion : ∀ᶠ z in 𝓝 (((0:ℝ),p),(0:ℝ)),
    HasDerivAt (fun t => B (z.1,t)) (A.field (z.1.1,B z)) z.2

lemma solution (p : Space) : ∃ B, A.Solution p B := by
  obtain ⟨B,h,h₀,hd⟩ := LocalODE.with_state (A.analytic (v := p) (.inl rfl))
  exact ⟨B,h,h₀,hd⟩

lemma world_rate (p : Space) :
    ∀ᶠ y in 𝓝 ((0:ℝ),p), ∀ (r : ℝ → Space) (t : ℝ), r t = y.2 →
      HasDerivAt r (A.field y) t →
      HasDerivAt (fun u => Ψ (y.1,r u)) (y.1^δ₀ • X.vertex i (Ψ y)) t := by
  have hL := w.ypos.trans_le A.basic
  have ht : Tendsto (fun y : ℝ × Space => w.D 0 L y.1 y.2) (𝓝 (0,p)) (𝓝 0) := by
    simpa only [w.zoom_zero hL (show Ground 0 p from .inl rfl)] using!
      (w.zoom_an 0 L (0,p)).continuousAt.tendsto
  filter_upwards [A.equation (.inl rfl),ht.eventually C.write_an.eventually_analyticAt,
    ht.eventually (C.relates_write i).eq] with y he ha hu r t hr hd
  have hx := (w.D 0 L y.1).hasFDerivAt.comp_hasDerivAt t hd
  rw [he] at hx
  have hh := ha.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq t hx (by simp [hr])
  rw [map_smul,hu] at hh
  exact hh

namespace Solution
variable {A} {B : BoxTime → Space} (h : A.Solution p B)
include h

lemma start : B ((0,p),0) = p := h.initial.self_of_nhds

lemma lifted : Tendsto (fun z : BoxTime => (z.1.1,B z)) (𝓝 ((0,p),0)) (𝓝 (0,p)) :=
  (continuousAt_fst.comp continuousAt_fst).tendsto.prodMk_nhds
    (by simpa only [h.start] using h.analytic.continuousAt.tendsto)

lemma original :
    ∀ᶠ z in 𝓝 (((0:ℝ),p),(0:ℝ)),
      HasDerivAt (fun t => Ψ (z.1.1,B (z.1,t)))
        (z.1.1^δ₀ • X.vertex i (Ψ (z.1.1,B z))) z.2 := by
  filter_upwards [h.lifted.eventually (A.world_rate p),h.motion] with z ha he
  exact ha _ _ rfl he

end Solution
end Lens.Model
end FastSector

end STLC3
