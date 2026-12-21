/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ReplaceSlots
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


open Taylor MonotoneChart
variable {V : View H} {C : Lens V} {ρ : ℝ} {d : Label m} {j' : Fin n}

variable {x y z : Fin n} {L : ℕ} {u₀ u₁ u₂ u₃ : Trial → State}

variable {M T : Value tiny} {θ : ℝ → ℝ} {d₀ : ℝ → State} {q : ℝ → Times n}

variable {J : Individual C (i x)}


namespace Spare
variable (G : Spare i V y x)

lemma flow {a b c : ℝ → ℝ} {q : ℝ → State}
    (ha : along tiny a ≪ₐ 1) (hb : along tiny b ≪ₐ 1) (hc : along tiny c ≪ₐ 1)
    (hq : Tendsto q tiny (𝓝 0)) :
    ∀ᶠ s in tiny, endpoint i X (q s) (G.triple (a s) (b s) (c s)) =
      X.evolve (corner_cube V.ref.val) (c s)
        (X.evolve (corner_cube (i x)) (b s)
          (X.evolve (corner_cube V.ref.val) (a s) (q s))) := by
  have ht := (infinitesimal.mp hb).smul_const (unit G.q)
  rw [zero_smul] at ht
  have hu := (infinitesimal.mp ha).smul_const (unit G.p)
  rw [zero_smul] at hu
  filter_upwards [padded_flow i X G.order ht (infinitesimal.mp ha) (infinitesimal.mp hc) hq,
    ((infinitesimal.mp ha).prodMk_nhds hq).eventually (Times.isolated i X G.p),
    ((infinitesimal.mp hb).prodMk_nhds ((flow_limit i X).comp
      (hu.prodMk_nhds hq))).eventually (Times.isolated i X G.q)] with s hs hi hj
  simp only [Function.comp_apply,Times.flow] at hj
  rw [triple,hs (G.center _),← hi,hj,hi,G.label₁,G.label₂,G.label₃]

end Spare

namespace Node
variable {h : f.Node a I} {P : FastSector.Pattern C} {j₀ j₁ : Fin n}

lemma Clear.spare (W : h.Clear P g l r) {t : ℕ}
    (hy : h.Cell g l t y) (hx : h.Play P g (t+3) r false x) (hl : l ≤ t) (hr : t+3 ≤ r) :
    Nonempty (Spare i V y x) := by
  have hi := W.zone.valid.ref
  obtain ⟨p,hp,hp',_⟩ := W.pick hi hl (by omega)
  obtain ⟨q,hq,hq',_⟩ := W.pick hx.mem (t := t+1) (by omega) (by omega)
  obtain ⟨w,hw,hw',_⟩ := W.pick hi (t := t+2) (by omega) (by omega)
  exact ⟨⟨p,q,w,hy.before hp le_rfl,hp.before hq le_rfl,hq.before hw le_rfl,
    hw.before hx.cell le_rfl,hp',hq',hw'⟩⟩

end Node
end Hierarchy.Family

end STLC3
