/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.NearestCenter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame.Preparation
variable {α ι γ : Type} {u : Ultrafilter α} {b : ι → α → ℝ} {g : α → ℝ}
    {l : Filter γ} {K : Base l} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {z : γ → V} {f h : γ → ℝ}

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {x : γ → α} {p : α → E} {T H δ : α → ℝ}
    {w v : γ → ℝ}

variable {B : E × ℝ → ℝ} {G : (E × ℝ) × ℝ → ℝ}

/-- The vertical coordinate is signed. If the gap vanishes, the
whole vertical part disappears, and the chart is the graph itself. -/
def boxPoint (p : α → E) (T H δ : α → ℝ) (B : E × ℝ → ℝ)
    (i : α) (w v : ℝ) : (E × ℝ) × ℝ :=
  let y := (p i,T i + δ i*w)
  (y,B y + (H i - B (p i,T i))*(1+v))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma box_center (i : α) : boxPoint p T H δ B i 0 0 = ((p i,T i),H i) := by
  simp [boxPoint]

def Rectangle (u : Ultrafilter α) (p : α → E) (T H δ : α → ℝ) (B : E × ℝ → ℝ)
    (G : (E × ℝ) × ℝ → ℝ) :=
  ∀ {γ V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {l : Filter γ} {K : Base l} {z : γ → V} {x : γ → α} {w v : γ → ℝ},
    Slide u K z x → Form K z w → Tendsto w l (𝓝 0) → Form K z v → Tendsto v l (𝓝 0) →
      Relative K z (fun i => G ((p (x i),T (x i)),H (x i)))
        (fun i => G (boxPoint p T H δ B (x i) (w i) (v i)))

lemma rectangle_at (h : FreeTime u p T δ) (hb : Func B)
    {s : Finset (Atom (E × ℝ))}
    (hs : Transport (u.map (fun a => ((p a,T a),H a))) read G s)
    (hn : ∀ j ∈ s, ∀ᶠ i in u, |H i - B (p i,T i)| ≤ |H i - j.2.val (p i,T i)|) :
    Rectangle u p T H δ B G := by
  intro γ V _ _ l K z x w v D hw hw' hv hv'
  let y := fun i => (p (x i),T (x i)+δ (x i)*w i)
  apply (D.map (fun a => ((p a,T a),H a))).apply
    (y := fun i => boxPoint p T H δ B (x i) (w i) (v i)) hs
  rintro ⟨_|_,c,hc⟩ hj
  · exact h.relative D hw hw' hc
  let a := fun i => H i - c (p i,T i)
  let d := fun i => H i - B (p i,T i)
  have hh : Relative K z (fun i => a (x i)-d (x i)) (fun i => B (y i)-c (y i)) := by
    apply (h.relative D hw hw' (hb.sub hc)).congr _ EventuallyEq.rfl
    exact Eventually.of_forall fun i => by dsimp [a,d]; ring
  apply (offset_relative D (a := a) (d := d) (hn _ hj) hh hv hv').congr EventuallyEq.rfl
  exact Eventually.of_forall fun i => by
    simp only [read,Function.comp_apply,boxPoint,ite_true,y,d]
    ring

/-- Joint finite analytic representation of an arbitrary finite list
in a rectangle about a selected graph. The list may include indicator
functions of the original domains. -/
theorem FreeTime.rectangle [Fintype ι] (h : FreeTime u p T δ) (H : α → ℝ)
    {G : ι → (E × ℝ) × ℝ → ℝ} (hg : ∀ j, Func (G j)) :
    ∃ B : E × ℝ → ℝ, Func B ∧ (∀ᶠ i in u, |H i - B (p i,T i)| ≤ |H i|) ∧
      ∀ j, Rectangle u p T H δ B (G j) := by
  classical
  choose s hs using fun j => Last.transport (u.map (fun a => ((p a,T a),H a))) (hg j)
  obtain ⟨B,hB,h₀,h₁⟩ := nearest u (fun a => (p a,T a)) H (Finset.univ.biUnion s)
  exact ⟨B,hB,h₀,fun j => rectangle_at h hB (hs j) fun k hk =>
    h₁ k (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hk⟩)⟩

end Tame.Preparation
end STLC3
