/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SingleMode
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


lemma twice (hj : h.Present c e j) (hk : h.Present c e j') (hy : h.Present c e y)
    (hj' : j ≤ y) (hk' : y ≤ j') (ha : Z.active y)
    (hf : Z.meets j d') (hg : Z.meets j' d') :
    ∀ z, h.Present c e z → Z.meets z d' := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  obtain ⟨u,hu,hp,hb,hr⟩ := S.toBand.first_active hj hy hj' ha
  obtain ⟨v,hv,hq,hc,hr'⟩ := S.toBand.last_active hy hk hk' ha
  have hs := S.path hp hq (hu.2.trans hv.1) hb hc
  have hₐ : (Z.mode d').Hit (w.ratio w.y) (Z.point u 0) := hr ▸ hf.hit h₀
  have hᵦ : (Z.mode d').Hit (w.ratio w.y) (Z.point v 1) := hr' ▸ hg.hit h₁
  have ht := hs.twice S.reg (S.mem _ hp _ h₀) (S.mem _ hq _ h₁) hₐ hᵦ
  exact fun _ hz => S.everywhere hp hb ht ((S.same _ hp hb).sustain ht h₀ hₐ) hz

lemma tests (ht : GroupLimit X D B) (he : c + 3 ≤ e)
    (hd : d' ∈ I) (hp : 0 < V.δ w d') :
    ∀ j, h.Present c e j → Z.meets j d' := by
  have hu := S.upper
  let u : Fin B := ⟨c,by omega⟩
  let v : Fin B := ⟨c+2,by omega⟩
  let g : Fin B := ⟨c+1,by omega⟩
  obtain ⟨x,hx⟩ := h.letter u hd
  obtain ⟨y,hy⟩ := h.letter v hd
  obtain ⟨z,hz,ha⟩ := Z.group_active ht (g := g) (S.lower.trans (Nat.le_succ _))
    (show c+1 < p.val by omega)
  have hj := Present.index x (l := c) (r := c+1) le_rfl (Nat.lt_succ_self _)
  have hk := Present.index y (l := c+2) (r := e) le_rfl he
  have hj' := hj.extend (r := e) le_rfl (by omega)
  have hk' := hk.extend (l := c) (by omega) le_rfl
  have hz' := hz.extend (l := c) (r := e) (Nat.le_succ _) (by change c+1+1 ≤ e; omega)
  refine S.twice hj' hk' hz' (hj.before hz le_rfl).le (hz.before hk le_rfl).le ha ?_ ?_
  · rw [← hx] at hp ⊢
    exact Z.test (S.toBand.inside hj') hp
  rw [← hy] at hp ⊢
  exact Z.test (S.toBand.inside hk') hp

end Single
end Blowup
end Node
end Hierarchy.Family

end STLC3
