/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TrialShift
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

namespace Spot
variable {S D : Spot}

open Monom
variable {w : PlaneWeight} {L : ℕ} {d : Label m × Bool} {P : Pattern C}

variable {N a b : Value tiny} {E : Spot}

open Hierarchy.Family
variable {Φ Ψ : Knobs → Space} {C₁ : Lens V} {w' : PlaneWeight} {k₀ : Knobs}

open Lens.Model
variable {α : ℝ → ℝ} {β : ℝ} {U : S.Shifted L Φ} {A : C.Model w 0 L i}
    {B : BoxTime → Space}

def Flight (S D : Spot) (C : Lens V) (i : Label m) (α : ℝ → ℝ) :=
  ∀ᶠ s in tiny, X.evolve (corner_cube i) (α s) (C.write (S.q s)) = C.write (D.q s)

lemma Zoom.depart (Z : S.Zoom w L) (hf : S.Flight D C i α) (hd : D.Basic)
    (hb : AnalyticAt ℝ B ((0,Z.q 0),β)) (he : Lifts C w L i β (Z.q 0) B)
    {t : ℝ → ℝ} (ht : AnalyticAt ℝ t 0) (ht₀ : t 0 = β)
    (ha : ∀ᶠ s in tiny, s^(V.δ w i)*t s = α s) :
    ∀ᶠ s in tiny, w.D 0 L s (B ((s,Z.q s),t s)) = D.q s := by
  have hz := tiny_limit.prodMk_nhds (Z.analytic.continuousAt.tendsto.comp tiny_limit)
  have hp := hz.prodMk_nhds (ht.continuousAt.tendsto.comp tiny_limit)
  rw [ht₀] at hp
  have hu := tiny_limit.prodMk_nhds (hb.continuousAt.tendsto.comp hp)
  have hc := (w.zoom_an 0 L (0,B ((0,Z.q 0),β))).continuousAt.tendsto
  rw [w.zoom_zero (w.ypos.trans_le Z.weight) (.inl rfl)] at hc
  filter_upwards [hp.eventually he,Z.state,hf,ha,(hc.comp hu).eventually C.return_space,
    hd.tends.eventually C.return_space] with s hs hz hf ha h₁ h₂
  simp only [Function.comp_apply,id_eq,world] at hs h₁
  rw [hz,ha,hf] at hs
  exact h₁.symm.trans ((congrArg C.read hs).trans h₂)

end Spot
end FastSector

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

lemma Record.original (f : Family B D F i X univ K) (C : Lens V) (j : Fin n) (ρ : ℝ) :
    ∀ᶠ s in tiny, C.write ((f.spot C j ρ).q s) = (f.segment j).q (s,ρ) := by
  filter_upwards [(Record.limit f j ρ).eventually C.return_state] with s he
  change C.write ((f.record C j).loc F (s,ρ)) = _
  rw [Record.loc]
  exact he

lemma Record.entry_state (f : Family B D F i X univ K) (j : Fin n) (s : ℝ) :
    (f.segment j).q (s,0) = f.entry j s := by
  simp only [segment,elapsed,strip,Visit.spent,zero_mul,zero_smul,add_zero]
  rfl

lemma Record.flight (f : Family B D F i X univ K) (C : Lens V) (j : Fin n) :
    (f.spot C j 0).Flight (f.spot C j 1) C (i j) (fun s => f.dur s j) := by
  have he := (component f.dur_analytic j).continuousAt.tendsto
  rw [f.dur_zero,Pi.zero_apply] at he
  filter_upwards [original f C j 0,original f C j 1,
    (tiny_limit.prodMk_nhds (he.comp tiny_limit)).eventually (f.strip_evolve j)] with s h₀ h₁ ht
  rw [h₀,h₁,entry_state]
  simp only [segment,elapsed,one_mul]
  exact ht.symm

end Hierarchy.Family

end STLC3
