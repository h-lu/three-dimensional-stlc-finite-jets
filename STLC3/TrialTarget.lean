/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TrialCorrection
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

structure Target (f : Family B D F i X univ K) (C : Lens V) (j : Fin n) (L : ℕ) where
  pos : ℝ × ℝ → Space
  smooth : AnalyticAt ℝ pos 0
  zero : pos 0 = 0
  base : ∀ᶠ s in tiny, pos (s,0) = 0
  face : ∀ᶠ d in 𝓝 (0:ℝ), pos (0,d) = (0,0,d)
  match_end : ∀ᶠ p in Tame.Preparation.box tiny ℝ, f.exitMap C j
    (p.1,(f.spot C j 0).q p.1+(f.spot C j 0).shift L p.1 (pos p)) =
    f.stop p.1+(p.1^L*p.2) • F.ez

lemma target (h : (f.spot C j 0).Basic) (hl : grain^L ≲ₐ (f.spot C j 0).y) :
    Nonempty (f.Target C j L) := by
  let S := f.spot C j 0
  have hx : orderAt S.x ≤ L := grain_index (hl.trans (h.narrow.weak.trans h.xr.2.2.1))
  have hy : orderAt S.y ≤ L := grain_index (hl.trans h.yr.2.2.1)
  have hL : 0 < L := by
    have he : 0 < orderAt S.y := Nat.cast_pos (α := ℝ) |>.mp h.yr.1
    exact he.trans_le hy
  obtain ⟨g,hg,h₀,hb,hf,he⟩ := correction h hL
  let G := fun p : ℝ × ℝ => (p.1^(L-orderAt S.x)*(g p).1,
    p.1^(L-orderAt S.y)*(g p).2.1,(g p).2.2)
  have ha : AnalyticAt ℝ G 0 :=
    (((analytic_fst _).fun_pow _).fun_mul ((analytic_fst _).comp hg)).prod
      ((((analytic_fst _).fun_pow _).fun_mul ((analytic_fst _).comp ((analytic_snd _).comp hg))).prod
        ((analytic_snd _).comp ((analytic_snd _).comp hg)))
  refine ⟨⟨G,ha,by simp only [G,h₀,Prod.fst_zero,Prod.snd_zero,mul_zero];rfl,?_,?_,?_⟩⟩
  · filter_upwards [hb] with s hs
    simp only [G,hs,Prod.fst_zero,Prod.snd_zero,mul_zero]; rfl
  · filter_upwards [hf] with d hd
    simp [G,hd]
  filter_upwards [he] with p hp
  have ht : S.shift L p.1 (G p) = p.1^L • g p := by
    simp only [Spot.shift,G,← mul_assoc,← pow_add,Nat.add_sub_of_le hx,Nat.add_sub_of_le hy]
    rfl
  exact (congrArg (fun v => f.exitMap C j (p.1,S.q p.1+v)) ht).trans hp

end Hierarchy.Family

end STLC3
