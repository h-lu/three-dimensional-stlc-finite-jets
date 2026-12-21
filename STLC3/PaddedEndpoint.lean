/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PaddedSolution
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

open FastSector.PolynomialFlow MatchEnd
variable {J : Individual C (i x)} {J' : Individual C (i z)}
    {R₀ : (f.spot C x 1).Extension L J} {R₁ : (f.spot C z 0).Extension L J'}
    {U : (f.spot C z 0).Shifted L R₀.down} {T₀ : f.Target C z L}

namespace MatchEnd.Solution
variable (E : Solution (residual R₀ R₁ U T₀) (heightPart R₀ R₁))
    (A : f.Revision x z L (R₀.opening.state C) (U.state C))

def word (p : Free) := f.splice x z p.1 (E.part A p)

lemma word_an : AnalyticAt ℝ (E.word A) 0 :=
  (((Visit.after f x).regular.comp_of_eq (analytic_fst (0:Free)) rfl).fun_add (E.part_an A)).fun_add
    ((Times.last_analytic _ _).comp (f.dur_analytic.comp_of_eq (analytic_fst (0:Free)) rfl))

lemma word_zero : E.word A 0 = 0 := by
  change (Visit.after f x).pre 0 + E.part A 0 + Times.last z.val (f.dur 0) = 0
  rw [(Visit.after f x).init,E.part_zero,f.dur_zero,last_zero,add_zero,add_zero]

lemma word_base (he : x < z) : ∀ᶠ s in tiny, E.word A (s,0) = f.dur s := by
  filter_upwards [A.base,E.base] with s ha hh
  have hp : E.plug (s,0) = (s,0) := by unfold plug; rw [hh.1]; rfl
  simp only [word,part,padded,hp,ha,hh.2.1,Spot.Extension.lapse_start,zero_smul,zero_add,
    add_zero,f.splice_id he]

lemma word_live (hx : f.Live x) (hz : f.Live z) :
    ∀ᶠ p in variations, ∀ k, ¬f.Live k → E.word A p k = 0 := by
  have hd : ∀ᶠ s in tiny, ∀ k, ¬f.Live k → f.dur s k = 0 := by
    refine eventually_all.mpr fun k => ?_
    by_cases h : f.Live k
    · exact Eventually.of_forall fun _ hn => (hn h).elim
    exact ((f.dead_zero h).filter_mono tiny_le).mono fun _ he _ => he
  filter_upwards [E.plug_limit.eventually A.live,tendsto_fst.eventually hd] with p hp hh k hk
  have hl : k ≠ x := fun h => hk (h.symm ▸ hx)
  have hr : k ≠ z := fun h => hk (h.symm ▸ hz)
  simp [word,splice,Visit.after_pre,Times.last,part,padded,unit_apply,hl,hr,hp k hk,hh k hk]

lemma word_flow (he : x < z) :
    ∀ᶠ p in variations, endpoint i X (f.start p.1) (E.word A p) =
      f.stop p.1+(p.1^L*E.z p) • F.ez := by
  have hs : Tendsto (fun p : Free => p.1) variations (𝓝 0) := tiny_limit.comp tendsto_fst
  have ht := (E.part_an A).continuousAt.tendsto
  rw [E.part_zero] at ht
  have hu := (trial_zero A.smooth A.small).comp E.plug_limit
  have ha := (left_an (R₀ := R₀)).continuousAt.tendsto
  have hb := E.right_an.continuousAt.tendsto
  simp only [Prod.fst_zero,Spot.Extension.lapse_zero] at ha hb
  have hq : Tendsto (fun p : Free => (Visit.after f x).q p.1) variations (𝓝 0) :=
    ((Visit.after f x).q_limit.mono_left tiny_le).comp tendsto_fst
  filter_upwards [f.splice_flow he hs (ht.mono_left variations_le),
    padded_flow i X he hu (ha.mono_left variations_le) (hb.mono_left variations_le) hq,
    E.plug_limit.eventually A.supported,E.plug_limit.eventually R₀.launch,
    E.plug_limit.eventually A.motion,E.fitted,tendsto_fst.eventually (Record.original f C x 1)]
    with p hh hm hu' hl hd hf ho
  have ht' : X.evolve (corner_cube (i x)) (R₀.lapse p.1 p.2) ((Visit.after f x).q p.1) =
      R₀.opening.state C (E.plug p) := by
    rw [← f.last_state x p.1,← ho]
    exact hl
  have he' : endpoint i X ((Visit.after f x).q p.1) (E.part A p) =
      X.evolve (corner_cube (i z)) (R₁.lapse p.1 (E.y p))
        (endpoint i X (X.evolve (corner_cube (i x)) (R₀.lapse p.1 p.2)
          ((Visit.after f x).q p.1)) (A.dur (E.plug p))) := hm hu'
  rw [word,hh (fun _ hk => padded_left he hu' _ _ hk) (fun _ hk => padded_right he hu' _ _ hk),
    he',ht',hd,hf]

end MatchEnd.Solution

end Hierarchy.Family

end STLC3
