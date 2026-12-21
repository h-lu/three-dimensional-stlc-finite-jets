/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ReplaceFlow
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
open FastSector.Spot.Detour
variable (G : Spare i V y x)
    (D₀ : (f.spot C x 1).Detour (f.spot C y 1) (f.spot C z 0) J ρ M)



def swap (s : ℝ) := G.triple (firstTime (f.spot C x 1) (f.spot C y 1) ρ s) (D₀.t s) (D₀.lastTime s)

variable {P : FastSector.Pattern C} (h : ((f.spot C x 1)).Charged P (i x) false (f.slotCharge x))
    (hd : ((f.spot C y 1)).Basic) (he : ((f.spot C z 0)).Basic) (hr : 0 < ρ)
    (hx : ((f.spot C x 1)).x ≪ₐ ((f.spot C y 1)).x) (hx' : ((f.spot C z 0)).x ≪ₐ ((f.spot C x 1)).x)
include h hd hx hr hx'

lemma swap_limit : Tendsto (G.swap D₀) tiny (𝓝 0) :=
  G.limit ((first_size ρ hd hx).2.faint hd.small) (D₀.short h)
    ((D₀.last_size hr h.toBasic hx').2.faint h.small)

lemma swap_nn : ∀ᶠ s in tiny, 0 ≤ G.swap D₀ s := by
  filter_upwards [along_pos.mp (first_size ρ hd hx).1,along_pos.mp (D₀.time_pos hr h),
    along_pos.mp (D₀.last_size hr h.toBasic hx').1] with s hp hq hw
  exact G.nonneg hp.le hq.le hw.le

include he
lemma swap_exact (hn : C.ε < 0) (hg : J.amount (f.spot C x 1) ≲ₐ M) (hm : M ≪ₐ 1) :
    ∀ᶠ s in tiny, endpoint i X ((Visit.after f y).q s) (G.swap D₀ s) =
      C.write (landing (f.spot C z 0) D₀.z s) := by
  have hf := G.flow ((first_size ρ hd hx).2.faint hd.small) (D₀.short h)
    ((D₀.last_size hr h.toBasic hx').2.faint h.small) (C.write_limit.comp hd.tends)
  filter_upwards [hf,Spot.Detour.start hn h.toBasic hd ρ,D₀.motion,D₀.stop hn h.toBasic he hg hm,
    Record.original f C y 1] with s hs ha hb hc hh
  simp only [Function.comp_apply] at hs
  rw [← f.last_state y s,← hh,swap,hs,ha,hb,hc]
  rfl

lemma swap_compare (A : f.Scene b α μ R k) (hz : x < z) (hn : C.ε < 0)
    (hg : J.amount (f.spot C x 1) ≲ₐ M) (hm : M ≪ₐ 1) (ht : ((f.spot C z 0)).z ≲ₐ M) :
    Slack (((f.spot C z 0)).z+f.paid x) (along tiny D₀.z+(f.paid y+f.levy (G.swap D₀))) M := by
  exact A.splice_compare he hm ht (D₀.new_height hg)
    (G.swap_limit D₀ h hd hr hx hx') (G.swap_nn D₀ h hd hr hx hx')
    (Eventually.of_forall fun _ => G.support hz _ _ _)
    (G.start.trans (G.order.trans (G.stop.trans hz))) hz
    (G.swap_exact D₀ h hd he hr hx hx' hn hg hm)

end Spare
end Hierarchy.Family

end STLC3
