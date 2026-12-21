/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlowCoordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open Scale Tame.Preparation Tame.OnStrip SecondOrder

open Tame Tame.Radius

namespace FlowWord
variable {κ : Type} {n m : ℕ} {G : FlowWord κ n} {i j a : Fin n}
    {L : Axis} {r M N : Value tiny} {u v : ℝ → ℝ} {w : ℝ} {b e : κ}
    {W V : Field}

variable {o : State}

namespace Reference
variable (H : G.Reference a o M e)
include H

lemma basis (i : Fin n) (hu : Inside u) :
    ∀ᶠ s in tiny, (G.A i).Independent G.F (G.Y e) s (s,u s) := by
  have hp : ∀ᶠ s in tiny, G.p i u s (G.F.point 0 1) ≠ 0 := by
    apply Ultrafilter.eventually_not.mpr
    intro he
    have hg := H.slow.vertical_unit i hu
    rw [along_eq.mpr he] at hg
    exact one_ne_zero hg.zero
  have hd : ∀ᶠ s in tiny, area G.F (G.J i u s) (G.value i u (G.Y e) s) ≠ 0 :=
    Ultrafilter.eventually_not.mpr (fun he => H.ne i hu (along_eq.mpr he))
  filter_upwards [H.slow.moving i hu,(H.slow.limit i hu).eventually
    (H.slow.field e).eventually_analyticAt,hp,hd] with s hs hf hz he
  exact ⟨hs.state,hs.dual,hf,hz,he⟩

lemma core (i : Fin n) (hu : Inside u) : (G.site e i u).Core :=
  ⟨(H.basis i hu).mono fun _ he => he.valid,H.slow.vertical_unit i hu,H.slow.positive,
    one_pos,le_rfl,H.slow.dual_bound i hu,mag_const _,
    mag_limit ((H.slow.field e).continuousAt.tendsto.comp (H.slow.limit i hu)),
    (H.letter i hu e).derivative,(H.slow.charge_bound i hu).2⟩

lemma moving (i : Fin n) (hu : Inside u) :
    0 < (G.site e i u).a (G.sample i u (G.Y (G.l i))) := by
  rw [coord_eq]
  exact H.positive i u hu

lemma price_speed (i : Fin n) (hu : Inside u) :
    G.charge ≲ₐ (G.site e i u).a (G.sample i u (G.Y (G.l i)))*M := by
  have hd : G.det i u (G.Y e) ≲ₐ G.radius a*M :=
    (H.area_le i u _).trans (H.error_ad i hu e e 0)
  have hh := ((H.slow.horizontal i hu).mul_right _).trans (H.slow.crossing i u hu)
  have he := hd.mul_left (G.det i u (G.Y (G.l i))/G.det i u (G.Y e))
  rw [div_mul_cancel₀ _ (H.ne _ hu),mul_comm (G.radius a) M,← mul_assoc] at he
  rw [coord_eq]
  exact (hh.trans he).swap.cancel H.slow.radius_ne

lemma first (i : Fin n) (hu : Inside u) :
    (G.site e i u).FirstScale (G.sample i u (G.Y (G.l i))) M :=
  ⟨rfl,H.row₁ _ hu,H.row₂ _ hu,H.payments _ hu _,H.price_speed i hu,
    (H.coordinates i hu (G.l i) 1).1,(H.coordinates i hu (G.l i) 1).2⟩

lemma column (i : Fin n) (hu : Inside u) (b : κ) :
    (G.site e i u).c (G.sample i u (G.Y b))*(G.site e i u).πE ≲ₐ 1 :=
  (H.first i hu).column (H.core i hu) (H.letter _ hu _).first (H.letter _ hu b)
    (H.payments _ hu _)

end Reference
end FlowWord
end Transport
end STLC3
