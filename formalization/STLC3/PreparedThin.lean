/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PreparedWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Comparison
open Tame Tame.Preparation
variable {α β : Type} {U : Ultrafilter α} {V : Ultrafilter β}
    {x y z s t c d m : ℝ}
    {i : α} {r : β} {T : β → Track} {Y : α × β → Track}

variable {D : β → Row} {R : Row} {δ η ρ τ C w b k : ℝ}
    {p q : Pair} {r₀ : ℝ → Pair}

variable {M : Pattern} {d : β → ℝ}

variable {rev : Bool} {γ : ℝ}


def Selected (V : Ultrafilter β) (T : β → Track) :=
  ∀ᶠ z in box V ℝ, (T z.1).target z.2 ∈ Ioo ((T z.1).lo z.2) ((T z.1).hi z.2) ∧
    (T z.1).fee < (T z.1).toRow.margin z.2 ((T z.1).target z.2)

lemma Prepared.thin (H : Prepared V (rows T)) (P : Panel V T)
    (hp : ∀ᶠ i in V, |(T i).gap| ≤ |(T i).H 0|) (he : Selected V T) : Thin V T := by
  have hc := H.corridor
  refine ⟨⟨P,hc.region,H.fee,hp,H.band,?_,hc.width_small,?_⟩,H.size,hc.travel,
    hc.positive,hc.narrow,H.cost⟩
  · exact he.mono fun _ h => ⟨Ioo_subset_Icc_self h.1,h.2⟩
  obtain ⟨γ,hγ,hh⟩ := H.rapid
  refine ⟨γ⁻¹,inv_pos.mpr hγ,?_⟩
  filter_upwards [(box_zero V ℝ).eventually hh,(box_zero V ℝ).eventually he] with i hi ht
  rw [le_inv_mul_iff₀ hγ]
  apply (mul_le_mul_of_nonneg_left ht.2.le hγ.le).trans
  have heq : (rows T i).clockLine 0 ((T i).target 0) = (T i).F := by
    simp [rows,Row.clockLine,Track.F,Track.clock,Track.point,Track.target]
    rfl
  rw [← heq]
  exact hi _ (Ioo_subset_Icc_self ht.1)

theorem Joint.ready (J : Joint U V Y)
    (H : ∀ᶠ i in U, Prepared V (rows (sectionAt Y i)))
    (P : ∀ᶠ i in U, Panel V (sectionAt Y i))
    (hp : ∀ᶠ i in tower U V, |(Y i).gap| ≤ |(Y i).H 0|)
    (he : ∀ᶠ i in U, Selected V (sectionAt Y i)) :
    ∃ M : Pattern, ∀ᶠ i in U, Window V (rows (sectionAt Y i)) M
      (Row.centreD ∘ (rows (sectionAt Y i))) := by
  refine J.windows ?_ (H.mono fun _ h => h.corridor)
    (H.mono fun _ h => h.positive.mono fun _ hi => hi.le)
  filter_upwards [H,P,tower_iff.mp hp,he] with i h p hp he
  exact h.thin p hp he

end Comparison
end STLC3
