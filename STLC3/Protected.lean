/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.NoContact
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


variable {m : ℕ} {X : System m} {D : PriceData X} {F : Frame} {b : ℝ≥0}
    {x : Plane} {s r : State × ℝ} {l δ : ℝ} {w u v : Plan m} {a c : State}
    {B : X.Region}

variable {U : Set State} {α : ℝ}

namespace PriceData

/-- The return-side comparison for every prefix, independent of prices. -/
def Protected (D : PriceData X) (F : Frame) (α : ℝ) (U : Set State) :=
  ∀ s ∈ D.S, ∀ w : Plan m, w.length ≤ D.L.length → w.Positive → w.time ≤ D.T →
    ∀ y ∈ U, F.gain α (w.finish X s.1) y ≤ 0

lemma Protected.start (h : D.Protected F α U) (hs : s ∈ D.S) (ha : a ∈ U) :
    F.gain α s.1 a ≤ 0 :=
  h s hs [] (Nat.zero_le _) Plan.pos_nil D.pos.le a ha

lemma Protected.prefix (h : D.Protected F α U) (hw : D.Optimal F b l x s w)
    (g : w.Slice X s.1 u v) (ha : a ∈ U) : F.gain α (u.finish X s.1) a ≤ 0 :=
  h s hw.source u (g.length.trans (by rw [← hw.layout]; simp [Plan.layout])) g.before
    (g.time_le.trans hw.time) a ha

theorem Protected.avoid (h : D.Protected F α U) (hw : D.Optimal F b l x s w)
    (g : w.Slice X s.1 u v) (hl : 0 < l) (hs : F.restartRate b D.B*w.time < 1)
    (ht : 0 < u.time) (hr : r ∈ D.S) (ha : r.1 ∈ U) :
    F.P (u.finish X s.1) ≠ F.P r.1 := by
  intro he
  have hh := h.prefix hw g ha
  rw [Frame.gain,he,sub_self,norm_zero,mul_zero,sub_zero] at hh
  exact (sub_pos.mpr (hw.no_contact g hr hl hs ht he)).not_ge hh

theorem Protected.both (h : D.Protected F α U) (hw : D.Optimal F b l x s w)
    (g : w.Slice X s.1 u v) (hl : 0 ≤ l) (hs : Optimal.Light D F b w)
    {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ (1-F.restartRate b D.B*v.time)*(l*u.cost)) :
    let q := u.finish X s.1
    (∀ a ∈ U, F.Z a - α*‖F.P q-F.P a‖ ≤ F.Z q + y) ∧
    ∀ r ∈ D.S, F.Z q + y ≤ F.Z r.1 + 2*b*‖F.P r.1-F.P q‖ := by
  refine ⟨fun a ha => ?_,fun r hr => hw.raised g hr hl hs hy'⟩
  have hh := h.prefix hw g ha
  unfold Frame.gain at hh
  linarith only [hh,hy]

end PriceData

namespace System.Front

variable {S V : ℝ → Set State} {R H : ℝ}

theorem protect (h : X.Front F.Z R S) (h' : X.opposite.Front (-F.Z) H V)
    (ho : F.Oriented X) (hX : X.drift 0 = 0) (hf : ¬X.PowerBall)
    (ha : 0 < α) (N : ℕ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      (∀ A : PriceData X, A.S ⊆ S t ×ˢ {0} → A.T ≤ t → A.L.length ≤ N →
        A.Protected F α (V t)) ∧
      (∀ B : PriceData X.opposite, B.S ⊆ V t ×ˢ {0} → B.T ≤ t → B.L.length ≤ N →
        B.Protected F.flip α (S t)) := by
  filter_upwards [h.schedules h' ho hX hf ha N,self_mem_nhdsWithin] with t ht hp
  have hp' : 0 ≤ t := le_of_lt hp
  have he : Word.Positive ([] : Schedule m) () := by simp [Word.Positive]
  constructor
  · intro A hA hT hN s hs w hw hw' hw'' y hy
    exact ht _ (hA hs).1 y hy w.schedule [] (by simpa [Plan.schedule] using hw.trans hN)
      (Nat.zero_le _) hw' he (hw''.trans hT) hp'
  intro A hA hT hN s hs w hw hw' hw'' y hy
  have hh := ht y hy _ (hA hs).1 [] w.schedule (Nat.zero_le _)
    (by simpa [Plan.schedule] using hw.trans hN) he hw' hp' (hw''.trans hT)
  rw [Frame.gain,Frame.flip_P,Frame.flip_P,Frame.flip_Z,Frame.flip_Z,neg_sub_neg,
    norm_sub_rev]
  exact hh

end System.Front
end STLC3
