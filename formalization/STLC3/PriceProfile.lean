/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TrialGerm

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Times
open Param

variable {m n : ℕ} {X : System m} {F : Frame} {b : ℝ≥0} {S : Set (Times n)}
    {i : Fin n → Label m} {j : Label m} {p : Times n} {Q : Set State}

/-- Prices are s^exponent times freely variable factors. The duration
pattern is fixed on an open neighbourhood for all small positive s. -/
structure Profile (F : Frame) (i : Fin n → Label m) (X : System m) (j : Label m)
    (Q : Set State) (p : Times n) where
  exponent : ℕ
  pos : 0 < exponent
  start : Times n × ℝ → State
  normal : Times n × ℝ → (Plane →L[ℝ] ℝ)
  duration : Times n × ℝ → Times n
  tolerance : Times n × ℝ → ℝ
  germ : TrialGerm F i X j Q p start normal duration (fun z => z.2^exponent) tolerance
  orders : ∀ r, Vanishing (fun z => duration z r) p

theorem profile (hs : Large S) (hq : FiniteTest (fun x => x ∈ Q))
    (hp : ∀ ρ ∈ S, Possible F i X j b Q ρ) :
    ∃ p ∈ S, Nonempty (Profile F i X j Q p) := by
  obtain ⟨T,hT,hl,q,g,t,l,ε,h⟩ := trial_germs hs hq hp
  have h₁ := unit_form hl (fun p h' => (h p h').price)
  have h₂ := unit_form_all (g := fun r z => t z r) h₁ (fun p h' r =>
    ((ContinuousLinearMap.proj r : Times n →L[ℝ] ℝ).analyticAt _).comp (h p h'.1).duration)
  obtain ⟨p,⟨hT',hu⟩,hd⟩ := h₂.exists
  have hh := h p hT'
  have h₀ := hh.line.mono (fun _ hs => hs.price.1)
  obtain ⟨k,u,ha,hu₀,he⟩ := (hu.vanish hh.price_zero
    (h₀.mono fun _ h => h.le)).positive h₀.frequently
  obtain ⟨v,hv,hv₀,hv'⟩ := Param.normalize (Nat.succ_pos k) ha hu₀ he
  refine ⟨p,hT hT',⟨⟨k+1,Nat.succ_pos _,_,_,_,_,hh.reparam hv hv₀ hv',?_⟩⟩⟩
  intro r
  have hd₀ := (hd r).vanish (by rw [hh.duration_zero]; rfl)
    (hh.line.mono (fun _ hs => hs.critical.pos r))
  exact hd₀.reparam hv hv₀

namespace Profile

variable (h : Profile F i X j Q p)
def ActiveAt (r : Fin n) := PositiveOrder (fun z => h.duration z r) p

theorem mask :
    ∀ᶠ z in 𝓝 (p,(0:ℝ)), 0 < z.2 →
      ∀ r, (0 < h.duration z r ↔ h.ActiveAt r) ∧
        (h.duration z r = 0 ↔ ¬ h.ActiveAt r) := by
  suffices ∀ r, ∀ᶠ z in 𝓝 (p,(0:ℝ)), 0 < z.2 →
      (0 < h.duration z r ↔ h.ActiveAt r) ∧
      (h.duration z r = 0 ↔ ¬ h.ActiveAt r) from
    (eventually_all.mpr this).mono (fun _ h hz r => h r hz)
  intro r
  by_cases hr : h.ActiveAt r
  · filter_upwards [PositiveOrder.pos hr] with z hz ht
    exact ⟨iff_of_true (hz ht) hr,iff_of_false (hz ht).ne' (not_not.mpr hr)⟩
  filter_upwards [(h.orders r).resolve_right hr] with z hz _
  exact ⟨iff_of_false (not_lt_of_ge hz.le) hr,iff_of_true hz hr⟩

theorem active_iff (r : Fin n) :
    h.ActiveAt r ↔ ∃ᶠ s in 𝓝[>] (0:ℝ), 0 < h.duration (p,s) r := by
  refine ⟨fun hr => ?_,(h.orders r).positive⟩
  apply Eventually.frequently
  filter_upwards [(vertical p).eventually h.mask,self_mem_nhdsWithin] with s hs hp
  exact (hs hp r).1.mpr hr

end Profile
end Times
end STLC3
