/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import STLC3.Theorem12

/-!
An external consumer of the proof. Spell out the two statements in the
notation of (1.1)–(1.4), including completed Lebesgue measurability on
the actual interval, the coordinate derivatives, and the order of choice.
-/
open MeasureTheory Metric Set
open STLC3
noncomputable section
namespace PaperCheck

variable {m : ℕ}

def measurableOnInterval (u : ℝ → Fin m → ℝ) (τ : ℝ) : Prop :=
  ∀ s : Set (Fin m → ℝ), MeasurableSet s →
    NullMeasurableSet ((u ⁻¹' s) ∩ Icc 0 τ) volume

def endpoints (f : Field) (g : Fin m → Field) (T : ℝ) : Set State :=
  {x | ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ T ∧ ∃ (u : ℝ → Fin m → ℝ) (q : ℝ → State),
    measurableOnInterval u τ ∧ (∀ t ∈ Icc 0 τ, ∀ j, |u t j| ≤ 1) ∧
    q 0 = 0 ∧ AbsolutelyContinuousOnInterval q 0 τ ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 τ),
      HasDerivAt q (f (q t) + ∑ j, (u t j) • g j (q t)) t) ∧ q τ = x}

def controllable (f : Field) (g : Fin m → Field) : Prop :=
  ∃ δ > (0 : ℝ), ∀ T, 0 < T → T < δ → (0 : State) ∈ interior (endpoints f g T)

def agrees (f : Field) (g : Fin m → Field) (f' : Field) (g' : Fin m → Field) (N : ℕ) : Prop :=
  ∀ k ≤ N, (∀ i : Fin k → Fin 3, mixed k i f' 0 = mixed k i f 0) ∧
    ∀ j i, mixed k i (g' j) 0 = mixed k i (g j) 0

def statement : Prop :=
  ∀ (m : ℕ) (f : Field) (g : Fin m → Field),
    AnalyticAt ℝ f 0 → (∀ j, AnalyticAt ℝ (g j) 0) → f 0 = 0 → controllable f g →
    (∃ c p δ : ℝ, 0 < c ∧ 0 < p ∧ 0 < δ ∧
      ∀ T : ℝ, 0 < T → T < δ → ball (0 : State) (c * T ^ p) ⊆ endpoints f g T) ∧
    (∃ N : ℕ, 0 < N ∧ ∀ (f' : Field) (g' : Fin m → Field),
      AnalyticAt ℝ f' 0 → (∀ j, AnalyticAt ℝ (g' j) 0) → agrees f g f' g' N →
      controllable f' g')

theorem measurable_iff (u : ℝ → Fin m → ℝ) (τ : ℝ) :
    measurableOnInterval u τ ↔ AEMeasurable u (volume.restrict (Icc 0 τ)) := by
  have hs : NullMeasurableSet (Icc 0 τ) volume := measurableSet_Icc.nullMeasurableSet
  constructor
  · intro h
    exact NullMeasurable.aemeasurable fun s h' => (nullMeasurableSet_restrict hs).2 (h s h')
  exact fun h s h' => (nullMeasurableSet_restrict hs).1 (h.nullMeasurable h')

theorem endpoints_eq (X : System m) (T : ℝ) : endpoints X.drift X.input T = X.reachable T := by
  ext x
  constructor
  · rintro ⟨τ, hτ, ht, u, q, hu, hc, h₀, ha, he, hx⟩
    exact ⟨τ, hτ, ht, u, q, ⟨(measurable_iff u τ).1 hu, hc⟩, ⟨h₀, ha, he⟩, hx⟩
  rintro ⟨τ, hτ, ht, u, q, ⟨hu, hc⟩, ⟨h₀, ha, he⟩, hx⟩
  exact ⟨τ, hτ, ht, u, q, (measurable_iff u τ).2 hu, hc, h₀, ha, he, hx⟩

theorem controllable_iff (X : System m) : controllable X.drift X.input ↔ X.STLC := by
  simp only [controllable, endpoints_eq, System.STLC]

theorem ball_iff (X : System m) : (∃ c p δ : ℝ, 0 < c ∧ 0 < p ∧ 0 < δ ∧
    ∀ T : ℝ, 0 < T → T < δ → ball (0 : State) (c * T ^ p) ⊆ endpoints X.drift X.input T) ↔
    X.PowerBall := by
  simp only [endpoints_eq, System.PowerBall]

theorem statement_iff : statement ↔ STLC3.Theorem_1_2 := by
  constructor
  · intro h m X h₀ hc
    obtain ⟨hb, N, hn, hj⟩ := h m X.drift X.input X.drift_analytic X.input_analytic h₀
      ((controllable_iff X).2 hc)
    exact ⟨(ball_iff X).1 hb, N, hn, fun Y he => (controllable_iff Y).1
      (hj Y.drift Y.input Y.drift_analytic Y.input_analytic (System.sameJet_iff_mixed.mp he))⟩
  intro h m f g hf hg h₀ hc
  let X : System m := ⟨f, g, hf, hg⟩
  obtain ⟨hb, N, hn, hj⟩ := h m X h₀ ((controllable_iff X).1 hc)
  refine ⟨(ball_iff X).2 hb, N, hn, ?_⟩
  intro f' g' hf' hg' he
  let Y : System m := ⟨f', g', hf', hg'⟩
  exact (controllable_iff Y).2 (hj Y (System.sameJet_iff_mixed.mpr he))

theorem verified : statement := statement_iff.mpr STLC3.theorem_1_2

#print statement
#print axioms statement_iff
#print axioms verified
end PaperCheck
