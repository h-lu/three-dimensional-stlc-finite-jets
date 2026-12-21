/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Plan
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System

variable {m : ℕ} {X : System m} {B : Region X} {δ d T : ℝ}
  {S : Set (State × ℝ)} {L : Layout m} {o : Offer}

lemma WordRadius.mono (h : WordRadius B d) (hδ : 0 < δ) (hle : δ ≤ d) :
    WordRadius B δ :=
  ⟨hδ, hle.trans_lt h.rad, hle.trans_lt h.hor, fun hw ht ha =>
    h.valid hw (ht.trans hle) (ha.trans hle)⟩

structure Chart (B : Region X) (δ : ℝ) : Prop extends WordRadius B δ where
  zero : ∀ (j : Label m) {a}, ‖a‖ ≤ δ → X.evolve (corner_cube j) 0 a = a
  analytic : ∀ (j : Label m) {a : State} {t : ℝ}, ‖a‖ ≤ δ → |t| ≤ δ →
    AnalyticAt ℝ (Function.uncurry (X.evolve (corner_cube j))) (t,a)
  deriv : ∀ (j : Label m) {a : State} {t : ℝ}, ‖a‖ ≤ δ → |t| ≤ δ →
    HasDerivAt (fun s => X.evolve (corner_cube j) s a)
      (X.vertex j (X.evolve (corner_cube j) t a)) t
  add : ∀ (j : Label m) {a : State} {s t : ℝ}, ‖a‖ ≤ δ → |s| ≤ δ → |t| ≤ δ →
    X.evolve (corner_cube j) (s+t) a =
      X.evolve (corner_cube j) t (X.evolve (corner_cube j) s a)

lemma chart_exists (B : Region X) : ∃ δ, Chart B δ := by
  obtain ⟨r,hr⟩ := wordRadius_exists B
  obtain ⟨d,hd,hh⟩ := Metric.eventually_nhds_iff_ball.mp
    (show ∀ᶠ p in 𝓝 (0:ℝ × ℝ × State), ∀ j : Label m,
      X.evolve (corner_cube j) 0 p.2.2 = p.2.2 ∧
      AnalyticAt ℝ (Function.uncurry (X.evolve (corner_cube j))) p.2 ∧
      HasDerivAt (fun s => X.evolve (corner_cube j) s p.2.2)
        (X.vertex j (X.evolve (corner_cube j) p.2.1 p.2.2)) p.2.1 ∧
      X.evolve (corner_cube j) (p.1+p.2.1) p.2.2 =
        X.evolve (corner_cube j) p.2.1 (X.evolve (corner_cube j) p.1 p.2.2) by
      rw [eventually_all]
      intro j
      have ht := (continuousAt_snd (p := (0:ℝ × ℝ × State))).tendsto
      have ht' := (continuousAt_snd (p := (0:ℝ × State))).tendsto
      filter_upwards [ht.eventually (ht'.eventually X.evolve_zero_time),
        ht.eventually (X.evolve_analytic (corner_cube j)).eventually_analyticAt,
        ht.eventually (X.evolve_deriv (corner_cube j)),X.evolve_add (corner_cube j)]
        with p h₀ h₁ h₂ h₃
      exact ⟨h₀ _,h₁,h₂,h₃⟩)
  let δ := min r (d/2)
  have hp : 0 < δ := lt_min hr.pos (half_pos hd)
  have hl : δ < d := (min_le_right _ _).trans_lt (half_lt_self hd)
  have hv {a : State} {s t : ℝ} (ha : ‖a‖ ≤ δ) (hs : |s| ≤ δ) (ht : |t| ≤ δ) :=
    hh (s,t,a) (by
      rw [mem_ball,dist_zero_right,Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
      exact max_lt (hs.trans_lt hl) (max_lt (ht.trans_lt hl) (ha.trans_lt hl)))
  have hz : |(0:ℝ)| ≤ δ := by simpa using hp.le
  exact ⟨δ,hr.mono hp (min_le_left _ _),fun j _ ha => (hv ha hz hz j).1,
    fun j _ _ ha ht => (hv ha hz ht j).2.1,fun j _ _ ha ht => (hv ha hz ht j).2.2.1,
    fun j _ _ _ ha hs ht => (hv ha hs ht j).2.2.2⟩

namespace Chart
variable (h : Chart B δ)
include h

lemma offer_bound (ht : T ≤ δ) (hS : ∀ s ∈ S, ‖s.1‖ + B.M*T ≤ δ)
    (ho : o ∈ X.offers S L T) : ‖o.1.1‖ ≤ δ := by
  obtain ⟨s,hs,w,_,hw,htw,rfl⟩ := ho
  have hb := (add_le_add (le_refl ‖s.1‖) (mul_le_mul_of_nonneg_left htw B.Mpos.le)).trans
    (hS s hs)
  exact (h.run_bound hw (htw.trans ht) hb).trans hb

/-- Compactness for an arbitrary finite list, with a single threshold for
all lengths, labels and factors. Sources are not presumed reachable. -/
theorem compact (hc : IsCompact S) (hT : 0 ≤ T) (ht : T ≤ δ)
    (hS : ∀ s ∈ S, ‖s.1‖ + B.M*T ≤ δ) (L : Layout m) :
    IsCompact (X.offers S L T) := by
  induction L using List.reverseRecOn with
  | nil =>
    have he : X.offers S [] T = (fun s => (s,0,0)) '' S := by
      ext o
      constructor
      · rintro ⟨s,hs,w,hw,_,_,rfl⟩
        have : w = [] := List.map_eq_nil_iff.mp hw
        subst w
        exact ⟨s,hs,rfl⟩
      · rintro ⟨s,hs,rfl⟩
        exact ⟨s,hs,[],rfl,Plan.pos_nil,hT,rfl⟩
    rw [he]
    exact hc.image (by fun_prop)
  | append_singleton l i ih =>
    rw [offers_append]
    apply IsCompact.image_of_continuousOn
    · exact (ih.prod isCompact_Icc).inter_right (isClosed_le (by fun_prop) continuous_const)
    · intro p hp
      have ha := h.offer_bound ht hS (L := l) (o := p.1) hp.1.1
      have hd : |p.2| ≤ δ := by rw [abs_of_nonneg hp.1.2.1]; exact hp.1.2.2.trans ht
      have he := (h.analytic i.1 ha hd).continuousAt.comp
        (f := fun r : Offer × ℝ => (r.2,r.1.1.1)) (x := p) (by fun_prop)
      apply ContinuousAt.continuousWithinAt
      exact (he.prodMk (by fun_prop)).prodMk (by fun_prop)

end Chart
end System
end STLC3
