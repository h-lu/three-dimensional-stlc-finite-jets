/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ProfileLower

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Times

open Plan Positions Param

variable {m n : ℕ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {a : Label m} {p : Times n} {Q : Set State}
    {q : State} {L : Plane →L[ℝ] ℝ} {l K ε : ℝ} {t : Times n}

lemma plan_letters (i : Fin n → Label m) (p t : Times n) :
    (plan i p t).letters = List.ofFn i := by rw [plan,letters,List.map_ofFn]; rfl

structure Tested (w : Plan m) (X : System m) (r : Axis) (q : State) (l K : ℝ) : Prop where
  valid : ∃ δ, w.Inside X.region δ q
  paired : w.Paired X r q l
  pos : 0 < l
  spread : w.layout.Spread K
  efficient : w.Efficient
  uncovered : ¬ w.Covered (alphabet m)

lemma trial_tested (X : System m) (hK : 1 ≤ K) :
    ∀ᶠ ε in 𝓝 (0:ℝ), ∀ {i : Fin n → Label m} {a p q L t l},
      p ∈ Box K n → Trial F i X a l p q L t ε →
        Tested (plan i p t) X (F.normal L) q l K := by
  obtain ⟨δ,hδ⟩ := System.chart_exists X.region
  have hs := (show ContinuousAt (fun ε : ℝ => ε + X.region.M*ε) 0 by
    fun_prop).tendsto.eventually_le_const (by simpa using hδ.pos)
  filter_upwards [hs,ge_mem_nhds (zero_lt_one' ℝ)] with ε he hε i a p q L t l hp h
  have hf := h.inside hδ he
  have hh := paired h.critical h.marginal hf.toFits
  have h₁ : ∀ r, 0 ≤ p r := fun r => zero_le_one.trans (hp.1 r).le
  have h₂ : ∀ b ∈ (plan i p t).layout, 0 ≤ b.2 := by
    rw [Times.layout]
    exact fun _ hw => zero_le_one.trans (table_pos (fun r => (hp.1 r).le) _ hw)
  exact ⟨⟨δ,hf⟩,hh,h.price.1,box_spread hp _ _,hh.efficient hf h.price.1
    (box_spread hp _ _) hK h₂,hh.uncovered hf (mem_alphabet a) (h.beats hε h₁)⟩

lemma Profile.tested (h : Profile F i X a Q p) (hp : p ∈ Box K n) (hK : 1 ≤ K) :
    ∀ᶠ z in 𝓝 (p,(0:ℝ)), 0 < z.2 →
      Tested (plan i z.1 (h.duration z)) X (F.normal (h.normal z))
        (h.start z) (z.2^h.exponent) K := by
  have ht := h.germ.tolerance.continuousAt.tendsto
  rw [h.germ.zero] at ht
  filter_upwards [h.germ.holds,ht.eventually (trial_tested (F := F) (n := n) X hK),
    continuousAt_fst.eventually (eventually_mem_set.mpr ((box_open K n).mem_nhds hp))]
    with z hz he hρ hs
  exact he hρ (hz hs).2

theorem Tested.design {w : Plan m} {r : Axis} {d : ℕ} (h : Tested w X r q l K)
    (hK : 1 ≤ K) (hd : 2 ≤ d) (hw : w.letters = tree d (alphabet m)) :
    ∃ u z v I, w = u ++ z ++ v ∧ I.Sublist (alphabet m) ∧ Stopped d I z ∧
      Design X (v.pull X r (z.finish X (u.finish X q))) (u.finish X q) l K d I z := by
  obtain ⟨δ,hf⟩ := h.valid
  obtain ⟨u,z,v,I,he,hI,hs⟩ := stop hd (nodup_alphabet m) hw h.efficient hf.pos h.uncovered
  subst w
  exact ⟨u,z,v,I,rfl,hI,hs,h.paired.stopped_design hf h.pos h.spread
    (zero_lt_one.trans_le hK) hs⟩

theorem Profile.design {d : ℕ} (h : Profile F i X a Q p) (hp : p ∈ Box K n)
    (hK : 1 ≤ K) (hd : 2 ≤ d) (hi : List.ofFn i = tree d (alphabet m)) :
    ∀ᶠ z in 𝓝 (p,(0:ℝ)), 0 < z.2 → ∃ u w v I,
      plan i z.1 (h.duration z) = u ++ w ++ v ∧ I.Sublist (alphabet m) ∧ Stopped d I w ∧
      Design X (v.pull X (F.normal (h.normal z)) (w.finish X (u.finish X (h.start z))))
        (u.finish X (h.start z)) (z.2^h.exponent) K d I w := by
  filter_upwards [h.tested hp hK] with z hz hs
  exact (hz hs).design hK hd ((plan_letters _ _ _).trans hi)

end Times
end STLC3
