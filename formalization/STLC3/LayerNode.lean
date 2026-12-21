/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LayerFamily

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Positions Param Plan

variable {B D n m : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {Q : Set State} (h : Family B D F i X Q K)

def layer (z : Times n × ℝ) := (h.data z).1
def basicPrice (z : Times n × ℝ) := (h.data z).2.1
def source (z : Times n × ℝ) := (h.data z).2.2.1
def normal (z : Times n × ℝ) := (h.data z).2.2.2.1
def times (z : Times n × ℝ) := (h.data z).2.2.2.2
def factors (z : Times n × ℝ) := prices B z.1 (h.layer z)
def word (z : Times n × ℝ) := plan i (h.factors z) (h.times z)
def actual (z : Times n × ℝ) (r : Fin n) := h.basicPrice z * h.factors z r

def Live (r : Fin n) := PositiveOrder (fun z => h.times z r) h.theta

lemma word_length (z : Times n × ℝ) : (h.word z).length = n := List.length_ofFn

lemma local_conditions : ∀ᶠ z in 𝓝 (h.theta,(0:ℝ)), 0 < z.2 →
    Layers h.depth h.frozen (h.layer z) (z.2^h.exponent) ∧
    Factors K (h.factors z) ∧ h.source z ∈ Q ∧
    h.basicPrice z < (floorPrice n (h.layer z))^2 ∧
    AtDepth B h.depth (h.word z) ∧
    Trial F i X h.letter (h.basicPrice z) (h.factors z)
      (h.source z) (h.normal z) (h.times z) (z.2^h.exponent) := by
  filter_upwards [h.germ.holds,continuousAt_fst.eventually
    (eventually_mem_set.mpr ((box_open K n).mem_nhds h.box))] with z hz hp ht
  exact ⟨(hz ht).1,Hierarchy.factors hp (hz ht).1.1 B,(hz ht).2⟩

lemma tested : ∀ᶠ z in 𝓝 (h.theta,(0:ℝ)), 0 < z.2 →
    Tested (h.word z) X (F.normal (h.normal z)) (h.source z) (h.basicPrice z) K := by
  have ht : Tendsto (fun z : Times n × ℝ => z.2^h.exponent) (𝓝 (h.theta,0)) (𝓝 0) := by
    simpa only [zero_pow h.germ.pos.ne'] using
      (show ContinuousAt (fun z : Times n × ℝ => z.2^h.exponent) (h.theta,0) by fun_prop).tendsto
  filter_upwards [h.local_conditions,ht.eventually (trial_factors (F := F) (n := n) X h.lower)]
    with z hz he hs
  exact he (hz hs).2.1 (hz hs).2.2.2.2.2

lemma signs :
    ∃ σ : Fin n → SignType, ∀ᶠ z in 𝓝 (h.theta,(0:ℝ)), 0 < z.2 →
      ∀ r, SignType.sign (h.times z r) = σ r := by
  have hs (r) : ∃ b : SignType, ∀ᶠ z in 𝓝 (h.theta,(0:ℝ)), 0 < z.2 →
      SignType.sign (h.times z r) = b := by
    rcases h.orders r with hz|hp
    · exact ⟨0,hz.mono (fun _ hh _ => sign_eq_zero_iff.mpr hh)⟩
    exact ⟨1,hp.pos.mono (fun _ hh ht => sign_eq_one_iff.mpr (hh ht))⟩
  choose σ hσ using hs
  exact ⟨σ,(eventually_all.mpr hσ).mono (fun _ hz ht r => hz r ht)⟩

structure Node (a : ℕ) (I : List (Label m)) : Prop where
  depth : I.length = h.depth.val + 1
  size : 2 ≤ I.length
  bound : a + width B I.length ≤ n
  aligned : Aligned B (grid B D) a I.length
  located : ∀ᶠ z in 𝓝 (h.theta,(0:ℝ)), 0 < z.2 → Located B D a I (h.word z)

theorem node : ∃ a I, h.Node a I := by
  obtain ⟨σ,hσ⟩ := h.signs
  obtain ⟨s,⟨hs,hc⟩,hp⟩ := (((vertical h.theta).eventually
    (hσ.and h.local_conditions)).and eventually_mem_nhdsWithin).exists
  obtain ⟨a,I,hI,hl⟩ := (hc hp).2.2.2.2.1
  have hn := hl.size
  rw [word_length] at hn
  refine ⟨a,I,hI,hn.1,hn.2,hl.2.1,?_⟩
  filter_upwards [hσ] with z hz ht
  exact hl.of_shape (shape_plan fun r => (hz ht r).trans (hs hp r).symm)

theorem Node.design {a : ℕ} {I : List (Label m)} {h : Family B D F i X Q K} (hn : h.Node a I) :
    ∀ᶠ z in 𝓝 (h.theta,(0:ℝ)), 0 < z.2 →
      ∃ p w v : Plan m, h.word z = p ++ w ++ v ∧ p.length = a ∧ Stopped (B*B) I w ∧
        Design X (v.pull X (F.normal (h.normal z)) (w.finish X (p.finish X (h.source z))))
          (p.finish X (h.source z)) (h.basicPrice z) K (B*B) I w := by
  filter_upwards [h.tested,hn.located] with z hz hl ht
  exact (hl ht).design (hz ht) h.lower

end Hierarchy.Family
end STLC3
