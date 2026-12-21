/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Orientation
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
variable {m k : ℕ} {X : System m} {s T : ℝ} {a b : State} {N : ℕ}

/-- A genuine endpoint realized by at most N constant vertex pieces. -/
def ByWord (X : System m) (N : ℕ) (T : ℝ) (a b : State) : Prop :=
  ∃ w : Schedule m, w.length ≤ N ∧ w.Positive () ∧ w.time () ≤ T ∧ X.run w () a = b ∧
    ∃ q, X.Solves (w.play ()).val a (w.time ()) q ∧ q (w.time ()) = b

lemma ByWord.mono (h : X.ByWord N T a b) {M : ℕ} {U : ℝ} (hN : N ≤ M) (hT : T ≤ U) :
    X.ByWord M U a b := by
  obtain ⟨w,hl,hp,ht,he,hq⟩ := h
  exact ⟨w,hl.trans hN,hp,ht.trans hT,he,hq⟩

lemma ByWord.reachable (h : X.ByWord N T 0 b) : b ∈ X.reachable T := by
  obtain ⟨w,_,hp,ht,_,q,hq,he⟩ := h
  exact ⟨_,hp.time_nonneg,ht,_,q,(w.play ()).admissible _,hq,he⟩

lemma byWord_small (X : System m) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {E : Type} {w : Word m E} {x : E} {T : ℝ} {a : State},
      w.Positive x → w.time x ≤ T → ‖a‖ + T ≤ δ →
      X.ByWord w.length T a (X.run w x a) := by
  let B := X.region
  obtain ⟨d,hd,he⟩ := run_solves (E := Unit) B
  have hp := B.Mpos
  refine ⟨min d (d/(1+B.M)),lt_min hd (by positivity),?_⟩
  intro E w x T a hn ht ha
  let u := w.pull (fun _ : Unit => x)
  have hu : u.Positive () := Word.positive_pull.mpr hn
  have hu' : u.time () = w.time x := Word.time_pull
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp ha
  have ht₁ : u.time () ≤ d := by rw [hu']; linarith [norm_nonneg a]
  have ht₂ : ‖a‖ + B.M*u.time () ≤ d := by
    rw [hu']
    linarith [(le_div_iff₀ (show 0 < 1+B.M by positivity)).mp h₂,
      mul_nonneg hp.le (norm_nonneg a),mul_le_mul_of_nonneg_left ht hp.le,
      hn.time_nonneg]
  obtain ⟨q,hq,hq',_⟩ := he hu ht₁ ht₂
  have hh : X.run u () a = X.run w x a := X.run_pull _ _ _ _
  exact ⟨u,by simp [u,Word.pull],hu,hu'.trans_le ht,hh,q,hq,hq'.trans hh⟩

/-- Exact inversion in normalized variables for a family whose leading
displacement is a translation. Times and budgets are uniform nearby. -/
lemma FamilyOrder.cover_near {v : State}
    (h : X.FamilyOrder k (fun y : State => v+y)) :
    ∃ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in 𝓝 ((0:ℝ),v), 0 < p.1 →
      X.ByWord N (C*p.1) 0 (p.1^k • p.2) := by
  obtain ⟨w,hw,V,hV,hV₀,he⟩ := h
  let f := fun p : ℝ × State => V (p,0) - v
  have hf : AnalyticAt ℝ f 0 :=
    ((hV 0).comp (f := fun p => (p,0)) (analyticAt_id.prod analyticAt_const)).fun_sub analyticAt_const
  have hf₀ : ∀ᶠ y in 𝓝 0, f (0,y) = y := by
    filter_upwards [hV₀] with y hy
    simp [f,hy]
  obtain ⟨g,hg,hg₀,hi,_⟩ := implicit_id hf hf₀
  let A := fun p : ℝ × State => (p.1,p.2 - v)
  have ht : Tendsto A (𝓝 (0,v)) (𝓝 0) := by
    change Tendsto A (𝓝 (0,v)) (𝓝 (0,0))
    simpa [A] using (show ContinuousAt A (0,v) by unfold A; fun_prop).tendsto
  let B := fun p : ℝ × State => (p.1,g (A p))
  have hB : Tendsto B (𝓝 (0,v)) (𝓝 0) := by
    have hh := hg.continuousAt.tendsto
    rw [hg₀] at hh
    exact continuousAt_fst.tendsto.prodMk_nhds (hh.comp ht)
  have hB' : Tendsto (fun p => (B p,(0:State))) (𝓝 (0,v)) (𝓝 (0,0)) :=
    hB.prodMk_nhds tendsto_const_nhds
  obtain ⟨C,hC,hc⟩ := hw.cost
  obtain ⟨δ,hδ,hr⟩ := X.byWord_small
  have hsmall : ∀ᶠ p in 𝓝 ((0:ℝ),v), ‖(0:State)‖ + C*p.1 ≤ δ :=
    (show ContinuousAt (fun p : ℝ × State => ‖(0:State)‖ + C*p.1) (0,v) by fun_prop).tendsto.eventually_le_const
      (by simpa using hδ)
  refine ⟨w.length,C,hC,?_⟩
  filter_upwards [ht.eventually hi,hB.eventually hc,hB'.eventually (he 0),hsmall]
    with p hi' hc' he' hs hp
  obtain ⟨hn,hl⟩ := hc' hp
  have hh := hr hn hl hs
  change V (B p,0) - v = p.2 - v at hi'
  change X.run w (B p) (p.1^k • (0:State)) = p.1^k • V (B p,0) at he'
  rw [smul_zero,sub_left_inj.mp hi'] at he'
  rw [he'] at hh
  exact hh

def Covers (X : System m) (k : ℕ) (K : Set State) : Prop :=
  ∃ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ v ∈ K,
    X.ByWord N (C*s) 0 (s^k • v)

lemma compact_cover {K : Set State} (hK : IsCompact K)
    (h : ∀ v ∈ K, X.FamilyOrder k (fun y : State => v+y)) : X.Covers k K := by
  apply hK.induction_on (p := X.Covers k)
  · exact ⟨0,1,one_pos,by simp⟩
  · rintro s t hst ⟨N,C,hC,he⟩
    exact ⟨N,C,hC,he.mono fun x hx v hv => hx v (hst hv)⟩
  · rintro s t ⟨N,C,hC,he⟩ ⟨M,D,hD,hf⟩
    refine ⟨max N M,max C D,lt_max_of_lt_left hC,?_⟩
    filter_upwards [he,hf,self_mem_nhdsWithin] with x hx hx' h₀ v hv
    have hp : 0 < x := h₀
    rcases hv with hv|hv
    · exact (hx v hv).mono (le_max_left _ _) (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le)
    · exact (hx' v hv).mono (le_max_right _ _) (mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le)
  · intro v hv
    obtain ⟨N,C,hC,he⟩ := (h v hv).cover_near
    obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff_ball.mp he
    refine ⟨ball v r,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr),N,C,hC,?_⟩
    filter_upwards [Ioo_mem_nhdsGT hr] with s hs u hu
    apply hr' (s,u) _ hs.1
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨by rw [Real.dist_eq,sub_zero,abs_of_pos hs.1]; exact hs.2,hu⟩

end System
end STLC3
