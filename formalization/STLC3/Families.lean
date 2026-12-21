/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WordCone
public import STLC3.Implicit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


variable {m k n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Word

/-- A fixed list with jointly analytic durations, nonnegative and of total
time at most a multiple of s in the positive half-neighborhood. -/
structure Family (w : Word m (ℝ × E)) : Prop where
  based : w.Based 0
  cost : ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in 𝓝 (0 : ℝ × E),
    0 < p.1 → w.Positive p ∧ w.time p ≤ C*p.1

lemma Family.append {u w : Word m (ℝ × E)} (hu : u.Family) (hw : w.Family) :
    Family (u ++ w) := by
  obtain ⟨C, hC, h₁⟩ := hu.cost
  obtain ⟨D, hD, h₂⟩ := hw.cost
  refine ⟨based_append.mpr ⟨hu.based, hw.based⟩, C+D, add_pos hC hD, ?_⟩
  filter_upwards [h₁, h₂] with p hu' hw' hp
  exact ⟨positive_append.mpr ⟨(hu' hp).1,(hw' hp).1⟩, by
    rw [time_append, add_mul]
    exact add_le_add (hu' hp).2 (hw' hp).2⟩

lemma Family.arc {w : Word m (ℝ × E)} (hw : w.Family)
    {y : ℝ → E} (hy : AnalyticAt ℝ y 0) (hy₀ : y 0 = 0) :
    (w.pull (fun s => (s,y s))).Arc := by
  have hf : AnalyticAt ℝ (fun s : ℝ => (s,y s)) 0 := analyticAt_id.prod hy
  have he : ((0:ℝ),y 0) = 0 := Prod.ext rfl hy₀
  refine ⟨Based.pull (by rw [he]; exact hw.based) hf, ?_⟩
  obtain ⟨_, _, hc⟩ := hw.cost
  have ht := hf.continuousAt.tendsto
  rw [he] at ht
  filter_upwards [(ht.eventually hc).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with s hs h₀
  exact positive_pull.mpr (hs h₀).1

lemma Arc.vary {w : Word m ℝ} (hw : w.Arc) {r : E → ℝ}
    (hr : AnalyticAt ℝ r 0) (hr₀ : 0 < r 0) :
    (w.pull (fun p : ℝ × E => p.1 * r p.2)).Family := by
  let f := fun p : ℝ × E => p.1 * r p.2
  have hf : AnalyticAt ℝ f 0 := (analytic_fst _).fun_mul (hr.comp (f := Prod.snd) (analytic_snd _))
  have hf₀ : f 0 = 0 := by simp [f]
  obtain ⟨C, hC, he⟩ := hw.linear_time
  refine ⟨Based.pull (by simpa using hw.based) hf, C * (r 0 + 1), by positivity, ?_⟩
  have ht := hf.continuousAt.tendsto
  rw [hf₀] at ht
  have hu := (hr.continuousAt.comp (f := Prod.snd) (continuousAt_snd (p := (0 : ℝ × E)))).tendsto
  filter_upwards [ht.eventually (eventually_nhdsWithin_iff.mp (hw.positive.and he)),
    hu.eventually (lt_mem_nhds hr₀), hu.eventually_le_const (show r 0 < r 0 + 1 by linarith)]
    with p hh hp hp' hs
  obtain ⟨hn, hl⟩ := hh (mul_pos hs hp)
  refine ⟨positive_pull.mpr hn, ?_⟩
  rw [time_pull]
  exact hl.trans (by unfold f; rw [mul_comm p.1, ← mul_assoc]
                     exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp' hC.le) hs.le)

end Word

namespace System
variable {X : System m} {g h : E → State}

/-- An analytic family realizes an increment at order k, with an analytic
normalized endpoint for every fixed normalized initial state. -/
def FamilyOrder (X : System m) (k : ℕ) (g : E → State) : Prop :=
  ∃ w : Word m (ℝ × E), w.Family ∧ ∃ F : (ℝ × E) × State → State,
    (∀ a, AnalyticAt ℝ F (0,a)) ∧
    (∀ᶠ y in 𝓝 (0 : E), ∀ a, F ((0,y),a) = a + g y) ∧
    ∀ a, ∀ᶠ p in 𝓝 ((0 : ℝ × E),a),
      X.run w p.1 (p.1.1^k • p.2) = p.1.1^k • F p

lemma FamilyOrder.add (h₁ : X.FamilyOrder k g) (h₂ : X.FamilyOrder k h) :
    X.FamilyOrder k (fun y => g y + h y) := by
  obtain ⟨u, hu, F, hf, hf₀, he⟩ := h₁
  obtain ⟨w, hw, G, hg, hg₀, hd⟩ := h₂
  let A := fun p : (ℝ × E) × State => (p.1,F p)
  have ha (a : State) : AnalyticAt ℝ A (0,a) := (analytic_fst _).prod (hf a)
  refine ⟨u ++ w, hu.append hw, G ∘ A, fun a => (hg (F (0,a))).comp (f := A) (ha a), ?_, ?_⟩
  · filter_upwards [hf₀, hg₀] with y hfy hgy
    intro a
    simp only [Function.comp_apply, A, hgy, hfy, add_assoc]
  · intro a
    filter_upwards [he a, (ha a).continuousAt.tendsto.eventually (hd (F (0,a)))] with p hp hp'
    rw [run_append, hp]
    exact hp'

lemma familyOrder_zero (X : System m) (k : ℕ) : X.FamilyOrder k (fun _ : E => 0) := by
  refine ⟨[], ⟨by simp [Word.Based], 1, one_pos, ?_⟩, Prod.snd, fun _ => analytic_snd _,
    Eventually.of_forall (by simp), fun _ => Eventually.of_forall (fun _ => rfl)⟩
  exact Eventually.of_forall (fun _ h => ⟨by simp [Word.Positive], by simpa using h.le⟩)


lemma AtOrder.vary {v : State} (hv : X.AtOrder k v) (hk : 0 < k)
    {c : E → ℝ} (hc : AnalyticAt ℝ c 0) (hc₀ : 0 < c 0) :
    X.FamilyOrder k (fun y => c y • v) := by
  obtain ⟨w, hw, V, hV, hV₀, hrun⟩ := hv
  obtain ⟨r₀, hr₀, hpos, hroot⟩ := root_germ hk hc₀
  let r := r₀ ∘ c
  have hr : AnalyticAt ℝ r 0 := hr₀.comp hc
  have hrpow : ∀ᶠ y in 𝓝 0, r y ^ k = c y := hc.continuousAt.tendsto.eventually hroot
  obtain ⟨J, hJ, hJ₀, hdiff⟩ := X.run_factor hw.based
  let f := fun p : ℝ × E => p.1 * r p.2
  let A := fun p : (ℝ × E) × State => (f p.1,p.1.1^k • p.2,(0:State))
  let F := fun p : (ℝ × E) × State =>
    J (A p) p.2 + (r p.1.2)^k • V (f p.1)
  have hs (a : State) : AnalyticAt ℝ (fun p : (ℝ × E) × State => p.1.1) (0,a) :=
    (analytic_fst _).comp (analytic_fst _)
  have hu (a : State) : AnalyticAt ℝ (fun p : (ℝ × E) × State => r p.1.2) (0,a) :=
    hr.comp (x := ((0:ℝ × E),a)) (g := r) (f := fun p : (ℝ × E) × State => p.1.2) ((analytic_snd _).comp (analytic_fst _))
  have hfa (a : State) : AnalyticAt ℝ (fun p : (ℝ × E) × State => f p.1) (0,a) :=
    (hs a).fun_mul (hu a)
  have hA (a : State) : AnalyticAt ℝ A (0,a) :=
    (hfa a).prod ((((hs a).fun_pow k).fun_smul (analytic_snd _)).prod analyticAt_const)
  have hA₀ (a : State) : A (0,a) = 0 := by simp [A, f, zero_pow hk.ne']
  have hf₀ : f 0 = 0 := by simp [f]
  refine ⟨w.pull f, hw.vary hr hpos, F, ?_, ?_, ?_⟩
  · intro a
    have hJ' : AnalyticAt ℝ J (A (0,a)) := by rwa [hA₀]
    have hV' : AnalyticAt ℝ V (f 0) := by rwa [hf₀]
    exact (analytic_eval (hJ'.comp (hA a)) (analytic_snd _)).fun_add
      (((hu a).fun_pow k).fun_smul (hV'.comp (f := fun p : (ℝ × E) × State => f p.1) (hfa a)))
  · filter_upwards [hrpow] with y hy
    intro a
    change J (0,0,0) = _ at hJ₀
    simp [F, A, f, zero_pow hk.ne', hV₀, hJ₀, hy]
  · intro a
    have ht : Tendsto A (𝓝 (0,a)) (𝓝 0) := by
      have h := (hA a).continuousAt.tendsto
      rwa [hA₀] at h
    have ht' : Tendsto (fun p : (ℝ × E) × State => f p.1) (𝓝 (0,a)) (𝓝 0) := by
      have h := (hfa a).continuousAt.tendsto
      change Tendsto _ _ (𝓝 (f 0)) at h
      rwa [hf₀] at h
    filter_upwards [ht.eventually hdiff, ht'.eventually hrun] with p hp hp'
    change X.run w (f p.1) (p.1.1^k • p.2) - X.run w (f p.1) 0 =
      J (A p) (p.1.1^k • p.2 - 0) at hp
    rw [sub_zero, map_smul, hp'] at hp
    rw [run_pull, sub_eq_iff_eq_add.mp hp]
    unfold F
    rw [smul_add, smul_smul, ← mul_pow]

end System
end STLC3
