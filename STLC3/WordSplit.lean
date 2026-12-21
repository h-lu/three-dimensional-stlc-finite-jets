/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.GroupLower
public import STLC3.HingeUpper

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Times

variable {m n : ℕ} {X : System m} {i : Fin n → Label m} {a : State} {t : Times n}

def first (c : ℕ) (t : Times n) : Times n := fun j => if j.val < c then t j else 0
def last (c : ℕ) (t : Times n) : Times n := fun j => if c ≤ j.val then t j else 0

@[simp] lemma first_zero (c : ℕ) : first c (0:Times n) = 0 := by ext; simp [first]
@[simp] lemma last_zero (c : ℕ) : last c (0:Times n) = 0 := by ext; simp [last]

lemma first_analytic (c : ℕ) (t : Times n) : AnalyticAt ℝ (first c) t := by
  apply AnalyticAt.pi
  intro j
  by_cases h : j.val < c
  · simpa only [first,h,ite_true,id_eq] using Hierarchy.component (analyticAt_id (𝕜 := ℝ) (z := t)) j
  simp only [first,h,ite_false]
  exact analyticAt_const

lemma last_analytic (c : ℕ) (t : Times n) : AnalyticAt ℝ (last c) t := by
  apply AnalyticAt.pi
  intro j
  by_cases h : c ≤ j.val
  · simpa only [last,h,ite_true,id_eq] using Hierarchy.component (analyticAt_id (𝕜 := ℝ) (z := t)) j
  simp only [last,h,ite_false]
  exact analyticAt_const

lemma first_shift (j : Fin n) (t : Times n) (r : ℝ) :
    first j.val (t + r • unit j) = first j.val t := by
  ext k
  by_cases hk : k = j
  · simp [first,hk]
  simp [first,unit_apply,hk]

lemma last_shift {j : Fin n} {c : ℕ} (hj : j.val < c) (t : Times n) (r : ℝ) :
    last c (t + r • unit j) = last c t := by
  ext k
  by_cases hk : k = j
  · simp [last,hk,not_le.mpr hj]
  simp [last,unit_apply,hk]

def flow (i : Fin n → Label m) (X : System m) (z : Times n × State) :=
  endpoint i X z.2 z.1

lemma flow_analytic (i : Fin n → Label m) (X : System m) : AnalyticAt ℝ (flow i X) 0 :=
  X.run_analytic (slots_based i)

lemma flow_zero (i : Fin n → Label m) (X : System m) : flow i X 0 = 0 :=
  X.run_zero (slots_based i)

lemma flow_id (i : Fin n → Label m) (X : System m) :
    ∀ᶠ a in 𝓝 (0:State), endpoint i X a 0 = a := X.run_initial (slots_based i)

def headState (i : Fin n → Label m) (X : System m) (j : Fin n) (z : Times n × State) :=
  endpoint i X z.2 (first j.val z.1)

def cutState (i : Fin n → Label m) (X : System m) (j : Fin n) (z : Times n × State) :=
  X.evolve (corner_cube (i j)) (z.1 j) (headState i X j z)

lemma head_analytic (i : Fin n → Label m) (X : System m) (j : Fin n) :
    AnalyticAt ℝ (headState i X j) 0 :=
  (flow_analytic i X).comp_of_eq
    (((first_analytic _ _).comp (analytic_fst _)).prod (analytic_snd _))
      (by simp [Prod.zero_eq_mk])

lemma head_zero (i : Fin n → Label m) (X : System m) (j : Fin n) :
    headState i X j 0 = 0 := by
  simp [headState,(flow_id i X).self_of_nhds]

lemma cut_analytic (i : Fin n → Label m) (X : System m) (j : Fin n) :
    AnalyticAt ℝ (cutState i X j) 0 :=
  X.evolve_comp_analytic _ (Hierarchy.component (analytic_fst _) j)
    (head_analytic i X j) rfl (head_zero _ _ _)

lemma cut_zero (i : Fin n → Label m) (X : System m) (j : Fin n) : cutState i X j 0 = 0 := by
  simp only [cutState,Prod.fst_zero,Pi.zero_apply,head_zero,X.evolve_zero]


def dropHead (i : Fin (n+1) → Label m) (X : System m) (z : Times (n+1) × State) :
    Times n × State := ((fun k => z.1 k.succ), X.evolve (corner_cube (i 0)) (z.1 0) z.2)

lemma dropHead_limit (i : Fin (n+1) → Label m) (X : System m) :
    Tendsto (dropHead i X) (𝓝 0) (𝓝 0) := by
  have h : AnalyticAt ℝ (dropHead i X) 0 :=
    (show AnalyticAt ℝ (fun z : Times (n+1) × State => fun k : Fin n => z.1 k.succ) 0 from
      AnalyticAt.pi fun k => Hierarchy.component (analytic_fst _) k.succ).prod
        (X.evolve_comp_analytic (corner_cube (i 0)) (Hierarchy.component (analytic_fst _) 0)
          (analytic_snd _) rfl rfl)
  have hz : dropHead i X 0 = 0 := Prod.ext rfl (X.evolve_zero _)
  exact hz ▸ h.continuousAt.tendsto

lemma cut_succ (i : Fin (n+1) → Label m) (X : System m) (j : Fin n)
    (z : Times (n+1) × State) :
    cutState i X j.succ z = cutState (fun k => i k.succ) X j (dropHead i X z) := by
  simp only [cutState,headState,endpoint_cons i,first,Fin.val_zero,Fin.val_succ,
    Nat.zero_lt_succ,ite_true,Nat.succ_lt_succ_iff,dropHead]
  rfl

lemma last_succ (i : Fin (n+1) → Label m) (X : System m) (c : ℕ) (t : Times (n+1))
    (h : X.evolve (corner_cube (i 0)) 0 a = a) :
    endpoint i X a (last (c+1) t) =
      endpoint (fun k => i k.succ) X a (last c (fun k => t k.succ)) := by
  simp [endpoint_cons i,last,h]
  rfl

/-- Split at a slot, keeping the original vector of times and zeroing the
discarded slots. This is a local identity of signed flows. -/
theorem split_at (i : Fin n → Label m) (X : System m) (j : Fin n) :
    ∀ᶠ z in 𝓝 (0 : Times n × State), flow i X z =
      endpoint i X (cutState i X j z) (last (j.val+1) z.1) := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    have ht := (cut_analytic i X j).continuousAt.tendsto
    rw [cut_zero] at ht
    have he : ∀ᶠ z in 𝓝 (0 : Times (n+1) × State),
        X.evolve (corner_cube (i 0)) 0 (cutState i X j z) = cutState i X j z :=
      (ht.eventually X.evolve_zero_time).mono fun _ h => h _
    cases j using Fin.cases with
    | zero =>
      filter_upwards [he, (continuousAt_snd (p := (0 : Times (n+1) × State))).tendsto.eventually
        (flow_id i X)] with z hz hz'
      have hf : first 0 z.1 = 0 := by ext; simp [first]
      have hl : last 0 (fun j : Fin n => z.1 j.succ) = (fun j => z.1 j.succ) := by ext; simp [last]
      rw [last_succ _ _ _ _ hz,flow,endpoint_cons i]
      simp [cutState,headState,hf,hz',hl]
    | succ k =>
      filter_upwards [he,(dropHead_limit i X).eventually (ih (fun r => i r.succ) k)] with z hz hk
      rw [last_succ _ _ _ _ hz,flow,endpoint_cons i,cut_succ]
      exact hk

end Times
end STLC3
