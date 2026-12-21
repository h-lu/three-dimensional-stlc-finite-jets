/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WordSplit

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Times

variable {m n : ℕ} {X : System m} {i : Fin n → Label m} {Y : Field}

def undo (i : Fin n → Label m) (X : System m) (z : Times n × State) :=
  X.run (slots i).inv z.1 z.2

/-- Push a state field to the terminal point of a signed word. -/
def push (i : Fin n → Label m) (X : System m) (Y : Field) (z : Times n × State) :=
  fderiv ℝ (flow i X) (z.1,undo i X z) (0,Y (undo i X z))

lemma undo_analytic (i : Fin n → Label m) (X : System m) : AnalyticAt ℝ (undo i X) 0 :=
  X.run_analytic (slots_based i).inv

lemma undo_zero (i : Fin n → Label m) (X : System m) : undo i X 0 = 0 :=
  X.run_zero (slots_based i).inv

lemma push_analytic (i : Fin n → Label m) (X : System m) (h : AnalyticAt ℝ Y 0) :
    AnalyticAt ℝ (push i X Y) 0 := by
  have ha := undo_analytic i X
  exact analytic_eval ((flow_analytic i X).fderiv.comp_of_eq
      ((analytic_fst _).prod ha) (Prod.ext rfl (undo_zero i X)))
    (analyticAt_const.prod (h.comp_of_eq ha (undo_zero i X)))

lemma push_id (i : Fin n → Label m) (X : System m) (Y : Field) :
    ∀ᶠ a in 𝓝 (0:State), push i X Y (0,a) = Y a := by
  have ht : Tendsto (fun a : State => ((0:Times n),a)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [X.run_initial (slots_based i).inv,
    ht.eventually (flow_analytic i X).eventually_analyticAt,
    (flow_id i X).eventually_nhds] with a hu hf hi
  have hd : HasFDerivAt (fun x => flow i X (0,x)) (ContinuousLinearMap.id ℝ State) a :=
    (hasFDerivAt_id _).congr_of_eventuallyEq hi
  change undo i X (0,a) = a at hu
  simp only [push,hu,← SecondOrder.slice_eq hf,hd.fderiv,ContinuousLinearMap.id_apply]

lemma push_flow (i : Fin n → Label m) (X : System m) (Y : Field) :
    ∀ᶠ z in 𝓝 (0 : Times n × State),
      HasFDerivAt (fun x => endpoint i X x z.1) (fderiv ℝ (fun x => endpoint i X x z.1) z.2)
        z.2 ∧
      fderiv ℝ (fun x => endpoint i X x z.1) z.2 (Y z.2) =
        push i X Y (z.1,flow i X z) := by
  filter_upwards [X.run_inverse (slots_based i), (flow_analytic i X).eventually_analyticAt]
    with z hi hf
  have ha : AnalyticAt ℝ (fun x => flow i X (z.1,x)) z.2 :=
    hf.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  refine ⟨ha.differentiableAt.hasFDerivAt,?_⟩
  have he : undo i X (z.1,flow i X z) = z.2 := hi
  simp only [push,he]
  exact SecondOrder.slice_eq hf _

def tailTime (j : Fin n) (t : Times n) := last (j.val+1) t

def column (i : Fin n → Label m) (X : System m) (j : Fin n) (z : Times n × State) :=
  push i X (X.vertex (i j)) (tailTime j z.1,z.2)

lemma column_analytic (i : Fin n → Label m) (X : System m) (j : Fin n) :
    AnalyticAt ℝ (column i X j) 0 :=
  (push_analytic i X (X.velocity_analytic (corner (i j)))).comp_of_eq
    (((last_analytic _ _).comp (analytic_fst _)).prod (analytic_snd _))
      (by simp [Prod.zero_eq_mk,tailTime])

lemma cut_deriv (i : Fin n → Label m) (X : System m) (j : Fin n) :
    ∀ᶠ z in 𝓝 (0 : Times n × State),
      HasDerivAt (fun s : ℝ => cutState i X j (z.1+s • unit j,z.2))
        (X.vertex (i j) (cutState i X j z)) 0 := by
  have ht := (head_analytic i X j).continuousAt.tendsto
  rw [head_zero] at ht
  have hp : Tendsto (fun z : Times n × State => (z.1 j,headState i X j z)) (𝓝 0) (𝓝 0) :=
    (Hierarchy.component (analytic_fst _) j).continuousAt.tendsto.prodMk_nhds ht
  filter_upwards [hp.eventually (X.evolve_deriv (corner_cube (i j)))] with z hz
  change HasDerivAt (fun s => X.evolve (corner_cube (i j)) s (headState i X j z))
    (X.vertex (i j) (cutState i X j z)) (z.1 j) at hz
  have hd := (show HasDerivAt _ _ (z.1 j + (0:ℝ)) by rw [add_zero]; exact hz).scomp
    (0:ℝ) (h := fun s => z.1 j + s) ((hasDerivAt_id' _).const_add (z.1 j))
  rw [one_smul] at hd
  apply hd.congr_of_eventuallyEq
  exact Eventually.of_forall fun s => by
    simp [cutState,headState,Function.comp_apply,first_shift,unit_apply]


/-- A time derivative is the field at the corresponding slot, pushed
through precisely the suffix lying strictly to its right. -/
theorem time_deriv (i : Fin n → Label m) (X : System m) (j : Fin n) :
    ∀ᶠ z in 𝓝 (0 : Times n × State),
      HasDerivAt (fun s : ℝ => flow i X (z.1+s • unit j,z.2))
        (column i X j (z.1,flow i X z)) 0 := by
  have ht := (cut_analytic i X j).continuousAt.tendsto
  rw [cut_zero] at ht
  have hl := ((last_analytic (j.val+1) _).comp (analytic_fst _)).continuousAt.tendsto
    (x := (0 : Times n × State))
  simp only [Function.comp_apply,Prod.fst_zero,last_zero] at hl
  have hp : Tendsto (fun z : Times n × State => (last (j.val+1) z.1,cutState i X j z))
      (𝓝 0) (𝓝 0) := hl.prodMk_nhds ht
  filter_upwards [hp.eventually (push_flow i X (X.vertex (i j))),cut_deriv i X j,
    (split_at i X j).eventually_nhds] with z h hcut he
  have hd := h.1
  have heq : cutState i X j z = cutState i X j (z.1 + (0:ℝ) • unit j,z.2) := by simp
  change HasFDerivAt (fun x => endpoint i X x (last (j.val+1) z.1))
    (fderiv ℝ (fun x => endpoint i X x (last (j.val+1) z.1)) (cutState i X j z))
    (cutState i X j z) at hd
  conv at hd => arg 3; rw [heq]
  have hd' := hd.comp_hasDerivAt _ hcut
  rw [show column i X j (z.1,flow i X z) =
      fderiv ℝ (fun x => endpoint i X x (last (j.val+1) z.1)) (cutState i X j z)
        (X.vertex (i j) (cutState i X j z)) by
    rw [he.self_of_nhds]
    exact h.2.symm]
  apply hd'.congr_of_eventuallyEq
  have ha : Tendsto (fun s : ℝ => (z.1 + s • unit j,z.2)) (𝓝 0) (𝓝 z) :=
    (SecondOrder.along_tendsto _ _).prodMk_nhds tendsto_const_nhds
  filter_upwards [ha.eventually he] with s hs
  simpa only [last_shift (Nat.lt_succ_self j.val),Function.comp_apply] using hs

end Times
end STLC3
