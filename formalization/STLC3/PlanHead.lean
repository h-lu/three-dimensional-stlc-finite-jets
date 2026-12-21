/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ClearGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Times
variable {m n : ℕ} (i : Fin n → Label m) (X : System m) (j : Fin n)


lemma take_head :
    ∀ᶠ z in 𝓝 (0 : Times n × State), ∀ ρ : Times n,
      Plan.finish ((plan i ρ z.1).take j.val) X z.2 = headState i X j z := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    cases j using Fin.cases with
    | zero =>
      filter_upwards [(continuousAt_snd (p := (0 : Times (n+1) × State))).tendsto.eventually
        (flow_id i X)] with z hz ρ
      have hf : first 0 z.1 = 0 := by ext; simp [first]
      simp [headState,hf,hz]
    | succ k =>
      filter_upwards [(dropHead_limit i X).eventually (ih (fun x => i x.succ) k)] with z hz ρ
      rw [cons,Fin.val_succ,List.take_succ_cons,Plan.finish_cons]
      refine (hz (fun x => ρ x.succ)).trans ?_
      simp only [headState,endpoint_cons i,first,Fin.val_zero,
        Nat.zero_lt_succ,ite_true,Fin.val_succ,Nat.succ_lt_succ_iff,dropHead]
      rfl

lemma drop_tail :
    ∀ᶠ a in 𝓝 (0 : State), ∀ ρ t : Times n,
      Plan.finish ((plan i ρ t).drop j.val) X a = endpoint i X a (last j.val t) := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    cases j using Fin.cases with
    | zero =>
      filter_upwards with a ρ t
      have ht : last 0 t = t := by ext; simp [last]
      simp only [Fin.val_zero,List.drop_zero,ht,finish]
    | succ k =>
      filter_upwards [X.evolve_zero_time,ih (fun x => i x.succ) k] with a ha hh ρ t
      rw [cons,Fin.val_succ,List.drop_succ_cons,last_succ i X _ t (ha _)]
      exact hh _ _

end Times

end STLC3
