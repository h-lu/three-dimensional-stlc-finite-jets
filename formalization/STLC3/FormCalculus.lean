/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.AnalyticForm
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame

variable {α : Type*} {l : Filter α}

variable {K : Base l}
    {E H G V W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {z : α → V} {w : α → W} {u : α → E} {v : α → H}

lemma real_power_analytic {a : ℝ} (ha : 0 < a) (b : ℝ) :
    AnalyticAt ℝ (fun x : ℝ => x ^ b) a :=
  ((analyticAt_log ha).fun_mul (analyticAt_const (v := b))).rexp.congr
    ((eventually_mem_set.mpr (lt_mem_nhds ha)).mono fun _ hx => (Real.rpow_def_of_pos hx b).symm)

namespace Form
variable {u' : α → E} {f g : α → ℝ}

lemma pair_bind {b : E × H → G} (h : Form K z u) (h' : Form K z v)
    (hb : ∀ p, AnalyticAt ℝ b p) : Form K z (fun x => b (u x,v x)) := by
  obtain ⟨a,ha⟩ := h.limit
  obtain ⟨c,hc⟩ := h'.limit
  exact (h.prod h').bind (ha.prodMk_nhds hc) (hb _)

lemma add (h : Form K z u) (h' : Form K z u') : Form K z (fun x => u x + u' x) :=
  h.pair_bind (b := fun y => y.1 + y.2) h' (fun _ => (analytic_fst _).fun_add (analytic_snd _))

lemma sub (h : Form K z u) (h' : Form K z u') : Form K z (fun x => u x - u' x) :=
  h.pair_bind (b := fun y => y.1 - y.2) h' (fun _ => (analytic_fst _).fun_sub (analytic_snd _))

lemma mul (h : Form K z f) (h' : Form K z g) : Form K z (fun x => f x * g x) :=
  h.pair_bind (b := fun y => y.1 * y.2) h' (fun _ => (analytic_fst _).fun_mul (analytic_snd _))

lemma pow (h : Form K z f) (n : ℕ) : Form K z (fun x => f x ^ n) := by
  obtain ⟨a,ha⟩ := h.limit
  exact h.bind ha (analyticAt_id.fun_pow n)

lemma inv {a : ℝ} (h : Form K z f) (ht : Tendsto f l (𝓝 a)) (ha : a ≠ 0) :
    Form K z (fun x => (f x)⁻¹) :=
  h.bind ht (analyticAt_id.fun_inv ha)

lemma rpow {a : ℝ} (h : Form K z f) (ht : Tendsto f l (𝓝 a)) (ha : 0 < a) (b : ℝ) :
    Form K z (fun x => (f x) ^ b) :=
  h.bind ht (real_power_analytic ha b)

lemma sum {ι : Type} {f : ι → α → E} (hz : Tendsto z l (𝓝 0)) (s : Finset ι)
    (h : ∀ i, Form K z (f i)) : Form K z (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const K hz (0:E)
  | @insert i s hi ih => simpa [hi] using (h i).add ih

lemma pi {ι : Type} [Fintype ι] {p : α → ι → ℝ} (hz : Tendsto z l (𝓝 0))
    (h : ∀ i, Form K z (fun x => p x i)) : Form K z p := by
  classical
  let s := fun i => ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) i
  apply (sum (f := fun i x => s i (p x i)) hz Finset.univ (fun i => (h i).linear (s i))).congr
  apply Eventually.of_forall
  intro x
  ext i
  dsimp only
  rw [Finset.sum_apply]
  exact Fintype.sum_pi_single _ _

end Form
end Tame
end STLC3
