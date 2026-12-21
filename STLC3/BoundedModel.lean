/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.JointExpansion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame.Radius
variable {α : Type} {l : Filter α} {K : Base l}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : α × ℝ → E} {a : α × ℝ → ℝ} {C : ℝ}

/-- A bounded section over a positive infinitesimal can be represented
after ramification using a finite tuple of parameters of the base. -/
def Model (K : Base l) (f : α × ℝ → E) :=
  ∃ d : ℕ, 0 < d ∧ ∃ (P : Type) (_ : NormedAddCommGroup P) (_ : NormedSpace ℝ P)
    (_ : FiniteDimensional ℝ P) (p : α → P) (G : P × ℝ → E), K.Tuple p ∧ Func G ∧
      ∀ᶠ x in l, AnalyticAt ℝ G (p x,0) ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), f (x,r^d) = G (p x,r)

lemma Laurent.nonneg {h : ℝ → ℝ} {d : ℕ} {k : ℤ} (hh : Laurent h d k)
    (hb : ∀ᶠ r in 𝓝[>] (0:ℝ), ‖h r‖ ≤ C) : 0 ≤ k := by
  by_contra! hk
  obtain ⟨a,ha,ht⟩ := hh.scaled
  have hd := hh.1
  have he : 0 < -((k:ℝ)/d) :=
    neg_pos.mpr (div_neg_of_neg_of_pos (by exact_mod_cast hk) (by positivity))
  have hs : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
  have hu := (hs.rpow_const (Or.inr he.le)).const_mul C
  rw [Real.zero_rpow he.ne',mul_zero] at hu
  apply ha
  apply tendsto_nhds_unique ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hu
  filter_upwards [hb,self_mem_nhdsWithin] with r hr hr'
  change 0 < r at hr'
  rw [div_eq_mul_inv,← Real.rpow_neg hr'.le,norm_mul,Real.norm_of_nonneg
    (Real.rpow_nonneg hr'.le _)]
  exact mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg hr'.le _)

lemma Model.const (K : Base l) (v : E) : Model K (fun _ : α × ℝ => v) :=
  ⟨1,one_pos,ℝ,inferInstance,inferInstance,inferInstance,fun _ => 0,fun _ => v,K.tuple_const _,Func.const _,
    Eventually.of_forall fun _ => ⟨analyticAt_const,Eventually.of_forall fun _ => rfl⟩⟩

lemma scalar_model (ha : (field K).known a)
    (hb : ∀ᶠ z in near l, ‖a z‖ ≤ C) : Model K a := by
  let := K.proper
  rcases ramified ha with he|⟨d,k,hr⟩
  · refine ⟨1,one_pos,ℝ,inferInstance,inferInstance,inferInstance,fun _ => 0,fun _ => 0,K.tuple_const _,Func.const _,?_⟩
    filter_upwards [eventually_curry_iff.mp he] with x hx
    exact ⟨analyticAt_const,by simpa only [pow_one] using hx⟩
  obtain ⟨x,hx,hx'⟩ := (hr.laurent.and (eventually_curry_iff.mp hb)).exists
  have hk := hx.nonneg hx'
  obtain ⟨hd,P,_,_,_,p,G,hp,hG,hg⟩ := hr
  refine ⟨d,hd,P,inferInstance,inferInstance,inferInstance,p,fun z => z.2^k.toNat * G z,hp,(Func.snd.pow _).mul hG,?_⟩
  filter_upwards [hg] with x he
  exact ⟨((analytic_snd _).fun_pow _).fun_mul he.1,
    by simpa only [← zpow_natCast,Int.toNat_of_nonneg hk] using he.2.2⟩

lemma Model.smul (ha : Model K a) (v : E) : Model K (fun z => a z • v) := by
  obtain ⟨d,hd,P,_,_,_,p,G,hp,hG,hg⟩ := ha
  refine ⟨d,hd,P,inferInstance,inferInstance,inferInstance,p,fun z => G z • v,hp,hG.smul (Func.const v),?_⟩
  filter_upwards [hg] with x hx
  exact ⟨hx.1.fun_smul analyticAt_const,hx.2.mono fun _ hy => congrArg (· • v) hy⟩

lemma Model.add (hf : Model K f) (hg : Model K g) : Model K (fun z => f z + g z) := by
  obtain ⟨d,hd,P,_,_,_,p,G,hp,hG,hG'⟩ := hf
  obtain ⟨e,he,Q,_,_,_,q,H,hq,hH,hH'⟩ := hg
  let M := fun z : (P × Q) × ℝ => G (z.1.1,z.2^e) + H (z.1.2,z.2^d)
  have hs := Func.fst (E := P × Q) (F := ℝ)
  refine ⟨d*e,Nat.mul_pos hd he,P × Q,inferInstance,inferInstance,inferInstance,fun x => (p x,q x),M,hp.prod hq,
    (hG.comp ((Func.fst.comp hs).prod (Func.snd.pow _))).add
      (hH.comp ((Func.snd.comp hs).prod (Func.snd.pow _))),?_⟩
  filter_upwards [hG',hH'] with x hx hy
  have hv := analytic_fst ((p x,q x),(0:ℝ))
  have hu := analytic_snd ((p x,q x),(0:ℝ))
  refine ⟨(hx.1.comp_of_eq (((analytic_fst _).comp hv).prod (hu.fun_pow e))
    (by simp [he.ne'])).fun_add (hy.1.comp_of_eq (((analytic_snd _).comp hv).prod
      (hu.fun_pow d)) (by simp [hd.ne'])),?_⟩
  filter_upwards [(powers he).eventually hx.2,(powers hd).eventually hy.2] with r hr hr'
  dsimp [M]
  rw [← hr,← hr',← pow_mul,← pow_mul,Nat.mul_comm e d]


lemma Model.sum {ι : Type*} (s : Finset ι) {u : ι → α × ℝ → E}
    (hu : ∀ i, Model K (u i)) : Model K (fun z => ∑ i ∈ s, u i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Model.const K (0:E)
  | @insert i t hi ih =>
    simpa only [Finset.sum_insert hi] using (hu i).add ih

theorem bounded_model [FiniteDimensional ℝ E] (hf : (field K).Tuple f)
    (hb : ∀ᶠ z in near l, ‖f z‖ ≤ C) : Model K f := by
  let b := Module.finBasis ℝ E
  let L := fun i => LinearMap.toContinuousLinearMap (b.coord i)
  have h (i) : Model K (fun z => (b.repr (f z)) i • b i) := by
    have hh : ∀ᶠ z in near l, ‖L i (f z)‖ ≤ ‖L i‖ * C :=
      hb.mono fun z hz => ((L i).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
    exact (scalar_model (hf (L i)) hh).smul (b i)
  simpa only [b.sum_repr] using Model.sum Finset.univ h

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {u : Filter A} {B : Base u} {R : (A × ℝ) × E → Prop} {y : A × ℝ → E}

/-- The hypotheses are required only on individual positive fibres.
The conclusion is uniform on a neighbourhood in all parameters. -/
theorem Model.joint (h : Model B y) (hr : Regular B) (hR : Rel R)
    (hy : ∀ᶠ z in near u, R (z,y z)) :
    ∃ (d : ℕ) (γ : A × ℝ → E), 0 < d ∧ ∀ᶠ a in u,
      AnalyticAt ℝ γ (a,0) ∧
        ∀ᶠ z in 𝓝 (a,(0:ℝ)), 0 < z.2 → R ((z.1,z.2^d),γ z) := by
  obtain ⟨d,hd,P,_,_,_,p,G,hp,hG,hg⟩ := h
  let T := fun z : (A × P) × ℝ => R ((z.1.1,z.2^d),G (z.1.2,z.2))
  have ht : Rel T := by
    have hv := Func.fst (E := A × P) (F := ℝ)
    exact hR.comp (((Func.fst.comp hv).prod (Func.snd.pow d)).prod
      (hG.comp ((Func.snd.comp hv).prod Func.snd)))
  have he : ∀ᶠ a in u, ∀ᶠ s in 𝓝[>] (0:ℝ), T ((a,p a),s) := by
    filter_upwards [hg,eventually_curry_iff.mp hy] with a ha hx
    filter_upwards [ha.2,(powers hd).eventually hx] with r hr hr'
    change R ((a,r^d),G (p a,r))
    rw [← hr]
    exact hr'
  refine ⟨d,fun z => G (p z.1,z.2),hd,?_⟩
  filter_upwards [hr.joint ht (hr.point.prod hp) he,hg,hr.analytic hp] with a ha hg' hp'
  exact ⟨hg'.1.comp_of_eq ((hp'.comp (analytic_fst (a,(0:ℝ)))).prod (analytic_snd _)) rfl,ha⟩

end Tame.Radius
end STLC3
