/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FreeDivision
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.RingTheory.Filtration

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace AnalyticGerm

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

def representatives (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Subring (Germ (𝓝 (0:E)) ℝ) where
  carrier := {a | ∃ f : E → ℝ, AnalyticAt ℝ f 0 ∧ (f : Germ (𝓝 (0:E)) ℝ) = a}
  add_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨_,hf.fun_add hg,rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨_,hf.fun_mul hg,rfl⟩
  neg_mem' := by
    rintro _ ⟨f,hf,rfl⟩
    exact ⟨_,hf.neg,rfl⟩
  zero_mem' := ⟨fun _ => 0,analyticAt_const,rfl⟩
  one_mem' := ⟨fun _ => 1,analyticAt_const,rfl⟩

abbrev A (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := ↥(representatives E)

def mk {f : E → ℝ} (hf : AnalyticAt ℝ f 0) : A E :=
  ⟨(f : Germ (𝓝 (0:E)) ℝ),f,hf,rfl⟩

lemma exists_rep (a : A E) : ∃ f : E → ℝ, AnalyticAt ℝ f 0 ∧
    (f : Germ (𝓝 (0:E)) ℝ) = a.val := a.property

def rep (a : A E) : E → ℝ := (exists_rep a).choose

lemma analytic (a : A E) : AnalyticAt ℝ (rep a) 0 := (exists_rep a).choose_spec.1

lemma mk_rep (a : A E) : mk (analytic a) = a := Subtype.ext (exists_rep a).choose_spec.2

lemma cases_mk {P : A E → Prop} (a : A E) (h : ∀ {f : E → ℝ} (hf : AnalyticAt ℝ f 0), P (mk hf)) :
    P a := (mk_rep a) ▸ h (analytic a)

lemma mk_eq {f g : E → ℝ} {hf : AnalyticAt ℝ f 0} {hg : AnalyticAt ℝ g 0} :
    mk hf = mk hg ↔ f =ᶠ[𝓝 0] g := Subtype.ext_iff.trans (Germ.coe_eq (f := f) (g := g))

lemma mk_zero {f : E → ℝ} {hf : AnalyticAt ℝ f 0} :
    mk hf = 0 ↔ ∀ᶠ x in 𝓝 0, f x = 0 := mk_eq (hf := hf) (hg := analyticAt_const (v := (0:ℝ)))

lemma rep_mk {f : E → ℝ} (hf : AnalyticAt ℝ f 0) : rep (mk hf) =ᶠ[𝓝 0] f :=
  mk_eq.mp (mk_rep _)

def eval : A E →+* ℝ where
  toFun a := rep a 0
  map_one' := (rep_mk (analyticAt_const (x := (0:E)) (v := (1:ℝ)))).self_of_nhds
  map_zero' := (rep_mk (analyticAt_const (x := (0:E)) (v := (0:ℝ)))).self_of_nhds
  map_add' a b := by
    change rep (a+b) 0 = rep a 0 + rep b 0
    have h := (rep_mk ((analytic a).fun_add (analytic b))).self_of_nhds
    change rep (mk (analytic a) + mk (analytic b)) 0 = _ at h
    rwa [mk_rep,mk_rep] at h
  map_mul' a b := by
    change rep (a*b) 0 = rep a 0 * rep b 0
    have h := (rep_mk ((analytic a).fun_mul (analytic b))).self_of_nhds
    change rep (mk (analytic a) * mk (analytic b)) 0 = _ at h
    rwa [mk_rep,mk_rep] at h

@[simp] lemma eval_mk {f : E → ℝ} (hf : AnalyticAt ℝ f 0) : eval (mk hf) = f 0 :=
  (rep_mk hf).self_of_nhds

lemma unit_of_eval {a : A E} (ha : eval a ≠ 0) : IsUnit a := by
  revert ha
  apply cases_mk a
  intro f hf hn
  rw [eval_mk] at hn
  apply isUnit_iff_exists_inv.mpr
  refine ⟨mk (hf.inv hn),?_⟩
  change mk (hf.mul (hf.inv hn)) = mk (analyticAt_const (x := (0:E)) (v := (1:ℝ)))
  apply mk_eq.mpr
  filter_upwards [hf.continuousAt.eventually_ne hn] with x hx
  exact mul_inv_cancel₀ hx

instance localRing : IsLocalRing (A E) where
  isUnit_or_isUnit_of_add_one := by
    intro a b h
    by_cases ha : eval a = 0
    · right
      apply unit_of_eval
      have hi := congrArg eval h
      rw [map_add,ha,zero_add,map_one] at hi
      exact hi.trans_ne one_ne_zero
    exact Or.inl (unit_of_eval ha)


/-- Substitution of a based analytic map into scalar germs. -/
def pull {u : E → H} (hu : AnalyticAt ℝ u 0) (h₀ : u 0 = 0) : A H →+* A E := by
  have ht : Tendsto u (𝓝 0) (𝓝 0) := by simpa only [h₀] using hu.continuousAt.tendsto
  let F := fun a : A H => a.val.compTendsto u ht
  have hf (a : A H) : F a ∈ representatives E := by
    refine ⟨_,(analytic a).comp_of_eq hu h₀,?_⟩
    unfold F
    rw [← (exists_rep a).choose_spec.2]
    rfl
  exact {
    toFun a := ⟨F a,hf a⟩
    map_one' := rfl
    map_zero' := rfl
    map_add' := by
      intro a b
      rw [← mk_rep a,← mk_rep b]
      rfl
    map_mul' := by
      intro a b
      rw [← mk_rep a,← mk_rep b]
      rfl }

lemma pull_mk {u : E → H} (hu : AnalyticAt ℝ u 0) (h₀ : u 0 = 0)
    {f : H → ℝ} (hf : AnalyticAt ℝ f 0) :
    pull hu h₀ (mk hf) = mk (hf.comp_of_eq hu h₀) := rfl

def lift : A E →+* A (E × H) := pull (analytic_fst _) rfl

lemma lift_mk {f : E → ℝ} (hf : AnalyticAt ℝ f 0) :
    lift (H := H) (mk hf) = mk (hf.comp_of_eq (f := Prod.fst) (analytic_fst _) rfl) := rfl

lemma mk_sum {ι : Type*} [Fintype ι] {f : ι → E → ℝ} (hf : ∀ i, AnalyticAt ℝ (f i) 0) :
    mk (Finset.analyticAt_fun_sum Finset.univ (fun i _ => hf i)) = ∑ i, mk (hf i) := by
  apply Subtype.ext
  let k := Germ.coeRingHom (R := ℝ) (𝓝 (0:E))
  have he := map_sum k f Finset.univ
  change _ = (representatives E).subtype (∑ i, mk (hf i))
  rw [map_sum]
  change k (fun x => ∑ i, f i x) = ∑ i, k (f i)
  rw [← he]
  congr 1
  ext x
  simp

end AnalyticGerm
end STLC3
