/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.DefectImmediate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Singular
open Average
variable {d N k : ℕ} {C t r u v δ : ℝ} {B : ℝ × ℝ → ℝ} {f g : ℝ → ℝ}
    {W : ℝ → Track} {p q : Track}

open Tame Tame.Radius RayHeight
variable {A : ℝ × ℝ → ℝ} {h a : ℝ → ℝ} {x y z : ℝ}

namespace Missing
variable (H : Missing A)

lemma band_tuple {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {p : ℝ × ℝ → E} {b : E} (hp : H.over.Tuple p) (ht : Tendsto p H.band (𝓝 b)) :
    ∃ q, one.Tuple q ∧ Tendsto q (𝓝[>] (0:ℝ)) (𝓝 b) ∧
      ∀ᶠ z in H.band, p z = q z.1 := by
  let L : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨a,ha,ht',he⟩ := Base.Along.pi (K := one) H.fst
    (b := L ∘ p) (fun i => hp ((ContinuousLinearMap.proj i).comp L.toContinuousLinearMap))
    ((L.continuous.tendsto _).comp ht)
  refine ⟨_,(one.pi ha).linear L.symm.toContinuousLinearMap,?_,?_⟩
  · simpa [Function.comp_def] using (L.symm.continuous.tendsto _).comp ht'
  filter_upwards [he] with z hz
  change a z.1 = L (p z) at hz
  simp [hz]


lemma expression : H.immediate.atlas.Expr A := by
  have h := H.immediate
  let L := Scale.Normal.extension h.normal
  have hk : L.Contains H.over := fun _ h => Base.factor _ h
  have ht : L.known Prod.snd := by
    obtain ⟨z,hz⟩ := h.start
    have hz' : L.known z := h.normal (h.atlas.coord ⟨z,hz⟩)
    obtain ⟨_,c,s,hc,hs,_,he⟩ := hz
    exact L.congr (L.add (hk hc) (L.mul (hk hs) hz')) (he.mono fun _ hx => hx.symm)
  have hp : L.Tuple Prod.fst := L.tuple_scalar (hk (one.pull_known H.fst identity))
  have ha : L.known A := (H.toLaw.tame L (hp.prod (L.tuple_scalar ht))).scalar
  obtain ⟨M,hM⟩ := H.toLaw.bound
  obtain ⟨a,hA⟩ := L.limit ha (C := M) ((H.fst.eventually hM).mono fun _ hs => hs _)
  exact Scale.Factor.expr (S := Base.scale h.atlas) ha hA

/-- Preparation is uniform on an entire tube, even though the
hypothetical solution has not been realised as a function. -/
theorem prepare :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (p : ℝ → E) (b : E) (U : E × ℝ → ℝ)
    (C S : ℝ → ℝ),
    one.Tuple p ∧ Tendsto p (𝓝[>] 0) (𝓝 b) ∧
    AnalyticAt ℝ U (b,0) ∧ one.known C ∧ one.known S ∧
    (∀ᶠ s in 𝓝[>] (0:ℝ), 0 < S s) ∧
    Tendsto (fun z => (z.2-C z.1)/S z.1) H.band (𝓝 0) ∧
    ∀ᶠ z in H.band, A z = U (p z.1,(z.2-C z.1)/S z.1) := by
  obtain ⟨i,_,E,_,_,_,p,b,U,hp,ht,hU,hue⟩ := H.expression
  obtain ⟨q,hq,hq',hq''⟩ := H.band_tuple hp ht
  obtain ⟨hw,c,s,⟨C,hC,hC'⟩,⟨S,hS,hS'⟩,hs,hz⟩ := i.property
  have hv : ∀ᶠ z in H.band, i.val z = (z.2-C z.1)/S z.1 := by
    filter_upwards [hz,hs,hC',hS'] with z hz hs hc ht
    change z.2 = c z + s z * i.val z at hz
    rw [hz,show C z.1 = _ from hc,show S z.1 = _ from ht]
    field_simp
    ring
  refine ⟨E,inferInstance,inferInstance,inferInstance,q,b,U,C,S,hq,hq',hU,
    hC,hS,?_,hw.congr' hv,?_⟩
  · exact one.transfer_lt (L := map Prod.fst H.band) H.fst (one.const 0) hS
      ((hs.and hS').mono fun _ hx => hx.1.trans_eq hx.2.symm)
  filter_upwards [hue,hq'',hv] with z hu hq hv
  change A z = U (p z,i.val z) at hu
  rw [hu,hq,hv]

end Missing
end Singular
end STLC3
