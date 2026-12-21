/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.StageExists
public import STLC3.LayerFamily
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

lemma Func.pi {ι : Type} [Fintype ι] {f : E → ι → ℝ} (h : ∀ i, Func (fun x => f x i)) :
    Func f := fun _ _ K _ hx => K.pi (fun i => (h i K hx).scalar)

lemma Func.coord {ι : Type} [Fintype ι] {f : E → ι → ℝ} (h : Func f) (i : ι) :
    Func (fun x => f x i) := (Func.linear (ContinuousLinearMap.proj i)).comp h

lemma Func.clm [FiniteDimensional ℝ F] {D : E → F →L[ℝ] G} {x : E → F}
    (hd : Func D) (hx : Func x) : Func (fun z => D z (x z)) := by
  let B := Module.finBasis ℝ F
  intro α l K p hp L
  have h (i) := hx K hp (B.coord i).toContinuousLinearMap
  have h' (i) := hd K hp (L.comp (ContinuousLinearMap.apply ℝ G (B i)))
  apply K.congr (K.sum Finset.univ (a := fun i z =>
    (B.repr (x (p z))) i * L (D (p z) (B i))) (fun i => K.mul (h i) (h' i)))
  apply Eventually.of_forall
  intro z
  dsimp only
  conv => rhs; rw [← B.sum_repr (x (p z))]
  simp only [map_sum,map_smul,smul_eq_mul]

/-- The differentiability test is at one point in the second
variable and needs no regularity of the other parameters. -/
lemma Func.hasFDerivAt {f : F × H → ℝ} {p : E → F} {x : E → H}
    {D : E → H →L[ℝ] ℝ} (h : Func f) (hp : Func p) (hx : Func x) (hd : Func D) :
    Rel (fun z => HasFDerivAt (fun y => f (p z,y)) (D z) (x z)) := by
  have z := Func.fst (E := (E × ℝ) × ℝ) (F := H)
  have u := Func.fst.comp (Func.fst.comp z)
  have y := Func.snd (E := (E × ℝ) × ℝ) (F := H)
  have c := Func.snd.comp (Func.fst.comp z)
  have δ := Func.snd.comp z
  have dx := y.sub (hx.comp u)
  have hy := h.comp ((hp.comp u).prod y)
  have hv := h.comp ((hp.comp u).prod (hx.comp u))
  have hz := (hd.comp u).clm dx
  have he := (dx.norm.lt δ).imp (((hy.sub hv).sub hz).abs.le (c.mul dx.norm))
  have hδ := (Func.const 0).lt (Func.snd (E := E × ℝ) (F := ℝ))
  have hc := (Func.const 0).lt (Func.snd (E := E) (F := ℝ))
  apply (hc.imp (hδ.and he.univ).ex).univ.congr
  intro a
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  simp only [Metric.eventually_nhds_iff,dist_eq_norm,Real.norm_eq_abs]

/-- The norm bound for a real linear functional is a quantified
inequality of tame scalar functions. -/
lemma Func.dual_le {f : E → H →L[ℝ] ℝ} {g : E → ℝ}
    (h : Func f) (hg : Func g) (hn : ∀ x, 0 ≤ g x) :
    Rel (fun x => ‖f x‖ ≤ g x) := by
  have he := (h.comp Func.fst).clm (Func.snd (E := E) (F := H))
  apply (he.abs.le ((hg.comp Func.fst).mul Func.snd.norm)).univ.congr
  intro x
  simp only [← Real.norm_eq_abs]
  exact ⟨fun h => (f x).opNorm_le_bound (hn x) h,
    fun h y => (f x).le_of_opNorm_le h y⟩
end Tame

end STLC3
