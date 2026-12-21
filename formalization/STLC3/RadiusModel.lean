/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.StripSeparation

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame.Radius
variable {f g : ℝ → ℝ} {d e : ℕ} {j k : ℚ} {a b c : ℝ}

open RayHeight

lemma one_model (h : one.known f) : ∃ g, Func g ∧ f =ᶠ[𝓝[>] 0] g := by
  rcases series h with h|⟨n,k,hn,u,hu,_,he⟩
  · exact ⟨_,Func.const 0,h⟩
  obtain ⟨G,hG,hg⟩ := analytic_germ hu
  have hr := root_func hn
  refine ⟨_,(hr.zpow k).mul (hG.comp hr),?_⟩
  filter_upwards [(root_near hn).eventually he,((root_near hn).mono_right
    nhdsWithin_le_nhds).eventually hg,self_mem_nhdsWithin] with r hr hg hp
  change 0 < r at hp
  rw [root_pow hn hp.le,hg] at hr
  simpa only [abs_of_pos hp] using hr

lemma one_tuple {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {p : ℝ → E} (hp : one.Tuple p) : ∃ q, Func q ∧ p =ᶠ[𝓝[>] 0] q := by
  let L : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  choose g hg he using fun i => one_model
    (hp ((ContinuousLinearMap.proj i).comp L.toContinuousLinearMap))
  have hf : Func (fun r i => g i r) := fun _ _ K _ hx => K.pi (fun i => (hg i K hx).scalar)
  refine ⟨_,(Func.linear L.symm.toContinuousLinearMap).comp hf,?_⟩
  filter_upwards [eventually_all.mpr he] with r hr
  exact (L.symm_apply_apply _).symm.trans (congrArg L.symm (funext hr))

abbrev corner := near (𝓝[>] (0:ℝ))

lemma field_model {G : ℝ × ℝ → ℝ} (h : (field one).known G) :
    ∃ g, Func g ∧ G =ᶠ[corner] g := by
  rcases ramified h with h|⟨d,k,hd,E,_,_,_,p,F,hp,hF,he⟩
  · exact ⟨_,Func.const 0,h⟩
  obtain ⟨q,hq,hh⟩ := one_tuple hp
  have hr := (root_func hd).comp (Func.snd (E := ℝ) (F := ℝ))
  refine ⟨_,(hr.zpow k).mul (hF.comp ((hq.comp Func.fst).prod hr)),eventually_curry_iff.mpr ?_⟩
  filter_upwards [he,hh] with x hx hx'
  filter_upwards [(root_near hd).eventually hx.2.2,self_mem_nhdsWithin] with r hr hp
  change 0 < r at hp
  rw [root_pow hd hp.le,hx'] at hr
  simpa only [abs_of_pos hp] using hr

end Tame.Radius
end STLC3
