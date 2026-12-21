/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LastVariable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame.Preparation
variable {α ι γ : Type} {u : Ultrafilter α} {b : ι → α → ℝ} {g : α → ℝ}
    {l : Filter γ} {K : Base l} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {z : γ → V} {f h : γ → ℝ}

/-- Relative analytic control of a change. The old value may be zero. -/
def Relative (K : Base l) (z : γ → V) (f h : γ → ℝ) :=
  ∃ w, Form K z w ∧ Tendsto w l (𝓝 1) ∧ ∀ᶠ a in l, h a = f a * w a

namespace Relative
lemma refl (K : Base l) (hz : Tendsto z l (𝓝 0)) (f : γ → ℝ) : Relative K z f f :=
  ⟨_,Form.const K hz 1,tendsto_const_nhds,Eventually.of_forall fun _ => (mul_one _).symm⟩

lemma congr (H : Relative K z f h) {f' h' : γ → ℝ}
    (hf : f =ᶠ[l] f') (hh : h =ᶠ[l] h') : Relative K z f' h' := by
  obtain ⟨w,hw,ht,he⟩ := H
  exact ⟨w,hw,ht,hh.symm.trans (EventuallyEq.trans he (hf.mul (EventuallyEq.rfl (f := w))))⟩

lemma close (H : Relative K z f h) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ a in l, Close r (f a) (h a) := by
  obtain ⟨w,hw,ht,he⟩ := H
  filter_upwards [Metric.tendsto_nhds.mp ht r hr,he] with a ha ha'
  exact ⟨w a-1,by rwa [Real.dist_eq] at ha,by rwa [add_sub_cancel]⟩

lemma change (H : Relative K z f h) (hf : K.known f) :
    Form K z (fun a => (h a-f a)/f a) ∧ Tendsto (fun a => (h a-f a)/f a) l (𝓝 0) := by
  obtain ⟨w,hw,ht,he⟩ := H
  rcases (K.sign hf).imp_right (fun h => h.elim
    (fun h => h.mono fun _ hx => hx.ne) (fun h => h.mono fun _ hx => hx.ne')) with hh|hh
  · have eq : (fun _ => (0:ℝ)) =ᶠ[l] fun a => (h a-f a)/f a := by
      filter_upwards [hh] with a ha
      simp [ha]
    exact ⟨(Form.const K hw.1 0).congr eq,tendsto_const_nhds.congr' eq⟩
  have eq : (fun a => w a-1) =ᶠ[l] fun a => (h a-f a)/f a := by
    filter_upwards [hh,he] with a ha he
    rw [he]
    field_simp
  have ht' := ht.sub_const 1
  rw [sub_self] at ht'
  exact ⟨(hw.sub (Form.const K hw.1 1)).congr eq,ht'.congr' eq⟩

lemma form (H : Relative K z f h) (hf : K.known f) {a : ℝ}
    (ht : Tendsto f l (𝓝 a)) : Form K z h := by
  obtain ⟨w,hw,_,he⟩ := H
  exact ((Form.scalar hw.1 hf ht).mul hw).congr (EventuallyEq.symm he)

lemma tends (H : Relative K z f h) {a : ℝ} (ht : Tendsto f l (𝓝 a)) :
    Tendsto h l (𝓝 a) := by
  obtain ⟨w,_,hw,he⟩ := H
  exact (show Tendsto (fun x => f x*w x) l (𝓝 a) by simpa using ht.mul hw).congr'
    (EventuallyEq.symm he)

end Relative

lemma pull_tuple {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NeBot l] {x : γ → α} (hx : Tendsto x l (u : Filter α))
    {p : γ → P} {a : P} (hp : ((Base.total u).pull hx).Tuple p)
    (ht : Tendsto p l (𝓝 a)) :
    ∃ q : α → P, Tendsto q (u : Filter α) (𝓝 a) ∧ ∀ᶠ t in l, p t = q (x t) := by
  let L : P ≃L[ℝ] (Fin (Module.finrank ℝ P) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨b,_,hb,he⟩ := Base.Along.pi (K := Base.total u) hx (b := L ∘ p)
    (fun i => hp ((ContinuousLinearMap.proj i).comp L.toContinuousLinearMap))
    ((L.continuous.tendsto _).comp ht)
  refine ⟨L.symm ∘ b,?_,?_⟩
  · simpa using (L.symm.continuous.tendsto _).comp hb
  filter_upwards [he] with t he
  change b (x t) = L (p t) at he
  simp [he]

end Tame.Preparation
end STLC3
