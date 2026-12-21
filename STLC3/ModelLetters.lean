/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LensModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.FlowWord
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {i j : Label m} {ν : Power} {κ : Type}
open MonotoneChart
variable {k : ℕ} {b : Bool}

namespace Lens
variable {C : Lens V} {w : PlaneWeight} {t L : ℕ}
open PlaneWeight
namespace Model
variable (A : C.Model w t L i) {v : Space}

lemma side_ne (hr : AxisChoice.Ready F X) (ho : V.order i = some k)
    (he : V.δ w i + w.x*k = w.y) : A.F₀ ≠ 0 := by
  obtain ⟨a,_,ha,hf,_⟩ := C.axis_order hr ho
  exact (A.second.face.axis_value he hf).trans_ne ha

lemma slow_side (hr : AxisChoice.Ready F X) (hd : 0 < V.δ w i) (hs : X.vertex i 0 = 0) :
    A.F₀ ≠ 0 := by
  cases ho : V.order i with
  | none =>
    simp [View.δ,PlaneWeight.lag,w.slow_time (not_not.mpr hs),PlaneWeight.sideTime,ho] at hd
  | some k =>
    apply A.side_ne hr ho
    simp only [View.δ,ho,PlaneWeight.lag,w.slow_time (not_not.mpr hs),PlaneWeight.sideTime,
      Option.elim_some] at hd ⊢
    omega

lemma ref_data (E : C.Model w t L V.ref.val) (hr : AxisChoice.Ready F X) :
    E.U = C.ε ∧ E.F₀ = 0 ∧ E.c = 0 := by
  have hu : C.u V.ref.val 0 = C.ε := congrArg Prod.fst C.ref_vector.self_of_nhds
  have hn := V.reference_index w hr
  refine ⟨(E.first.face.read 0 0 (by simp [level,hn])).trans hu,?_,E.third.face.ref_zero C.G_ref⟩
  by_contra he
  obtain ⟨k,hk⟩ := E.second.face.used 0 he
  have hf : (fun x => C.f V.ref.val (x,0)) =ᶠ[𝓝 0] fun _ => 0 :=
    (C.axis_zero hr (V.ref_order hr)).mono fun _ h => h.1
  exact he ((E.second.face.read _ _ hk).trans
    ((Taylor.term_congr hf k).trans (Taylor.leading_term (Leading.zero _))))

lemma carrier_data (J : C.Model w t L C.carrier) (hr : AxisChoice.Ready F X)
    (ho : V.order C.carrier = some k) (he : V.δ w C.carrier + w.x*k = w.y) :
    J.F₀ ≠ 0 ∧ ∀ l : ℕ, w.ratio L = w.ratio w.y * (l+1) → J.c.coeff l = 0 :=
  ⟨J.side_ne hr ho he,J.third.face.no_resonance (C.removed hr ho) he⟩

lemma reaches {l : ℕ} (he : w.level (V.δ w i) k l = L)
    (hn : Taylor.cell (C.G i) k l ≠ 0) : A.c ≠ 0 :=
  A.third.face.term he hn

end Model
end Lens
end FastSector

end STLC3
