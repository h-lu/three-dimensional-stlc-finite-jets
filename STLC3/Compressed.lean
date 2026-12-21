/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SwitchLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge Visit Tame.Preparation
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c : ℝ}
    {α : Type} {u : Ultrafilter α} {s : α → ℝ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] 
    {f : Family B D F i X univ K} {j k l : Fin n}

namespace ScaledPair
variable (A : ScaledPair f u s j k E)

open Turn
variable {M σ L H : α → ℝ} {Z : Field} {V W : α → E → E}
    {π : E →L[ℝ] Plane} {J : α → E} {p : E →L[ℝ] ℝ}

variable {G : Plane}

/-- The determinant hypotheses are stated in terms of the endpoint
limits. The end and entry have the same limit across a short gap. -/
structure Comparable (Z : Field) (M : α → ℝ) (p : E →L[ℝ] ℝ) : Prop where
  live : f.Live j ∧ f.Live k
  dual : Tendsto (A.dual M) (u : Filter α) (𝓝 p)
  left : Tendsto (fun a => f.toll (s a) j * A.d j a / M a) (u : Filter α) (𝓝 0)
  right : Tendsto (fun a => f.toll (s a) k * A.d k a / M a) (u : Filter α) (𝓝 0)
  angle : ∃ π J G, A.Coordinates Z π J ∧
    Tendsto (fun a => π (J a)) (u : Filter α) (𝓝 G) ∧
    0 < det G (π (A.velocity j)) * det G (π (A.velocity k))

variable {A} [CompleteSpace E]

lemma Comparable.failure (h : A.Comparable Z M p)
    (hz : AnalyticAt ℝ Z 0) (hn : f.covector 0 (Z 0) ≠ 0)
    (hq : 0 < p (A.comm j)) :
    ∃ w : Switch α n, w.j = j ∧ w.k = k ∧ w.Valid f u s (fun _ => 1) Z ∧
      w.Fails f u s (fun _ => 1) M := by
  obtain ⟨π,J,G,hc,hg,ha⟩ := h.angle
  obtain ⟨V,hv⟩ := A.lift (left_mem_Icc.mpr A.lt.le)
  obtain ⟨W,hw⟩ := A.lift (right_mem_Icc.mpr A.lt.le)
  have hi : Tendsto (fun a => π (V a 0)) (u : Filter α) (𝓝 (π (A.velocity j))) :=
    (π.continuous.tendsto _).comp hv.value
  have hk : Tendsto (fun a => π (W a 0)) (u : Filter α) (𝓝 (π (A.velocity k))) :=
    (π.continuous.tendsto _).comp hw.value
  have hσ := det_limit hi hk
  have hl := det_limit hk hg
  have hh := det_limit hg hi
  have ht : det (π (A.velocity k)) G * det G (π (A.velocity j)) < 0 := by
    rw [det_swap G,neg_mul,mul_comm]
    exact neg_neg_of_pos ha
  refine ⟨_,rfl,rfl,⟨h.live,?_,A.variation_bound hσ hl hh⟩,
    A.violation h.dual h.left h.right hσ hl hh ht hq⟩
  exact hc.aligned hz hn hv hw (Eventually.of_forall fun _ => signed_minors _ _ _)

variable {ι : Type} [LinearOrder ι] {r t : ι → Fin n}

/-- Lemma on intervening segments after rescaling, with common M.
Each ordered subcollection with strictly positive limiting bracket
has at most three members. -/
theorem compressed (hr : f.Realizes P Q b c)
    (hz : AnalyticAt ℝ Z 0) (hn : f.covector 0 (Z 0) ≠ 0)
    (hs : Tendsto s (u : Filter α) (𝓝[>] 0)) (hm : ∀ᶠ a in u, 0 < M a)
    (A : ∀ x, ScaledPair f u s (r x) (t x) E) (w : ι → E →L[ℝ] ℝ)
    (ho : ∀ x y, x < y → t x ≤ r y) (h : ∀ x, (A x).Comparable Z M (w x))
    (T : Finset ι) (ht : ∀ x ∈ T, 0 < w x ((A x).comm (r x))) : T.card ≤ 3 := by
  choose v hv hg ha hb using fun x : T =>
    (h x).failure hz hn (ht x x.property)
  have he : Switch.Ordered v := by
    intro x y hxy
    rw [hv y,hg x]
    exact ho x y hxy
  simpa using Switch.weak hr hz hn hs (Eventually.of_forall fun _ => le_rfl) hm he ha hb

end ScaledPair
end Hierarchy.Family
end STLC3
