/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Zoom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame RayHeight

variable {m : ℕ} {X : System m} {F : Frame} {e : Plane} {a : ℝ}

namespace Study

variable {A : Study} {r p q z w u v t h d R C : ℝ} {x y : State}

variable {b : ℝ} {f g : ℝ → ℝ}

open Tame.Radius
variable {ε η Δ : ℝ → ℝ} {s : ℝ}

structure TestArc (A : Study) (f : ℝ → ℝ) where
  scale : ℝ → ℝ
  step : ℝ → ℝ
  zoom : Zoom scale
  known : one.known step
  ok : ∀ᶠ r in 𝓝[>] (0:ℝ), step r ∈ Ioc (0:ℝ) 1 ∧
    0 < A.outward f (scale r) r (step r)

/-- Parameterize a strict test by its larger radius without making
any monotonicity assumption on an original choice function. -/
theorem Upper.arc (h : A.Upper f) (ha : A.Valid X) (hf : Puiseux f) :
    Nonempty (TestArc A f) := by
  obtain ⟨q,d,j,hq,hd,_,he⟩ := h.select ha hf
  have hz : Zoom q := zoom_iff hq (squeeze_zero' (he.mono fun _ h => h.1.1.le)
    (he.mono fun _ h => h.1.2.le) (tendsto_id.mono_left nhdsWithin_le_nhds))
    (he.mono fun _ h => h.1.1)
  obtain ⟨ε,hε,hq'⟩ := hz.right_inverse
  refine ⟨ε,fun x => d (ε x),hε,hε.pull hd,?_⟩
  filter_upwards [hε.tends.eventually he,hq'] with r he hq
  rw [hq] at he
  exact ⟨he.2.1,he.2.2.1.trans he.2.2.2.2⟩

namespace TestArc

variable (J : TestArc A f)

def inner (r : ℝ) := (1-J.step r)*r
def time (r : ℝ) := J.scale r*J.step r

lemma known_inner : one.known J.inner :=
  one.mul (one.sub (one.const 1) J.known) identity

lemma known_time : one.known J.time := one.mul J.zoom.known J.known

lemma mem : ∀ᶠ r in 𝓝[>] (0:ℝ), J.inner r ∈ Ico 0 r := by
  filter_upwards [J.ok,self_mem_nhdsWithin] with r h hr
  exact ⟨(inner_mem hr (show J.step r ∈ Icc (0:ℝ) 1 from ⟨h.1.1.le,h.1.2⟩)).1,
    mul_lt_of_lt_one_left hr (sub_lt_self _ h.1.1)⟩

lemma small : Tendsto J.inner (𝓝[>] 0) (𝓝 0) :=
  squeeze_zero' (J.mem.mono fun _ h => h.1) (J.mem.mono fun _ h => h.2.le)
    (tendsto_id.mono_left nhdsWithin_le_nhds)

lemma fast : Zoom J.time := by
  have hp : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < J.time r :=
    (J.ok.and J.zoom.pos).mono fun _ h => mul_pos h.2 h.1.1.1
  refine zoom_iff J.known_time (squeeze_zero' (hp.mono fun _ h => h.le) ?_ J.zoom.small) hp
  filter_upwards [J.ok,J.zoom.pos] with r h hr
  exact mul_le_of_le_one_right hr.le h.1.2

lemma gain : ∀ᶠ r in 𝓝[>] (0:ℝ),
    0 < A.value (J.time r) (J.inner r) r (f (J.inner r)) (f r) :=
  J.ok.mono fun _ h => h.2

lemma small_step (hb : 0 < b) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), J.time r < b*J.step r := by
  filter_upwards [J.zoom.small.eventually_lt_const hb,J.ok] with r hr h
  exact mul_lt_mul_of_pos_right hr h.1.1

end TestArc

abbrev SplitPoint := ℝ × State × State

def Strike (A : Study) (t p q z w : ℝ) (v : SplitPoint) :=
  v.1 ∈ Icc 0 t ∧ A.left (v.1,p,A.atRay p z,v.2.1) ∧
    A.right (v.1,q,A.atRay q w,v.2.2) ∧ 0 < A.frame.gain A.price v.2.1 v.2.2

lemma Valid.strike (h : A.Valid X) :
    Rel (fun z : Args × SplitPoint => A.Strike z.1.1 z.1.2.1.1 z.1.2.1.2 z.1.2.2.1 z.1.2.2.2 z.2) := by
  have arg := Func.fst (E := Args) (F := SplitPoint)
  have b := Func.snd (E := Args) (F := SplitPoint)
  have s := Func.fst.comp b
  have xy := Func.snd.comp b
  have pq := Func.fst.comp (Func.snd.comp arg)
  have zw := Func.snd.comp (Func.snd.comp arg)
  have p := Func.fst.comp pq
  have q := Func.snd.comp pq
  have hp := h.left.tame.comp (s.prod (p.prod
    ((A.ray_func.comp (p.prod (Func.fst.comp zw))).prod (Func.fst.comp xy))))
  have hq := h.right.tame.comp (s.prod (q.prod
    ((A.ray_func.comp (q.prod (Func.snd.comp zw))).prod (Func.snd.comp xy))))
  exact (((Func.const 0).le s).and (s.le (Func.fst.comp arg))).and
    (hp.and (hq.and ((Func.const 0).lt ((A.frame.gain_func A.price).comp xy))))

lemma TestArc.strike (J : TestArc A f) (ha : A.Valid X) (hf : Puiseux f) :
    ∃ v : ℝ → SplitPoint, one.Tuple v ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),
      A.Strike (J.time r) (J.inner r) r (f (J.inner r)) (f r) (v r) := by
  obtain ⟨g,hg,_,he⟩ := hf.tame
  have hv : one.known (fun r => f (J.inner r)) := by
    apply one.congr (hg one (one.tuple_scalar J.known_inner)).scalar
    filter_upwards [he,J.mem] with r hr h
    exact (hr _ ⟨h.1,h.2.le⟩).symm
  have ht := (one.tuple_scalar J.known_time).prod
    (((one.tuple_scalar J.known_inner).prod regular.point).prod
      ((one.tuple_scalar hv).prod (one.tuple_scalar hf.known)))
  obtain ⟨R,C,b,s,h⟩ := ha.range
  apply ha.strike.select ht
  apply Eventually.frequently
  filter_upwards [J.gain,J.mem,Ioo_mem_nhdsGT h.radius,
    J.fast.tends.eventually (Ioo_mem_nhdsGT h.radius),small_height hf h.radius] with r he hm hr ht hf'
  obtain ⟨a,ha,x,y,hh⟩ := h.witness ⟨ht.1.le,ht.2.le⟩ ⟨hm.1,hm.2.le.trans hr.2.le⟩
    ⟨hr.1.le,hr.2.le⟩ (hf' _ ⟨hm.1,hm.2.le⟩) (hf' _ (right_mem_Icc.mpr hr.1.le)) he
  exact ⟨(a,x,y),ha,hh⟩

end Study
end System
end STLC3
