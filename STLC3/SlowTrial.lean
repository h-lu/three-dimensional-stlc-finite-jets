/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlowModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Coupled
open Tame Tame.Radius MonotoneChart Turn ArcFlow
variable {m n k l j : ℕ} {F : Frame} {X : System m} {u v : Input m}
    {x y z e r q : State} {V W : Field} {a b d c s t : ℝ}
    {Q R U : ℝ → State} {f g h p : ℝ → ℝ} {N : ℝ → Axis}

variable {S : Ground F}

variable {B : Leg S X u} {D : Leg S X v}

variable {p₀ p₁ p₂ p₃ : State} {w : Space}

abbrev Argument := Comparison.Point Data × ℝ

def arg (z : Argument) : Domain := (z.1.1.1,z.1.1.2,z.1.2,z.2)

lemma arg_tame : Func arg :=
  (Func.fst.comp (Func.fst.comp Func.fst)).prod
    ((Func.snd.comp (Func.fst.comp Func.fst)).prod ((Func.snd.comp Func.fst).prod Func.snd))

def Model.field {hu : InCube u} (P : Model F X hu v) : Comparison.Field Data where
  a z := (P.value (arg z)).1
  f z := (P.value (arg z)).2.1
  g z := (P.value (arg z)).2.2
  fee _ := 0
  horizontal := Func.fst.comp (P.tame.comp arg_tame)
  time := Func.fst.comp (Func.snd.comp (P.tame.comp arg_tame))
  height := Func.snd.comp (Func.snd.comp (P.tame.comp arg_tame))
  fixed := Func.const 0

namespace Tube
variable {G : Tube B} {C : Graph G}

def data (G : Tube B) (s : ℝ) : Data := (S.Q s,s^B.l • G.j,s^B.l • F.point 0 1)

lemma data_an (G : Tube B) : AnalyticAt ℝ G.data 0 :=
  S.arc.prod ((((analyticAt_id : AnalyticAt ℝ (@id ℝ) 0).fun_pow B.l).fun_smul
    analyticAt_const).prod ((analyticAt_id.fun_pow _).fun_smul analyticAt_const))

lemma data_zero (G : Tube B) : G.data 0 = 0 := by
  simp [data,S.zero,zero_pow (B.pos.trans_le B.order).ne',Prod.zero_eq_mk]

lemma depart_data (G : Tube B) (z : Box) : depart (G.data z.1,z.2) = G.start z := by
  simp [depart,data,start,base,smul_add,smul_comm (z.1^B.l)]

structure Sample (C : Graph G) where
  trial : Comparison.Trial Data
  param : ∀ᶠ s in 𝓝 (0:ℝ), trial.p s = G.data s
  eq : ∀ᶠ z in 𝓝 (0:Pair), trial.A (z.2,z.1) = C.A z ∧ trial.H (z.2,z.1) = C.H z

theorem sample (C : Graph G) : Nonempty (Sample C) := by
  obtain ⟨p,hp,h₁⟩ := analytic_germ G.data_an
  obtain ⟨J,hJ,h₂⟩ := analytic_germ (C.time.prod C.height)
  have ht := hJ.comp (Func.snd.prod Func.fst)
  let T : Comparison.Trial Data := {
    p := p, A := fun z => (J (z.2,z.1)).1, H := fun z => (J (z.2,z.1)).2
    parameter := hp, position := Func.fst.comp ht, height := Func.snd.comp ht }
  refine ⟨⟨T,h₁.symm,?_⟩⟩
  filter_upwards [h₂] with z hz
  exact ⟨congrArg Prod.fst hz.symm, congrArg Prod.snd hz.symm⟩

variable (P : Model F X B.cube v) (U : Sample C)

def row (s : ℝ) := U.trial.row P.field s

lemma graph_eq : ∀ᶠ z in 𝓝 (0:Pair),
    (row P U z.1).A z.2 = C.A z ∧ (row P U z.1).H z.2 = C.H z := U.eq

lemma field_eq : ∀ᶠ z in 𝓝 (0:Box), P.value (U.trial.p z.1,z.2) = G.field v z := by
  have ht : Tendsto (fun z : Box => (G.data z.1,z.2)) (𝓝 0) (𝓝 0) :=
    ((by simpa [G.data_zero] using G.data_an.continuousAt.tendsto :
      Tendsto G.data (𝓝 0) (𝓝 0)).comp continuousAt_fst.tendsto).prodMk_nhds
      continuousAt_snd.tendsto
  filter_upwards [continuousAt_fst.eventually U.param,ht.eventually P.eq] with z hz he
  rw [hz,he]
  have hm (x : State) : ((0,z.1^B.l • x) : Start) = z.1^B.l • ((0,x):Start) := by simp
  simp only [run,G.depart_data]
  simp only [data,hm,map_smul]
  rfl

end Tube
end Coupled
end STLC3
