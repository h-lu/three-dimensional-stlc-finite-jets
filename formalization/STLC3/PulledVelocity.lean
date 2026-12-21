/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ExactHorizontal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Hierarchy.Family
open Times Positions Transport Scale FastSector Tame.Preparation Tame.OnStrip
variable {B D n m a N : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {l r : ℕ}
    {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    {H : Fan F X} {κ : Type} {u v : ℝ → ℝ} {s t : ℝ}

open Taylor MonotoneChart
variable {V : View H} {C : Lens V} {ρ : ℝ} {d : Label m} {j' : Fin n}

open PlaneWeight Visit Sheet 
variable {w : PlaneWeight} {L : ℕ} {M : Value tiny} {y : Fin n}

namespace LocalPair
variable (A : LocalPair f C j j' w L)


lemma pulled {U : ℝ → Space → Space} (hu : A.Lift j' U) :
    ∀ᶠ s in tiny, A.d j' s • f.pulled C j j' s = w.D 0 L s (U s 0) := by
  filter_upwards [A.chain,A.derivative,hu.column,(f.moving_regular.filter_mono tiny_le),
    f.localize_apply j C,(Record.after_limit f j).eventually (read_write_derivative C)]
    with s hs he hv g hc hd
  have ht := hv g
  simp only [id_eq,hs,f.terminal_eq] at ht
  change f.finalD j s (A.spatialD s (U s 0)) = A.d j' s • f.terminal s j' (f.stop s) at ht
  rw [Family.pulled,← map_smul,← ht,hc,he,origin,hd]

lemma change (hw : (f.spot C j 1).Fits w) :
    A.factor j' * (f.pullX C j j' - (f.spot C j 1).vx (C.vector (i j'))) ≪ₐ (f.spot C j 1).x ∧
    A.factor j' * (f.pullY C j j' - (f.spot C j 1).vy (C.vector (i j'))) ≪ₐ (f.spot C j 1).y := by
  have hj := right_mem_Icc.mpr A.lt.le
  obtain ⟨U,hu⟩ := A.lift hj
  have ht := hu.value.sub (A.velocity_limit hj)
  rw [sub_self] at ht
  let e := fun s => U s 0 - A.U j' (s,0)
  have hx : along tiny (fun s => (e s).1) ≪ₐ 1 :=
    infinitesimal.mpr (continuous_fst.tendsto _ |>.comp ht)
  have hy : along tiny (fun s => (e s).2.1) ≪ₐ 1 :=
    infinitesimal.mpr ((continuous_fst.comp continuous_snd).tendsto _ |>.comp ht)
  have hh : ∀ᶠ s in tiny, A.d j' s • (f.pulled C j j' s -
      C.vector (i j') ((f.spot C j 1).q s)) = w.D 0 L s (e s) := by
    filter_upwards [A.pulled hu,(A.tracks j' hj).motion,A.source] with s ha hb hc
    rw [smul_sub,ha,← hc,← hb,← map_sub]
  constructor
  · have he := along_eq.mpr (hh.mono fun _ h => congrArg Prod.fst h)
    simp only [Prod.smul_fst,smul_eq_mul,Prod.fst_sub,D_full] at he
    exact ((fun {a b : Value tiny} (h : a = b) => (show a ≲ₐ b by rw [h])) he).faint ((hx.bounded w.R).swap.trans hw.1.2)
  have he := along_eq.mpr (hh.mono fun _ h => congrArg (fun z : Space => z.2.1) h)
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst_sub,Prod.snd_sub,D_full] at he
  exact ((fun {a b : Value tiny} (h : a = b) => (show a ≲ₐ b by rw [h])) he).faint ((hy.bounded w.S).swap.trans hw.2.2)

end LocalPair
end Hierarchy.Family

end STLC3
