/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CurveDifference
public import STLC3.SlowFlow
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System.Orbit
variable {m e : ℕ} {X : System m} {P : Axis} {i j l : Label m}
  {c : ℝ} {v : State} (G : X.Orbit P i) (H : X.Orbit P j)

/-- Insert a stationary-at-zero label between two opposite orbits agreeing
through degree e. Use the actual shifted projection for the return leg. -/
theorem three_legs (hi : 0 < c * (X.speed P i)⁻¹) (hj : c * (X.speed P j)⁻¹ < 0)
    (hl : X.vertex l 0 = 0) (hc : Leading e (fun x => G.q x - H.q x) 0)
    (hb : Leading e (G.curve.b (X.vertex l)) v) :
    X.AtOrder (2*e+1) (c^e • v) := by
  have h₁ := G.out (Leading.pow 2 c) (by decide) hi
  have h₂ := Word.Arc.single l Leading.id.analytic rfl
    ((Leading.id.pos one_pos).mono fun _ h => h.le)
  obtain ⟨hx,hw⟩ := G.curve.inserted hl hb c
  apply H.return_difference (h₁.append h₂) hx (by decide) hj
  obtain ⟨z,hz⟩ := hc.upgrade
  have hd := (hz.comp hx (by decide)).mono (show 2*e+1 < 2*(e+1) by omega)
  have he := hw.add hd
  rw [add_zero] at he
  apply he.congr
  filter_upwards with s
  let q := G.curve.middle X l (s,c*s^2)
  change q - G.q (P q) + (G.q (P q) - H.q (P q)) = q - H.q (P q)
  exact sub_add_sub_cancel _ _ _

theorem slow (hi : 0 < X.speed P i) (hj : X.speed P j < 0)
    (hl : X.vertex l 0 = 0) (hc : Leading e (fun x => G.q x - H.q x) 0)
    (hb : Leading e (G.curve.b (X.vertex l)) v) :
    X.WordCone v ∧ X.WordCone ((-1:ℝ)^e • v) ∧ P v = 0 := by
  have hp := G.three_legs H (c := 1) (by simpa using inv_pos.mpr hi)
    (by simpa using inv_lt_zero.mpr hj) hl hc hb
  rw [one_pow,one_smul] at hp
  have hc' : Leading e (fun x => H.q x - G.q x) 0 := by simpa using hc.neg
  obtain ⟨u,hu⟩ := hc'.upgrade
  have hdiff := Curve.b_same (G := H.curve) (H := G.curve) hu
    (V := X.vertex l) (X.velocity_analytic _) (by rw [hl,map_zero])
  have hb' : Leading e (H.curve.b (X.vertex l)) v := by
    simpa using hdiff.add hb
  have hn := H.three_legs G (c := -1) (by simpa using inv_lt_zero.mpr hj)
    (by simpa using inv_pos.mpr hi) hl hc' hb'
  exact ⟨⟨_,Nat.succ_pos _,hp⟩,⟨_,Nat.succ_pos _,hn⟩,G.curve.b_transverse hb⟩

end System.Orbit
end STLC3
