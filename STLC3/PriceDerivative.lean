/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Rates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c s : ℝ}
    (f : Family B D F i X univ K)

open Positions
variable {a : ℕ} {I : List (Label m)}
    {M N : System.Move} {α : ℝ} {u v : Plan m}

variable {f}

lemma derivative_monomial {u : ℝ → ℝ} {d : ℕ} {A : ℝ}
    (h : ∀ᶠ s in 𝓝[>] (0:ℝ), u s = s^d*A) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), radial u s = (d:ℝ) * u s := by
  filter_upwards [right_open h] with s hs
  rw [radial,smul_eq_mul,hs.self_of_nhds,
    (show u =ᶠ[𝓝 s] fun t => t^d*A from hs).deriv_eq,
    (((hasDerivAt_id' s).fun_pow d).mul_const A).deriv]
  cases d with
  | zero => simp
  | succ d => simp only [Nat.succ_sub_one,pow_succ]; ring

namespace Rates
variable (g : f.Rates)

def ratio (j : Fin n) : ℝ := ((g.degree-g.lagAt j:ℕ) : ℝ) / g.degree

lemma range (j : Fin n) : g.ratio j ∈ Ioc (1/2) 1 := by
  have hd : (0:ℝ) < g.degree := by exact_mod_cast g.pos
  have he := g.small j
  rw [ratio,mem_Ioc,lt_div_iff₀ hd,div_le_iff₀ hd,one_mul]
  have hh : g.degree < 2 * (g.degree-g.lagAt j) := by omega
  have hh' : (g.degree:ℝ) < 2 * ((g.degree-g.lagAt j:ℕ) : ℝ) := by exact_mod_cast hh
  exact ⟨by linarith,by exact_mod_cast Nat.sub_le _ _⟩

lemma decreasing : Antitone g.ratio := by
  intro j k hj
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le_sub_left (g.mono hj) _)
    (Nat.cast_nonneg _)

lemma at_group (hn : f.Node a I) (k : Fin B) (x y : Fin (band B f.depth.val)) :
    g.ratio (hn.slot k x) = g.ratio (hn.slot k y) := by
  rw [ratio,ratio,Nat.add_right_cancel (g.groups hn k k x y)]

lemma at_next (hn : f.Node a I) {j k : Fin B} (hk : k.val = j.val + 1)
    (x y : Fin (band B f.depth.val)) :
    g.lagAt (hn.slot k y) = g.lagAt (hn.slot j x) + f.exponent := by
  have he := g.groups hn j k x y
  rw [hk,Nat.mul_succ] at he
  omega

lemma base_rate : ∀ᶠ s in 𝓝[>] (0:ℝ), radial f.price s = g.degree * f.price s :=
  derivative_monomial (A := 1) (by simpa using g.base)

lemma derivative :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ j, f.rate s j / g.degree = g.ratio j * f.toll s j := by
  have hd (j) : ∀ᶠ s in 𝓝[>] (0:ℝ), radial (fun s => f.toll s j) s =
      ((g.degree-g.lagAt j:ℕ) : ℝ) * f.toll s j := by
    apply derivative_monomial (A := g.coeffAt j * f.theta j)
    filter_upwards [(vertical f.theta).eventually g.formula,self_mem_nhdsWithin] with s hs ht
    exact hs ht j
  filter_upwards [eventually_all.mpr hd,
    f.toll_analytic.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with s hs ht j
  rw [rate,radial_component ht.differentiableAt,hs j,ratio,div_mul_eq_mul_div]

end Rates
end Hierarchy.Family
end STLC3
