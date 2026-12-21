/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RayScale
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

variable {m : ℕ} {X : System m} {F : Frame} {i j : Label m}
variable {x y z a b t : ℝ} {p q u v w : State}

namespace Cut
variable {V W : Field}

open Tame.Radius
variable {L B : Axis} {f g : ℝ → ℝ} {s r θ ε δ η γ c d : ℝ} {n k l : ℕ}

variable {α C : ℝ} {P : State → ℝ → Prop} {u' v' : ℝ → ℝ} {p' q' : ℝ → State}

variable {β A B' u v ρ w' : ℝ}


/-- A definable point of the section, asymptotic to the horizontal ray. -/
structure Anchor (F : Frame) (a : ℝ) (p : ℝ → State) : Prop where
  known : one.Tuple p
  on_section : ∀ᶠ y in 𝓝[>] (0:ℝ), T F a (p y) = 0
  verticalScale : UnitScale (fun y => Y F (p y))
  flat : Tendsto (fun y => F.Z (p y)/y) (𝓝[>] (0:ℝ)) (𝓝 0)

lemma Anchor.tilted (hp : Anchor F a p') (θ : ℝ) :
    UnitScale (fun y => ordinate F θ (p' y)) := by
  have ht := hp.verticalScale.add (hp.flat.const_mul θ)
  rw [mul_zero,add_zero] at ht
  apply ht.congr'
  exact Eventually.of_forall fun y => by simp only [ordinate_eq,add_div,mul_div_assoc]

theorem Anchor.normalize (hp : Anchor F a p') (θ : ℝ) :
    ∃ g f, UnitScale g ∧ Flat f ∧
      ∀ᶠ y in 𝓝[>] (0:ℝ), p' (g y) = seat F a θ (y,f y) := by
  have hu := hp.tilted θ
  have hv : Zoom (fun y => ordinate F θ (p' y)) := ⟨hp.known _,hu.tends⟩
  obtain ⟨g,hg,he⟩ := hv.right_inverse
  have hs := hu.inverse hg he
  obtain ⟨f,hf,hh⟩ := flat_extend (hg.pull (hp.known F.Z)) (hs.pull_flat hp.flat)
  refine ⟨g,f,hs,hf,?_⟩
  filter_upwards [he,hh,hg.tends.eventually hp.on_section] with y he hh ht
  have h := seat_restore θ ht
  rw [he,hh] at h
  exact h.symm

/-- Coverage by one fast letter, stated independently of the choice
of analytic representative for its normalized time. -/
def Sweep (X : System m) (F : Frame) (a : ℝ) (i : Label m)
    (P : State → ℝ → Prop) (t : ℝ) (k n : ℕ) (β A B : ℝ) :=
  ∀ D : Transit X (T F a) i, ∃ p : ℝ → State, Anchor F a p ∧
    Projects X P t k n β A B (fun y x => D.flow (p y,x))

lemma Sweep.restrict (h : Sweep X F a i P t k n β A B') (hu : A ≤ u) (hv : v ≤ B') :
    Sweep X F a i P t k n β u v := by
  intro D
  obtain ⟨p,hp,he⟩ := h D
  exact ⟨p,hp,he.restrict hu hv⟩

lemma Sweep.weaken (h : Sweep X F a i P t k n β A B') (hp : Thin F α P)
    {k' n' : ℕ} (hk : k ≤ k') (hn : n' ≤ n) :
    Sweep X F a i P t k' n' β A B' := by
  intro D
  obtain ⟨p,hq,he⟩ := h D
  refine ⟨p,hq,?_⟩
  intro u v hu hv
  filter_upwards [he u v hu hv,Ioo_mem_nhdsGT one_pos] with y he hy x hx
  obtain ⟨h₁,h₂⟩ := he _ hx
  exact ⟨hp.enlarge h₁ (pow_le_pow_of_le_one hy.1.le hy.2.le hn),fun q hq =>
    (pow_le_pow_of_le_one hy.1.le hy.2.le hk).trans (h₂ q hq)⟩

theorem Sweep.normalize (h : Sweep X F a i P t k (n+1) β A B')
    (hp : Thin F α P) (D : Transit X (T F a) i) (θ : ℝ) :
    ∃ f, Flat f ∧ Projects X P t (k+1) n β A B' (D.line θ f) := by
  obtain ⟨p,hq,he⟩ := h D
  obtain ⟨g,f,hg,hf,hh⟩ := hq.normalize θ
  refine ⟨f,hf,(he.reparam hp hg).change ?_⟩
  filter_upwards [hh] with y hh x
  rw [hh]; rfl

theorem disjoint_sweeps (hd : Distinct X (T F a))
    (hi : 0 < X.speed (T F a) i) (hj : X.speed (T F a) j < 0) :
    ∃ α : ℝ, 0 < α ∧ ∀ l k : ℕ, ∃ n : ℕ, 0 < n ∧
      ∀ P, Thin F α P → ∀ t : ℝ, 0 < t → ∀ β A B, Window l β A B →
        Sweep X F a i P t k n β A B → ¬Sweep X F a j P t k n β A B := by
  obtain ⟨D⟩ := transit_exists hi.ne'
  obtain ⟨W⟩ := transit_exists hj.ne
  obtain ⟨θ,α,hα,he⟩ := D.no_overlap W hd hi hj
  refine ⟨α,hα,?_⟩
  intro l k
  obtain ⟨n,_,hh⟩ := he l (k+1)
  refine ⟨n+2,by omega,?_⟩
  intro P hp t ht β A B hw hu hv
  obtain ⟨f,hf,he⟩ := hu.normalize hp D θ
  obtain ⟨g,hg,hq⟩ := hv.normalize hp W θ
  exact hh P hp f g hf hg t ht (D.overlap_of_projects W hp hw he hq)


def NoSweep (X : System m) (F : Frame) (a : ℝ)
    (P : State → ℝ → Prop) (t : ℝ) (l k n : ℕ) :=
  ∀ i j : Label m, 0 < X.speed (T F a) i → X.speed (T F a) j < 0 →
    ∀ β A B, Window l β A B → Sweep X F a i P t k n β A B →
      ¬Sweep X F a j P t k n β A B

theorem no_sweep (hd : Distinct X (T F a)) :
    ∃ α : ℝ, 0 < α ∧ ∀ l k : ℕ, ∀ᶠ n : ℕ in atTop,
      ∀ P, Thin F α P → ∀ t : ℝ, 0 < t → NoSweep X F a P t l k n := by
  let L := T F a
  have he (p : X.Opposite L) :
      ∀ᶠ α in 𝓝[>] (0:ℝ), ∀ l k : ℕ, ∀ᶠ n : ℕ in atTop,
        ∀ P, Thin F α P → ∀ t : ℝ, 0 < t →
          ∀ β A B, Window l β A B →
            Sweep X F a p.i P t k n β A B → ¬Sweep X F a p.j P t k n β A B := by
    obtain ⟨c,hc,hs⟩ := disjoint_sweeps hd p.pos p.neg
    filter_upwards [Ioo_mem_nhdsGT hc] with α hα l k
    obtain ⟨n,_,hh⟩ := hs l k
    filter_upwards [eventually_ge_atTop n] with N hN P hp t ht β A B hw hu hv
    exact hh P (hp.weaken hα.2.le) t ht _ _ _ hw (hu.weaken hp le_rfl hN)
      (hv.weaken hp le_rfl hN)
  obtain ⟨α,hα,he⟩ := (eventually_mem_nhdsWithin.and (eventually_all.mpr he)).exists
  refine ⟨α,hα,?_⟩
  intro l k
  filter_upwards [eventually_all.mpr fun p => he p l k] with n hn P hp t ht
  exact fun i j hi hj => hn ⟨i,j,hi,hj⟩ P hp t ht

lemma NoSweep.opposed (hn : NoSweep X F a P t l k n)
    (ho : Transit.Opposed X (T F a) i j)
    (hw : Window l β A B') (hi : Sweep X F a i P t k n β A B')
    (hj : Sweep X F a j P t k n β A B') : False := by
  rcases ho with h|h
  · exact hn _ _ h.2 h.1 _ _ _ hw hj hi
  exact hn _ _ h.1 h.2 _ _ _ hw hi hj

end Cut
end System
end STLC3
