/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.UltraNorm
public import STLC3.TransportCommuting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open Scale
variable {Ω : Type} {U : Ultrafilter Ω}

/-- Values on a selected family of points, with the two scales of §15. -/
structure Site {Ω : Type} (U : Ultrafilter Ω) where
  B : Ω → Point
  σ : Value U
  ξ : Value U


namespace Site
variable {A : Site U} {V W K : Ω → Jet} {H L : Ω → Hess} {j : Ω → State}
    {w r : Ω → ℝ} {x y z₀ M N D : Value U} {k : ℕ}


def ref (A : Site U) (i : Ω) := (A.B i).E

def next (A : Site U) (V : Ω → Jet) (H L : Ω → Hess) (i : Ω) :=
  commutator (A.B i).E (V i) (H i) (L i)

def z (A : Site U) := along U (fun i => (A.B i).z)
def θ (A : Site U) := along U (fun i => (A.B i).θ)
def P (A : Site U) := along U (fun i => (A.B i).P)
def pJ (A : Site U) := along U (fun i => (A.B i).p (A.B i).J)
def dE (A : Site U) := along U (fun i => (A.B i).change (A.B i).E)
def dpZ (A : Site U) := along U (fun i => (A.B i).dp (A.B i).e)
def Ee (A : Site U) := along U (fun i => (A.B i).p ((A.B i).E.D (A.B i).e))
def πE (A : Site U) := along U (fun i => (A.B i).π ((A.B i).E.D (A.B i).e))

def a (A : Site U) (V : Ω → Jet) :=
  along U (fun i => (A.B i).a (V i))
def b (A : Site U) (V : Ω → Jet) :=
  along U (fun i => (A.B i).b (V i))
def val (A : Site U) (V : Ω → Jet) :=
  along U (fun i => (A.B i).val (V i))
def change (A : Site U) (V : Ω → Jet) :=
  along U (fun i => (A.B i).change (V i))
def c (A : Site U) (V : Ω → Jet) :=
  along U (fun i => (A.B i).c (V i))
def γ (A : Site U) (V : Ω → Jet) :=
  along U (fun i => (A.B i).γ (V i))
def F (A : Site U) (V : Ω → Jet) :=
  along U (fun i => (A.B i).F (V i))
def G (A : Site U) (V : Ω → Jet) :=
  along U (fun i => (A.B i).G (V i))
def S (A : Site U) (V : Ω → Jet) :=
  along U (fun i => (A.B i).S (V i))
def eD (A : Site U) (V : Ω → Jet) :=
  along U (fun i => (A.B i).p ((V i).D (A.B i).e))
def πD (A : Site U) (V : Ω → Jet) :=
  along U (fun i => (A.B i).π ((V i).D (A.B i).e))
def ψD (A : Site U) (V : Ω → Jet) :=
  along U (fun i => (A.B i).ψ ((V i).D (A.B i).e))
def πK (A : Site U) (V : Ω → Jet) :=
  along U (fun i => (A.B i).π (bracket (A.B i).E (V i)))
def ψK (A : Site U) (V : Ω → Jet) :=
  along U (fun i => (A.B i).ψ (bracket (A.B i).E (V i)))
def ellJ (A : Site U) (V : Ω → Jet) :=
  along U (fun i => (A.B i).ell (V i) (A.B i).J)
def ellZ (A : Site U) (V : Ω → Jet) :=
  along U (fun i => (A.B i).ell (V i) (A.B i).e)
def ellE (A : Site U) (V : Ω → Jet) :=
  along U (fun i => (A.B i).ell (V i) (A.B i).E.v)
def nab (A : Site U) (V : Ω → Jet) :=
  along U (fun i => (A.B i).ell (V i) ((A.B i).nabU (V i)))
def EDe (A : Site U) (V : Ω → Jet) :=
  along U (fun i => (A.B i).p ((A.B i).E.D ((V i).D (A.B i).e)))

def π (A : Site U) := mag U (fun i => (A.B i).π)
def ψ (A : Site U) := mag U (fun i => (A.B i).ψ)

def pair (A : Site U) (V W : Ω → Jet) :=
  along U (fun i => (A.B i).pair (V i) (W i))

def ell (A : Site U) (V W : Ω → Jet) :=
  along U (fun i => (A.B i).ell (V i) (W i).v)

def dotA (A : Site U) (V W : Ω → Jet) (w : Ω → ℝ) :=
  along U (fun i => (A.B i).dotA (V i) (W i) (w i))

def dotB (A : Site U) (V : Ω → Jet) :=
  along U (fun i => (A.B i).dotB (V i) (V i) 0)

def alongA (A : Site U) (V W : Ω → Jet) (r : Ω → ℝ) (j : Ω → State) :=
  along U (fun i => (A.B i).da (W i) ((A.B i).J + r i • (V i).v) (j i))

def dotG (A : Site U) (V : Ω → Jet) (H L : Ω → Hess) :=
  along U (fun i => (A.B i).dotG (V i) (H i) (L i) 0)

def dotS (A : Site U) (V : Ω → Jet) (H L : Ω → Hess) (w : Ω → ℝ) :=
  along U (fun i => (A.B i).dotS (V i) (H i) (L i) (w i))

def curvature (A : Site U) (L : Ω → Hess) :=
  along U (fun i => (A.B i).p (L i (A.B i).e (A.B i).U))

def move (A : Site U) (V : Ω → Jet) (r : Ω → ℝ) : Site U :=
  ⟨fun i => (A.B i).move (V i) (r i), A.σ, A.ξ⟩

def toll (A : Site U) (V : Ω → Jet) := A.ξ + A.a V*|A.P|
def cost (A : Site U) (V : Ω → Jet) := |A.G V| + A.toll V/A.σ

lemma val_split (A : Site U) (V : Ω → Jet) :
    A.c V = (A.val V-A.a V*A.P-A.b V*A.pJ)/A.z :=
  along_eq.mpr (Eventually.of_forall fun i => (A.B i).val_split (V i))

lemma G_def (ha : 0 < A.a V) : A.G V = A.a V*A.S V :=
  along_eq.mpr ((along_pos.mp ha).mono fun i hi => (A.B i).G_eq hi.ne')

lemma S_deriv (A : Site U) (V : Ω → Jet) (H L : Ω → Hess) :
    A.dotS V H L (fun _ => 0) = (A.dotG V H L - A.S V*A.dotA V V (fun _ => 0))/A.a V := rfl

end Site
end Transport
end STLC3
