import BeyondBayesian

/-! A finite intervention model. This file starts at the signed-area
limit. It does not assume that nervous systems implement this reader. -/
namespace Timing
open BeyondBayesian
abbrev Pulse := Bool × Bool × Bool
abbrev History := List Pulse
abbrev Triple := Int × Int × Int

def accumulate (f : Pulse → Triple) : History → Triple
  | [] => (0,0,0)
  | p :: ps =>
    let t := accumulate f ps
    ((f p).1 + t.1, (f p).2.1 + t.2.1, (f p).2.2 + t.2.2)

def sign (b : Bool) : Int := if b then -1 else 1
def counts (h : History) := (h.length, accumulate (fun p =>
  (sign p.1, sign p.2.1, sign p.2.2)) h)

def products (p : Pulse) : Triple :=
  (sign p.1 * sign p.2.1, sign p.1 * sign p.2.2, sign p.2.1 * sign p.2.2)

def correlations := accumulate products

/-- Squared oriented areas of the three reference pairs, scaled by 625. -/
def readout (t : Triple) (p : Pulse) : Bool :=
  let s := products p
  decide (400*t.1*s.1 + 576*t.2.1*s.2.1 + 400*t.2.2*s.2.2 < 0)

def response (h : History) := readout (correlations h)

def common : History := [(false,false,false),(false,false,false),(true,true,true),(true,true,true)]
def offset : History := [(false,false,false),(false,true,false),(true,true,true),(true,false,true)]

theorem identical_counts : counts common = counts offset := by decide

theorem acquired : ∀ p : Pulse,
    response common p = ((p.1 ^^ p.2.1) || (p.2.1 ^^ p.2.2)) ∧
    response offset p = (p.1 ^^ p.2.2) := by
  intro ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide

theorem discriminating : ∀ p : Pulse,
    response common p ≠ response offset p ↔ p.1 = p.2.2 ∧ p.1 ≠ p.2.1 := by
  intro ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide

theorem collision : StateCollision counts response (Tolerance.exact Bool) :=
  ⟨common,offset,(false,true,false),identical_counts,by change response common (false,true,false) ≠ response offset (false,true,false); decide⟩

theorem counts_fail : ¬ CausallyAdequate counts response (Tolerance.exact Bool) :=
  collision_refutes_adequacy _ _ _ collision

theorem correlations_suffice : CausallyAdequate correlations response (Tolerance.exact Bool) := by
  intro h k p e
  exact congrArg (fun t => readout t p) e

theorem necessary_distinction {S : Type} (f : History → S)
    (ok : CausallyAdequate f response (Tolerance.exact Bool)) : f common ≠ f offset := by
  intro e
  have bad : response common (false,true,false) ≠ response offset (false,true,false) := by decide
  exact bad (ok _ _ _ e)

end Timing
#print axioms Timing.identical_counts
#print axioms Timing.acquired
#print axioms Timing.discriminating
#print axioms Timing.collision
#print axioms Timing.counts_fail
#print axioms Timing.correlations_suffice
#print axioms Timing.necessary_distinction
