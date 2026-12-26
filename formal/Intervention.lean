import Timing

/-! A worked example for the companion page. Both devices keep the
same archive and pair totals. Only their use at query time differs. -/
namespace Intervention
open Timing

structure Memory where
  archive : History
  totals : Triple

def learn (h : History) : Memory := ⟨h, correlations h⟩

-- A one-off edit after learning. Nothing is held at zero during readout.
def clearLC (m : Memory) : Memory := { m with totals := (0, m.totals.2) }

def cached (m : Memory) (p : Pulse) := readout m.totals p
def replay (m : Memory) (p : Pulse) := readout (correlations m.archive) p

theorem all_intact (h : History) (p : Pulse) :
    cached (learn h) p = response h p ∧ replay (learn h) p = response h p :=
  ⟨rfl,rfl⟩

theorem replay_unchanged (m : Memory) (p : Pulse) :
    replay (clearLC m) p = replay m p := rfl

theorem offset_control (p : Pulse) :
    cached (clearLC (learn offset)) p = cached (learn offset) p := rfl

theorem separating_tests : ∀ p : Pulse,
    cached (clearLC (learn common)) p ≠ replay (clearLC (learn common)) p ↔
    p.1 = p.2.2 ∧ p.1 ≠ p.2.1 := by
  intro ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide

theorem example_010 :
    let p : Pulse := (false,true,false)
    let m := learn common
    cached m p = true ∧ replay m p = true ∧
      cached (clearLC m) p = false ∧ replay (clearLC m) p = true := by
  decide

end Intervention
#print axioms Intervention.all_intact
#print axioms Intervention.replay_unchanged
#print axioms Intervention.offset_control
#print axioms Intervention.separating_tests
#print axioms Intervention.example_010
