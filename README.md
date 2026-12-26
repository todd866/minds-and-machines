# Bayesian descriptions are not mechanisms

Ian Todd · *Minds and Machines* **36**, 45 (2026) · [Journal article](https://doi.org/10.1007/s11023-026-09801-z)

**Where does a prediction happen?** Imagine lifting a folded shirt. Your grip tightens just before the cloth slips. A Bayesian model estimates the probability of a slip with remarkable accuracy. What would show that your nervous system computed that probability?

[Try the two readers](https://todd866.github.io/minds-and-machines/#experiment) · [Timing note](https://github.com/todd866/minds-and-machines/tree/main/2027-edition) · [Lean proofs](https://github.com/todd866/minds-and-machines/tree/main/formal)

## What counts as a physical mechanism?

A mechanism is the physical organisation that produces a particular change. To explain the grip, name what carries the relevant distinction, how it changes as the hand moves, and how that change alters the force the fingers exert. Then say what would happen if that link were altered.

The shirt matters here. Each pull changes which layers touch and where tension travels. The next signal reaching the hand depends partly on what the hand has just done. A modeller can put a probability distribution over possible folds. **Whose distinctions are those?** The modeller chose which folds to count as different. Whether the nervous system uses those same distinctions is a further question.

A Bayesian algorithm could do that work. So could a process distributed across hand and cloth. Calling the process “coupling” leaves the same explanatory debt. Which physical relationship makes a difference to the next action?

## Two ways to be right

**First ask what the system must remember.** In the [timing example](https://github.com/todd866/minds-and-machines/blob/main/formal/Timing.lean), three signals each spend two encounters in each phase. In one history they change together. In the other, the centre signal shifts by one encounter. Counting each signal separately erases the difference.

Six of the eight test inputs give the same answer after either history. On `010` and `101` the answers differ. An exact reader must preserve some distinction between the histories. One way to do it is to keep a total for each pair of signals. Add one each time they agree and subtract one each time they differ. The [fixed scoring rule](https://github.com/todd866/minds-and-machines/tree/main/2027-edition) combines these totals with the test input. A negative score gives output 1. Otherwise the output is 0.

**Now ask how the system uses its memory.** Give two devices the same archive and the same pair totals. One reads the stored totals. The other calculates them afresh from the archive. Both give identical answers for every history and test input. Even inspecting their memory after learning would reveal the same values.

Clear the left–centre total once, just before the test. Leave the archive intact. After the together history, test `010` gives the following results.

| Reader | Intact | After clearing |
| --- | ---: | ---: |
| Uses stored totals | 1 | 0 |
| Recomputes from the archive | 1 | 1 |

The number was present in both devices. **Only one depended on its being there.** The [intervention proof](https://github.com/todd866/minds-and-machines/blob/main/formal/Intervention.lean) checks this difference in the two specified designs. This companion example makes no claim about which design a brain uses.

## Back to the hand

Suppose two grasps reach the same proposed controller state by different histories of tension and slip. Apply the same small tug. Preserve the grip, match the task and the other relevant physical conditions, and account for the subsequent sensory inputs the controller is supposed to receive. Leave the timing relation under test free to vary.

If the grip corrections differ systematically by more than the agreed tolerance within a time window fixed in advance, the proposed state has grouped together histories that matter. For a probabilistic account, compare response distributions. A single surprising trial settles little.

The next experiment has to distinguish competing explanations. If both predict that anaesthetising a fingertip will impair grip, observing impairment tells us little about which is right. Seek a change in timing or force for which the accounts predict different corrections. If the matched grasps cannot be produced, the test remains inconclusive.

A richer Bayesian controller could preserve the missing relation. Its physical implementation would need its own evidence. The same standard applies to a proposed oscillator, a field or a feedback loop.

## When is a constraint an explanation?

A constraint can tell us which states are possible without telling us how a particular system keeps to them. Consider a fold that stays shut. Friction between layers and a hidden stitch might hold the same shape. Gently reducing the contact pressure could let one fold open while the other holds. The shape alone left that question unanswered.

There is a useful reversal here. **A mechanism can make a description true. The truth of the description does not, by itself, tell us which mechanism made it true.** The same caution applies when we move from probabilities to geometry. In either language we still owe an account of what sustains the relation and when it would fail.

## Reading the paper with Lean

The names below locate the formal results in [BeyondBayesian.lean](https://github.com/todd866/minds-and-machines/blob/main/formal/BeyondBayesian.lean). Each result concerns its stated model. The literature review, philosophical interpretation and proposed experiments require separate evaluation.

| Article | Question | Formal result or boundary |
| --- | --- | --- |
| §1 Introduction | Does matching behaviour locate a controller? | `conant_ashby_location_neutrality` gives two ways to realise the same regulation map. |
| §2 Three levels of Bayesian claim | When does behavioural fit fail to identify a mechanism? | `behavioral_fit_does_not_entail_realisation` supplies a counterexample. |
| §3 Physical realisation | Can representations grow inside a fixed formal specification? | `reachable_is_least_closed` and `growing_representation_unbounded_in_fixed_closure` separate reachable closure from a bound on growth. |
| §4 Predictive-processing evidence | Can the same cue combination fit different accounts? | `cue_combination_observational_equivalence` and `cue_combination_separates_under_reliability_shift` give a model contrast. The experimental evidence is outside the proof. |
| §5 Description and realisation | What must a proposed state preserve? | `collision_refutes_adequacy` and `refinement_preserves_adequacy` relate intervention outcomes to state descriptions. |
| §6 Active constraints | What follows when the same observed state has two futures? | `coarse_single_valued_forecast_fails` excludes a unique exact forecast. `coarse_probabilistic_forecast_exists` constructs a distribution on the two outcomes. |
| §7 Prediction through coupling | Can temporal structure matter? | `phase_grain_separates_windowed_and_enriched` exhibits a distinction a windowed description loses. Its neural implementation is open. |
| §8 Predictive processing as projection | Does an observed projection specify the realiser? | `projection_underdetermines_mechanism` treats the ambiguity of a projection. |
| §9 Empirical commitments | What would distinguish competing accounts? | `coupling_support_defeat_disjoint` checks decision criteria. `shared_prediction_cannot_discriminate` explains why a shared prediction is uninformative. No trial outcome is assumed. |
| §10 Implications | How far can one negative test reach? | `single_mapping_failure_leaves_family_open` limits the inference. The broader argument remains philosophical. |

## Verify the proofs

With Python 3 and Lean 4.36.0 available, run the checker from the repository root.

```sh
python3 verify.py
```

It compiles the three modules in a temporary directory, treats warnings as errors and audits the dependencies of 44 paper theorems, seven timing theorems and five intervention theorems. It uses only the Lean distribution. The permitted dependencies are propositional extensionality, classical choice and quotient soundness.

## Editions

The [published article](https://doi.org/10.1007/s11023-026-09801-z), *Bayesian Descriptions Are Not Mechanisms: Predictive Processing and the Realisation Gap in Embodied Neural Dynamics*, is the version of record. The proofs, [2027 working note](https://github.com/todd866/minds-and-machines/tree/main/2027-edition) and two-reader experiment are subsequent work. Cite a specific commit for a proof.

[Edition history](https://github.com/todd866/minds-and-machines/commits/main/2027-edition/) · [Research workshop](https://github.com/todd866/workshop)
