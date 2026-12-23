# Bayesian descriptions are not mechanisms

Ian Todd · *Minds and Machines* **36**, 45 (2026) · [Read the journal article](https://doi.org/10.1007/s11023-026-09801-z)

Two systems can make the same prediction for different reasons. What would an experiment have to change to tell them apart?

This is the author's mathematical companion to *Bayesian Descriptions Are Not Mechanisms: Predictive Processing and the Realisation Gap in Embodied Neural Dynamics*. The published article remains the version of record. The proofs and the 2027 working note are subsequent work.

**[Read the 2027 follow-up](https://github.com/todd866/minds-and-machines/tree/main/2027-edition)** · [Paper proofs](https://github.com/todd866/minds-and-machines/blob/main/formal/BeyondBayesian.lean) · [Timing example](https://github.com/todd866/minds-and-machines/blob/main/formal/Timing.lean)

**Work in progress:** what this line of work is growing into is in the [Workshop](https://github.com/todd866/workshop).

## What counts as a mechanism?

Suppose a proposed controller treats two histories as the same state. Apply the same intervention to both. If their responses differ beyond the stated tolerance, the proposed state omitted a distinction the task requires. Finding that collision rules out this particular description. A richer Bayesian algorithm or a coupled physical system could still pass the test.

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

With Python 3 and Lean 4.36.0 available, run the following from the repository root.

```sh
python3 verify.py
```

The checker compiles both files in a temporary directory, treats warnings as errors and checks the dependencies of 44 paper theorems and seven follow-up theorems. It uses the Lean distribution alone. The permitted dependencies are propositional extensionality, classical choice and quotient soundness.

## Editions

The [journal article](https://doi.org/10.1007/s11023-026-09801-z) is the citation for the original argument. Cite a specific commit when discussing a subsequent proof. The [edition history](https://github.com/todd866/minds-and-machines/commits/main/2027-edition/) retains each committed revision.
