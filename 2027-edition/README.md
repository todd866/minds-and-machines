# What a record of exposure leaves out

Ian Todd · 2027 working note · [Original article](https://doi.org/10.1007/s11023-026-09801-z) · [Lean proof](../formal/Timing.lean)

Imagine three sources that can each present either phase of a signal. Each source presents both phases twice. A record of individual exposure therefore agrees exactly across the two histories below.

| History | Left | Centre | Right |
| --- | --- | --- | --- |
| Together | ++−− | ++−− | ++−− |
| Offset | ++−− | +−−+ | ++−− |

A shift of one encounter in the centre channel changes which sources vary together. Can that difference change what the system will do next?

## A reader that distinguishes the histories

Take the three reference vectors (1, 0), (3/5, 4/5) and (−7/25, 24/25). The squared determinants for the left–centre, left–right and centre–right pairs, multiplied by 625, are 400, 576 and 400. For each pair, count agreements minus disagreements across the four encounters. Multiply that count by the pair's weight and by the product of its two signs in the test input. Add the three results. A negative sum gives output one.

The first history leaves three counts of four. The second leaves only the outer pair with a nonzero count. Six of the eight possible tests give identical answers. Only 010 and 101 separate the histories. In Wolfram's elementary cellular automaton notation these response tables are Rules 126 and 90.

The reader is fixed across both histories. This finite model starts from the signed pair products. It does not establish how a physical system acquires that reader or how a nervous system implements it.

## What changes in the original argument?

The original criterion asks whether a proposed state preserves the responses needed for a specified set of interventions. Here we can name both the missing distinction and a way of recovering it.

* `counts_fail` rejects a state made of individual exposure counts for this task.
* `correlations_suffice` proves that three pair totals suffice for every history in the model.
* `necessary_distinction` shows that every exact realiser must separate these two histories. It can do so in other coordinates.

An observer using the six uninformative tests could record perfect agreement indefinitely. Adding a single discriminating intervention changes the conclusion. A Bayesian controller that represents the relevant timing relations can pass the same test. The open empirical question is which physical variables carry those relations through to action.

## Does the device use the number we can see?

[Try the two readers](https://todd866.github.io/minds-and-machines/#experiment) · [Intervention.lean](../formal/Intervention.lean)

Give both readers the raw history and the three pair totals. At query time the first uses the stored totals. The second calculates them again from the raw history. For every intact history and every input the devices agree. A readout of their memory before the query would agree too.

Set just the stored left–centre total to zero once, after learning and before the query. Leave the underlying history intact. For the together history the totals were (4, 4, 4). Test `010` gives signs (−, +, −) for the three pairs.

| Calculation | Weighted sum | Output |
| --- | ---: | ---: |
| Intact or recomputed | −1600 + 2304 − 1600 = −896 | 1 |
| Edited totals | 0 + 2304 − 1600 = 704 | 0 |

The offset history is a control. Its totals were already (0, 4, 0), so clearing the first total changes neither answer. In the together history, exactly `010` and `101` distinguish the edited devices. The edit is momentary. Holding the total at zero throughout recomputation would be a different intervention.

The experiment separates the two specified designs. Other implementations could give the same response to this edit. A physical experiment would also have to establish that the edit selectively reached the proposed storage site.
