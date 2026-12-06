# Controlled English for mathematical proofs

The compiler offers a controlled-English profile for generated proof paragraphs. It draws on ASD-STE100's practice of giving a word a consistent meaning. It also uses short transitions familiar from contest solutions, such as “Notice that” before a calculation and “Without loss of generality” when a reduction justifies treating one case. [ASD-STE100 writing rules and dictionary](https://www.asd-ste100.org/about_STE.html) · [AoPS-hosted Mock AIME solutions](https://services.artofproblemsolving.com/download.php?id=YXR0YWNobWVudHMvYy80LzBkNzcyN2M0ZmJkYjhiMTAxZjA1NGZjZWIyYzBjZmE4ZTJmNmVk&rn=VGhvbWFzTWlsZG9yZkFpbWVzLnBkZg%3D%3D#page=20)

## Writing rules

1. State the purpose of an instruction when the checked evidence supplies it. For example, identify which existential statement a witness proves.
2. Start a proof step with its reason or action. Use “Fix” to introduce an arbitrary element, “Assume” to state a hypothesis, and “Choose” to give a witness.
3. Put the hypothesis or citation before the conclusion it supports. Keep the clickable title and number together.
4. Use “assumption” for a proposition already available in the current scope. Keep “induction hypothesis” for the proposition supplied by induction.
5. Keep quantifiers, types, scopes, equations and case boundaries explicit. Use established technical terms such as “bijection”, “multiset” and “extensionality” when they identify a precise idea.
6. Aim for one operation per sentence. Use a separate displayed equation or paragraph when a derivation is hard to follow in a single line.
7. Name the induction method and keep the starting case, the induction hypothesis, and the step in their own scopes. In strong induction, keep the range of earlier cases that the hypothesis permits.
8. State what permits a reduction. Use “Without loss of generality” when the proof shows how the restricted case covers the original claim. Use “Notice that” to draw attention to a specific checked fact and give its reason.

Enable the dictionary with `--controlled-english`. The renderer takes the earliest matching phrase and uses the longest match at that position. It also standardizes the two generated induction step labels listed below. Formulas, citations, theorem headings, and author-supplied text keep their wording.

## Dictionary

| Generated wording | Controlled wording | Definition |
| --- | --- | --- |
| Applying the same function to equal arguments, we obtain | Apply the same function to both sides to get | Apply one function to the two sides of a known equality. |
| By the preceding argument, we obtain | The preceding argument gives | State the result established by the preceding steps. |
| The substitution uses the following argument. | The next argument justifies the substitution. | Introduce a subproof that justifies the replacement of equals. |
| Consider the following case. | Consider this case. | Open a branch under its own assumptions. |
| The cases exhaust the possibilities. | This covers all cases. | Finish a case split after accounting for every alternative. |
| For the required implication, argue as follows. | Prove the implication as follows. | Open a subproof of a conditional statement. |
| Together the two implications give the equivalence. | The two implications give the equivalence. | Conclude an equivalence from its forward and reverse implications. |
| Chaining the equalities, we obtain | Combine the equalities to get | Link successive equalities to relate their first and last expressions. |
| Use the hypothesis | Use the assumption | Invoke a premise already in scope. |
| Applying the hypothesis | Applying the assumption | Supply arguments or premises to an assumption. |
| , we obtain | , we get | State the result of the reason given before the comma. |
| Hence | Thus | State a conclusion that follows from the preceding step. |
| Evaluating the two sides gives | Notice that evaluating the two sides gives | Call attention to a formula obtained by evaluating the sides of a statement. |
| By computation, we have | Notice that direct computation gives | Call attention to a fact justified by direct calculation. |
| Use the previously proved fact | Recall that | Refer to a fact already established in the current proof. |
| By extensionality it suffices to show | By extensionality, it suffices to show | Reduce equality to the pointwise claim supplied by extensionality. |
| Suppose for contradiction that | Assume for contradiction that | Introduce a temporary assumption that the proof will show to be impossible. |
| By sign symmetry, it suffices to consider nonnegative integers. | Without loss of generality, consider the nonnegative case. Changing the sign preserves the claim. | Restrict an integer argument to nonnegative inputs after establishing invariance under negation. |

### Induction

| Generated wording | Controlled wording | Definition |
| --- | --- | --- |
| We proceed by induction on / Proceed by induction on | We prove the claim by induction on | Name the index or object on which the proof proceeds inductively. |
| Proceed by strong induction on / Use strong induction on | We prove the claim by strong induction on | Name the induction subject when the hypothesis is available for the whole specified range of smaller cases. |
| We use induction to prove | We use induction to establish | Introduce the claim that the following induction proves. |
| Base case. | Base case. | Prove a starting case without using the induction hypothesis. |
| Inductive step. / Successor step. | Induction step. | Prove the next case using the induction hypothesis available in that branch. |
| As the induction hypothesis, assume / Assume as induction hypothesis that | For the induction hypothesis, assume / For the induction hypothesis, assume that | State the exact earlier case or range of cases supplied by induction. |
| Apply the induction hypothesis to | Use the induction hypothesis at | Apply the hypothesis at a specific smaller index, keeping any required bound. |
| This completes the induction. / This proves the assertion by induction. | This proves the claim by induction. | Close the inductive argument after its required cases are established. |

### Checked reductions in relatively informal prose

The compiler can write out WLOG as “Without loss of generality” for Lean's integer sign-reduction theorem, `Int.wlog_sign`. The proof supplies both the equivalence under sign reversal and the proof for nonnegative integers. The reduction sentence appears between them. An ordinary case split retains its separate branches. Other reductions, such as swapping two variables, need their own checked rule before the compiler can use this phrase for them.

Add a pattern only when its replacement expresses the same checked step in every matched template. Improve terms inside a formula or citation in the corresponding notation or citation rule. [Compiler dictionary](../src/narration/controlled_english.cpp)
