# Controlled English for mathematical proofs

The compiler offers a controlled-English profile for generated proof paragraphs. It draws on ASD-STE100's practice of giving a word a consistent meaning and choosing a different sentence construction when a word substitution would be ambiguous. The project uses its own dictionary for mathematical reasoning and retains standard mathematical terms. [ASD-STE100 writing rules and dictionary](https://www.asd-ste100.org/about_STE.html)

## Writing rules

1. State the purpose of an instruction when the checked evidence supplies it. For example, identify which existential statement a witness proves.
2. Start a proof step with its reason or action. Use “Fix” to introduce an arbitrary element, “Assume” to state a hypothesis, and “Choose” to give a witness.
3. Put the hypothesis or citation before the conclusion it supports. Keep the clickable title and number together.
4. Use “assumption” for a proposition already available in the current scope. Keep “induction hypothesis” for the proposition supplied by induction.
5. Keep quantifiers, types, scopes, equations and case boundaries explicit. Use established technical terms such as “bijection”, “multiset” and “extensionality” when they identify a precise idea.
6. Aim for one operation per sentence. Use a separate displayed equation or paragraph when a derivation is hard to follow in a single line.

Enable the current dictionary with `--controlled-english`. The renderer searches the English portions of each compiled proof for the listed patterns, selecting the first match and preferring the more specific rule on a tie. It preserves mathematics, LaTeX command arguments, links, statement headings and author-supplied text. The rules guide new proof templates. The option applies the concrete phrase rules below.

## Dictionary

| Generated wording | Controlled wording |
| --- | --- |
| Applying the same function to equal arguments, we obtain | Apply the same function to both sides to get |
| By the preceding argument, we obtain | The preceding argument gives |
| The substitution uses the following argument. | The next argument justifies the substitution. |
| Consider the following case. | Consider this case. |
| For the required implication, argue as follows. | Prove the implication as follows. |
| Together the two implications give the equivalence. | The two implications give the equivalence. |
| Chaining the equalities, we obtain | Combine the equalities to get |
| Use the hypothesis | Use the assumption |
| Applying the hypothesis | Applying the assumption |
| , we obtain | , we get |

Add a pattern only when its replacement expresses the same checked step in every matched template. Terms inside a formula or citation are part of that formula or citation. Improve their wording in the corresponding notation or citation rule. [Compiler dictionary](../src/narration/controlled_english.cpp)
