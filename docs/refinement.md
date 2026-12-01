# Draft an abstract with a language model

Compile the paper as usual. The optional abstract generator uses its title and the numbered statements whose proofs rendered completely. It sends those statements and their mathematical notation to the selected API. Proof bodies, prerequisites and other sections stay local.

## Preview and generate

Preview the prompt and the exact statement data locally. This command works without a key.

~~~sh
python scripts/refine_abstract.py build/cli/divisibility.tex --preview
~~~

Choose a provider and set its developer API key in your environment. Replace MODEL_ID with the model ID from that provider. The script uses Python 3.9 or later and the standard library.

| Provider argument | Environment variable | API reference |
| --- | --- | --- |
| openai | OPENAI_API_KEY | [Responses API](https://developers.openai.com/api/reference/resources/responses/methods/create) |
| openrouter | OPENROUTER_API_KEY | [Chat completions](https://openrouter.ai/docs/api/api-reference/chat/create-a-chat-completion) |
| anthropic | ANTHROPIC_API_KEY | [Claude Messages API](https://platform.claude.com/docs/en/api/messages/create) |

For an Anthropic key scoped to an organization, also set ANTHROPIC_WORKSPACE_ID. [Claude API authentication](https://platform.claude.com/docs/en/api/overview#authentication)

~~~sh
python scripts/refine_abstract.py build/cli/divisibility.tex build/cli/abstract.txt --provider openai --model MODEL_ID
~~~

Check the draft against the paper's numbered statements. It is editorial prose, and live API runs can return different drafts. Save the text you approve to reuse it across builds. Add it as plain UTF-8 text with the compiler's abstract option.

~~~sh
./build/cli/lean-to-latex build/cli/checked.json build/cli/divisibility-with-abstract.tex --abstract-file build/cli/abstract.txt
~~~

Use the same options that produced the first paper. The compiler escapes the abstract for LaTeX and renders the same checked statements, proofs and citations. A chapter with an author-supplied introduction already uses that introduction as its abstract.

## Prompt

The prompt asks for one short English paragraph that states the topic and main results. It tells the model to keep hypotheses and quantifiers, omit claims it cannot justify from the supplied statements, and leave out novelty, applications and proof methods without evidence. It asks for words in place of notation and one paragraph of plain text. [Prompt source](../scripts/refine_abstract.py)
