# Contributing to the formalization

Please distinguish changes to an argument, a statement, an external assumption and the software used to check them.

* For a mathematical issue, give the declaration, source location, hypotheses and an example or derivation that isolates the issue. Specify the relevant endpoint or exceptional event.
* For a build issue, include the toolchain, platform, command and first diagnostic. Remove credentials, private paths and unrelated environment details.
* For changes to Lean code, keep the module hierarchy and explicit theorem parameters. Do not introduce global axioms, placeholders or unchecked proof shortcuts. Identify any change to a uniform constant, quantifier order, domain or normalization.
* For literature inputs, supply the primary reference, version, original statement and a proof that each application satisfies its hypotheses. Update the source register and correspondence.
* Run the [serial audit](docs/REPRODUCE.md). Changes to reference source hashes, statement exports or graph edges require a documented comparison and separate review. Do not refresh reference files merely to make a test pass.

## Licensing and attribution

Contribute only material you are entitled to share under the [applicable license](LICENSE). Software, Lean code and verification scripts use [Apache-2.0](LICENSES/Apache-2.0.txt). Original exposition and documentation use [CC BY 4.0](LICENSES/CC-BY-4.0.txt). Identify third-party material, preserve its notices and cite the source of mathematical arguments. Do not include unpublished manuscripts or private correspondence.

Describe substantial AI assistance and how you checked the resulting work. See the [project disclosure](docs/AI.md).
