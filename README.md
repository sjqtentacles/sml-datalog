# sml-datalog

[![CI](https://github.com/sjqtentacles/sml-datalog/actions/workflows/ci.yml/badge.svg)](https://github.com/sjqtentacles/sml-datalog/actions/workflows/ci.yml)

A Datalog engine in pure Standard ML: facts, rules (Horn clauses over
relations with variables), **semi-naive** bottom-up evaluation to a
fixpoint, and **stratified negation**. Terminology and the stratification
condition follow the standard treatment (Ullman, "Principles of Database
and Knowledge-Base Systems", vol. I, ch. 3; see also the Wikipedia
"Datalog" article's "Stratified negation" section).

No dependencies, no FFI, no threads, no clock, no randomness: the same
inputs always produce the same outputs under **MLton** and **Poly/ML**.
`database` is persistent/immutable (like this fleet's other data
structures) -- `addFact`/`evaluate` return a new database and never mutate
their argument.

- **Core**: terms (`Const`/`Var`, with the conventional `Var "_"` anonymous
  wildcard), atoms (predicate + argument terms), facts (stored as ground
  `tuple`s under their predicate name), and rules (`head :- body`).
- **Stratification**: builds the predicate dependency graph (positive vs.
  negative edges) and assigns each predicate a stratum via a longest-path
  (Bellman-Ford-style) relaxation -- a purely-positive cycle (e.g.
  self-recursive `ancestor`) converges to one shared stratum; a cycle
  containing a negated edge forces unbounded growth, which is exactly what
  makes a program non-stratifiable, and is detected and rejected
  (`NotStratifiable`).
- **Evaluation**: each stratum is run to a fixpoint before the next starts
  (so any negated relation a rule uses is already fully, and permanently,
  computed), using **semi-naive** joins: a bootstrap round joins the whole
  body against the current database once (nothing has been "newly derived"
  yet), then every further round only re-joins body combinations using at
  least one fact derived in the *previous* round, rather than re-deriving
  the whole relation from scratch every time.
- **Safety**: every rule must have at least one positive body literal, and
  every variable in the head or a negated literal must be bound by a
  positive body literal ("range restriction"); violations raise
  `UnsafeRule`.

See [`datalog.sig`](lib/github.com/sjqtentacles/sml-datalog/datalog.sig)
for the full documented API.

## API

```sml
signature DATALOG =
sig
  datatype term = Const of string | Var of string
  type atom = { pred : string, args : term list }
  type tuple = string list
  datatype literal = Pos of atom | Neg of atom
  type rule = { head : atom, body : literal list }
  type database

  val empty     : database
  val addFact   : database -> string -> tuple -> database
  val addFacts  : database -> string -> tuple list -> database
  val query     : database -> string -> tuple list
  val relations : database -> string list

  exception NotStratifiable of string
  exception UnsafeRule of string

  val stratify : rule list -> string list list
  val evaluate : rule list -> database -> database
end
```

## Example

```sml
val db =
  Datalog.addFacts Datalog.empty "edge"
    [["a","b"], ["b","c"], ["c","d"]]

val pathBase =
  { head = { pred = "path", args = [Datalog.Var "X", Datalog.Var "Y"] },
    body = [Datalog.Pos { pred = "edge", args = [Datalog.Var "X", Datalog.Var "Y"] }] }
val pathStep =
  { head = { pred = "path", args = [Datalog.Var "X", Datalog.Var "Y"] },
    body = [ Datalog.Pos { pred = "edge", args = [Datalog.Var "X", Datalog.Var "Z"] },
             Datalog.Pos { pred = "path", args = [Datalog.Var "Z", Datalog.Var "Y"] } ] }

val result = Datalog.evaluate [pathBase, pathStep] db
val 6 = length (Datalog.query result "path")   (* a-b,a-c,a-d,b-c,b-d,c-d *)
```

Running [`examples/demo.sml`](examples/demo.sml) with `make example` prints:

```
1. Transitive closure: edge(a,b), edge(b,c), edge(c,d)
   path = {(a,b) (a,c) (a,d) (b,c) (b,d) (c,d)}

2. Family relations: parent(tom,bob), parent(bob,ann), parent(bob,pat)
   grandparent = {(tom,ann) (tom,pat)}
   ancestor = {(bob,ann) (bob,pat) (tom,ann) (tom,bob) (tom,pat)}

3. Stratified negation: nodes with no incoming edge
   strata: {edge,node,nonSource} -> {source}
   nonSource = {(b) (c)}
   source = {(a) (d)}

4. Non-stratifiable program: p(X) :- q(X), not p(X)
   rejected: NotStratifiable (a relation negatively depends on itself (even transitively))
```

## Build & test

Requires [MLton](http://mlton.org/) and/or [Poly/ML](https://polyml.org/).

```sh
make test        # build + run the suite under MLton
make test-poly   # run the suite under Poly/ML
make all-tests   # both + byte-identical diff of their stdout
make example     # build + run the demo
make clean
```

## Installing with smlpkg

```sh
smlpkg add github.com/sjqtentacles/sml-datalog
smlpkg sync
```

Reference `lib/github.com/sjqtentacles/sml-datalog/datalog.mlb` from your
own `.mlb` (MLton / MLKit), or feed `sources.mlb` to `tools/polybuild`
(Poly/ML).

## Layout

```
sml.pkg                                       smlpkg manifest
Makefile                                      MLton + Poly/ML targets
.github/workflows/ci.yml                      CI: MLton + Poly/ML
lib/github.com/sjqtentacles/sml-datalog/
  datalog.sig    DATALOG signature
  datalog.sml    database + stratification + semi-naive evaluation
  sources.mlb    ordered source list
  datalog.mlb    public basis
examples/
  demo.sml       transitive closure / family relations / negation walkthrough
test/
  harness.sml    shared assertion harness
  test.sml       30 checks against independently-computed reference sets
  entry.sml / main.sml
tools/polybuild  Poly/ML build wrapper
```

## Tests

30 deterministic checks: the database API (`addFact`/`addFacts`/`query`/
`relations`, including dedup); the classic transitive-closure program
(`edge`/`path`) on both an acyclic and a cyclic graph, checked against an
independent list-fixpoint reachability reference computed directly in the
test file (no use of the Datalog engine); a family-relations program
(`parent` -> `grandparent`/`ancestor`) checked the same way; the
`source`/`nonSource` "nodes with no incoming edge" stratified-negation
example, checked against a hand-computed expected set; negated literals
written before the positive ones that bind their variables; `stratify`'s
dependency-partitioning output on pure-positive and negation programs; and
error paths -- direct and mutual (odd-cycle) non-stratifiable programs
rejected by both `stratify` and `evaluate`, plus unsafe rules (no positive
body literal; a head/negated variable unbound by any positive literal).
Run `make all-tests` to verify identical output under both compilers.

## License

MIT. See [LICENSE](LICENSE).
