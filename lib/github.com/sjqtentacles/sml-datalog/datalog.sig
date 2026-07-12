(* datalog.sig

   A Datalog engine in pure Standard ML: facts, rules (Horn clauses over
   relations with variables), semi-naive bottom-up evaluation to a
   fixpoint, and stratified negation. Terminology and the stratification
   condition follow the standard treatment (Ullman, "Principles of
   Database and Knowledge-Base Systems", vol. I, ch. 3; see also the
   Wikipedia "Datalog" article's "Stratified negation" section): a program
   is *stratifiable* iff no relation depends negatively on itself, even
   transitively, and stratified evaluation runs each stratum's rules to a
   joint fixpoint before moving to the next (so any negated relation a
   rule uses has already been fully, and permanently, computed).

   Term/atom model:
     - a *term* is a constant or a variable; `Var "_"` is the conventional
       anonymous wildcard -- each occurrence is independent and never
       needs to unify with anything (Prolog/Datalog convention);
     - an *atom* is a predicate name applied to a list of terms;
     - a *fact* is an implicitly-ground atom, represented directly as a
       `tuple` (the argument values) stored under its predicate name;
     - a *literal* is a positive or negated atom appearing in a rule body;
     - a *rule* is `head :- body`, read as a Horn clause: for every way
       the body's literals can be jointly satisfied (a *join* over shared
       variables), the head becomes a derived fact.

   Safety (a standard Datalog well-formedness condition, checked lazily
   during evaluation rather than by a separate static pass): every rule
   must have at least one positive body literal, and every variable used
   in the head or in a negated literal must also appear in some positive
   body literal ("range restriction"); violations raise `UnsafeRule`.
   Evaluation is naive-ish per rule but *semi-naive across rounds*: within
   one stratum's fixpoint, each round only re-joins combinations that use
   at least one fact newly derived in the previous round, rather than
   rejoining the whole relation from scratch every time.

   Purity: no FFI, threads, wall-clock, or randomness; `database` is a
   persistent (immutable) value like this fleet's other data structures --
   `addFact`/`evaluate` return a new database and never mutate their
   argument. Same inputs always produce the same outputs under MLton and
   Poly/ML. *)

signature DATALOG =
sig
  datatype term = Const of string | Var of string

  type atom = { pred : string, args : term list }

  (* A fact's argument values, in order (i.e. an implicitly-ground atom). *)
  type tuple = string list

  datatype literal = Pos of atom | Neg of atom

  type rule = { head : atom, body : literal list }

  type database

  val empty : database

  val addFact  : database -> string -> tuple -> database
  val addFacts : database -> string -> tuple list -> database

  (* All known tuples of a relation (dedup'd; [] if the relation is unknown). *)
  val query : database -> string -> tuple list

  (* Predicate names with at least one known fact. *)
  val relations : database -> string list

  (* Raised by `stratify`/`evaluate` when some relation depends negatively
     on itself, even transitively through other relations -- the program
     admits no valid stratification. *)
  exception NotStratifiable of string

  (* Raised (by `evaluate`, lazily as the offending rule is used) when a
     rule has no positive body literal, or its head / a negated literal
     uses a variable (or the wildcard `_`) not bound by a positive body
     literal. Carries the offending variable name or a description. *)
  exception UnsafeRule of string

  (* Compute the dependency graph among the predicates mentioned in
     `rules` (as a head or in a body literal) and partition them into
     strata, returned lowest-first: `stratify rules` = [stratum0 preds,
     stratum1 preds, ...]. A predicate with no rules (pure EDB) is always
     in stratum 0. Raises NotStratifiable if the program has no valid
     stratification. *)
  val stratify : rule list -> string list list

  (* Evaluate `rules` against an initial database of EDB facts, stratum by
     stratum in dependency order, each to a semi-naive bottom-up fixpoint,
     and return the resulting database (original facts plus every derived
     fact). Raises NotStratifiable / UnsafeRule as described above. *)
  val evaluate : rule list -> database -> database
end
