(* datalog.sml - facts/rules over relations, stratified negation, and
   semi-naive bottom-up evaluation to a fixpoint.

   Internal representation uses small association lists (linear scan) for
   both the database (predicate name -> tuple list) and every intermediate
   binding environment. No hashing, no default `Word`/`int`-width-sensitive
   operations, so behavior is identical on MLton and Poly/ML by
   construction; fine at the modest program/database sizes this library
   targets. *)

structure Datalog :> DATALOG =
struct
  datatype term = Const of string | Var of string

  type atom = { pred : string, args : term list }
  type tuple = string list
  datatype literal = Pos of atom | Neg of atom
  type rule = { head : atom, body : literal list }

  type database = (string * tuple list) list

  exception NotStratifiable of string
  exception UnsafeRule of string

  val empty : database = []

  fun lookupRel (db : database) (p : string) : tuple list =
    case List.find (fn (k, _) => k = p) db of SOME (_, ts) => ts | NONE => []

  fun addFact (db : database) (p : string) (t : tuple) : database =
    let val cur = lookupRel db p
    in
      if List.exists (fn t' => t' = t) cur then db
      else (p, t :: cur) :: List.filter (fn (k, _) => k <> p) db
    end

  fun addFacts (db : database) (p : string) (ts : tuple list) : database =
    List.foldl (fn (t, d) => addFact d p t) db ts

  fun query db p = lookupRel db p

  fun relations (db : database) : string list = List.map #1 db

  (* ---------------------------------------------------------------- *)
  fun nub (xs : ''a list) : ''a list =
    List.foldr (fn (x, acc) => if List.exists (fn y => y = x) acc then acc else x :: acc) [] xs

  fun headPred (r : rule) : string = #pred (#head r)
  fun litPred (Pos a) = #pred a
    | litPred (Neg a) = #pred a
  fun litAtom (Pos a) = a
    | litAtom (Neg a) = a
  fun isPos (Pos _) = true
    | isPos (Neg _) = false

  fun allPreds (rules : rule list) : string list =
    nub (List.concat (List.map (fn r => headPred r :: List.map litPred (#body r)) rules))

  (* Longest-path (Bellman-Ford style) stratum assignment: stratum(head) is
     forced to be >= stratum(body pred) for a positive body literal, and
     >= stratum(body pred) + 1 for a negated one. A purely-positive cycle
     converges to equal values on all its members (same stratum, jointly
     fixpointed by `evaluate`); a cycle containing a negated edge forces
     unbounded growth, which running one round past the point every valid
     assignment must have stabilized (|preds| rounds) reveals. *)
  fun stratumAssign (rules : rule list) : (string * int) list =
    let
      val preds = allPreds rules
      val n = length preds
      val strata = ref (List.map (fn p => (p, 0)) preds)
      fun getS p = case List.find (fn (k, _) => k = p) (!strata) of SOME (_, s) => s | NONE => 0
      fun setS p v = strata := (p, v) :: List.filter (fn (k, _) => k <> p) (!strata)
      fun neededFor (r : rule) : int =
        List.foldl
          (fn (lit, acc) =>
            case lit of
              Pos a => Int.max (acc, getS (#pred a))
            | Neg a => Int.max (acc, getS (#pred a) + 1))
          0 (#body r)
      fun relaxOnce () : bool =
        List.foldl
          (fn (r, changed) =>
            let val hp = headPred r and need = neededFor r
            in if need > getS hp then (setS hp need; true) else changed end)
          false rules
      fun loop i =
        if i > n then
          (if relaxOnce () then raise NotStratifiable
                                        "a relation negatively depends on itself (even transitively)"
           else ())
        else if relaxOnce () then loop (i + 1) else ()
    in loop 0; !strata end

  fun stratify (rules : rule list) : string list list =
    let
      val assign = stratumAssign rules
      val maxS = List.foldl (fn ((_, s), acc) => Int.max (s, acc)) 0 assign
    in
      List.tabulate
        (maxS + 1, fn k => List.map #1 (List.filter (fn (_, s) => s = k) assign))
    end

  (* ---------------------------------------------------------------- *)
  type env = (string * string) list

  fun matchArg (env : env) (Const cst) (v : string) : env option =
        if cst = v then SOME env else NONE
    | matchArg env (Var "_") _ = SOME env
    | matchArg env (Var x) v =
        (case List.find (fn (k, _) => k = x) env of
           SOME (_, v0) => if v0 = v then SOME env else NONE
         | NONE => SOME ((x, v) :: env))

  fun matchArgs env [] [] = SOME env
    | matchArgs env (t :: ts) (v :: vs) =
        (case matchArg env t v of NONE => NONE | SOME env' => matchArgs env' ts vs)
    | matchArgs _ _ _ = NONE

  fun matchAtom (env : env) (a : atom) (t : tuple) : env option = matchArgs env (#args a) t

  fun groundArg (env : env) (Const cst) : string = cst
    | groundArg env (Var "_") =
        raise UnsafeRule "wildcard _ may not appear in a rule head or a negated literal"
    | groundArg env (Var x) =
        (case List.find (fn (k, _) => k = x) env of
           SOME (_, v) => v
         | NONE => raise UnsafeRule (x ^ " is not bound by any positive body literal"))

  fun groundAtom (env : env) (a : atom) : tuple = List.map (groundArg env) (#args a)

  (* Every rule must be range-restricted by at least one positive body
     literal (a standard, statically-checkable Datalog safety condition);
     checked once, eagerly, for every rule before any evaluation runs. *)
  fun validateRule (r : rule) : unit =
    if List.null (List.filter isPos (#body r))
    then raise UnsafeRule
                 ("rule for " ^ headPred r ^ " has no positive body literal "
                  ^ "(every rule must be range-restricted by at least one)")
    else ()

  (* A negated literal can only be tested once its variables are bound, so
     delay each one just until the positive literals before it bind them all.
     One that is testable where it stands stays there and prunes the join as
     early as written, and so does one that no positive literal ever makes
     testable, which then raises UnsafeRule when it is reached. *)
  fun delayNegations (r : rule) : rule =
    let
      fun bindable (Var "_") = false
        | bindable _ = true
      fun boundBy vars lit =
        List.all (fn Var x => List.exists (fn y => y = x) vars | Const _ => true)
                 (#args (litAtom lit))
      fun varsOf lit =
        List.mapPartial (fn Var x => SOME x | Const _ => NONE)
                        (List.filter bindable (#args (litAtom lit)))
      val allVars = List.concat (List.map varsOf (List.filter isPos (#body r)))
      fun go (_, waiting, []) = waiting
        | go (vars, waiting, lit :: rest) =
            if isPos lit then
              let
                val vars = varsOf lit @ vars
                val (ready, waiting) = List.partition (boundBy vars) waiting
              in lit :: ready @ go (vars, waiting, rest) end
            else if boundBy vars lit orelse not (boundBy allVars lit)
            then lit :: go (vars, waiting, rest)
            else go (vars, waiting @ [lit], rest)
    in { head = #head r, body = go ([], [], #body r) } end

  (* All bindings of `body`, requiring that the literal at `targetIdx`
     (which must be positive) draws from `delta` while every other
     positive literal draws from `full`; negated literals always test
     against `full` (their predicate belongs to an earlier, already-fixed
     stratum). Passing a `targetIdx` that matches no real position (e.g.
     ~1) makes every positive literal draw from `full`, i.e. a plain naive
     join -- used for a stratum's bootstrap round, before any delta exists.

     For real semi-naive rounds, a round unions evalBody over every
     positive-literal position as the target, so every combination using
     at least one newly-derived fact from the previous round is found,
     without rejoining combinations that used only already-known facts
     (those were already found in an earlier round). *)
  fun evalBody (full : database) (delta : database) (targetIdx : int) (body : literal list)
      : env list =
    let
      fun go _ [] env = [env]
        | go idx (lit :: rest) env =
            (case lit of
               Pos a =>
                 let val src = if idx = targetIdx then lookupRel delta (#pred a)
                               else lookupRel full (#pred a)
                 in
                   List.concat
                     (List.map
                        (fn t =>
                          case matchAtom env a t of NONE => [] | SOME env' => go (idx + 1) rest env')
                        src)
                 end
             | Neg a =>
                 let val grounded = groundAtom env a
                 in
                   if List.exists (fn t => t = grounded) (lookupRel full (#pred a))
                   then []
                   else go (idx + 1) rest env
                 end)
    in go 0 body [] end

  fun posIdxsOf (r : rule) : int list =
    let val body = #body r
    in List.filter (fn i => isPos (List.nth (body, i))) (List.tabulate (length body, fn i => i)) end

  fun tuplesFor (full : database) (delta : database) (targets : int list) (r : rule) : tuple list =
    let
      val envs = List.concat (List.map (fn ti => evalBody full delta ti (#body r)) targets)
    in nub (List.map (fn env => groundAtom env (#head r)) envs) end

  fun applyNew (db : database) (facts : (string * tuple) list) : database =
    List.foldl (fn ((p, t), d) => addFact d p t) db facts

  fun freshOnly (full : database) (produced : (string * tuple) list) : (string * tuple) list =
    nub (List.filter (fn (p, t) => not (List.exists (fn t' => t' = t) (lookupRel full p))) produced)

  fun evalStratum (db : database) (rs : rule list) : database =
    if List.null rs then db
    else
      let
        val preds = nub (List.map headPred rs)
        (* bootstrap round: a plain naive join against `db` (no delta yet). *)
        val round0 =
          List.concat
            (List.map (fn r => List.map (fn t => (headPred r, t)) (tuplesFor db empty [~1] r)) rs)
        val new0 = freshOnly db round0
        val full0 = applyNew db new0
        val delta0 = applyNew empty new0
        fun loop (full : database, delta : database) : database =
          if List.all (fn p => List.null (lookupRel delta p)) preds then full
          else
            let
              val produced =
                List.concat
                  (List.map
                     (fn r => List.map (fn t => (headPred r, t)) (tuplesFor full delta (posIdxsOf r) r))
                     rs)
              val newOnly = freshOnly full produced
              val full' = applyNew full newOnly
              val delta' = applyNew empty newOnly
            in loop (full', delta') end
      in loop (full0, delta0) end

  fun evaluate (rules : rule list) (db0 : database) : database =
    let
      val () = List.app validateRule rules
      val assign = stratumAssign rules
      val maxStratum = List.foldl (fn ((_, s), acc) => Int.max (s, acc)) 0 assign
      fun stratumOf p = case List.find (fn (k, _) => k = p) assign of SOME (_, s) => s | NONE => 0
      val ordered = List.map delayNegations rules
      fun rulesInStratum k = List.filter (fn r => stratumOf (headPred r) = k) ordered
    in
      List.foldl (fn (k, db) => evalStratum db (rulesInStratum k)) db0
        (List.tabulate (maxStratum + 1, fn i => i))
    end
end
