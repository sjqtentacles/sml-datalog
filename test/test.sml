(* Tests for sml-datalog: database API, stratification, semi-naive positive
   evaluation, and stratified negation. Reference vectors: the classic
   transitive-closure program (edge/path) and a family-relations program
   (parent/grandparent/ancestor) are checked against an independently
   computed fixpoint over plain (string*string) pairs written directly in
   this file (no use of the Datalog engine); the negation example
   (source/nonSource, "nodes with no incoming edge") is checked against a
   hand-computed expected set. See datalog.sig for the stratification
   condition (Ullman, "Principles of Database and Knowledge-Base Systems",
   ch. 3 / Wikipedia "Datalog", "Stratified negation"). *)

structure Tests =
struct
  open Harness
  structure D = Datalog

  fun c s = D.Const s
  fun var s = D.Var s

  (* ---- tuple-set comparison helpers (order-independent) ---- *)
  fun tupCompare ([], []) = EQUAL
    | tupCompare ([], _) = LESS
    | tupCompare (_, []) = GREATER
    | tupCompare (x :: xs, y :: ys) =
        (case String.compare (x, y) of EQUAL => tupCompare (xs, ys) | other => other)

  fun insertSorted x [] = [x]
    | insertSorted x (y :: ys) =
        if tupCompare (x, y) = GREATER then y :: insertSorted x ys else x :: y :: ys

  fun sortTuples ts = List.foldl (fn (t, acc) => insertSorted t acc) [] ts

  fun sameTupleSet (a, b) = sortTuples a = sortTuples b

  fun pairToTuple (x, y) = [x, y]
  fun pairsToTuples ps = List.map pairToTuple ps

  (* independent reference: transitive closure of a set of (x,y) edges,
     i.e. all pairs reachable via one or more edges -- computed by plain
     list fixpoint iteration, no Datalog involved. *)
  fun closureRef (edges : (string * string) list) : (string * string) list =
    let
      fun step acc =
        let
          val newPairs =
            List.concat
              (List.map
                 (fn (x, y) =>
                   List.mapPartial (fn (y2, z) => if y2 = y then SOME (x, z) else NONE) acc)
                 edges)
        in acc @ List.filter (fn p => not (List.exists (fn q => q = p) acc)) newPairs end
      fun fix acc = let val acc' = step acc in if length acc' = length acc then acc else fix acc' end
    in fix edges end

  fun runAll () =
    let
      (* ---------------------------------------------------------- *)
      val () = section "database: addFact / addFacts / query / relations"
      val db0 = D.empty
      val db1 = D.addFact db0 "edge" ["a", "b"]
      val () = check "query returns the one fact just added" (D.query db1 "edge" = [["a", "b"]])
      val db2 = D.addFact db1 "edge" ["a", "b"] (* duplicate, should dedup *)
      val () = checkInt "duplicate addFact does not grow the relation" (1, length (D.query db2 "edge"))
      val db3 = D.addFacts db2 "edge" [["b", "c"], ["c", "d"]]
      val () = checkInt "addFacts adds all new tuples" (3, length (D.query db3 "edge"))
      val () = check "unknown relation queries as empty" (D.query db3 "nope" = [])
      val () = checkStringList "relations lists predicate names with facts"
                 (["edge"], D.relations db3)

      (* ---------------------------------------------------------- *)
      val () = section "semi-naive evaluation: transitive closure (edge/path), acyclic"
      val edgePairs = [("a", "b"), ("b", "c"), ("c", "d")]
      val edgeDb = D.addFacts D.empty "edge" (pairsToTuples edgePairs)
      val pathBase =
        { head = { pred = "path", args = [var "X", var "Y"] },
          body = [D.Pos { pred = "edge", args = [var "X", var "Y"] }] }
      val pathStep =
        { head = { pred = "path", args = [var "X", var "Y"] },
          body = [D.Pos { pred = "edge", args = [var "X", var "Z"] },
                  D.Pos { pred = "path", args = [var "Z", var "Y"] }] }
      val acyclicResult = D.evaluate [pathBase, pathStep] edgeDb
      val acyclicExpected = pairsToTuples (closureRef edgePairs)
      val () = checkInt "acyclic path has 6 pairs (a-b,a-c,a-d,b-c,b-d,c-d)"
                 (6, length acyclicExpected)
      val () = check "engine 'path' matches independent transitive-closure reference"
                 (sameTupleSet (acyclicExpected, D.query acyclicResult "path"))

      val () = section "semi-naive evaluation: transitive closure with a cycle"
      val cyclicPairs = edgePairs @ [("d", "a")]
      val cyclicDb = D.addFacts D.empty "edge" (pairsToTuples cyclicPairs)
      val cyclicResult = D.evaluate [pathBase, pathStep] cyclicDb
      val cyclicExpected = pairsToTuples (closureRef cyclicPairs)
      val () = checkInt "cyclic path reaches every pair, including self-loops (16)"
                 (16, length cyclicExpected)
      val () = check "engine 'path' matches reference on a cyclic graph"
                 (sameTupleSet (cyclicExpected, D.query cyclicResult "path"))

      (* ---------------------------------------------------------- *)
      val () = section "family relations: parent -> grandparent, ancestor"
      val parentPairs = [("tom", "bob"), ("bob", "ann"), ("bob", "pat")]
      val famDb = D.addFacts D.empty "parent" (pairsToTuples parentPairs)
      val grandparentRule =
        { head = { pred = "grandparent", args = [var "X", var "Z"] },
          body = [D.Pos { pred = "parent", args = [var "X", var "Y"] },
                  D.Pos { pred = "parent", args = [var "Y", var "Z"] }] }
      val ancestorBase =
        { head = { pred = "ancestor", args = [var "X", var "Y"] },
          body = [D.Pos { pred = "parent", args = [var "X", var "Y"] }] }
      val ancestorStep =
        { head = { pred = "ancestor", args = [var "X", var "Y"] },
          body = [D.Pos { pred = "parent", args = [var "X", var "Z"] },
                  D.Pos { pred = "ancestor", args = [var "Z", var "Y"] }] }
      val famResult = D.evaluate [grandparentRule, ancestorBase, ancestorStep] famDb
      val () = check "grandparent(tom,ann) and grandparent(tom,pat) derived, nothing else"
                 (sameTupleSet ([["tom", "ann"], ["tom", "pat"]], D.query famResult "grandparent"))
      val () = check "ancestor matches independent transitive-closure reference on parent"
                 (sameTupleSet (pairsToTuples (closureRef parentPairs), D.query famResult "ancestor"))

      (* ---------------------------------------------------------- *)
      val () = section "stratified negation: nodes with no incoming edge"
      val negDb =
        D.addFacts (D.addFacts D.empty "node" [["a"], ["b"], ["c"], ["d"]])
          "edge" [["a", "b"], ["b", "c"]]
      val nonSourceRule =
        { head = { pred = "nonSource", args = [var "X"] },
          body = [D.Pos { pred = "edge", args = [var "_", var "X"] }] }
      val sourceRule =
        { head = { pred = "source", args = [var "X"] },
          body = [D.Pos { pred = "node", args = [var "X"] },
                  D.Neg { pred = "nonSource", args = [var "X"] }] }
      val negResult = D.evaluate [nonSourceRule, sourceRule] negDb
      val () = check "nonSource = {b,c} (targets of some edge)"
                 (sameTupleSet ([["b"], ["c"]], D.query negResult "nonSource"))
      val () = check "source = {a,d} (nodes with no incoming edge)"
                 (sameTupleSet ([["a"], ["d"]], D.query negResult "source"))

      (* The order of a body's literals does not affect its meaning. *)
      val sourceNegFirst =
        { head = #head sourceRule, body = List.rev (#body sourceRule) }
      val () = check "negated literal written first gives the same source"
                 (sameTupleSet ([["a"], ["d"]],
                    D.query (D.evaluate [nonSourceRule, sourceNegFirst] negDb) "source")
                  handle D.UnsafeRule _ => false)
      (* far(X,Z) :- not edge(X,Z), edge(X,Y), not blocked(Y), edge(Y,Z).
         The second program is recursive with its negation in front, so that
         the semi-naive delta positions are exercised too:
         reach(X) :- start(X).  reach(Y) :- not blocked(Y), reach(X), edge(X,Y). *)
      val farRule =
        { head = { pred = "far", args = [var "X", var "Z"] },
          body = [D.Neg { pred = "edge", args = [var "X", var "Z"] },
                  D.Pos { pred = "edge", args = [var "X", var "Y"] },
                  D.Neg { pred = "blocked", args = [var "Y"] },
                  D.Pos { pred = "edge", args = [var "Y", var "Z"] }] }
      val reachBase =
        { head = { pred = "reach", args = [var "X"] },
          body = [D.Pos { pred = "start", args = [var "X"] }] }
      val reachStep =
        { head = { pred = "reach", args = [var "Y"] },
          body = [D.Neg { pred = "blocked", args = [var "Y"] },
                  D.Pos { pred = "reach", args = [var "X"] },
                  D.Pos { pred = "edge", args = [var "X", var "Y"] }] }
      val mixedDb =
        D.addFacts (D.addFacts (D.addFacts D.empty
          "edge" [["1","2"], ["2","3"], ["1","3"], ["3","4"], ["4","5"], ["5","6"]])
          "blocked" [["5"]])
          "start" [["1"]]
      fun evalMixed rules p =
        D.query (D.evaluate rules mixedDb) p handle D.UnsafeRule _ => [["unsafe"]]
      val () = check "negated literals before and between positive ones"
                 (sameTupleSet ([["1","4"], ["2","4"], ["3","5"]], evalMixed [farRule] "far"))
      val () = check "recursive rule with its negation first"
                 (sameTupleSet ([["1"], ["2"], ["3"], ["4"]],
                                evalMixed [reachBase, reachStep] "reach"))
      (* not off(on), n(A), ..., n(H): the negation is false and must be
         tested before the 40^8 joins that follow it. *)
      val prunedRule =
        { head = { pred = "out", args = [var "A"] },
          body = D.Neg { pred = "off", args = [D.Const "on"] }
                 :: List.map (fn v => D.Pos { pred = "n", args = [var v] })
                      ["A", "B", "C", "D", "E", "F", "G", "H"] }
      val prunedDb =
        D.addFacts (D.addFacts D.empty "off" [["on"]])
          "n" (List.tabulate (40, fn i => [Int.toString i]))
      val () = check "a testable negation is not delayed past later joins"
                 (sameTupleSet ([], D.query (D.evaluate [prunedRule] prunedDb) "out"))

      (* ---------------------------------------------------------- *)
      val () = section "stratify: dependency partitioning"
      val () = checkInt "pure-positive program (edge/path) needs only 1 stratum"
                 (1, length (D.stratify [pathBase, pathStep]))
      val () = checkInt "family program (all positive, incl. self-recursive ancestor) needs 1 stratum"
                 (1, length (D.stratify [grandparentRule, ancestorBase, ancestorStep]))
      val negStrata = D.stratify [nonSourceRule, sourceRule]
      val () = checkInt "negation program needs exactly 2 strata" (2, length negStrata)
      val () = check "stratum 0 contains edge and nonSource, not source"
                 (case negStrata of
                    s0 :: _ =>
                      List.exists (fn p => p = "nonSource") s0
                      andalso List.exists (fn p => p = "edge") s0
                      andalso not (List.exists (fn p => p = "source") s0)
                  | [] => false)
      val () = check "stratum 1 contains source"
                 (case negStrata of
                    [_, s1] => List.exists (fn p => p = "source") s1
                  | _ => false)

      (* ---------------------------------------------------------- *)
      val () = section "errors: non-stratifiable programs are rejected"
      (* p(X) :- q(X), not p(X)  -- p negatively depends on itself. *)
      val selfNegRule =
        { head = { pred = "p", args = [var "X"] },
          body = [D.Pos { pred = "q", args = [var "X"] },
                  D.Neg { pred = "p", args = [var "X"] }] }
      val () = checkRaises "directly self-negative rule is rejected by stratify"
                 (fn () => D.stratify [selfNegRule])
      val () = checkRaises "directly self-negative rule is rejected by evaluate"
                 (fn () => D.evaluate [selfNegRule] (D.addFacts D.empty "q" [["a"]]))
      (* odd negative cycle through two relations: r depends negatively on s,
         s depends negatively on r. *)
      val rRule =
        { head = { pred = "r", args = [var "X"] },
          body = [D.Pos { pred = "base", args = [var "X"] },
                  D.Neg { pred = "s", args = [var "X"] }] }
      val sRule =
        { head = { pred = "s", args = [var "X"] },
          body = [D.Pos { pred = "base", args = [var "X"] },
                  D.Neg { pred = "r", args = [var "X"] }] }
      val () = checkRaises "mutual negative-recursion cycle (r <-> s) is rejected"
                 (fn () => D.stratify [rRule, sRule])

      (* ---------------------------------------------------------- *)
      val () = section "errors: unsafe rules"
      val noPositiveRule =
        { head = { pred = "u", args = [var "X"] }, body = [D.Neg { pred = "q", args = [var "X"] }] }
      val () = checkRaises "rule with no positive body literal is rejected"
                 (fn () => D.evaluate [noPositiveRule] (D.addFacts D.empty "q" [["a"]]))
      val unboundHeadVarRule =
        { head = { pred = "w", args = [var "Z"] },
          body = [D.Pos { pred = "q", args = [var "X"] }] }
      val () = checkRaises "head variable not bound by any positive body literal is rejected"
                 (fn () => D.evaluate [unboundHeadVarRule] (D.addFacts D.empty "q" [["a"]]))
      val unboundNegVarRule =
        { head = { pred = "w", args = [var "X"] },
          body = [D.Neg { pred = "r", args = [var "Y"] },
                  D.Pos { pred = "q", args = [var "X"] }] }
      val () = checkRaises "negated-literal variable in no positive literal is still rejected"
                 (fn () => D.evaluate [unboundNegVarRule] (D.addFacts D.empty "q" [["a"]]))
      val () = checkRaises "an unsafe leading negation is rejected even with no facts"
                 (fn () => D.evaluate [unboundNegVarRule] D.empty)
      val () = checkRaises "a leading negated wildcard is rejected even with no facts"
                 (fn () => D.evaluate
                    [{ head = { pred = "w", args = [var "X"] },
                       body = [D.Neg { pred = "r", args = [var "_"] },
                               D.Pos { pred = "q", args = [var "X"] }] }] D.empty)
    in
      Harness.run ()
    end

  val run = runAll
end
