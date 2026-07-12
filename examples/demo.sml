(* demo.sml - transitive closure, family relations, and stratified negation
   over a small Datalog program, plus a rejected non-stratifiable program.
   Deterministic: identical output on every run and both compilers. *)

structure D = Datalog

fun var s = D.Var s

fun tupCompare ([], []) = EQUAL
  | tupCompare ([], _) = LESS
  | tupCompare (_, []) = GREATER
  | tupCompare (x :: xs, y :: ys) =
      (case String.compare (x, y) of EQUAL => tupCompare (xs, ys) | other => other)

fun insertSorted x [] = [x]
  | insertSorted x (y :: ys) =
      if tupCompare (x, y) = GREATER then y :: insertSorted x ys else x :: y :: ys

fun sortTuples ts = List.foldl (fn (t, acc) => insertSorted t acc) [] ts

fun showTuple t = "(" ^ String.concatWith "," t ^ ")"
fun showRelation db name =
  name ^ " = {" ^ String.concatWith " " (List.map showTuple (sortTuples (D.query db name))) ^ "}"

fun pairsToTuples ps = List.map (fn (x, y) => [x, y]) ps

(* ---- 1. transitive closure ------------------------------------------- *)
val () = print "1. Transitive closure: edge(a,b), edge(b,c), edge(c,d)\n"
val edgeDb = D.addFacts D.empty "edge" (pairsToTuples [("a", "b"), ("b", "c"), ("c", "d")])
val pathBase =
  { head = { pred = "path", args = [var "X", var "Y"] },
    body = [D.Pos { pred = "edge", args = [var "X", var "Y"] }] }
val pathStep =
  { head = { pred = "path", args = [var "X", var "Y"] },
    body = [D.Pos { pred = "edge", args = [var "X", var "Z"] },
            D.Pos { pred = "path", args = [var "Z", var "Y"] }] }
val closureDb = D.evaluate [pathBase, pathStep] edgeDb
val () = print ("   " ^ showRelation closureDb "path" ^ "\n")

(* ---- 2. family relations ------------------------------------------------ *)
val () = print "\n2. Family relations: parent(tom,bob), parent(bob,ann), parent(bob,pat)\n"
val famDb =
  D.addFacts D.empty "parent" (pairsToTuples [("tom", "bob"), ("bob", "ann"), ("bob", "pat")])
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
val () = print ("   " ^ showRelation famResult "grandparent" ^ "\n")
val () = print ("   " ^ showRelation famResult "ancestor" ^ "\n")

(* ---- 3. stratified negation --------------------------------------------- *)
val () = print "\n3. Stratified negation: nodes with no incoming edge\n"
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
val strata = D.stratify [nonSourceRule, sourceRule]
val () =
  print ("   strata: "
        ^ String.concatWith " -> " (List.map (fn s => "{" ^ String.concatWith "," s ^ "}") strata)
        ^ "\n")
val negResult = D.evaluate [nonSourceRule, sourceRule] negDb
val () = print ("   " ^ showRelation negResult "nonSource" ^ "\n")
val () = print ("   " ^ showRelation negResult "source" ^ "\n")

(* ---- 4. rejected non-stratifiable program -------------------------------- *)
val () = print "\n4. Non-stratifiable program: p(X) :- q(X), not p(X)\n"
val selfNegRule =
  { head = { pred = "p", args = [var "X"] },
    body = [D.Pos { pred = "q", args = [var "X"] }, D.Neg { pred = "p", args = [var "X"] }] }
val () =
  (D.stratify [selfNegRule];
   print "   unexpectedly stratified\n")
  handle D.NotStratifiable msg => print ("   rejected: NotStratifiable (" ^ msg ^ ")\n")
