module

/- Adapted from assets/Audit.lean in vltanh/formalize-math-paper,
commit 768ec76957ee8cfbec4ca0b2c12983c9b8889a9c, Apache-2.0. -/

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all Myers
import all Myers.Basic
import all Myers.Biased
import all Myers.Columns
import all Myers.Conditional
import all Myers.Defs
import all Myers.Deletion
import all Myers.Examples
import all Myers.Fair
import all Myers.Matching
import all Myers.Mixture
import all Myers.Probability
import all Myers.Product
import all Myers.Results
import all Myers.Search
import all Myers.Theorem
import all Myers.Uniform
import all Palomar.Solution

/-! Check every library and Solution declaration and trace proof dependencies
between results that have labels in the manuscript. -/

open Lean Elab Command

namespace Audit

meta def paperResults : List (String × Name) :=
  [("Lemma 3.1", ``Myers.greedy_hit),
   ("Lemma 3.1", ``Myers.greedy_end),
   ("Lemma 3.1", ``Myers.stop),
   ("Lemma 3.1", ``Myers.state_count),
   ("Lemma 3.1", ``Myers.trace_lower),
   ("Remark 3.2", ``Myers.unary_work),
   ("Example 4.2", ``Myers.actual_biased),
   ("Theorem 4.3", ``Myers.actual_fair),
   ("Theorem 5.1", ``Myers.search_bound),
   ("Theorem 5.1", ``Myers.deterministic),
   ("Lemma 6.1", ``Myers.Rate.tail),
   ("Theorem 1.1", ``Myers.one_random_input),
   ("Theorem 1.1", ``Myers.high_probability),
   ("Theorem 1.1", ``Myers.strengthened),
   ("Theorem 1.1", ``Myers.product_bound),
   ("Section 6.1", ``Myers.Mixture.separation),
   ("Proposition 7.2", ``Myers.Conditioned.unbounded)]

meta def solutionResults : List Name :=
  [``MyersChallenge.greedy,
   ``MyersChallenge.stopping,
   ``MyersChallenge.uniqueComparison,
   ``MyersChallenge.unaryWork,
   ``MyersChallenge.triangle,
   ``MyersChallenge.simultaneous,
   ``MyersChallenge.highProbability,
   ``MyersChallenge.expectedWork,
   ``MyersChallenge.productWork,
   ``MyersChallenge.moments,
   ``MyersChallenge.visited,
   ``MyersChallenge.biasedExcess,
   ``MyersChallenge.fairDeficit,
   ``MyersChallenge.conditionedRatio]

meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`Myers).isPrefixOf m || m == `Palomar.Solution

meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.insert c
  return s

/-- The constants used by the type and the value of `c`. -/
meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

meta def routeFile : System.FilePath := ".lake/route_deps.tsv"

/-- The numbered results that the proof of `root` uses: those reached from it through constants
of the library, without looking inside the proofs of numbered results themselves. -/
meta def resultUses (env : Environment) (library results : NameSet) (root : Name) :
    Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := (usedConstants env root).toList
  let mut found : Array Name := #[]
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c || c == root then continue
      visited := visited.insert c
      if results.contains c then
        found := found.push c
        continue
      if !library.contains c then continue
      for d in usedConstants env c do
        if !visited.contains d then stack := d :: stack
  return found

/-- The code spans of the docstring of `c` that contain no space or comma: the candidates for its
TeX label. -/
meta def docLabels (env : Environment) (c : Name) : IO (Array String) := do
  let some doc ← findDocString? env c | return #[]
  let mut out : Array String := #[]
  let mut inside := false
  for part in doc.splitOn "`" do
    if inside && !part.isEmpty && !part.any (fun ch => ch.isWhitespace || ch == ',') then
      out := out.push part
    inside := !inside
  return out

elab "#audit" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let library := libraryConstants env

  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  unless bad.isEmpty do
    throwError m!"Disallowed axiom dependencies in {bad}"
  for n in solutionResults do
    unless library.contains n do throwError m!"Missing Solution theorem {n}"
    let axs ← liftCoreM <| collectAxioms n
    logInfo m!"{n} uses {axs}"
  let results : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut routes : Array String := #[]
  for (label, n) in paperResults do
    let labels ← docLabels env n
    let uses := resultUses env library results n
    routes := routes.push (s!"{label}\t{n}\t{",".intercalate labels.toList}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.createDirAll ".lake"
  IO.FS.writeFile routeFile ("\n".intercalate routes.toList ++ "\n")

end Audit

#audit
