import Lean

/-!
# UsedConstants (NOTE/UNAUDITED)

VERIFIED-program tool (design note: `internal working notes`).
`#used_closure Name` computes the transitive closure of constants occurring in the statement type
and in the value (proof term / definition body) of `Name`, descending only into constants whose
defining module starts with `Erdos634` (or that live in the current file), and prints the project
constants grouped by module, with declaration line ranges.  Constants of Mathlib / Lean core /
Batteries are only counted.  Output is a single `logInfo` message (stdout under `lean`).
Meta code only; proves nothing.  Credit Laczkovich, Beeson, Zhang, Paliy for the program it serves.
-/

open Lean Elab Command Meta

namespace Erdos634.Draft.UsedConstants

/-- kind label of a constant. -/
def kindOf (env : Environment) (n : Name) (ci : ConstantInfo) : String :=
  match ci with
  | .thmInfo _ => "thm"
  | .defnInfo _ => if (Meta.instanceExtension.getState env).instanceNames.contains n then "instance" else "def"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom"
  | .inductInfo _ => if isStructure env n then "structure" else "inductive"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"
  | .quotInfo _ => "quot"

def isProjectName (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!.getRoot == `Erdos634
  | none => true

def modOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => `_current_file

/-- Constants directly referenced by `ci` (type, value, constructors of an inductive). -/
def directRefs (ci : ConstantInfo) : Array Name :=
  let a := ci.type.getUsedConstants
  let a := match ci.value? (allowOpaque := true) with
    | some v => a ++ v.getUsedConstants
    | none => a
  match ci with
  | .inductInfo v => a ++ v.ctors.toArray
  | _ => a

structure Entry where
  name : Name
  kind : String
  lo : Nat
  hi : Nat   -- 0 if unknown

def closure (root : Name) : CoreM (Array Entry × Nat) := do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut ext : NameSet := {}
  let mut stack : Array Name := #[root]
  let mut out : Array Entry := #[]
  while stack.size > 0 do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    if !isProjectName env n then
      ext := ext.insert n
      continue
    let some ci := env.find? n | continue
    let r ← findDeclarationRanges? n
    let (lo, hi) := match r with
      | some r => (r.range.pos.line, r.range.endPos.line)
      | none => (0, 0)
    let last := n.componentsRev.headD .anonymous |>.toString
    let aux := n.isInternal || n.hasMacroScopes || last.startsWith "eq_" || last.startsWith "match_" || last.startsWith "proof_"
    let k := (if aux then "aux-" else "") ++ kindOf env n ci
    out := out.push { name := n, kind := k, lo, hi }
    for m in directRefs ci do
      if !seen.contains m then stack := stack.push m
  return (out, ext.size)

def render (root : Name) : CoreM String := do
  let env ← getEnv
  let (es, nExt) ← closure root
  let mods := es.foldl (fun (s : NameSet) e => s.insert (modOf env e.name)) {}
  let cnt (k : String → Bool) := (es.filter (fun e => k e.kind)).size
  let nAux := cnt (fun k => k.startsWith "aux-")
  let nThm := cnt (· == "thm")
  let nDef := cnt (fun k => k == "def" || k == "opaque" || k == "axiom" || k == "instance")
  let nStr := cnt (fun k => k == "structure" || k == "inductive")
  let nCtor := cnt (fun k => k == "ctor" || k == "rec" || k == "quot")
  let nInst := cnt (· == "instance")
  let span (e : Entry) : Nat := if e.hi ≥ e.lo && e.lo > 0 then e.hi - e.lo + 1 else 0
  let lines := es.foldl (fun s e => if e.kind == "ctor" || e.kind == "rec" then s else s + span e) 0
  let mut s := s!"=== USED_CLOSURE {root} ===\n"
  s := s ++ s!"project_constants {es.size} (of which auxiliary: _proof/eq_/match_ etc. {nAux}; the counts below exclude auxiliary)\nproject_modules {mods.size}\n"
  s := s ++ s!"theorems {nThm}\ndefs(def+opaque+axiom+instance) {nDef} (of which instances {nInst})\n"
  s := s ++ s!"structures_inductives {nStr}\nctors_recs_quot {nCtor}\n"
  s := s ++ s!"declaration_lines_sum {lines} (ctors/recs excluded; auxiliary decls without ranges count 0)\n"
  s := s ++ s!"external_constants_not_descended {nExt}\n\n"
  let modsArr := (mods.toArray.qsort (fun a b => a.toString < b.toString))
  for m in modsArr do
    let mes := (es.filter (fun e => modOf env e.name == m)).qsort
      (fun a b => a.lo < b.lo || (a.lo == b.lo && a.name.toString < b.name.toString))
    let ml := mes.foldl (fun s e => if e.kind == "ctor" || e.kind == "rec" then s else s + span e) 0
    s := s ++ s!"## module {m}  ({mes.size} constants, {ml} lines)\n"
    for e in mes do
      let loc := if e.lo == 0 then "?" else s!"L{e.lo}-{e.hi}"
      s := s ++ s!"  [{e.kind}] {e.name}  {loc}\n"
    s := s ++ "\n"
  return s

syntax (name := usedClosure) "#used_closure " ident : command

@[command_elab usedClosure] def elabUsedClosure : CommandElab := fun stx => do
  let id := stx[1]
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let s ← liftCoreM <| render n
  logInfo s

end Erdos634.Draft.UsedConstants
