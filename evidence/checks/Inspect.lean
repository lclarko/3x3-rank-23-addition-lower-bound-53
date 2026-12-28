import Lean
open Lean

-- Post-build diagnostic only. Open the actual endpoint with private bodies.
def isProject (m : Name) : Bool :=
  !(Name.mkSimple "Init").isPrefixOf m

def kind (c : ConstantInfo) : String :=
  match c with
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .inductInfo _ => "induct"
  | .recInfo _ => "rec"
  | .ctorInfo _ => "ctor"
  | .thmInfo _ => "theorem"
  | .quotInfo _ => "quot"
  | .opaqueInfo _ => "opaque"

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mod := (args.headD "ProgramProof.Interval").toName
  let e ← Lean.importModules #[{module := mod}] {} (trustLevel := 0) (level := .private)
  let mut todo : List Name := []
  for m in e.header.moduleNames do
    if isProject m then
      IO.println s!"MOD\t{m}"
  for (n, _) in e.constants.map₁.toList do
    if let some idx := e.getModuleIdxFor? n then
      if isProject e.header.moduleNames[idx.toNat]! then
        todo := n :: todo
  let mut done : NameSet := {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail
    if done.contains n then continue
    done := done.insert n
    let some c := e.toKernelEnv.find? n | throw <| IO.userError s!"missing {n}"
    let mod := match e.getModuleIdxFor? n with
      | none => Name.anonymous
      | some idx => e.header.moduleNames[idx.toNat]!
    let deps := c.getUsedConstantsAsSet.toList
    let names := String.intercalate "\t" (deps.map toString)
    IO.println s!"DECL\t{n}\t{mod}\t{kind c}\t{c.isUnsafe}\t{c.isPartial}\t{names}"
    todo := deps ++ todo
  IO.println s!"DONE\t{done.size}"
