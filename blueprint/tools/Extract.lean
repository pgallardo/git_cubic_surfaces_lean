import GITCubicSurfaces

/-!
Reads `blueprint/tools/.nodes.json` (made by `sync_uses.py`): a list of `{label, decls}`.
Writes `blueprint/tools/.lean_info.json`: for each node the other nodes used in its statement and in its
proof, and for each declaration its kind, module, line range and axioms.

A node uses another if a chain of Lean constants leads from one to the other without passing through a third.
-/

open Lean

structure Node where
  label : String
  decls : Array Name
  deriving Inhabited

def parseNodes (j : Json) : Except String (Array Node) := do
  (← j.getArr?).mapM fun n => do
    let ds ← (← n.getObjVal? "decls").getArr?
    return ⟨← (← n.getObjVal? "label").getStr?, ← ds.mapM fun d => return (← d.getStr?).toName⟩

/-- Constants of this project. Others cannot use the project, so they are not followed. -/
def isOurs (env : Environment) (c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | some i => (`GITCubicSurfaces).isPrefixOf env.header.moduleNames[i.toNat]!
  | none => false

def constsOf (e : Expr) : Array Name := e.getUsedConstants

/-- Labels reachable from `start`, not passing through tagged constants. -/
partial def reach (env : Environment) (tag : NameMap String) (start : Array Name) : NameSet × Array String := Id.run do
  let mut seen : NameSet := {}
  let mut out : Array String := #[]
  let mut todo := start.toList
  while !todo.isEmpty do
    match todo with
    | [] => break
    | c :: rest =>
      todo := rest
      if seen.contains c || !isOurs env c then continue
      seen := seen.insert c
      match tag.find? c with
      | some l => unless out.contains l do out := out.push l
      | none =>
        if let some i := env.find? c then
          let mut next := constsOf i.type
          if let some v := i.value? (allowOpaque := true) then next := next ++ constsOf v
          if let .inductInfo v := i then next := next ++ v.ctors.toArray
          if let .ctorInfo v := i then next := next.push v.induct
          if let .recInfo v := i then next := next ++ v.all.toArray
          todo := next.toList ++ todo
  return (seen, out)

def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `GITCubicSurfaces }] {}
  let txt ← IO.FS.readFile "blueprint/tools/.nodes.json"
  let nodes ← IO.ofExcept (Json.parse txt >>= parseNodes)
  let mut bad := false
  let mut tag : NameMap String := {}
  for n in nodes do
    for d in n.decls do
      if !env.contains d then
        IO.eprintln s!"ERROR: {n.label}: no Lean declaration named {d}"; bad := true
      if tag.contains d then
        IO.eprintln s!"ERROR: {d} is attached to two nodes"; bad := true
      tag := tag.insert d n.label
  if bad then return 1
  -- The axioms of each declaration, computed in parallel.
  let ctx : Core.Context := { fileName := "<blueprint>", fileMap := default }
  let mut axTasks : NameMap (Task (Except IO.Error (Array Name))) := {}
  for n in nodes do
    for d in n.decls do
      axTasks := axTasks.insert d (← IO.asTask do return (← (collectAxioms d : CoreM _).toIO ctx { env }).1)
  let mut outNodes : Array Json := #[]
  let mut outDecls : Array Json := #[]
  for n in nodes do
    let mut st : Array Name := #[]
    let mut pf : Array Name := #[]
    for d in n.decls do
      let i := (env.find? d).get!
      st := st ++ constsOf i.type
      match i with
      | .thmInfo v => pf := pf ++ constsOf v.value
      | .inductInfo v => for c in v.ctors do st := st ++ constsOf (env.find? c).get!.type
      | _ => if let some v := i.value? (allowOpaque := true) then
          -- an instance of a proposition is a proof
          if n.label.startsWith "def:" then st := st ++ constsOf v else pf := pf ++ constsOf v
      let axs ← IO.ofExcept (axTasks.find? d).get!.get
      let kind := match i with
        | .axiomInfo _ => "axiom" | .thmInfo _ => "theorem" | .inductInfo _ => "structure" | _ => "definition"
      let rng ← ((findDeclarationRanges? d : CoreM _).toIO ctx { env })
      let some r := rng.1 | IO.eprintln s!"ERROR: no source range for {d}"; return 1
      outDecls := outDecls.push <| Json.mkObj [("name", toString d), ("label", n.label), ("kind", kind),
        ("module", toString (env.header.moduleNames[(env.getModuleIdxFor? d).get!.toNat]!)),
        ("line", r.range.pos.line), ("endLine", r.range.endPos.line),
        ("axioms", toJson (axs.map toString))]
    let s := (reach env tag st).2.filter (· != n.label)
    let p := (reach env tag pf).2.filter (· != n.label)
    outNodes := outNodes.push <| Json.mkObj [("label", n.label), ("statement", toJson s), ("proof", toJson p)]
  IO.FS.writeFile "blueprint/tools/.lean_info.json"
    (Json.mkObj [("nodes", Json.arr outNodes), ("decls", Json.arr outDecls)]).pretty
  IO.println s!"checked {outDecls.size} Lean declarations in {nodes.size} nodes"
  return 0
