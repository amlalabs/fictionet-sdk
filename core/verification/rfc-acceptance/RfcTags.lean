import Lean

/-! # The tags `#stack_shape_report` reads

A tag says why a part of a reading is what it is, with the RFC's words and
a theorem that the part can fail. `RfcAcceptance.lean` (`#stack_shape_report`)
reads them; this module only stores them, so a spec can import it without
importing the checker. The rule of thumb: a tag that comes with a witness
sits on the witness theorem and names what it is about (the theorem is
declared last, so every name it gives resolves); a tag with no witness sits
on the thing itself, written where the thing is or later with
`attribute [tag …] name`.

* `@[rfc_discard P C₁ C₂ …] theorem w : … ¬ …` (C5). `P` is the predicate
  that lets the events `Cᵢ` (constructors of a reading's event type) take an
  input and give nothing up or down; its docstring holds the RFC's
  permission under an `RFC text (verbatim):` line, which
  `cargo xtask rfc-quotes` checks. `w` is the negative witness: a theorem
  whose conclusion is a negation and that names `P` or a `Cᵢ` (the spec
  refuses the discard of an input the RFC says must be processed).
* `@[rfc_trigger timer C₁ …] theorem w` and `@[rfc_trigger drain C₁ …]
  theorem w` (C7). The events `Cᵢ` take nothing from either neighbour (an
  `Own` event, the kind `Rfc.Recoverable` may finish a log with) and are
  justified by a timer (the RFC's deadline in the state) or by draining what
  a triggered event put in the state (an owed frame, a pending report). `w`
  is the negative witness: a negation naming a `Cᵢ` (the event refused in a
  state with nothing due, or nothing owed).
* `@[rfc_no_deadline] def d` (C6). `d` is a reading's `Due` for a layer
  whose RFCs set it no deadline; its docstring quotes the RFC text that says
  so (`RFC text (verbatim):`).
* Fields of a reading's configuration (`Choices`, `HostConfig`,
  `LocalConfig`, `EndpointConfig`, the readings' facts) (class E):
  - `attribute [rfc_must v] S.f`: the RFC allows only the value `v`;
  - `attribute [rfc_from_config] S.f`: the value comes from the Rust
    constructor's configuration, a binder of the top theorem, never a
    literal;
  - `@[rfc_optional S.f₁ …] theorem w`: the RFC makes the choice optional;
    each field's docstring quotes the RFC under `RFC text (verbatim):`, and
    `w` states that the Rust implements the branch the reading chooses.
-/

open Lean Elab

namespace RfcTags

/-- What a tag says. -/
inductive Kind where
  /-- C5: a discard, with its permission and negative witness. -/
  | discard
  /-- C7: an event of this side alone, justified by a timer. -/
  | timer
  /-- C7: an event of this side alone, draining what a triggered event left. -/
  | drain
  /-- C6: a reading's `Due` with no deadline, by the RFC. -/
  | noDeadline
  /-- E: an optional choice of the RFC, with the consistency witness. -/
  | optional
  /-- E: only the RFC's MUST value. -/
  | must
  /-- E: the value comes from the constructor's configuration. -/
  | fromConfig
  deriving Inhabited, BEq, Repr

/-- One tag: its kind, the declaration it sits on, the names it is about,
and for `rfc_must` the value the RFC requires. -/
structure Tag where
  kind : Kind
  decl : Name
  about : Array Name := #[]
  value : Option Expr := none
  deriving Inhabited

initialize tagsExt : SimplePersistentEnvExtension Tag (Array Tag) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun as => as.flatten }

/-- Every tag in the environment. -/
def tags (env : Environment) : Array Tag := tagsExt.getState env

/-- The tags of one kind. -/
def tagsOf (env : Environment) (k : Kind) : Array Tag := (tags env).filter (·.kind == k)

syntax (name := rfc_discard) "rfc_discard" (ppSpace ident)+ : attr
syntax (name := rfc_trigger) "rfc_trigger " (&"timer" <|> &"drain") (ppSpace ident)+ : attr
syntax (name := rfc_no_deadline) "rfc_no_deadline" : attr
syntax (name := rfc_optional) "rfc_optional" (ppSpace ident)+ : attr
syntax (name := rfc_must) "rfc_must " term:max : attr
syntax (name := rfc_from_config) "rfc_from_config" : attr

/-- Resolves the names a tag gives. -/
def resolve (ids : Array Syntax) : CoreM (Array Name) :=
  ids.mapM fun id => realizeGlobalConstNoOverloadWithInfo id

/-- The tag is on a theorem: the witness. -/
def onTheorem (attr decl : Name) : CoreM Unit := do
  unless (← getEnv).find? decl matches some (.thmInfo _) do
    throwError "@[{attr}] goes on the witness theorem, and {decl} is not a theorem"

/-- The text of the first atom (or identifier) in `stx`, depth first. -/
partial def firstAtom (stx : Syntax) : Option String :=
  match stx with
  | .atom _ v => some v
  | .ident _ raw _ _ => some raw.toString
  | .node _ _ args => args.findSome? firstAtom
  | _ => none

/-- Adds a tag. -/
def add (t : Tag) : CoreM Unit := modifyEnv (tagsExt.addEntry · t)

initialize registerBuiltinAttribute {
  name := `rfc_discard
  descr := "C5: a discard predicate and the events it lets take an input and give nothing, on the negative witness"
  applicationTime := .afterTypeChecking
  add := fun decl stx _ => do
    let `(attr| rfc_discard $ids*) := stx | throwUnsupportedSyntax
    onTheorem `rfc_discard decl
    let names ← resolve (ids.map (·.raw))
    unless names.size ≥ 2 do
      throwError "@[rfc_discard P C₁ …] names the discard predicate and at least one event constructor"
    add { kind := .discard, decl, about := names } }

initialize registerBuiltinAttribute {
  name := `rfc_trigger
  descr := "C7: the events of this side alone a timer or a drain justifies, on the negative witness"
  applicationTime := .afterTypeChecking
  add := fun decl stx _ => do
    onTheorem `rfc_trigger decl
    -- The kind is the first atom under the `timer`/`drain` choice: the
    -- choice may wrap the keyword in a node, so `stx[1]` itself need not be
    -- the atom.
    let kind ← match firstAtom stx[1] with
      | some "timer" => pure Kind.timer
      | some "drain" => pure Kind.drain
      | _ => throwError "@[rfc_trigger] takes `timer` or `drain`, then the event constructors"
    let names ← resolve stx[2].getArgs
    add { kind, decl, about := names } }

initialize registerBuiltinAttribute {
  name := `rfc_no_deadline
  descr := "C6: a reading's Due for a layer whose RFCs set no deadline"
  add := fun decl _ _ => add { kind := .noDeadline, decl } }

initialize registerBuiltinAttribute {
  name := `rfc_optional
  descr := "E: configuration fields the RFC makes optional, on the consistency witness"
  applicationTime := .afterTypeChecking
  add := fun decl stx _ => do
    onTheorem `rfc_optional decl
    add { kind := .optional, decl, about := ← resolve stx[1].getArgs } }

initialize registerBuiltinAttribute {
  name := `rfc_must
  descr := "E: a configuration field that takes only the RFC's MUST value"
  add := fun decl stx _ => do
    let some info := (← getEnv).find? decl | throwError "{decl} is not declared"
    let run : Term.TermElabM Expr := Meta.forallTelescope info.type fun _ ty => do
      let v ← Term.elabTermEnsuringType stx[1] ty
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars v
    let value ← run.run'.run'
    if value.hasFVar || value.hasMVar then
      throwError "@[rfc_must v]: v must be a closed value"
    add { kind := .must, decl, value := some value } }

initialize registerBuiltinAttribute {
  name := `rfc_from_config
  descr := "E: a configuration field whose value comes from the constructor's configuration"
  add := fun decl _ _ => add { kind := .fromConfig, decl } }

end RfcTags
