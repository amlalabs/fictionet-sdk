import IpRustEngine
import Entropy

/-! # How far one call moves the delivery serial and the identification stream

Rust-side facts only: no spec, no step theorem. Every call into the engine
(`step` with any message, `take_received`, `take_transmitted`, `emit_icmp`)
that returns moves `next_serial` by at most one and the identification
stream (`EntropyProofs.view s.ids`) by at most 32 octets. Only
`receive::deliver` writes `next_serial`, and only `skip_ids` (from
`take_id` and `commit_fragments6`) moves the stream; every other function is
a frame for both.

**The judgment.** `OkThen m P`: when `m` returns `ok z`, `P z` holds. A
failure or a divergence proves nothing about the state, so they satisfy it.
It is partial correctness for the Rust effects with failure allowed
(`okThen_iff`, the `DWLP` of `okWP`), so it is admissible and the loops,
translated as `partial_fixpoint`, are proved by fixpoint induction.

**The lemmas.** `pc.f` is the fact for the translated function `f`: one for
every function on the way from the four calls that hands back the engine
(or its fields), and for the values the stream bound needs (`fresh_id`,
`fresh_id6` and `encode_icmp` take at most eight draws; `head_of` keeps the
count it is given). `pc_go` proves each from the translated body and the
lemmas of its callees. Two places need more than a frame: a received IPv4
datagram may go to `whole4` twice, and the second only after the first
delivered nothing (`flagCost`: a refused delivery changes nothing); the IPv6
walk delivers only on the step that ends it (`doneCost`).

**The run.** `limits_of_run`: from `Ip::new` (serial and stream at zero),
after any run of `n` calls with `n + 1 < 2 ^ 64`, the engine is inside
`Limits`. `ids_room_of_run` is the stream clause, for `32 * (n + 1)` octets
of keystream. -/

open Aeneas Aeneas.Std Result
open Aeneas.Data.Coinductive
open fictionet_engine_ip
open Lean.Order

set_option linter.dupNamespace false
set_option maxHeartbeats 1000000

namespace IpRust

namespace RunLimits

section Judgment

unseal Result

/-- The weakest precondition of the Rust effects that lets a call fail. -/
@[reducible]
def okWP : EffectWP RustEffect where
  State := Unit
  wp effect _ _ :=
    match effect with
    | .fail _ => True

instance : EffectWP.Monotonic okWP where
  wp_monotonic := by
    intro effect _ _ _ _ _
    cases effect
    trivial

instance : EffectWP.Conjunctive okWP where
  wp_conj := by
    intro effect _ _ _ _
    cases effect
    trivial

/-- When `m` returns, its value meets `P`. -/
@[irreducible]
def OkThen {α : Type} (m : Result α) (P : α → Prop) : Prop :=
  ∀ z, m = ok z → P z

theorem okThen_def {α : Type} {m : Result α} {P : α → Prop} :
    OkThen m P ↔ ∀ z, m = ok z → P z := by
  unfold OkThen
  exact Iff.rfl

theorem okThen_iff {α : Type} (m : Result α) (P : α → Prop) :
    DWLP okWP m (fun v _ => P v) () ↔ OkThen m P := by
  rw [okThen_def]
  constructor
  · intro h z hz
    subst hz
    exact DWLP.ret_iff.mp h
  · intro h
    cases m using ITree.cases with
    | ret value => exact DWLP.ret_iff.mpr (h value rfl)
    | div => exact DWLP.div
    | vis effect k =>
      apply DWLP.vis
      cases effect
      trivial

theorem OkThen.bind {α β : Type} {m : Result α} {k : α → Result β} {P : β → Prop}
    {Pm : α → Prop} (hm : OkThen m Pm) (hk : ∀ x, Pm x → OkThen (k x) P) :
    OkThen (Std.bind m k) P :=
  (okThen_iff _ _).mp
    (DWLP.bind ((okThen_iff _ _).mpr hm) fun v _ hv => (okThen_iff _ _).mpr (hk v hv))

theorem okThen_admissible {β : Type} (P : β → Prop) :
    admissible (fun m : Result β => OkThen m P) := by
  have e : (fun m : Result β => OkThen m P) = (fun m => DWLP okWP m (fun v _ => P v) ()) :=
    funext fun m => propext (okThen_iff m P).symm
  rw [e]
  exact DWLP.admissible okWP _ ()

end Judgment

@[dspec_admissible]
theorem okThen_func_admissible {α : Sort _} {β : Type} (arg : α) (P : β → Prop) :
    admissible (fun f : α → Result β => OkThen (f arg) P) :=
  admissible_apply (fun _ m => OkThen m P) arg (okThen_admissible P)

theorem OkThen.ok {α : Type} {x : α} {P : α → Prop} (h : P x) : OkThen (Result.ok x) P := by
  rw [okThen_def]
  intro z hz
  rw [Result.ok.injEq] at hz
  exact hz ▸ h

theorem OkThen.mono {α : Type} {m : Result α} {P Q : α → Prop} (h : OkThen m P)
    (hPQ : ∀ x, P x → Q x) : OkThen m Q := by
  rw [okThen_def] at h ⊢
  exact fun z hz => hPQ z (h z hz)

theorem OkThen.true {α : Type} (m : Result α) : OkThen m (fun _ => True) := by
  rw [okThen_def]
  exact fun _ _ => trivial

/-! ## The bound on a state change -/

/-- `s'` is `s` with the delivery serial moved up by at most `a` and the
identification stream by at most `b` octets. -/
def Moves {B : Type} {Q S F H : Usize} (a b : Nat) (s s' : engine.Ip B Q S F H) : Prop :=
  s'.next_serial.val ≤ s.next_serial.val + a ∧
    (EntropyProofs.view s'.ids).pos ≤ (EntropyProofs.view s.ids).pos + b

/-- `Moves` for a loop that hands back the engine's fields as a tuple: the
fifth is the stream, the sixteenth the delivery serial. -/
def MovesT {B : Type} {Q S F H : Usize}
    {α1 α2 α3 α4 α6 α7 α8 α9 α10 α11 α12 α13 α14 α15 ρ : Type}
    (a b : Nat) (s : engine.Ip B Q S F H)
    (t : α1 × α2 × α3 × α4 × fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20 ×
      α6 × α7 × α8 × α9 × α10 × α11 × α12 × α13 × α14 × α15 × U64 × ρ) : Prop :=
  t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.val ≤ s.next_serial.val + a ∧
    (EntropyProofs.view t.2.2.2.2.1).pos ≤ (EntropyProofs.view s.ids).pos + b

/-- `ID_DRAWS`, the draws `fresh_id` and `fresh_id6` make before they search. -/
theorem id_draws_val : send.ID_DRAWS.val = 8 := by
  unfold send.ID_DRAWS
  rfl

/-- What a step of the IPv6 walk may spend of the serial: one when it ends
the walk (it may deliver), none when it hands back a packet to walk again. -/
def doneCost {B : Type} {S : Usize} : receive6.Next6 B S → Nat
  | .Done => 1
  | .Again .. => 0

theorem doneCost_done {B : Type} {S : Usize} : doneCost (B := B) (S := S) .Done = 1 := rfl

theorem doneCost_again {B : Type} {S : Usize} (p : B) (a : receive6.Walking)
    (r : receive6.Released S) : doneCost (.Again p a r) = 0 := rfl

/-- What a call that reports whether it delivered may spend of the serial:
one when it did, none when it did not (a delivery that does not fit changes
nothing). -/
def flagCost : Bool → Nat
  | true => 1
  | false => 0

theorem flagCost_le (b : Bool) : flagCost b ≤ 1 := by
  cases b <;> simp [flagCost]

theorem flagCost_true : flagCost true = 1 := rfl

theorem flagCost_false : flagCost false = 0 := rfl

/-! ## The tactic

`pc_call` closes `OkThen (f ..) ?P` with the lemma `pc.f` proved below for
`f`. `pc_go` walks a translated body: a bind is split at its first call (with
the call's lemma, or with no fact when the call has none), tuples are taken
apart, `if` and `match` are split, and a returned value is checked by `omega`
(or `scalar_tac`) from the facts gathered on the way. -/

open Lean Meta Elab Tactic in
elab "pc_call" : tactic => withMainContext do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  if let .const c _ := ty.appFn!.appArg!.getAppFn then
    let n := `IpRust.RunLimits.pc ++ c.replacePrefix `fictionet_engine_ip .anonymous
    if (← getEnv).contains n then
      replaceMainGoal (← g.apply (← mkConstWithFreshMVarLevels n))
      return
    throwError "pc_call: no lemma {n}"
  -- A loop's own call, under its fixpoint induction: the hypothesis `ih`.
  let some ih := (← getLCtx).findFromUserName? `ih | throwError "pc_call: no lemma, no ih"
  replaceMainGoal (← g.apply ih.toExpr)

open Lean Meta in
/-- Take apart a local of a product type, all the way down its right spine. -/
partial def splitProd (g : MVarId) (x : FVarId) : MetaM MVarId := g.withContext do
  let ty := (← instantiateMVars (← x.getType)).cleanupAnnotations
  if ty.isAppOfArity ``Prod 2 then
    let subs ← g.cases x
    let some sub := subs[0]? | throwError "splitProd: no case"
    let some snd := sub.fields[1]? | throwError "splitProd: no field"
    splitProd sub.mvarId snd.fvarId!
  else
    return g

open Lean Meta Elab Tactic in
/-- Introduce a call's value and its fact, taking a tuple value apart. -/
elab "pc_intro" : tactic => withMainContext do
  let g ← getMainGoal
  let (x, g) ← g.intro1
  let (_, g) ← g.intro1
  replaceMainGoal [← splitProd g x]

open Lean Meta in
/-- The first `match` on the spine of a program: the program itself, or the
first computation of a bind. -/
partial def spineMatch (e : Expr) : MetaM (Option Expr) := do
  let e := e.cleanupAnnotations
  if let .const f _ := e.getAppFn then
    if (← getMatcherInfo? f).isSome then return some e
    if f == ``Aeneas.Std.uncurry && e.getAppNumArgs == 5 then return some e
  if e.isAppOfArity ``Aeneas.Std.bind 4 then
    return ← spineMatch e.appFn!.appArg!
  return none

open Lean Meta Elab Tactic in
/-- Reduce the first `match` on the program's spine when its discriminants are
constructors; else case on its first discriminant that is not one. The
translated crate is a module, so its matchers have no equations for `split`
or `simp` to use; this works from the matcher's definition instead. -/
elab "pc_match" : tactic => withMainContext do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  unless ty.isAppOfArity ``OkThen 3 do throwError "pc_match: not an OkThen goal"
  let some e ← spineMatch ty.appFn!.appArg! | throwError "pc_match: no match"
  if e.isAppOf ``Aeneas.Std.uncurry then
    let x := e.appArg!
    unless x.isFVar do throwError "pc_match: uncurry of a value that is not a local"
    replaceMainGoal [← splitProd g x.fvarId!]
    return
  match ← reduceMatcher? e with
  | .reduced e' =>
    let ty' := ty.replace fun x => if x == e then some e' else none
    replaceMainGoal [← g.replaceTargetDefEq ty']
  | _ =>
    let .const f _ := e.getAppFn | throwError "pc_match: no matcher"
    let some info ← getMatcherInfo? f | throwError "pc_match: no matcher"
    let args := e.getAppArgs
    for i in [info.getFirstDiscrPos : info.getFirstDiscrPos + info.numDiscrs] do
      let d := args[i]!
      if d.isFVar then
        let ty := (← instantiateMVars (← d.fvarId!.getType)).cleanupAnnotations
        if ty.isAppOfArity ``Prod 2 then
          replaceMainGoal [← splitProd g d.fvarId!]
        else
          let subs ← g.cases d.fvarId!
          replaceMainGoal (subs.map (·.mvarId)).toList
        return
      unless d.getAppFn.isConst && (← isConstructorApp d) do
        let (fvars, g') ← g.generalize #[{ expr := d, hName? := `h }]
        let subs ← g'.cases fvars[0]!
        replaceMainGoal (subs.map (·.mvarId)).toList
        return
      for a in d.getAppArgs do
        if a.isFVar then
          let aty := (← whnfR (← instantiateMVars (← a.fvarId!.getType))).cleanupAnnotations
          if let .const n _ := aty.getAppFn then
            if (← isInductive n) && !(← isProp aty) &&
                (n == ``Prod || !isStructure (← getEnv) n) then
              let subs ← g.cases a.fvarId!
              replaceMainGoal (subs.map (·.mvarId)).toList
              return
    throwError "pc_match: nothing to case on"

open Lean in
/-- The closed `flagCost b` terms in `e`. -/
partial def flagTerms (e : Expr) (acc : Array Expr) : Array Expr :=
  let acc := if e.isAppOfArity ``flagCost 1 && !e.hasLooseBVars && !acc.contains e
    then acc.push e else acc
  match e with
  | .app f a => flagTerms a (flagTerms f acc)
  | .lam _ t b _ | .forallE _ t b _ => flagTerms b (flagTerms t acc)
  | .letE _ t v b _ => flagTerms b (flagTerms v (flagTerms t acc))
  | .mdata _ b | .proj _ _ b => flagTerms b acc
  | _ => acc

open Lean Meta Elab Tactic in
/-- For each `flagCost b` in the goal or a hypothesis, add `flagCost b ≤ 1`. -/
elab "pc_flags" : tactic => withMainContext do
  let mut ts := flagTerms (← instantiateMVars (← getMainTarget)) #[]
  for d in ← getLCtx do
    unless d.isImplementationDetail do ts := flagTerms (← instantiateMVars d.type) ts
  let mut g ← getMainGoal
  for t in ts do
    let pf ← mkAppM ``flagCost_le #[t.appArg!]
    let (_, g') ← (← g.assert `hflag (← inferType pf) pf).intro1P
    g := g'
  replaceMainGoal [g]

macro "pc_leaf" : tactic =>
  `(tactic| first
    | assumption
    | ((try simp only [Moves, MovesT, doneCost_done, doneCost_again, flagCost_true, flagCost_false, EntropyProofs.view, id_draws_val, ge_iff_le, gt_iff_lt, UScalar.lt_equiv, UScalar.le_equiv, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none] at *) <;>
        first | omega | scalar_tac |
          (pc_flags; (try simp only [Bool.not_eq_true] at *); subst_vars;
            (try simp only [flagCost_true, flagCost_false] at *); omega)))

open Lean Meta in
/-- The program of an `OkThen` goal, when it is a bind whose first computation
is a call (not an `if` or a `match`, which `split` and `pc_match` take). -/
def bindOfCall (ty : Expr) : MetaM Bool := do
  unless ty.isAppOfArity ``OkThen 3 do return false
  let m := ty.appFn!.appArg!.cleanupAnnotations
  unless m.isAppOfArity ``Aeneas.Std.bind 4 do return false
  let first := m.appFn!.appArg!.cleanupAnnotations
  if first.isAppOf ``ite || first.isAppOf ``dite then return false
  if let .const f _ := first.getAppFn then
    if (← getMatcherInfo? f).isSome then return false
  return true

open Lean Meta Elab Tactic in
/-- Split a bind at its first call. -/
elab "pc_bind" : tactic => withMainContext do
  let g ← getMainGoal
  unless ← bindOfCall (← instantiateMVars (← g.getType)) do throwError "pc_bind: not a bind"
  let gs ← withReducible <| g.apply (← mkConstWithFreshMVarLevels ``OkThen.bind)
  replaceMainGoal gs

open Lean Meta Elab Tactic in
/-- Weaken the goal to the fact of the call it ends in. -/
elab "pc_mono" : tactic => withMainContext do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  unless ty.isAppOfArity ``OkThen 3 do throwError "pc_mono: not an OkThen goal"
  let m := ty.appFn!.appArg!.cleanupAnnotations
  if m.isAppOfArity ``Aeneas.Std.bind 4 || m.isAppOf ``Result.ok then throwError "pc_mono: not a call"
  let gs ← withReducible <| g.apply (← mkConstWithFreshMVarLevels ``OkThen.mono)
  replaceMainGoal gs

macro "pc_go" : tactic => `(tactic| repeat' (first
  | (refine OkThen.ok ?_; pc_leaf)
  | (simp only [bind_ok, bind_tc_ok, bind_tc_eq, Std.bind_assoc, uncurry_apply_pair])
  | (pc_bind; (first | pc_call | exact OkThen.true _); pc_intro)
  | (pc_mono; pc_call; pc_intro; pc_leaf)
  | pc_match
  | split))


theorem pc.HAdd.hAdd {ty : UScalarTy} (x y : UScalar ty) :
    OkThen (x + y) (fun z => z.val = x.val + y.val) := by
  rw [okThen_def]
  intro z hz
  have h := UScalar.add_equiv x y
  rw [hz] at h
  simp only [Result.match.ok] at h
  exact h.2.1

variable {B Draft : Type} {Q S F H : Usize}

theorem pc.engine.Ip.stamp_id (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (key : engine.Key) :
    OkThen (fictionet_engine_ip.engine.Ip.stamp_id bufferBufferInst self key) (fun s' => Moves 0 0 self s') := by
  unfold fictionet_engine_ip.engine.Ip.stamp_id
  pc_go

theorem pc.engine.Ip.hand_up (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (o : engine.Output B) :
    OkThen (fictionet_engine_ip.engine.Ip.hand_up bufferBufferInst self o) (fun r => Moves 0 0 self r.2) := by
  unfold fictionet_engine_ip.engine.Ip.hand_up
  pc_go


/-! ## The stream

A draw moves a ChaCha20 stream on by at most its length. `next_byte` moves
the position by one, or, from a state whose block is used up, to the first
octet of the next block, which is never further on. -/

theorem pc.fictionet_core.entropy.Stream.next_block {G : Type}
    (inst : fictionet_core.entropy.Generator G) (self : fictionet_core.entropy.Stream G) :
    OkThen (_root_.fictionet_core.entropy.Stream.next_block inst self)
      (fun m => m.counter.val = self.counter.val + 1 ∧ m.used.val = 0) := by
  unfold _root_.fictionet_core.entropy.Stream.next_block
  pc_go

theorem pc.fictionet_core.entropy.Stream.next_byte {G : Type}
    (inst : fictionet_core.entropy.Generator G) (self : fictionet_core.entropy.Stream G) :
    OkThen (_root_.fictionet_core.entropy.Stream.next_byte inst self)
      (fun r => (EntropyProofs.view r.2).pos ≤ (EntropyProofs.view self).pos + 1) := by
  unfold _root_.fictionet_core.entropy.Stream.next_byte
  pc_go

theorem pc.fictionet_core.entropy.Stream.random_u32 {G : Type}
    (inst : fictionet_core.entropy.Generator G) (self : fictionet_core.entropy.Stream G) :
    OkThen (_root_.fictionet_core.entropy.Stream.random_u32 inst self)
      (fun r => (EntropyProofs.view r.2).pos ≤ (EntropyProofs.view self).pos + 4) := by
  unfold _root_.fictionet_core.entropy.Stream.random_u32
  pc_go

/-! ## Frames -/

theorem pc.send.redraw_loop (taken : Array U64 1024#usize) :
    ∀ (ids : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20) (draws : U32) (id : U16),
      OkThen (fictionet_engine_ip.send.redraw_loop ids taken draws id) (fun t => t.2.1.val ≤ max 8 draws.val) := by
  dspec_induction fictionet_engine_ip.send.redraw_loop
  intro f ih ids draws id
  simp only
  pc_go

theorem pc.send.redraw (ids : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20) (taken : Array U64 1024#usize) (first : U16) :
    OkThen (fictionet_engine_ip.send.redraw ids taken first) (fun r => r.1.draws.val ≤ 8) := by
  unfold fictionet_engine_ip.send.redraw
  pc_go

theorem pc.send.Ip.fresh_id (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (source : U32) (destination : U32) (protocol : U8) :
    OkThen (fictionet_engine_ip.send.Ip.fresh_id bufferBufferInst self source destination protocol) (fun o => (o.map fun p => p.2.val).getD 0 ≤ 8) := by
  unfold fictionet_engine_ip.send.Ip.fresh_id
  pc_go

theorem pc.send6.Ip.fresh_id6_loop (i : U64) (i1 : U64) (i2 : U8) (i3 : U8) (s : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20) (i4 : U64) (i5 : U64) (q : fictionet_core.queue.Queue engine.Pending Q) (qo : fictionet_core.queue.Queue (engine.Output B) Q) (q1 : fictionet_core.queue.Queue (engine.Frame B) Q) (d : fictionet_core.deque.Deque (engine.IcmpOutgoing B) Q) (l : types.Links (engine.Delivery B) Q) (c : types.Chain) (a : Array U64 Q) (ac : Array U64 Q) (i6 : U64) (ih0 : U64) (ap : Array (Option (engine.Delivery B)) Q) (l1 : types.Links (engine.Reassembly B) S) (c1 : types.Chain) (l2 : types.Links (engine.Fragment B) F) (d1 : fictionet_core.deque.Deque engine.Recent H) (iu : engine.IdStamps H) (d2 : fictionet_core.deque.Deque (engine.Sent B) H) (r : types.Rows engine.PathMtu H) (r1 : types.Rows engine.Route H) (r2 : types.Rows fictionet_core.net.header.Address H) (c2 : config.Config) (source : U128) (destination : U128) :
    ∀ (ids : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20) (draws : U32) (id : U32),
      OkThen (fictionet_engine_ip.send6.Ip.fresh_id6_loop i i1 i2 i3 s i4 i5 q qo q1 d l c a ac i6 ih0 ap l1 c1 l2 d1 iu d2 r r1 r2 c2 source destination ids draws id) (fun o => (o.map fun p => p.2.val).getD 0 ≤ max 8 draws.val) := by
  dspec_induction fictionet_engine_ip.send6.Ip.fresh_id6_loop
  intro f ih ids draws id
  simp only
  pc_go

theorem pc.send6.Ip.fresh_id6 (self : engine.Ip B Q S F H) (source : U128) (destination : U128) :
    OkThen (fictionet_engine_ip.send6.Ip.fresh_id6 self source destination) (fun o => (o.map fun p => p.2.val).getD 0 ≤ 8) := by
  unfold fictionet_engine_ip.send6.Ip.fresh_id6
  pc_go

theorem pc.send.Ip.head_of (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (r : engine.Send B) (id : U16) (draws : U32) :
    OkThen (fictionet_engine_ip.send.Ip.head_of bufferBufferInst self r id draws) (fun h => h.draws.val = draws.val) := by
  unfold fictionet_engine_ip.send.Ip.head_of
  pc_go

theorem pc.send.Ip.encode_icmp (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (o : engine.IcmpOutgoing B) :
    OkThen (fictionet_engine_ip.send.Ip.encode_icmp bufferBufferInst self o) (fun o => (o.map fun e => e.1.draws.val).getD 0 ≤ 8) := by
  unfold fictionet_engine_ip.send.Ip.encode_icmp
  pc_go

theorem pc.send.Ip.encode_first (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) :
    OkThen (fictionet_engine_ip.send.Ip.encode_first bufferBufferInst self) (fun o => (o.map fun e => e.1.draws.val).getD 0 ≤ 8) := by
  unfold fictionet_engine_ip.send.Ip.encode_first
  pc_go

theorem pc.engine.Ip.clear_probes_loop (bufferBufferInst : buffer.Buffer B Draft) (r : engine.Route) :
    ∀ (self : engine.Ip B Q S F H) (i : Usize),
      OkThen (fictionet_engine_ip.engine.Ip.clear_probes_loop bufferBufferInst self r i) (fun t => MovesT 0 0 self t) := by
  dspec_induction fictionet_engine_ip.engine.Ip.clear_probes_loop
  intro f ih self i
  simp only
  pc_go

theorem pc.engine.Ip.clear_probes (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (r : engine.Route) :
    OkThen (fictionet_engine_ip.engine.Ip.clear_probes bufferBufferInst self r) (fun s' => Moves 0 0 self s') := by
  unfold fictionet_engine_ip.engine.Ip.clear_probes
  pc_go

theorem pc.engine.Ip.move_route (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) («at» : Usize) (r : engine.Route) (gateway : fictionet_core.net.header.Address) :
    OkThen (fictionet_engine_ip.engine.Ip.move_route bufferBufferInst self «at» r gateway) (fun s' => Moves 0 0 self s') := by
  unfold fictionet_engine_ip.engine.Ip.move_route
  pc_go

theorem pc.engine.Ip.reroute_loop (bufferBufferInst : buffer.Buffer B Draft) (old : fictionet_core.net.header.Address) (new : fictionet_core.net.header.Address) :
    ∀ (self : engine.Ip B Q S F H) (i : Usize),
      OkThen (fictionet_engine_ip.engine.Ip.reroute_loop bufferBufferInst self old new i) (fun t => MovesT 0 0 self t) := by
  dspec_induction fictionet_engine_ip.engine.Ip.reroute_loop
  intro f ih self i
  simp only
  pc_go

theorem pc.engine.Ip.reroute (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (old : fictionet_core.net.header.Address) (new : fictionet_core.net.header.Address) :
    OkThen (fictionet_engine_ip.engine.Ip.reroute bufferBufferInst self old new) (fun s' => Moves 0 0 self s') := by
  unfold fictionet_engine_ip.engine.Ip.reroute
  pc_go

theorem pc.engine.Ip.release_storage (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (charge : U64) :
    OkThen (fictionet_engine_ip.engine.Ip.release_storage bufferBufferInst self charge) (fun s' => Moves 0 0 self s') := by
  unfold fictionet_engine_ip.engine.Ip.release_storage
  pc_go

theorem pc.engine.Ip.unfail_loop (bufferBufferInst : buffer.Buffer B Draft) (g : fictionet_core.net.header.Address) :
    ∀ (self : engine.Ip B Q S F H) (i : Usize),
      OkThen (fictionet_engine_ip.engine.Ip.unfail_loop bufferBufferInst self g i) (fun t => MovesT 0 0 self t) := by
  dspec_induction fictionet_engine_ip.engine.Ip.unfail_loop
  intro f ih self i
  simp only
  pc_go

theorem pc.engine.Ip.unfail (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (g : fictionet_core.net.header.Address) :
    OkThen (fictionet_engine_ip.engine.Ip.unfail bufferBufferInst self g) (fun s' => Moves 0 0 self s') := by
  unfold fictionet_engine_ip.engine.Ip.unfail
  pc_go

theorem pc.engine.Ip.gateway_failed (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (g : fictionet_core.net.header.Address) :
    OkThen (fictionet_engine_ip.engine.Ip.gateway_failed bufferBufferInst self g) (fun r => Moves 0 0 self r.2) := by
  unfold fictionet_engine_ip.engine.Ip.gateway_failed
  pc_go

theorem pc.engine.Ip.advise (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (positive : Bool) («local» : fictionet_core.net.header.Address) (remote : fictionet_core.net.header.Address) (tos : U8) :
    OkThen (fictionet_engine_ip.engine.Ip.advise bufferBufferInst self positive «local» remote tos) (fun r => Moves 0 0 self r.2) := by
  unfold fictionet_engine_ip.engine.Ip.advise
  pc_go

theorem pc.engine.Ip.announce_aging_loop (bufferBufferInst : buffer.Buffer B Draft) (old : U64) (now : U64) :
    ∀ (self : engine.Ip B Q S F H) (i : Usize),
      OkThen (fictionet_engine_ip.engine.Ip.announce_aging_loop bufferBufferInst self old now i) (fun t => MovesT 0 0 self t) := by
  dspec_induction fictionet_engine_ip.engine.Ip.announce_aging_loop
  intro f ih self i
  simp only
  pc_go

theorem pc.engine.Ip.announce_aging (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (old : U64) (now : U64) :
    OkThen (fictionet_engine_ip.engine.Ip.announce_aging bufferBufferInst self old now) (fun s' => Moves 0 0 self s') := by
  unfold fictionet_engine_ip.engine.Ip.announce_aging
  pc_go

theorem pc.reassembly.Ip.free_slot (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (row : Usize) :
    OkThen (fictionet_engine_ip.reassembly.Ip.free_slot bufferBufferInst self row) (fun s' => Moves 0 0 self s') := by
  unfold fictionet_engine_ip.reassembly.Ip.free_slot
  pc_go

theorem pc.engine.Ip.emit_freeing (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (o : engine.Output B) (release : Usize) :
    OkThen (fictionet_engine_ip.engine.Ip.emit_freeing bufferBufferInst self o release) (fun r => Moves 0 0 self r.2) := by
  unfold fictionet_engine_ip.engine.Ip.emit_freeing
  pc_go

theorem pc.engine.Ip.emit (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (o : engine.Output B) :
    OkThen (fictionet_engine_ip.engine.Ip.emit bufferBufferInst self o) (fun r => Moves 0 0 self r.2) := by
  unfold fictionet_engine_ip.engine.Ip.emit
  pc_go

theorem pc.engine.Ip.error_action (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (r : engine.Report B) (quote : engine.Quote) :
    OkThen (fictionet_engine_ip.engine.Ip.error_action bufferBufferInst self r quote) (fun s' => Moves 0 0 self s') := by
  unfold fictionet_engine_ip.engine.Ip.error_action
  pc_go

theorem pc.engine.Ip.expire_recent_loop (bufferBufferInst : buffer.Buffer B Draft) (now : U64) :
    ∀ (self : engine.Ip B Q S F H),
      OkThen (fictionet_engine_ip.engine.Ip.expire_recent_loop bufferBufferInst self now) (fun s' => Moves 0 0 self s') := by
  dspec_induction fictionet_engine_ip.engine.Ip.expire_recent_loop
  intro f ih self
  simp only
  pc_go

theorem pc.engine.Ip.expire_recent (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (now : U64) :
    OkThen (fictionet_engine_ip.engine.Ip.expire_recent bufferBufferInst self now) (fun s' => Moves 0 0 self s') := by
  unfold fictionet_engine_ip.engine.Ip.expire_recent
  pc_go

theorem pc.engine.Ip.expire_sent_loop (bufferBufferInst : buffer.Buffer B Draft) (now : U64) :
    ∀ (self : engine.Ip B Q S F H),
      OkThen (fictionet_engine_ip.engine.Ip.expire_sent_loop bufferBufferInst self now) (fun s' => Moves 0 0 self s') := by
  dspec_induction fictionet_engine_ip.engine.Ip.expire_sent_loop
  intro f ih self
  simp only
  pc_go

theorem pc.engine.Ip.expire_sent (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (now : U64) :
    OkThen (fictionet_engine_ip.engine.Ip.expire_sent bufferBufferInst self now) (fun s' => Moves 0 0 self s') := by
  unfold fictionet_engine_ip.engine.Ip.expire_sent
  pc_go

theorem pc.engine.Ip.expire_slot (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (row : Usize) (reports : engine.Reports) :
    OkThen (fictionet_engine_ip.engine.Ip.expire_slot bufferBufferInst self row reports) (fun s' => Moves 0 0 self s') := by
  unfold fictionet_engine_ip.engine.Ip.expire_slot
  pc_go

theorem pc.engine.Ip.expire_slots_loop (bufferBufferInst : buffer.Buffer B Draft) (now : U64) (reports : engine.Reports) (n : Usize) :
    ∀ (self : engine.Ip B Q S F H) (row : Usize) (k : Usize),
      OkThen (fictionet_engine_ip.engine.Ip.expire_slots_loop bufferBufferInst self now reports row k n) (fun s' => Moves 0 0 self s') := by
  dspec_induction fictionet_engine_ip.engine.Ip.expire_slots_loop
  intro f ih self row k
  simp only
  pc_go

theorem pc.engine.Ip.expire_slots (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (now : U64) (reports : engine.Reports) :
    OkThen (fictionet_engine_ip.engine.Ip.expire_slots bufferBufferInst self now reports) (fun s' => Moves 0 0 self s') := by
  unfold fictionet_engine_ip.engine.Ip.expire_slots
  pc_go

theorem pc.engine.Ip.forget (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (row : Usize) :
    OkThen (fictionet_engine_ip.engine.Ip.forget bufferBufferInst self row) (fun s' => Moves 0 0 self s') := by
  unfold fictionet_engine_ip.engine.Ip.forget
  pc_go

theorem pc.engine.Ip.link_failure (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (failure : engine.LinkFailure) :
    OkThen (fictionet_engine_ip.engine.Ip.link_failure bufferBufferInst self failure) (fun r => Moves 0 0 self r.2) := by
  unfold fictionet_engine_ip.engine.Ip.link_failure
  pc_go

theorem pc.engine.Ip.max_sizes4 (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (source : U32) (destination : U32) (tos : U8) :
    OkThen (fictionet_engine_ip.engine.Ip.max_sizes4 bufferBufferInst self source destination tos) (fun r => Moves 0 0 self r.2) := by
  unfold fictionet_engine_ip.engine.Ip.max_sizes4
  pc_go

theorem pc.engine.Ip.max_sizes6 (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (source : U128) (destination : U128) (tos : U8) :
    OkThen (fictionet_engine_ip.engine.Ip.max_sizes6 bufferBufferInst self source destination tos) (fun r => Moves 0 0 self r.2) := by
  unfold fictionet_engine_ip.engine.Ip.max_sizes6
  pc_go

theorem pc.engine.Ip.raise_paths (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (source : fictionet_core.net.header.Address) (destination : fictionet_core.net.header.Address) (tos : U8) (mtu : U32) :
    OkThen (fictionet_engine_ip.engine.Ip.raise_paths bufferBufferInst self source destination tos mtu) (fun s' => Moves 0 0 self s') := by
  unfold fictionet_engine_ip.engine.Ip.raise_paths
  pc_go

theorem pc.engine.Ip.probe_succeeded (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (source : fictionet_core.net.header.Address) (destination : fictionet_core.net.header.Address) (tos : U8) (mtu : U32) :
    OkThen (fictionet_engine_ip.engine.Ip.probe_succeeded bufferBufferInst self source destination tos mtu) (fun r => Moves 0 0 self r.2) := by
  unfold fictionet_engine_ip.engine.Ip.probe_succeeded
  pc_go

theorem pc.engine.Ip.release (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (handle : engine.Handle) :
    OkThen (fictionet_engine_ip.engine.Ip.release bufferBufferInst self handle) (fun r => Moves 0 0 self r.2) := by
  unfold fictionet_engine_ip.engine.Ip.release
  pc_go

theorem pc.engine.Ip.set_hop_limit (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (value : U32) :
    OkThen (fictionet_engine_ip.engine.Ip.set_hop_limit bufferBufferInst self value) (fun r => Moves 0 0 self r.2) := by
  unfold fictionet_engine_ip.engine.Ip.set_hop_limit
  pc_go

theorem pc.engine.Ip.set_ttl (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (value : U32) :
    OkThen (fictionet_engine_ip.engine.Ip.set_ttl bufferBufferInst self value) (fun r => Moves 0 0 self r.2) := by
  unfold fictionet_engine_ip.engine.Ip.set_ttl
  pc_go

theorem pc.engine.Ip.source_for4 (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (remote : U32) (tos : U8) :
    OkThen (fictionet_engine_ip.engine.Ip.source_for4 bufferBufferInst self remote tos) (fun r => Moves 0 0 self r.2) := by
  unfold fictionet_engine_ip.engine.Ip.source_for4
  pc_go

theorem pc.engine.Ip.source_for6 (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (remote : U128) (tos : U8) :
    OkThen (fictionet_engine_ip.engine.Ip.source_for6 bufferBufferInst self remote tos) (fun r => Moves 0 0 self r.2) := by
  unfold fictionet_engine_ip.engine.Ip.source_for6
  pc_go

theorem pc.engine.Ip.tick (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (now : U64) :
    OkThen (fictionet_engine_ip.engine.Ip.tick bufferBufferInst self now) (fun r => Moves 0 0 self r.2) := by
  unfold fictionet_engine_ip.engine.Ip.tick
  pc_go

theorem pc.receive.Ip.deliver (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (d : engine.Delivery B) (release : Usize) :
    OkThen (fictionet_engine_ip.receive.Ip.deliver bufferBufferInst self d release) (fun r => Moves (flagCost r.1) 0 self r.2) := by
  unfold fictionet_engine_ip.receive.Ip.deliver
  pc_go

theorem pc.receive.Ip.transport_error (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (c : engine.Control B) (ipv6 : Bool) (release : Usize) :
    OkThen (fictionet_engine_ip.receive.Ip.transport_error bufferBufferInst self c ipv6 release) (fun r => Moves 0 0 self r.2) := by
  unfold fictionet_engine_ip.receive.Ip.transport_error
  pc_go

set_option maxHeartbeats 4000000 in
theorem pc.pmtu.Ip.too_big4 (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (c : engine.Control B) (release : Usize) :
    OkThen (fictionet_engine_ip.pmtu.Ip.too_big4 bufferBufferInst self c release) (fun r => Moves 0 0 self r.2) := by
  unfold fictionet_engine_ip.pmtu.Ip.too_big4
  pc_go

theorem pc.receive.Ip.outgoing (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (o : engine.IcmpOutgoing B) (release : Usize) :
    OkThen (fictionet_engine_ip.receive.Ip.outgoing bufferBufferInst self o release) (fun r => Moves 0 0 self r.2) := by
  unfold fictionet_engine_ip.receive.Ip.outgoing
  pc_go

theorem pc.receive.Ip.echo4 (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (c : engine.Control B) (release : Usize) :
    OkThen (fictionet_engine_ip.receive.Ip.echo4 bufferBufferInst self c release) (fun r => Moves 0 0 self r.2) := by
  unfold fictionet_engine_ip.receive.Ip.echo4
  pc_go

theorem pc.send.Ip.redirect_freeing_loop (bufferBufferInst : buffer.Buffer B Draft) (sender : fictionet_core.net.header.Address) (destination : fictionet_core.net.header.Address) (tos : Option U8) (gateway : fictionet_core.net.header.Address) :
    ∀ (self : engine.Ip B Q S F H) (i : Usize),
      OkThen (fictionet_engine_ip.send.Ip.redirect_freeing_loop bufferBufferInst self sender destination tos gateway i) (fun t => MovesT 0 0 self t) := by
  dspec_induction fictionet_engine_ip.send.Ip.redirect_freeing_loop
  intro f ih self i
  simp only
  pc_go

theorem pc.send.Ip.redirect_freeing (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (sender : fictionet_core.net.header.Address) (destination : fictionet_core.net.header.Address) (tos : Option U8) (gateway : fictionet_core.net.header.Address) (release : Usize) :
    OkThen (fictionet_engine_ip.send.Ip.redirect_freeing bufferBufferInst self sender destination tos gateway release) (fun r => Moves 0 0 self r.2) := by
  unfold fictionet_engine_ip.send.Ip.redirect_freeing
  pc_go

theorem pc.receive.Ip.redirect4 (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (c : engine.Control B) (release : Usize) :
    OkThen (fictionet_engine_ip.receive.Ip.redirect4 bufferBufferInst self c release) (fun r => Moves 0 0 self r.2) := by
  unfold fictionet_engine_ip.receive.Ip.redirect4
  pc_go

theorem pc.receive.Ip.icmp4 (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (c : engine.Control B) (release : Usize) :
    OkThen (fictionet_engine_ip.receive.Ip.icmp4 bufferBufferInst self c release) (fun r => Moves 0 0 self r.2) := by
  unfold fictionet_engine_ip.receive.Ip.icmp4
  pc_go

theorem pc.receive.Ip.report (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (r : engine.Report B) (release : Usize) :
    OkThen (fictionet_engine_ip.receive.Ip.report bufferBufferInst self r release) (fun r => Moves 0 0 self r.2) := by
  unfold fictionet_engine_ip.receive.Ip.report
  pc_go

theorem pc.receive.Ip.dispatch4 (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (source : U32) (destination : U32) (protocol : U8) (header : types.Held B) (payload : types.Held B) (invoking : types.Held B) (reportable : Bool) (fragmented : Bool) (release : Usize) :
    OkThen (fictionet_engine_ip.receive.Ip.dispatch4 bufferBufferInst self source destination protocol header payload invoking reportable fragmented release) (fun r => Moves (flagCost r.1) 0 self r.2) := by
  unfold fictionet_engine_ip.receive.Ip.dispatch4
  pc_go

theorem pc.reassembly.Ip.finish4 (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (found : Usize) (piece : engine.Fragment B) (zero : Option (engine.Zero B)) (n : U32) (s : reassembly.Scan) :
    OkThen (fictionet_engine_ip.reassembly.Ip.finish4 bufferBufferInst self found piece zero n s) (fun r => Moves 1 0 self r.2) := by
  unfold fictionet_engine_ip.reassembly.Ip.finish4
  pc_go

theorem pc.reassembly.Ip.add_fragment (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (row : Usize) (piece : engine.Fragment B) (zero : Option (engine.Zero B)) (last : Option U32) (after : Usize) :
    OkThen (fictionet_engine_ip.reassembly.Ip.add_fragment bufferBufferInst self row piece zero last after) (fun s' => Moves 0 0 self s') := by
  unfold fictionet_engine_ip.reassembly.Ip.add_fragment
  pc_go

theorem pc.reassembly.Ip.keep (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (found : Usize) (key : engine.Key) (piece : engine.Fragment B) (zero : Option (engine.Zero B)) (last : Option U32) (after : Usize) :
    OkThen (fictionet_engine_ip.reassembly.Ip.keep bufferBufferInst self found key piece zero last after) (fun r => Moves 0 0 self r.2) := by
  unfold fictionet_engine_ip.reassembly.Ip.keep
  pc_go

theorem pc.reassembly.Ip.fragment4 (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (packet : B) (ihl : Usize) (total : Usize) (link : types.LinkCast) :
    OkThen (fictionet_engine_ip.reassembly.Ip.fragment4 bufferBufferInst self packet ihl total link) (fun r => Moves 1 0 self r.2) := by
  unfold fictionet_engine_ip.reassembly.Ip.fragment4
  pc_go

theorem pc.receive.Ip.refuse4 (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (packet : B) (total : Usize) (ihl : Usize) (link : types.LinkCast) (kind : U8) (code : U8) (pointer : Usize) :
    OkThen (fictionet_engine_ip.receive.Ip.refuse4 bufferBufferInst self packet total ihl link kind code pointer) (fun r => Moves 0 0 self r.2) := by
  unfold fictionet_engine_ip.receive.Ip.refuse4
  pc_go

theorem pc.receive.Ip.whole4 (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (packet : B) (ihl : Usize) (total : Usize) (link : types.LinkCast) (release : Usize) :
    OkThen (fictionet_engine_ip.receive.Ip.whole4 bufferBufferInst self packet ihl total link release) (fun r => Moves (flagCost r.1) 0 self r.2) := by
  unfold fictionet_engine_ip.receive.Ip.whole4
  pc_go

theorem pc.receive.Ip.packet4 (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (packet : B) (link : types.LinkCast) :
    OkThen (fictionet_engine_ip.receive.Ip.packet4 bufferBufferInst self packet link) (fun r => Moves 1 0 self r.2) := by
  unfold fictionet_engine_ip.receive.Ip.packet4
  pc_go

theorem pc.receive.Ip.port_unreachable (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (row : Usize) (ipv6 : Bool) :
    OkThen (fictionet_engine_ip.receive.Ip.port_unreachable bufferBufferInst self row ipv6) (fun r => Moves 0 0 self r.2) := by
  unfold fictionet_engine_ip.receive.Ip.port_unreachable
  pc_go

theorem pc.receive.Ip.port_unreachable4 (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (handle : engine.Handle) (link : types.LinkCast) :
    OkThen (fictionet_engine_ip.receive.Ip.port_unreachable4 bufferBufferInst self handle link) (fun r => Moves 0 0 self r.2) := by
  unfold fictionet_engine_ip.receive.Ip.port_unreachable4
  pc_go

theorem pc.receive.Ip.port_unreachable6 (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (handle : engine.Handle) (group : Bool) :
    OkThen (fictionet_engine_ip.receive.Ip.port_unreachable6 bufferBufferInst self handle group) (fun r => Moves 0 0 self r.2) := by
  unfold fictionet_engine_ip.receive.Ip.port_unreachable6
  pc_go

theorem pc.reassembly6.Ip.abandon6 (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (row : Usize) :
    OkThen (fictionet_engine_ip.reassembly6.Ip.abandon6 bufferBufferInst self row) (fun s' => Moves 0 0 self s') := by
  unfold fictionet_engine_ip.reassembly6.Ip.abandon6
  pc_go

theorem pc.receive6.Ip.free_released_loop (bufferBufferInst : buffer.Buffer B Draft) (released : receive6.Released S) :
    ∀ (self : engine.Ip B Q S F H) (i : Usize),
      OkThen (fictionet_engine_ip.receive6.Ip.free_released_loop bufferBufferInst self released i) (fun s' => Moves 0 0 self s') := by
  dspec_induction fictionet_engine_ip.receive6.Ip.free_released_loop
  intro f ih self i
  simp only
  pc_go

theorem pc.receive6.Ip.free_released (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (released : receive6.Released S) :
    OkThen (fictionet_engine_ip.receive6.Ip.free_released bufferBufferInst self released) (fun s' => Moves 0 0 self s') := by
  unfold fictionet_engine_ip.receive6.Ip.free_released
  pc_go

theorem pc.reassembly6.Ip.finish6 (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (found : Usize) (piece : engine.Fragment B) (zero : Option (engine.Zero B)) (n : U32) (ecn : U8) (released : receive6.Released S) :
    OkThen (fictionet_engine_ip.reassembly6.Ip.finish6 bufferBufferInst self found piece zero n ecn released) (fun r => Moves (doneCost r.1) 0 self r.2) := by
  unfold fictionet_engine_ip.reassembly6.Ip.finish6
  pc_go

theorem pc.reassembly6.Ip.keep6 (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (found : Usize) (key : engine.Key) (piece : engine.Fragment B) (zero : Option (engine.Zero B)) (last : Option U32) (after : Usize) (released : receive6.Released S) :
    OkThen (fictionet_engine_ip.reassembly6.Ip.keep6 bufferBufferInst self found key piece zero last after released) (fun s' => Moves 0 0 self s') := by
  unfold fictionet_engine_ip.reassembly6.Ip.keep6
  pc_go

theorem pc.reassembly6.Ip.queue6 (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (packet : B) («at» : receive6.Walking) (fp : Usize) (field : Usize) (released : receive6.Released S) :
    OkThen (fictionet_engine_ip.reassembly6.Ip.queue6 bufferBufferInst self packet «at» fp field released) (fun r => Moves (doneCost r.1) 0 self r.2) := by
  unfold fictionet_engine_ip.reassembly6.Ip.queue6
  pc_go

theorem pc.receive6.Ip.lend (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (released : receive6.Released S) :
    OkThen (fictionet_engine_ip.receive6.Ip.lend bufferBufferInst self released) (fun r => Moves 0 0 self r.2) := by
  unfold fictionet_engine_ip.receive6.Ip.lend
  pc_go

theorem pc.receive6.Ip.settle (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (taken : Bool) (lent : U64) (released : receive6.Released S) :
    OkThen (fictionet_engine_ip.receive6.Ip.settle bufferBufferInst self taken lent released) (fun s' => Moves 0 0 self s') := by
  unfold fictionet_engine_ip.receive6.Ip.settle
  pc_go

theorem pc.receive6.Ip.problem6 (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (packet : B) («at» : receive6.Walking) (code : U8) (pointer : Usize) (exempt : Bool) (released : receive6.Released S) :
    OkThen (fictionet_engine_ip.receive6.Ip.problem6 bufferBufferInst self packet «at» code pointer exempt released) (fun r => Moves 0 0 self r.2) := by
  unfold fictionet_engine_ip.receive6.Ip.problem6
  pc_go

theorem pc.reassembly6.Ip.fragment6 (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (packet : B) («at» : receive6.Walking) (fp : Usize) (field : Usize) (released : receive6.Released S) :
    OkThen (fictionet_engine_ip.reassembly6.Ip.fragment6 bufferBufferInst self packet «at» fp field released) (fun r => Moves (doneCost r.1) 0 self r.2) := by
  unfold fictionet_engine_ip.reassembly6.Ip.fragment6
  pc_go

theorem pc.receive6.Ip.emit_released (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (o : engine.Output B) (released : receive6.Released S) :
    OkThen (fictionet_engine_ip.receive6.Ip.emit_released bufferBufferInst self o released) (fun r => Moves 0 0 self r.2) := by
  unfold fictionet_engine_ip.receive6.Ip.emit_released
  pc_go

theorem pc.pmtu.Ip.put_estimate (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) («at» : Usize) (updated : engine.PathMtu) (noticed : Bool) (error : Option (engine.Output B)) (release : Usize) :
    OkThen (fictionet_engine_ip.pmtu.Ip.put_estimate bufferBufferInst self «at» updated noticed error release) (fun r => Moves 0 0 self r.2) := by
  unfold fictionet_engine_ip.pmtu.Ip.put_estimate
  pc_go

theorem pc.pmtu.Ip.too_big6 (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (c : engine.Control B) (release : Usize) :
    OkThen (fictionet_engine_ip.pmtu.Ip.too_big6 bufferBufferInst self c release) (fun r => Moves 0 0 self r.2) := by
  unfold fictionet_engine_ip.pmtu.Ip.too_big6
  pc_go

theorem pc.receive6.Ip.echo6 (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (c : engine.Control B) (released : receive6.Released S) :
    OkThen (fictionet_engine_ip.receive6.Ip.echo6 bufferBufferInst self c released) (fun r => Moves 0 0 self r.2) := by
  unfold fictionet_engine_ip.receive6.Ip.echo6
  pc_go

theorem pc.receive6.Ip.icmp6 (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (c : engine.Control B) (kind : U8) (released : receive6.Released S) :
    OkThen (fictionet_engine_ip.receive6.Ip.icmp6 bufferBufferInst self c kind released) (fun r => Moves 0 0 self r.2) := by
  unfold fictionet_engine_ip.receive6.Ip.icmp6
  pc_go

theorem pc.receive6.Ip.control6 (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (c : engine.Control B) (source : U128) (destination : U128) (released : receive6.Released S) :
    OkThen (fictionet_engine_ip.receive6.Ip.control6 bufferBufferInst self c source destination released) (fun r => Moves 0 0 self r.2) := by
  unfold fictionet_engine_ip.receive6.Ip.control6
  pc_go

theorem pc.receive6.Ip.dispatch6 (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (packet : B) («at» : receive6.Walking) (protocol : U8) (position : Usize) (released : receive6.Released S) :
    OkThen (fictionet_engine_ip.receive6.Ip.dispatch6 bufferBufferInst self packet «at» protocol position released) (fun r => Moves 1 0 self r.2) := by
  unfold fictionet_engine_ip.receive6.Ip.dispatch6
  pc_go

theorem pc.receive6.Ip.step6 (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (packet : B) («at» : receive6.Walking) (released : receive6.Released S) :
    OkThen (fictionet_engine_ip.receive6.Ip.step6 bufferBufferInst self packet «at» released) (fun r => Moves (doneCost r.1) 0 self r.2) := by
  unfold fictionet_engine_ip.receive6.Ip.step6
  pc_go

theorem pc.receive6.Ip.receive6_loop (bufferBufferInst : buffer.Buffer B Draft) :
    ∀ (done1 : receive6.Released S) (self : engine.Ip B Q S F H) (current : B) (here : receive6.Walking),
      OkThen (fictionet_engine_ip.receive6.Ip.receive6_loop bufferBufferInst done1 self current here) (fun s' => Moves 1 0 self s') := by
  dspec_induction fictionet_engine_ip.receive6.Ip.receive6_loop
  intro f ih done1 self current here
  simp only
  pc_go

theorem pc.receive6.Ip.receive6 (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (packet : B) («at» : receive6.Walking) (released : receive6.Released S) :
    OkThen (fictionet_engine_ip.receive6.Ip.receive6 bufferBufferInst self packet «at» released) (fun r => Moves 1 0 self r.2) := by
  unfold fictionet_engine_ip.receive6.Ip.receive6
  pc_go

theorem pc.receive6.Ip.packet6 (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (packet : B) (group : Bool) :
    OkThen (fictionet_engine_ip.receive6.Ip.packet6 bufferBufferInst self packet group) (fun r => Moves 1 0 self r.2) := by
  unfold fictionet_engine_ip.receive6.Ip.packet6
  pc_go

theorem pc.send.Ip.probe_path (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) («at» : Usize) (mtu : U32) :
    OkThen (fictionet_engine_ip.send.Ip.probe_path bufferBufferInst self «at» mtu) (fun s' => Moves 0 0 self s') := by
  unfold fictionet_engine_ip.send.Ip.probe_path
  pc_go

theorem pc.send.Ip.account (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (released : U64) (charge : U64) :
    OkThen (fictionet_engine_ip.send.Ip.account bufferBufferInst self released charge) (fun s' => Moves 0 0 self s') := by
  unfold fictionet_engine_ip.send.Ip.account
  pc_go

theorem pc.send.Ip.add_route (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (added : Option engine.Route) :
    OkThen (fictionet_engine_ip.send.Ip.add_route bufferBufferInst self added) (fun s' => Moves 0 0 self s') := by
  unfold fictionet_engine_ip.send.Ip.add_route
  pc_go

theorem pc.send.Ip.keep_sent (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (frame : engine.Frame B) (ipv6 : Bool) :
    OkThen (fictionet_engine_ip.send.Ip.keep_sent bufferBufferInst self frame ipv6) (fun s' => Moves 0 0 self s') := by
  unfold fictionet_engine_ip.send.Ip.keep_sent
  pc_go

theorem pc.send.Ip.skip_ids_loop (draws : U32) :
    ∀ (self : engine.Ip B Q S F H) (k : U32),
      OkThen (fictionet_engine_ip.send.Ip.skip_ids_loop self draws k) (fun s' => Moves 0 (4 * (draws.val - k.val)) self s') := by
  dspec_induction fictionet_engine_ip.send.Ip.skip_ids_loop
  intro f ih self k
  simp only
  pc_go

theorem pc.send.Ip.skip_ids (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (draws : U32) :
    OkThen (fictionet_engine_ip.send.Ip.skip_ids bufferBufferInst self draws) (fun s' => Moves 0 (4 * draws.val) self s') := by
  unfold fictionet_engine_ip.send.Ip.skip_ids
  pc_go

theorem pc.send.Ip.take_id (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (key : Option engine.Key) (draws : U32) :
    OkThen (fictionet_engine_ip.send.Ip.take_id bufferBufferInst self key draws) (fun s' => Moves 0 (4 * draws.val) self s') := by
  unfold fictionet_engine_ip.send.Ip.take_id
  pc_go

theorem pc.send.Ip.transmit (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (head : send.Head) (body : types.Held B) (icmp : Option (Array U8 8#usize)) (freed : U64) :
    OkThen (fictionet_engine_ip.send.Ip.transmit bufferBufferInst self head body icmp freed) (fun r => Moves 0 (4 * head.draws.val) self r.2) := by
  unfold fictionet_engine_ip.send.Ip.transmit
  pc_go

theorem pc.send.Ip.probe (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (request : engine.Send B) (mtu : U32) :
    OkThen (fictionet_engine_ip.send.Ip.probe bufferBufferInst self request mtu) (fun r => Moves 0 32 self r.2) := by
  unfold fictionet_engine_ip.send.Ip.probe
  pc_go

theorem pc.send.Ip.redirect (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (sender : fictionet_core.net.header.Address) (destination : fictionet_core.net.header.Address) (tos : Option U8) (gateway : fictionet_core.net.header.Address) :
    OkThen (fictionet_engine_ip.send.Ip.redirect bufferBufferInst self sender destination tos gateway) (fun r => Moves 0 0 self r.2) := by
  unfold fictionet_engine_ip.send.Ip.redirect
  pc_go

theorem pc.send.Ip.transmit_fragments_loop1 (bufferBufferInst : buffer.Buffer B Draft) (body : types.Held B) (icmp : Option (Array U8 8#usize)) (a : fictionet_core.net.header.Address) (first : Array U8 72#usize) (first_end : Usize) (later : Array U8 72#usize) (later_end : Usize) (i : U64) (i1 : U64) (i2 : U64) (i3 : U64) (history : Bool) (i4 : U64) :
    ∀ (self : engine.Ip B Q S F H) (k : U64),
      OkThen (fictionet_engine_ip.send.Ip.transmit_fragments_loop1 bufferBufferInst self body icmp a first first_end later later_end i i1 i2 i3 history i4 k) (fun s' => Moves 0 0 self s') := by
  dspec_induction fictionet_engine_ip.send.Ip.transmit_fragments_loop1
  intro f ih self k
  simp only
  pc_go

theorem pc.send.Ip.transmit_fragments (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (head : send.Head) (body : types.Held B) (icmp : Option (Array U8 8#usize)) (freed : U64) :
    OkThen (fictionet_engine_ip.send.Ip.transmit_fragments bufferBufferInst self head body icmp freed) (fun r => Moves 0 32 self r.2) := by
  unfold fictionet_engine_ip.send.Ip.transmit_fragments
  pc_go

theorem pc.send6.Ip.commit_fragments6_loop1 (bufferBufferInst : buffer.Buffer B Draft) (a : fictionet_core.net.header.Address) (body : types.Held B) (icmp : Option (Array U8 8#usize)) (i : U64) (i1 : U64) (i2 : U64) (j3 : U64) (j4 : U64) (history : Bool) (i3 : U64) (a1 : fictionet_core.net.header.Address) (a2 : fictionet_core.net.header.Address) (i4 : U8) (i5 : U8) (i6 : U8) (b : Bool) (i7 : U16) (i8 : U32) (a3 : Array U8 40#usize) (i9 : Usize) (i10 : U32) :
    ∀ (self : engine.Ip B Q S F H) (k : U64),
      OkThen (fictionet_engine_ip.send6.Ip.commit_fragments6_loop1 bufferBufferInst self a body icmp i i1 i2 j3 j4 history i3 a1 a2 i4 i5 i6 b i7 i8 a3 i9 i10 k) (fun s' => Moves 0 0 self s') := by
  dspec_induction fictionet_engine_ip.send6.Ip.commit_fragments6_loop1
  intro f ih self k
  simp only
  pc_go

theorem pc.send6.Ip.commit_fragments6 (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (head : send.Head) (source : U128) (destination : U128) (drawn : (U32 × U32)) (hop : send.Hop) (body : types.Held B) (icmp : Option (Array U8 8#usize)) (plan : send6.Plan6) (freed : U64) :
    OkThen (fictionet_engine_ip.send6.Ip.commit_fragments6 bufferBufferInst self head source destination drawn hop body icmp plan freed) (fun r => Moves 0 (4 * drawn.2.val) self r.2) := by
  unfold fictionet_engine_ip.send6.Ip.commit_fragments6
  pc_go

theorem pc.send6.Ip.transmit_fragments6 (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (head : send.Head) (body : types.Held B) (icmp : Option (Array U8 8#usize)) (freed : U64) :
    OkThen (fictionet_engine_ip.send6.Ip.transmit_fragments6 bufferBufferInst self head body icmp freed) (fun r => Moves 0 32 self r.2) := by
  unfold fictionet_engine_ip.send6.Ip.transmit_fragments6
  pc_go

theorem pc.send6.Ip.send6 (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (r : engine.Send B) (source : U128) (destination : U128) :
    OkThen (fictionet_engine_ip.send6.Ip.send6 bufferBufferInst self r source destination) (fun r => Moves 0 32 self r.2) := by
  unfold fictionet_engine_ip.send6.Ip.send6
  pc_go

theorem pc.send.Ip.send (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (r : engine.Send B) :
    OkThen (fictionet_engine_ip.send.Ip.send bufferBufferInst self r) (fun r => Moves 0 32 self r.2) := by
  unfold fictionet_engine_ip.send.Ip.send
  pc_go

theorem pc.engine.Ip.step (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) (message : engine.Message B) :
    OkThen (fictionet_engine_ip.engine.Ip.step bufferBufferInst self message) (fun r => Moves 1 32 self r.2) := by
  unfold fictionet_engine_ip.engine.Ip.step
  pc_go

theorem pc.engine.Ip.take_received (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) :
    OkThen (fictionet_engine_ip.engine.Ip.take_received bufferBufferInst self) (fun r => Moves 0 0 self r.2) := by
  unfold fictionet_engine_ip.engine.Ip.take_received core.option.Option.take
  pc_go

theorem pc.engine.Ip.take_transmitted (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) :
    OkThen (fictionet_engine_ip.engine.Ip.take_transmitted bufferBufferInst self) (fun r => Moves 0 0 self r.2) := by
  unfold fictionet_engine_ip.engine.Ip.take_transmitted
  pc_go

theorem pc.send.Ip.refuse_first (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) :
    OkThen (fictionet_engine_ip.send.Ip.refuse_first bufferBufferInst self) (fun r => Moves 0 0 self r.2) := by
  unfold fictionet_engine_ip.send.Ip.refuse_first
  pc_go

theorem pc.send.Ip.emit_icmp (bufferBufferInst : buffer.Buffer B Draft) (self : engine.Ip B Q S F H) :
    OkThen (fictionet_engine_ip.send.Ip.emit_icmp bufferBufferInst self) (fun r => Moves 0 32 self r.2) := by
  unfold fictionet_engine_ip.send.Ip.emit_icmp
  pc_go

/-! ## The two bounds, call by call

Every call into the engine that returns moves the delivery serial by at most
one (`step`; the drains and `emit_icmp` never deliver) and the identification
stream by at most 32 octets, the eight draws of one Identification (`step`
and `emit_icmp`; the drains draw none). -/

theorem step_serial (inst : buffer.Buffer B Draft) (s s' : engine.Ip B Q S F H)
    (x : engine.Message B) (r : Bool) (h : engine.Ip.step inst s x = ok (r, s')) :
    s'.next_serial.val ≤ s.next_serial.val + 1 :=
  (okThen_def.mp (pc.engine.Ip.step inst s x) _ h).1

theorem step_stream (inst : buffer.Buffer B Draft) (s s' : engine.Ip B Q S F H)
    (x : engine.Message B) (r : Bool) (h : engine.Ip.step inst s x = ok (r, s')) :
    (EntropyProofs.view s'.ids).pos ≤ (EntropyProofs.view s.ids).pos + 32 :=
  (okThen_def.mp (pc.engine.Ip.step inst s x) _ h).2

theorem take_received_serial (inst : buffer.Buffer B Draft) (s s' : engine.Ip B Q S F H)
    (o : Option (engine.Output B)) (h : engine.Ip.take_received inst s = ok (o, s')) :
    s'.next_serial.val ≤ s.next_serial.val + 0 :=
  (okThen_def.mp (pc.engine.Ip.take_received inst s) _ h).1

theorem take_received_stream (inst : buffer.Buffer B Draft) (s s' : engine.Ip B Q S F H)
    (o : Option (engine.Output B)) (h : engine.Ip.take_received inst s = ok (o, s')) :
    (EntropyProofs.view s'.ids).pos ≤ (EntropyProofs.view s.ids).pos + 0 :=
  (okThen_def.mp (pc.engine.Ip.take_received inst s) _ h).2

theorem take_transmitted_serial (inst : buffer.Buffer B Draft) (s s' : engine.Ip B Q S F H)
    (f : Option (engine.Frame B)) (h : engine.Ip.take_transmitted inst s = ok (f, s')) :
    s'.next_serial.val ≤ s.next_serial.val + 0 :=
  (okThen_def.mp (pc.engine.Ip.take_transmitted inst s) _ h).1

theorem take_transmitted_stream (inst : buffer.Buffer B Draft) (s s' : engine.Ip B Q S F H)
    (f : Option (engine.Frame B)) (h : engine.Ip.take_transmitted inst s = ok (f, s')) :
    (EntropyProofs.view s'.ids).pos ≤ (EntropyProofs.view s.ids).pos + 0 :=
  (okThen_def.mp (pc.engine.Ip.take_transmitted inst s) _ h).2

theorem emit_icmp_serial (inst : buffer.Buffer B Draft) (s s' : engine.Ip B Q S F H)
    (r : Bool) (h : send.Ip.emit_icmp inst s = ok (r, s')) :
    s'.next_serial.val ≤ s.next_serial.val + 0 :=
  (okThen_def.mp (pc.send.Ip.emit_icmp inst s) _ h).1

theorem emit_icmp_stream (inst : buffer.Buffer B Draft) (s s' : engine.Ip B Q S F H)
    (r : Bool) (h : send.Ip.emit_icmp inst s = ok (r, s')) :
    (EntropyProofs.view s'.ids).pos ≤ (EntropyProofs.view s.ids).pos + 32 :=
  (okThen_def.mp (pc.send.Ip.emit_icmp inst s) _ h).2

/-- Any of the four calls (`Call.next`, `IpRustView`). -/
theorem call_moves (inst : buffer.Buffer B Draft) (c : Call B) (s s' : engine.Ip B Q S F H)
    (h : c.next inst s = ok s') :
    s'.next_serial.val ≤ s.next_serial.val + 1 ∧
      (EntropyProofs.view s'.ids).pos ≤ (EntropyProofs.view s.ids).pos + 32 := by
  cases c with
  | step x =>
    have k := OkThen.bind (k := fun r => ok r.2) (pc.engine.Ip.step inst s x)
      (fun r hr => OkThen.ok (P := fun s' => Moves 1 32 s s') hr)
    exact okThen_def.mp k _ h
  | takeReceived =>
    have k := OkThen.bind (k := fun r => ok r.2) (pc.engine.Ip.take_received inst s)
      (fun r hr => OkThen.ok (P := fun s' => Moves 0 0 s s') hr)
    have m := okThen_def.mp k _ h
    exact ⟨by have := m.1; omega, by have := m.2; omega⟩
  | takeTransmitted =>
    have k := OkThen.bind (k := fun r => ok r.2) (pc.engine.Ip.take_transmitted inst s)
      (fun r hr => OkThen.ok (P := fun s' => Moves 0 0 s s') hr)
    have m := okThen_def.mp k _ h
    exact ⟨by have := m.1; omega, by have := m.2; omega⟩
  | emitIcmp =>
    have k := OkThen.bind (k := fun r => ok r.2) (pc.send.Ip.emit_icmp inst s)
      (fun r hr => OkThen.ok (P := fun s' => Moves 0 32 s s') hr)
    have m := okThen_def.mp k _ h
    exact ⟨by have := m.1; omega, m.2⟩

/-! ## Runs from `Ip::new` -/

/-- The engine after a list of calls, each on the state the last left. -/
def runCalls (inst : buffer.Buffer B Draft) : engine.Ip B Q S F H → List (Call B) →
    Result (engine.Ip B Q S F H)
  | s, [] => ok s
  | s, c :: cs => Std.bind (c.next inst s) fun s1 => runCalls inst s1 cs

theorem run_moves (inst : buffer.Buffer B Draft) :
    ∀ (calls : List (Call B)) (s s' : engine.Ip B Q S F H), runCalls inst s calls = ok s' →
      s'.next_serial.val ≤ s.next_serial.val + calls.length ∧
        (EntropyProofs.view s'.ids).pos ≤ (EntropyProofs.view s.ids).pos + 32 * calls.length
  | [], s, s', h => by
    simp only [runCalls, Result.ok.injEq] at h
    subst h
    simp
  | c :: cs, s, s', h => by
    have k : OkThen (runCalls inst s (c :: cs)) (fun s' =>
        s'.next_serial.val ≤ s.next_serial.val + (c :: cs).length ∧
          (EntropyProofs.view s'.ids).pos ≤
            (EntropyProofs.view s.ids).pos + 32 * (c :: cs).length) := by
      refine OkThen.bind (Pm := fun s1 =>
        s1.next_serial.val ≤ s.next_serial.val + 1 ∧
          (EntropyProofs.view s1.ids).pos ≤ (EntropyProofs.view s.ids).pos + 32) ?_ ?_
      · rw [okThen_def]
        exact call_moves inst c s
      · intro s1 h1
        rw [okThen_def]
        intro s2 h2
        have := run_moves inst cs s1 s2 h2
        simp only [List.length_cons]
        omega
    exact okThen_def.mp k _ h

theorem pc.fictionet_core.entropy.Stream.with_generator {G : Type}
    (inst : fictionet_core.entropy.Generator G) (g : G) (seed : Std.Array U8 32#usize) :
    OkThen (_root_.fictionet_core.entropy.Stream.with_generator inst g seed)
      (fun m => (EntropyProofs.view m).pos = 0) := by
  unfold _root_.fictionet_core.entropy.Stream.with_generator
  pc_go

theorem pc.fictionet_core.entropy.StreamChaCha20.new (seed : Std.Array U8 32#usize) :
    OkThen (_root_.fictionet_core.entropy.StreamChaCha20.new seed)
      (fun m => (EntropyProofs.view m).pos = 0) := by
  unfold _root_.fictionet_core.entropy.StreamChaCha20.new
  pc_go

theorem pc.engine.Ip.new (inst : buffer.Buffer B Draft) (c : config.Config) (now : U64) :
    OkThen (fictionet_engine_ip.engine.Ip.new Q S F H inst c now)
      (fun o => (o.map fun s => s.next_serial.val + (EntropyProofs.view s.ids).pos).getD 0 = 0) := by
  unfold fictionet_engine_ip.engine.Ip.new
  pc_go

/-- `Ip::new` starts the serial and the stream at zero. -/
theorem new_start (inst : buffer.Buffer B Draft) (c : config.Config) (now : U64)
    (s : engine.Ip B Q S F H) (h : engine.Ip.new Q S F H inst c now = ok (some s)) :
    s.next_serial.val = 0 ∧ (EntropyProofs.view s.ids).pos = 0 := by
  have := okThen_def.mp (pc.engine.Ip.new inst c now) _ h
  simp only [Option.map_some, Option.getD_some] at this
  omega

/-- After any `n` calls from `Ip::new`, the serial is at most `n` and the
stream has moved at most `32 * n` octets. -/
theorem run_from_new (inst : buffer.Buffer B Draft) (c : config.Config) (now : U64)
    (s0 s : engine.Ip B Q S F H) (new : engine.Ip.new Q S F H inst c now = ok (some s0))
    (calls : List (Call B)) (run : runCalls inst s0 calls = ok s) :
    s.next_serial.val ≤ calls.length ∧ (EntropyProofs.view s.ids).pos ≤ 32 * calls.length := by
  have h0 := new_start inst c now s0 new
  have h := run_moves inst calls s0 s run
  omega

/-- The stream clause of `Limits` (`Limits.ids`): after `n` calls from
`Ip::new` with `32 * (n + 1)` octets in the keystream, the next call has its
32. -/
theorem ids_room_of_run (inst : buffer.Buffer B Draft) (c : config.Config) (now : U64)
    (s0 s : engine.Ip B Q S F H) (new : engine.Ip.new Q S F H inst c now = ok (some s0))
    (calls : List (Call B)) (run : runCalls inst s0 calls = ok s)
    (room : 32 * (calls.length + 1) ≤ EntropySpec.keystreamLength) :
    (EntropyProofs.view s.ids).pos + 32 ≤ EntropySpec.keystreamLength := by
  have := (run_from_new inst c now s0 s new calls run).2
  omega

/-- Owner decision 1's domain is not empty: after any run of fewer than
`2 ^ 64 - 1` calls from `Ip::new`, the engine is inside `Limits`, so `takes`
holds for every call it is handed. The stream clause needs no more: such a
run asks for fewer than `32 * 2 ^ 64` octets, and the keystream has
`64 * 2 ^ 64`. -/
theorem limits_of_run (inst : buffer.Buffer B Draft) (c : config.Config) (now : U64)
    (s0 s : engine.Ip B Q S F H) (new : engine.Ip.new Q S F H inst c now = ok (some s0))
    (calls : List (Call B)) (run : runCalls inst s0 calls = ok s)
    (few : calls.length + 1 < 2 ^ 64) : Limits s :=
  ⟨by have := (run_from_new inst c now s0 s new calls run).1; omega,
    ids_room_of_run inst c now s0 s new calls run
      (by unfold EntropySpec.keystreamLength; omega)⟩

end RunLimits

end IpRust

#print axioms IpRust.RunLimits.step_serial
#print axioms IpRust.RunLimits.step_stream
#print axioms IpRust.RunLimits.take_received_serial
#print axioms IpRust.RunLimits.take_received_stream
#print axioms IpRust.RunLimits.take_transmitted_serial
#print axioms IpRust.RunLimits.take_transmitted_stream
#print axioms IpRust.RunLimits.emit_icmp_serial
#print axioms IpRust.RunLimits.emit_icmp_stream
#print axioms IpRust.RunLimits.call_moves
#print axioms IpRust.RunLimits.run_moves
#print axioms IpRust.RunLimits.new_start
#print axioms IpRust.RunLimits.limits_of_run
#print axioms IpRust.RunLimits.ids_room_of_run
