module
public import Http1EngineLengthBody.Basics
public meta import Lean.Elab.Tactic
@[expose] public section

/-! # Application commands

`command_spec`: an application command never touches the reading state and
queues only benign events, except `Command::Close`, which may first report
the message being read `Incomplete` and then stops reading.

Each handler `rules.Http1.f` reachable from `command` that changes the
state has a lemma `f_quiet` (or `f_spec`). The handlers that only read the
state (`oldest_info`, `info`, `may_close_locally`, `holds`, `blocks`, the
`process` loops, `response_selects_offered` and its loop) return no state,
so there is nothing for them to keep.

The handlers are proved by `walk`, which goes through a translated body
from its start to each `ok`, keeping `hq : Quiet s cur` for the state `cur`
reached so far. At each step it splits the `if` or `match` at the head of
the code still to run, applies `f_quiet` to a call of a handler `f` that
has one, and steps over every other call (the encoder, the table, the
read-only queries) without assuming anything about its result. Two steps
keep the walk from going through the rest of the body once per branch of
an earlier choice: a branch whose value holds neither a state nor a `Read`
is stepped over like a call, and a `match` that copies the `Read` it
matched into its value is replaced by that fact (`copiesRead`). At an `ok`,
the state returned is a field update of `cur` that `quiet_upd` checks. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineLengthBody

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-! ## The walk -/

/-- Every call meets the trivial property. -/
theorem Ok.triv {α : Type _} (x : Result α) : Ok x (fun _ => True) := fun _ _ => trivial

theorem Ok.dite {α : Type _} {c : Prop} [Decidable c] {x : c → Result α} {y : ¬ c → Result α}
    {P : α → Prop} (hx : ∀ h : c, Ok (x h) P) (hy : ∀ h : ¬ c, Ok (y h) P) :
    Ok (if h : c then x h else y h) P := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

/-- Move the running `Quiet s cur` past an update `cur → st` and a call `st → n`. -/
theorem Quiet.then {s cur st n : Http1 B H K C HEAD LINES PENDING USER WIRE} {G : Prop}
    (hq : Quiet s cur) (hu : Quiet cur st) (wq : Quiet st n) (k : Quiet s n → G) : G :=
  k (hq.trans (hu.trans wq))

/-- A state built from `cur` by changing fields outside the reading state,
moving `read` the way `ReadStep` allows. -/
macro "quiet_upd" : tactic =>
  `(tactic| first
  | exact quiet_read_live rfl rfl rfl rfl rfl rfl rfl (ReadStep.refl _) id rfl
  | (refine quiet_read_live ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    first
      | exact rfl
      | exact id
      | exact ReadStep.refl _
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr (Or.inl rfl))
      | (apply Or.inl; assumption)
      | (apply Or.inl; simp_all; done)
      | (refine Or.inr (Or.inr (Or.inr ⟨?_, rfl⟩)); simp_all; done)
      | (intro; simp_all; done)
      | (simp_all; done)))

set_option hygiene false in
/-- A call of a handler with a lemma: the lemma, then `hq` moved past it. -/
macro "wcall " l:ident : tactic => `(tactic| (
  apply Ok.mono;
  (case h => apply $l);
  (case' w =>
    intro wa wha;
    (first
      | have wq : Quiet _ _ := wha
      | have wq : Quiet _ _ := wha.1);
    refine Quiet.then hq ?_ wq (fun hq => ?_);
    quiet_upd)))

/-- Any other call: nothing is assumed of its result. -/
macro "wpure" : tactic => `(tactic| refine Ok.mono (Ok.triv _) (fun _ _ => ?_))

set_option hygiene false in
/-- At an `ok`: the state returned is reached quietly from the start. -/
macro "wclose" : tactic => `(tactic| first
  | (refine Quiet.trans hq ?_; quiet_upd)
  | (refine ⟨Quiet.trans hq ?_, rfl, rfl⟩; quiet_upd)
  | still_rfl
  | (refine ⟨Quiet.trans hq ?_, rfl, ?_⟩; quiet_upd; simp_all; done))

open Lean Meta Elab Tactic in
/-- A `match` on a `Read` in bind position whose value is a pair starting
with the `Read` it matched (`Read.Head => ok (Read.Head, b)`,
`Read.Body _ => ok (self.read, b)`, ...): its value's first component is
the discriminant. Proves that on the match alone and walks the rest once
with it, instead of once per branch. -/
meta def copiesRead (g : MVarId) (x P : Expr) : TacticM Bool := g.withContext do
  let some app ← matchMatcherApp? x | return false
  let some d := app.discrs[0]? | return false
  unless (← instantiateMVars (← inferType d)).isConstOf ``fictionet_engine_http1.Read do return false
  let rty ← instantiateMVars (← inferType x)
  unless rty.isAppOfArity ``Aeneas.Std.Result 1 do return false
  let α := rty.appArg!
  unless α.isAppOfArity ``Prod 2 && α.appFn!.appArg!.isConstOf ``fictionet_engine_http1.Read do
    return false
  match P with
  | .lam _ _ b _ => unless b.isAppOf ``Http1EngineLengthBody.Ok do return false
  | _ => return false
  let saved ← saveState
  try
    let Q ← withLocalDeclD `a α fun a => do mkLambdaFVars #[a] (← mkEq (← mkAppM ``Prod.fst #[a]) d)
    let hx ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``Http1EngineLengthBody.Ok #[x, Q])
    let wty ← withLocalDeclD `a α fun a => do
      withLocalDeclD `ha (Q.beta #[a]) fun ha => do mkForallFVars #[a, ha] (P.beta #[a])
    let w ← mkFreshExprSyntheticOpaqueMVar wty
    g.assign (← mkAppM ``Http1EngineLengthBody.Ok.mono #[hx, w])
    setGoals [hx.mvarId!]
    evalTactic (← `(tactic| (split <;> (refine Ok.ret.mpr ?_; first | rfl | (simp_all; done)))))
    unless (← getGoals).isEmpty do throwError "copiesRead: unsolved"
    let (_, w') ← w.mvarId!.introN 2
    setGoals [w']
    return true
  catch _ =>
    saved.restore
    return false

open Lean Meta Elab Tactic in
/-- One step of the walk on the main goal `Ok x P`. -/
meta def walkStep (copy : Bool) (g : MVarId) : TacticM Unit := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let t := t.consumeMData.headBeta
  let g ← g.replaceTargetDefEq t
  setGoals [g]
  unless t.isAppOfArity ``Http1EngineLengthBody.Ok 3 do
    evalTactic (← `(tactic| wclose))
    return
  let x := t.appFn!.appArg!.consumeMData.headBeta
  let P := t.appArg!
  -- In bind position, a branch whose value carries neither a state nor a
  -- `Read` is stepped over like any other call: its value does not matter.
  let stateful : TacticM Bool := do
    let ty ← instantiateMVars (← inferType x)
    let mentions (e : Expr) : Bool := (e.find? fun c => c.isConstOf ``fictionet_engine_http1.Http1 ||
      c.isConstOf ``fictionet_engine_http1.Read).isSome
    if mentions ty then return true
    -- at the top (not in bind position) the code itself branches
    match P with
    | .lam _ _ b _ => return !(b.isAppOf ``Http1EngineLengthBody.Ok)
    | _ => return true
  let rebuild (x' : Expr) : TacticM Unit := do
    let g' ← g.replaceTargetDefEq (mkApp3 t.appFn!.appFn!.appFn! t.appFn!.appFn!.appArg! x' P)
    setGoals [g']
  if x.isAppOfArity ``Aeneas.Std.bind 4 then
    evalTactic (← `(tactic| refine Ok.bind.mpr ?_))
  else if x.isAppOf ``Aeneas.Std.Result.ok then
    evalTactic (← `(tactic| refine Ok.ret.mpr ?_))
  else if x.isAppOf ``Aeneas.Std.Result.fail then
    evalTactic (← `(tactic| exact Ok.fail))
  else if x.isAppOf ``Aeneas.Std.Result.div then
    evalTactic (← `(tactic| exact Ok.div))
  else if x.isAppOfArity ``Aeneas.Std.uncurry 5 then
    let f := x.appFn!.appArg!
    let p := x.appArg!.consumeMData
    if p.isAppOfArity ``Prod.mk 4 then
      rebuild (mkApp2 f p.appFn!.appArg! p.appArg!).headBeta
    else
      rebuild (mkApp2 f (← mkAppM ``Prod.fst #[p]) (← mkAppM ``Prod.snd #[p])).headBeta
  else if x.isLet then
    rebuild (x.letBody!.instantiate1 x.letValue!)
  else if (x.isAppOfArity ``ite 5 || x.isAppOfArity ``dite 5 || (← isMatcherApp x)) &&
      !(← stateful) then
    evalTactic (← `(tactic| wpure))
  else if copy && (← copiesRead g x P) then return
  else if x.isAppOfArity ``ite 5 then
    evalTactic (← `(tactic| refine Ok.ite (fun _ => ?_) (fun _ => ?_)))
  else if x.isAppOfArity ``dite 5 then
    evalTactic (← `(tactic| refine Ok.dite (fun _ => ?_) (fun _ => ?_)))
  else
    match ← reduceMatcher? x with
    | .reduced x' => rebuild x'
    | .stuck _ => setGoals (← Split.splitMatch g x)
    | .partialApp => throwError "walk: partially applied match"
    | .notMatcher =>
      let f := x.getAppFn
      let lemma? : Option Name := match f with
        | .const n _ =>
          if (`fictionet_engine_http1.rules.Http1).isPrefixOf n then
            match n with
            | .str _ last => some (`Http1EngineLengthBody ++ Name.mkSimple (last ++ "_quiet"))
            | _ => none
          else none
        | _ => none
      match lemma? with
      | some l =>
        if (← getEnv).contains l then
          evalTactic (← `(tactic| wcall $(mkIdent l)))
        else evalTactic (← `(tactic| wpure))
      | none => evalTactic (← `(tactic| wpure))

open Lean Meta Elab Tactic in
meta partial def walkAll (copy : Bool) : TacticM Unit := do
  for g in ← getGoals do
    unless ← g.isAssigned do
      walkStep copy g
      walkAll copy
  setGoals []

open Lean Elab Tactic in
meta def walkMain (copy : Bool) : TacticM Unit := withEnableInfoTree false (walkAll copy)

/-- Walk every branch of the goal `Ok x P` to its `ok`s. -/
elab "walk" : tactic => walkMain true

/-- `walk`, splitting every `match` on a `Read` (for a statement about
which branch was taken). -/
elab "walk_split" : tactic => walkMain false

/-! ## Handlers that only update fields -/

theorem insert_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (info : Info)
    (head : Option H) :
    Ok (rules.Http1.insert aR aM cB hH kK cC s info head) fun r => Still s r.2 := by
  unfold rules.Http1.insert
  have hq := Quiet.refl s
  walk

theorem remove_oldest_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.remove_oldest aR aM cB hH kK cC s) (Still s) := by
  unfold rules.Http1.remove_oldest
  have hq := Quiet.refl s
  walk

theorem start_request_body_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (row : Usize)
    (number : U64) (kind : fictionet_proto_http1.http1.head.BodyKind) (wait expects : Bool) :
    Ok (rules.Http1.start_request_body aR aM cB hH kK cC s row number kind wait expects)
      (Still s) := by
  unfold rules.Http1.start_request_body
  have hq := Quiet.refl s
  walk

theorem encode_request_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (head : H)
    (line : rules.RequestLine) (room : B) (kind : fictionet_proto_http1.http1.head.BodyKind)
    (wait : Bool) (context : RequestContext) :
    Ok (rules.Http1.encode_request aR aM cB hH kK cC s head line room kind wait context)
      fun r => Still s r.2 := by
  unfold rules.Http1.encode_request
  have hq := Quiet.refl s
  walk

theorem encode_response_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (head : H)
    (response : rules.ResponseMessage) (room : B) (closes : Bool) :
    Ok (rules.Http1.encode_response aR aM cB hH kK cC s head response room closes)
      fun r => Still s r.2 := by
  unfold rules.Http1.encode_response
  have hq := Quiet.refl s
  walk

/-- `resume_after_connect` moves `read` only from `Paused`, to `Head` or `Discard`. -/
theorem resume_after_connect_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (connect : Bool) :
    Ok (rules.Http1.resume_after_connect aR aM cB hH kK cC s connect) fun s' =>
      Quiet s s' ∧ s'.connection = s.connection ∧
      (s'.read = s.read ∨ s.read = Read.Paused ∧ (s'.read = Read.Head ∨ s'.read = Read.Discard)) := by
  unfold rules.Http1.resume_after_connect
  have hq := Quiet.refl s
  walk_split

/-! ## Handlers that call others -/

theorem start_response_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (number : U64)
    (cl : Bool) (kind : fictionet_proto_http1.http1.head.BodyKind) (content_allowed : Bool)
    (bytes : fictionet_core.byte_stream.octets.Octets B) :
    Ok (rules.Http1.start_response aR aM cB hH kK cC s number cl kind content_allowed bytes)
      (Quiet s) := by
  unfold rules.Http1.start_response
  have hq := Quiet.refl s
  walk

theorem finish_sending_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (w : Sending) :
    Ok (rules.Http1.finish_sending aR aM cB hH kK cC s w) (Quiet s) := by
  unfold rules.Http1.finish_sending
  have hq := Quiet.refl s
  walk

theorem send_close_delimited_end_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.send_close_delimited_end aR aM cB hH kK cC s) fun r => Quiet s r.2 := by
  unfold rules.Http1.send_close_delimited_end
  have hq := Quiet.refl s
  walk

theorem server_upgrade_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (exchange : Info)
    (facts : fields.Facts) (head : H) (response : rules.ResponseMessage) (room : B) :
    Ok (rules.Http1.server_upgrade aR aM cB hH kK cC s exchange facts head response room)
      fun r => Quiet s r.2 := by
  unfold rules.Http1.server_upgrade
  have hq := Quiet.refl s
  walk

theorem server_tunnel_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (head : H)
    (response : rules.ResponseMessage) (room : B) :
    Ok (rules.Http1.server_tunnel aR aM cB hH kK cC s head response room)
      fun r => Quiet s r.2 := by
  unfold rules.Http1.server_tunnel
  have hq := Quiet.refl s
  walk

theorem continue_now_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (x : Info) :
    Ok (rules.Http1.continue_now aR aM cB hH kK cC s x) (Quiet s) := by
  unfold rules.Http1.continue_now
  intro s' h
  ok_simp h
  obtain ⟨o, back, -, t, -, o1, -, h⟩ := h
  split at h
  · ok_simp h; subst h; quiet_rfl
  · ok_simp h
    obtain ⟨date, -, sl, -, rc, -, ctx, -, head, -, out, rb, -, sl1, -, r, e, out1, -, h⟩ := h
    split at h
    · ok_simp h
      obtain ⟨r1, e1, out2, -, h⟩ := h
      split at h
      · split at h
        · ok_simp h; subst h; quiet_rfl
        · ok_simp h
          obtain ⟨head2, -, s1, h1, h⟩ := h
          refine Quiet.trans ?_ ((active_quiet aR aM cB hH kK cC _ s1 h1).1.trans
            (send_quiet aR aM cB hH kK cC _ _ s' h).1)
          quiet_rfl
      · ok_simp h; subst h; quiet_rfl
    · ok_simp h; subst h; quiet_rfl


theorem server_interim_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (exchange : Info)
    (facts : fields.Facts) (head : H) (response : rules.ResponseMessage) (room : B) :
    Ok (rules.Http1.server_interim aR aM cB hH kK cC s exchange facts head response room)
      fun r => Quiet s r.2 := by
  unfold rules.Http1.server_interim
  have hq := Quiet.refl s
  walk


theorem server_final_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (exchange : Info)
    (facts : fields.Facts) (head : H) (response : rules.ResponseMessage) (room : B) (drain : Bool) :
    Ok (rules.Http1.server_final aR aM cB hH kK cC s exchange facts head response room drain)
      fun r => Quiet s r.2 := by
  delta rules.Http1.server_final
  have hq := Quiet.refl s
  walk

theorem respond_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (head : H)
    (response : rules.ResponseMessage) (room : B) (drain : Bool) :
    Ok (rules.Http1.respond aR aM cB hH kK cC s head response room drain)
      fun r => Quiet s r.2 := by
  unfold rules.Http1.respond
  have hq := Quiet.refl s
  walk

theorem client_request_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (head : H)
    (line : rules.RequestLine) (room : B) (kind : fictionet_proto_http1.http1.head.BodyKind)
    (wait : Bool) (context : RequestContext) :
    Ok (rules.Http1.client_request aR aM cB hH kK cC s head line room kind wait context)
      fun r => Quiet s r.2 := by
  delta rules.Http1.client_request
  have hq := Quiet.refl s
  walk

theorem send_data_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (bytes : fictionet_core.byte_stream.octets.Octets B) :
    Ok (rules.Http1.send_data aR aM cB hH kK cC s bytes) fun r => Quiet s r.2 := by
  unfold rules.Http1.send_data
  have hq := Quiet.refl s
  walk

theorem send_end_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (trailers : Option (H × B)) :
    Ok (rules.Http1.send_end aR aM cB hH kK cC s trailers) fun r => Quiet s r.2 := by
  unfold rules.Http1.send_end
  have hq := Quiet.refl s
  walk

theorem process_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (number : U64) :
    Ok (rules.Http1.process aR aM cB hH kK cC s number) fun r => Still s r.2 := by
  unfold rules.Http1.process
  have hq := Quiet.refl s
  walk

theorem processed_quiet (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (number : U64) :
    Ok (rules.Http1.processed aR aM cB hH kK cC s number) fun r => Still s r.2 := by
  unfold rules.Http1.processed
  have hq := Quiet.refl s
  walk

/-- `application_close`: when it acts, it may first report the message
being read `Incomplete`, and then it stops reading. -/
theorem application_close_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.application_close aR aM cB hH kK cC s) fun r =>
      Quiet s r.2 ∨
      (r.1 = true ∧ ∃ rd es, s.read = Read.Body rd ∧
        Calm s r.2 (Event.Error rd.number Error.Incomplete :: es) ∧ (∀ e ∈ es, Benign e) ∧
        (r.2.read = Read.Discard ∨ r.2.read = Read.Ended)) := by
  unfold rules.Http1.application_close
  intro r h
  ok_simp h
  obtain ⟨b, -, h⟩ := h
  split at h
  · ok_simp h
    obtain ⟨s1, h1, s2, h2, s3, h3, rfl⟩ := h
    obtain ⟨-, -, es, c1, hes, -⟩ := abandon_response_spec aR aM cB hH kK cC s s1 h1
    obtain ⟨q2, hr2, -⟩ := half_close_quiet aR aM cB hH kK cC s1 s2 h2
    obtain ⟨q3, hr3⟩ := finish_closure_quiet aR aM cB hH kK cC s2 s3 h3
    rcases hes with rfl | ⟨rd, hrd, rfl⟩
    · exact Or.inl ((Quiet.of_calm c1).trans (q2.trans q3))
    · obtain ⟨es2, c23, b23⟩ := q2.trans q3
      refine Or.inr ⟨rfl, rd, es2, hrd, c1.trans c23, b23, ?_⟩
      rcases hr3 with ⟨h3r, -⟩ | ⟨h3r, -⟩
      · rw [h3r]; exact hr2
      · exact Or.inr h3r
  · ok_simp h; subst h; exact Or.inl (Quiet.refl _)

/-! ## Commands -/

/-- An application command never touches the reading state and queues only
benign events, except `Command::Close` (`application_close`), which may
first report the message being read `Incomplete` (`abandon_response`) and
then stops reading (`half_close`). -/
theorem command_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (c : Command B H) :
    Ok (rules.Http1.command aR aM cB hH kK cC s c) fun s' =>
      Quiet s s' ∨
      (∃ rd es, s.read = Read.Body rd ∧ Calm s s' (Event.Error rd.number Error.Incomplete :: es) ∧
        (∀ e ∈ es, Benign e) ∧ (s'.read = Read.Discard ∨ s'.read = Read.Ended)) := by
  unfold rules.Http1.command
  intro s' h
  split at h
  · ok_simp h
    obtain ⟨s1, done, hm, h⟩ := h
    have key : Quiet s s1 ∨
        (done = true ∧ ∃ rd es, s.read = Read.Body rd ∧
          Calm s s1 (Event.Error rd.number Error.Incomplete :: es) ∧ (∀ e ∈ es, Benign e) ∧
          (s1.read = Read.Discard ∨ s1.read = Read.Ended)) := by
      split at hm
      all_goals try split at hm
      all_goals try split at hm
      all_goals
        ok_simp hm
        obtain ⟨d2, s2, hc, he⟩ := hm
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
      · exact Or.inl (client_request_quiet aR aM cB hH kK cC _ _ _ _ _ _ _ _ hc)
      · exact Or.inl (respond_quiet aR aM cB hH kK cC _ _ _ _ _ _ hc)
      · exact Or.inl (send_data_quiet aR aM cB hH kK cC _ _ _ hc)
      · exact Or.inl (send_end_quiet aR aM cB hH kK cC _ _ _ hc)
      · exact Or.inl (send_close_delimited_end_quiet aR aM cB hH kK cC _ _ hc)
      · exact Or.inl (send_end_quiet aR aM cB hH kK cC _ _ _ hc)
      · exact Or.inl (send_end_quiet aR aM cB hH kK cC _ _ _ hc)
      · exact Or.inl (send_end_quiet aR aM cB hH kK cC _ _ _ hc)
      · exact Or.inl (process_quiet aR aM cB hH kK cC _ _ _ hc).1
      · exact Or.inl (processed_quiet aR aM cB hH kK cC _ _ _ hc).1
      · exact application_close_spec aR aM cB hH kK cC _ _ hc
    split at h
    · ok_simp h; subst h
      rcases key with k | ⟨-, k⟩
      · exact Or.inl k
      · exact Or.inr k
    · ok_simp h
      obtain ⟨e, -, h⟩ := h
      have q := emit_quiet aR aM cB hH kK cC _ _ (by simp [Benign]) s' h
      rcases key with k | ⟨hd, -⟩
      · exact Or.inl (k.trans (Quiet.trans (by quiet_rfl) q.1))
      · simp_all
  · exact Or.inl (emit_quiet aR aM cB hH kK cC _ _ (by simp [Benign]) s' h).1

#print axioms command_spec

end Http1EngineLengthBody
