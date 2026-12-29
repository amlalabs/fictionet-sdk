import LayerTcpAcceptance.Reads
import TcpLayer.Top.Join.Learned

/-! # What the functions the stack calls must do

The stack calls more of TCP than the release theorem has calls for: it reads by name and by place, writes,
reads, closes and aborts by place, and passes on what the layers below say.
`StackCalls takes settle caller fns` is the release theorem's statement with these functions, for one relation
`Rel` between a host and its log, in every state the calls reach:

* the reads by name and by place say what the log says (`NameReads.Say`, `PlaceReads.Say`, `InUse`, `NamesLeft`);
* a call by place is the call on the name the place holds, and is answered as that call (`Made`, `AnswerOk`);
  a write takes what fits (`WriteAnswer`);
* writing in the send room, a lesson taken, and the device MTU set again change nothing;
* the start of the wait of text that a poll left (RFC 9293 3.8.6.2.1) shows as time passed at most;
* IP learns of a smaller path exactly from an ICMP error about a segment in flight (`Lesson`, RFC 5927 4.1),
  asked after each arrival, as the stack asks (`teach`); a lesson not taken yet is one that arrived (`Taught`);
* the connection whose segment waits for a next hop is told when that fails (`ToldOk`, RFC 1122 4.2.4.1, RFC 4861 7.2.2).

`StackCalls tcpTakes Tcp.settle inPlaceCall stackFns` is what must be proved. Not here:
`Tcp::set_device_mtu` with another MTU after the start, a reset put off
in the last two milliseconds of the 64-bit clock, which is dropped, and `Tcp::memory_mut`, which nothing calls. The log does not say which connection's segment `prepare` chose, so
`StackCalls` does not say that the connection told to wait is that one. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpTop
open fictionet_interface_streams.tcp (TcpHostAnswer TcpHostCall TcpError TcpName)

set_option autoImplicit false

namespace TcpLayerAcceptance

/-! ## The functions -/

/-- The functions the stack calls on a host, besides the layer's and those of the release theorem. -/
structure StackFns (M Bf Rn Rw Ow : Type) where
  names : Tcp M Bf Rn Rw Ow → TcpName → Result NameReads
  room : Tcp M Bf Rn Rw Ow → TcpName →
    Result (Option (Slice U8 × Slice U8) × (Option (Slice U8 × Slice U8) → Tcp M Bf Rn Rw Ow))
  places : Tcp M Bf Rn Rw Ow → Usize → Result PlaceReads
  inUse : Tcp M Bf Rn Rw Ow → Result Bool
  namesLeft : Tcp M Bf Rn Rw Ow → Result Bool
  waitsBelow : Tcp M Bf Rn Rw Ow → Result Bool
  idleWake : Tcp M Bf Rn Rw Ow → Result U64
  isRow : Tcp M Bf Rn Rw Ow → Result Bool
  writeAt : Tcp M Bf Rn Rw Ow → U64 → Usize → Slice U8 →
    Result (core.result.Result Usize TcpError × Tcp M Bf Rn Rw Ow)
  readAt : Tcp M Bf Rn Rw Ow → U64 → Usize → Slice U8 →
    Result (core.result.Result (Usize × Bool) TcpError × Tcp M Bf Rn Rw Ow × Slice U8)
  closeAt : Tcp M Bf Rn Rw Ow → U64 → Usize →
    Result (Option (core.result.Result Unit TcpError) × Tcp M Bf Rn Rw Ow)
  abortAt : Tcp M Bf Rn Rw Ow → U64 → Usize → Result (Option Bool × Tcp M Bf Rn Rw Ow)
  learned : Tcp M Bf Rn Rw Ow →
    Result (Option fictionet_interface_datagrams.TooBig × Tcp M Bf Rn Rw Ow)
  setMtu : Tcp M Bf Rn Rw Ow → U32 → Result (Tcp M Bf Rn Rw Ow)
  textWaits : Tcp M Bf Rn Rw Ow → U64 → Result (Tcp M Bf Rn Rw Ow)

/-- Such functions on any storage. -/
abbrev Fns := ∀ {M Bf Rn Rw Ow : Type}, memory.Memory M Bf Rn Rw Ow → StackFns M Bf Rn Rw Ow

/-- The functions that run. -/
def stackFns : Fns := fun mem =>
  { names := fun s who => do
      let status ← stream.Tcp.status mem s who
      let readable ← stream.Tcp.readable mem s who
      let refusal ← stream.Tcp.read_refusal mem s who
      let (room, _) ← stream.Tcp.send_room mem s who
      ok { status, readable, refusal, room }
    room := stream.Tcp.send_room mem
    places := fun s slot => do
      let state ← stream.Tcp.row_state mem s slot
      let unread ← stream.Tcp.row_unread mem s slot
      let ready ← stream.Tcp.row_ready mem s slot
      let maySend ← stream.Tcp.row_may_send mem s slot
      let mayRecv ← stream.Tcp.row_may_recv mem s slot
      let canSend ← stream.Tcp.row_can_send mem s slot
      let synAcknowledged ← stream.Tcp.row_syn_acknowledged mem s slot
      ok { state, unread, ready, maySend, mayRecv, canSend, synAcknowledged }
    inUse := stream.Tcp.in_use mem
    namesLeft := stream.Tcp.names_left mem
    waitsBelow := Tcp.waits_below mem
    idleWake := Tcp.single_row_idle_wake mem
    isRow := Tcp.prepared_is_row mem
    writeAt := stream.Tcp.write_send_at mem
    readAt := stream.Tcp.read_recv_at mem
    closeAt := stream.Tcp.close_at mem
    abortAt := stream.Tcp.abort_at mem
    learned := (tcpLearns mem).learned
    setMtu := Tcp.set_device_mtu mem
    textWaits := Tcp.held_text_waits mem }

/-! ## What the log says -/

/-- The application gave the connection up without a RELEASE: it aborted it. -/
def Aborted (l : List TcpSettleEv) (nm : Nat) : Prop :=
  RecordGivenUp (subLog nm (toHostLog (project l))) ∧
    releasedIn ((subLog nm (toHostLog (project l))).map Tagged.ev) = false

/-- The host has something to keep: a reply or a reset not sent, a connection not CLOSED, or one the
application holds of which a RECEIVE still says something. -/
def InUse (cs : Nat → List (Inc Msg)) (l : List TcpSettleEv) : Prop :=
  (∃ owed, owedState (project l) = some owed ∧ (owed.replies ≠ [] ∨ owed.aborts ≠ [])) ∨
  (∃ slot, PlaceOpen cs l slot) ∨
  ∃ nm last, NameHeld l nm ∧ lastLog (cs nm) = some last ∧
    ¬ ReceiveAnswer last.agreed (entries last.log) 1 (.Refused .ConnectionDoesNotExist) .closed

/-- "In use" is answered of a host that has something to keep, and else only of one with a place whose
connection the application released and that did not settle. -/
def InUseOk (cs : Nat → List (Inc Msg)) (l : List TcpSettleEv) (said : Bool) : Prop :=
  (InUse cs l → said = true) ∧
  (said = true → InUse cs l ∨ ∃ nm, NameGiven l nm ∧
    releasedIn ((subLog nm (toHostLog (project l))).map Tagged.ev) = true ∧
    ¬ SettledBefore l (project l).length nm)

/-- A name is left for a new connection: the last of the host's names was not given (as in `NoRoom`, RFC 9293 3.10.1). -/
def NamesLeft (l : List TcpSettleEv) : Prop :=
  ¬ ∃ nm ∈ names (toHostLog (project l)), nm % 2 ^ 64 = 2 ^ 64 - 1

/-- A write of `count` octets takes those that fit (RFC 9293 3.10.2). -/
def WriteAnswer {Message : Type} (buffer : Nat) (a : Agreed) (tr : List (Entry Message)) (count : Nat)
    (answer : core.result.Result Usize TcpError) : Stands → Prop
  | .closed => answer = .Err .ConnectionDoesNotExist
  | .listens => answer = .Err .RemoteSocketUnspecified
  | .connected =>
    if tr.any Entry.closeCall then answer = .Err .ConnectionClosing
    else (∃ n, answer = .Ok n ∧ n.val = min count (buffer - unacked a tr)) ∨
      (answer = .Err .InsufficientResources ∧ streamEnd ≤ ackedStreamOffset a (proj tr) + buffer)

/-- The ICMP error `b` says that the path of a segment in flight is smaller, as `t`: it quotes a segment of
an open connection with a sequence number sent and not acknowledged (RFC 5927 4.1). The path's estimate
must then be reduced (RFC 1191 3, RFC 8201 4). -/
def Lesson (cs : Nat → List (Inc Msg)) (l : List TcpSettleEv) (b : Bl)
    (t : fictionet_interface_datagrams.TooBig) : Prop :=
  ∃ proto e p nm last, b = .Upward (.Error proto e) ∧ e.protocol.val = 6 ∧
    fictionet_interface_datagrams.ErroredSharedASliceU8.too_big e = ok (some t) ∧
    icmpQuotedPair (tcpErroredOf e) = some p ∧ nm ∈ names (toHostLog (project l)) ∧
    p ∈ (recordAt cs (toHostLog (project l)) nm).tcbs ∧ lastLog (cs nm) = some last ∧
    (tcpErroredOf e).seqInFlight last.agreed (proj (entries last.log)) = true

/-- The connection of `nm` waits for the next hop `token`: its last segment did not go for want of it, none
went since, and it stayed open. -/
def Waiting (cs : Nat → List (Inc Msg)) (l : List TcpSettleEv) (nm token : Nat) : Prop :=
  ∃ before after, project l = before ++ .resolution (.waiting token (some nm)) :: after ∧
    (∀ other, .resolution (.waiting other (some nm)) ∉ after) ∧
    (∀ told, .resolution (.failed token told) ∉ after) ∧
    (∀ x tx more, HostEv.conn nm x ∈ toHostLog after → x.ev ≠ .entry (.sent tx more)) ∧
    ∀ mid rest, after = mid ++ rest →
      (recordAt cs (toHostLog (before ++ .resolution (.waiting token (some nm)) :: mid)) nm).tcbs ≠ []

/-- Every connection that waits for the next hop `token` and has its reports on is among those told. -/
def ToldOk (cs : Nat → List (Inc Msg)) (l : List TcpSettleEv) (token : Nat) (told : List Nat) : Prop :=
  ∀ nm last, Waiting cs l nm token → lastLog (cs nm) = some last →
    reportsOn tcpEndpointConfig (entries last.log) = true → nm ∈ told

/-! ## The statement -/

section Statement

variable {M Bf Rn Rw Ow : Type}

/-- The relation of the hosts started from one `c`. -/
abbrev HostRel (M Bf Rn Rw Ow : Type) :=
  Tcp M Bf Rn Rw Ow → List TcpSettleEv → List LayerEvSettle → Prop

/-- The form of a host started from `c`. -/
noncomputable abbrev formOf (mem : memory.Memory M Bf Rn Rw Ow) (c : TcpInit M Bf Rn Rw Ow) :=
  settleForm (c.host mem) c.key c.cookieKey c.deviceMtu.val

/-- The host `s'` made the call `q` of the application at `now`, answered `a`, after the log `l`. -/
def Made (mem : memory.Memory M Bf Rn Rw Ow) (c : TcpInit M Bf Rn Rw Ow) (Rel : HostRel M Bf Rn Rw Ow)
    (l : List TcpSettleEv) (h : List LayerEvSettle) (now : U64) (q : HostQ) (a : HostA) (s' : Tcp M Bf Rn Rw Ow) : Prop :=
  ∃ es, Rel s' (l ++ es) (h ++ [.above (.call (.inl q)), .up (.answer (.inl a))]) ∧
    (formOf mem c).At ((formOf mem c).clock l now) es ∧
    OnTime (formOf mem c) l es ((formOf mem c).clock l now) ((formOf mem c).clock l now)

/-- `who` is the name of the place `slot` the application holds, if it holds one. -/
def NameOf (l : List TcpSettleEv) (slot : Usize) (who : TcpName) : Prop :=
  who.row = slot ∧ ∀ other : TcpName, other.row = slot → NameHeld l (tcpNameId other) → other = who

/-- `t` was the lesson of an ICMP error that arrived. -/
def Taught (c : TcpInit M Bf Rn Rw Ow) (l : List TcpSettleEv) (h : List LayerEvSettle)
    (t : fictionet_interface_datagrams.TooBig) : Prop :=
  ∃ l₀ l₁ h₀ h₁ b, l = l₀ ++ l₁ ∧ h = h₀ ++ .below b :: h₁ ∧ (∃ cs, Reads c l₀ cs) ∧
    ∀ cs, Reads c l₀ cs → Lesson cs l₀ b t

/-- The host has no work earlier in `s'` than in `s`. -/
def NoSooner (m : fictionet_core.layer.Takes (Tcp M Bf Rn Rw Ow) Bl Ab Rf Ur fictionet_core.layer.NoUnit Rd Nr
    Unit) (s s' : Tcp M Bf Rn Rw Ow) : Prop :=
  ∃ w w', m.LayerInst.wake s = ok w ∧ m.LayerInst.wake s' = ok w' ∧ w.val ≤ w'.val

/-- The calls of the application are answered by `AnswerOk` (as in `CallAnswers`). -/
def Answered (mem : memory.Memory M Bf Rn Rw Ow)
    (caller : Tcp M Bf Rn Rw Ow → U64 → HostQ → Result (HostA × Tcp M Bf Rn Rw Ow))
    (c : TcpInit M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (l : List TcpSettleEv) : Prop :=
  ∀ now call octets answer read s', tcpAdmits c.deviceMtu.val (call, octets) →
    caller s now (call, octets) = ok ((answer, read), s') →
    ∀ filled ring,
      (∀ slot, ∃ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows slot = ok row ∧
        filled slot = row.isSome) →
      mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok ring →
      ∀ cs, Reads c l cs → AnswerOk mem c l cs filled ring.val.length now (call, octets) answer

/-- What the reads say. -/
def ReadsOk (mem : memory.Memory M Bf Rn Rw Ow) (f : StackFns M Bf Rn Rw Ow)
    (m : fictionet_core.layer.Takes (Tcp M Bf Rn Rw Ow) Bl Ab Rf Ur fictionet_core.layer.NoUnit Rd Nr Unit)
    (c : TcpInit M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (l : List TcpSettleEv) : Prop :=
  (∀ who, ∃ r, f.names s who = ok r ∧ (¬ NameHeld l (tcpNameId who) → r.Nothing) ∧
    (NameHeld l (tcpNameId who) → ∀ cs, Reads c l cs → ∃ last buffer,
      lastLog (cs (tcpNameId who)) = some last ∧ SendBuffer mem c who.row buffer ∧
      r.Say buffer last.agreed (entries last.log)
        (recordAt cs (toHostLog (project l)) (tcpNameId who)))) ∧
  (∀ slot, ∃ r, f.places s slot = ok r ∧
    ((∀ nm, NameGiven l nm → nameRow nm ≠ slot.val) → r.Nothing) ∧
    ∀ nm, NameGiven l nm → nameRow nm = slot.val →
      (∀ later, NameGiven l later → nameRow later = slot.val → later ≤ nm) →
      (Aborted l nm → r.Nothing) ∧
      ∀ cs, Reads c l cs → ∃ last buffer,
        lastLog (cs nm) = some last ∧ SendBuffer mem c slot buffer ∧
        r.state = stateNow last.agreed (entries last.log)
          (standsOf (recordAt cs (toHostLog (project l)) nm)) ∧
        (NameHeld l nm → r.Say buffer last.agreed (entries last.log)
          (standsOf (recordAt cs (toHostLog (project l)) nm)))) ∧
  (∃ said, f.inUse s = ok said ∧ ∀ cs, Reads c l cs → InUseOk cs l said) ∧
  (∃ said, f.namesLeft s = ok said ∧ (said = true ↔ NamesLeft l)) ∧
  -- A nonzero quick wake is the wake.
  (∃ w, f.idleWake s = ok w ∧ (w.val ≠ 0 → m.LayerInst.wake s = ok w)) ∧
  -- Whether something was put off until the layers below move on.
  (∃ said s₁, f.waitsBelow s = ok said ∧ m.LayerInst.unblocked s = ok s₁ ∧
    (said = false → s₁ = s) ∧ f.waitsBelow s₁ = ok false) ∧
  -- A segment of a connection put off waits at any time; an owed reset, up to the last two
  -- milliseconds of the host's clock.
  ∀ now hd s₁ s₂, m.LayerInst.prepare s now = ok (some hd, s₁) →
    f.isRow s₁ = ok true ∨ (formOf mem c).clock l now + 2 < 2 ^ 64 →
    m.LayerInst.deferred s₁ now = ok s₂ → f.waitsBelow s₂ = ok true

/-- The time of a SEND or a RECEIVE by place that moved `n` octets. With none the host's clock stays, as in a
call at the time 0. -/
def movedAt (n : Usize) (now : U64) : U64 := if n.val = 0 then 0#u64 else now

/-- The calls by place are calls on the name the place holds. -/
def PlaceCallsOk (mem : memory.Memory M Bf Rn Rw Ow) (f : StackFns M Bf Rn Rw Ow)
    (m : fictionet_core.layer.Takes (Tcp M Bf Rn Rw Ow) Bl Ab Rf Ur fictionet_core.layer.NoUnit Rd Nr Unit)
    (c : TcpInit M Bf Rn Rw Ow) (Rel : HostRel M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (l : List TcpSettleEv) (h : List LayerEvSettle) : Prop :=
  let right now call answer := ∀ cs, Reads c l cs →
    AnswerOk mem c l cs (fun _ => true) 0 now (call, Slice.new U8) answer
  (∀ now slot, ∃ o s' who, f.closeAt s now slot = ok (o, s') ∧ NameOf l slot who ∧
    let said : TcpHostAnswer := match o with
      | some (.Ok _) => .Taken
      | some (.Err why) => .Refused why
      | none => .Refused .ConnectionDoesNotExist
    Made mem c Rel l h now (.Close who, Slice.new U8) (said, []) s' ∧ right now (.Close who) said) ∧
  (∀ now slot, ∃ o s' who, f.abortAt s now slot = ok (o, s') ∧ NameOf l slot who ∧
    let said : TcpHostAnswer := if o = some true then .Taken else .Refused .ConnectionDoesNotExist
    Made mem c Rel l h now (.Abort who, Slice.new U8) (said, []) s' ∧ right now (.Abort who) said) ∧
  (∀ now slot data, ∃ o s', f.writeAt s now slot data = ok (o, s') ∧
    ((∀ who : TcpName, who.row = slot → ¬ NameHeld l (tcpNameId who)) → Rel s' l h ∧ ∃ why, o = .Err why) ∧
    ∀ who : TcpName, who.row = slot → NameHeld l (tcpNameId who) →
      (match o with
        | .Ok n => (∃ part : Slice U8, part.val = data.val.take n.val ∧
            Made mem c Rel l h (movedAt n now) (.SendWritten who n false, part) (.Taken, []) s') ∧
          (n.val = 0 → NoSooner m s s')
        | .Err why => Made mem c Rel l h 0#u64 (.SendWritten who (Slice.len data) false, data)
            (.Refused why, []) s') ∧
      ∀ cs, Reads c l cs → ∃ last buffer, lastLog (cs (tcpNameId who)) = some last ∧
        SendBuffer mem c slot buffer ∧ WriteAnswer buffer last.agreed (entries last.log) data.length o
          (standsOf (recordAt cs (toHostLog (project l)) (tcpNameId who)))) ∧
  (∀ now slot out, ∃ o s' out', f.readAt s now slot out = ok (o, s', out') ∧ out'.length = out.length ∧
    ((∀ who : TcpName, who.row = slot → ¬ NameHeld l (tcpNameId who)) →
      Rel s' l h ∧ o = .Err .ConnectionDoesNotExist ∧ out' = out) ∧
    ∀ who : TcpName, who.row = slot → NameHeld l (tcpNameId who) →
      match o with
      | .Ok (n, owes) => Made mem c Rel l h (movedAt n now) (.ReceiveRead who (Slice.len out), Slice.new U8)
            (.Received n, out'.val.take n.val) s' ∧
          out'.val.drop n.val = out.val.drop n.val ∧
          -- What the layers below put off is due at a later clock, and so is work near the end of the clock.
          (owes = false → n.val = 0 ∨ f.waitsBelow s = ok false ∧ callTime now < U64.max / 2 →
            NoSooner m s s') ∧
          right (movedAt n now) (.ReceiveRead who (Slice.len out)) (.Received n)
      | .Err why => Made mem c Rel l h 0#u64 (.ReceiveRead who (Slice.len out), Slice.new U8)
            (.Refused why, []) s' ∧ out' = out ∧
          right 0#u64 (.ReceiveRead who (Slice.len out)) (.Refused why))

/-- What changes nothing the log shows, and what the layers below say. -/
def BelowOk (mem : memory.Memory M Bf Rn Rw Ow) (f : StackFns M Bf Rn Rw Ow)
    (m : fictionet_core.layer.Takes (Tcp M Bf Rn Rw Ow) Bl Ab Rf Ur fictionet_core.layer.NoUnit Rd Nr Unit)
    (c : TcpInit M Bf Rn Rw Ow) (Rel : HostRel M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (l : List TcpSettleEv) (h : List LayerEvSettle) : Prop :=
  (∀ who, ∃ o back, f.room s who = ok (o, back) ∧
    match o with
    | none => Rel (back none) l h
    | some (first, second) => ∀ first' second' : Slice U8, first'.length = first.length →
        second'.length = second.length → Rel (back (some (first', second'))) l h) ∧
  (∃ s', f.setMtu s c.deviceMtu.val = ok s' ∧ Rel s' l h) ∧
  (∃ o s', f.learned s = ok (o, s') ∧ Rel s' l h ∧ f.learned s' = ok (none, s') ∧
    (∀ t, o = some t → Taught c l h t) ∧
    -- With no lesson left from before, an arrival's lesson is the next one told.
    (o = none → ∀ now b a s₁, tcpArrivalEvidence c.deviceMtu.val b → m.arrive s now b = ok (a, s₁) →
      ∃ told s₂, f.learned s₁ = ok (told, s₂) ∧
        ∀ cs, Reads c l cs → ∀ t, told = some t ↔ Lesson cs l b t)) ∧
  (∀ now, ∃ s' es, f.textWaits s now = ok s' ∧ Rel s' (l ++ es) h ∧
    (formOf mem c).At ((formOf mem c).clock l now) es ∧
    OnTime (formOf mem c) l es ((formOf mem c).clock l now) ((formOf mem c).clock l now)) ∧
  (∀ (now : U64) (token : U128) hd s₁, token ≠ 0#u128 → m.LayerInst.prepare s now = ok (some hd, s₁) →
    ∃ row s₂ s₃ es, f.isRow s₁ = ok row ∧ m.LayerInst.waiting_for_v6 s₁ token = ok s₂ ∧
      m.LayerInst.deferred s₂ now = ok s₃ ∧
      Rel s₃ (l ++ es) (h ++ [.waiting token.val, .deferred (callTime now)]) ∧
      (formOf mem c).At ((formOf mem c).clock l now) es ∧
      OnTime (formOf mem c) l es ((formOf mem c).clock l now) ((formOf mem c).clock l now) ∧
      (row = true ↔ ∃ nm, .base (.resolution (.waiting token.val (some nm))) ∈ es)) ∧
  ∀ (now : U64) (token : U128), token ≠ 0#u128 → ∃ s' told, m.LayerInst.failed_v6 s now token = ok s' ∧
    Rel s' (l ++ [.base (.resolution (.failed token.val told))]) (h ++ [.failed token.val]) ∧
    ∀ cs, Reads c l cs → ToldOk cs l token.val told

end Statement

/-- The layer `takes`, with the settlement `settle`, the calls `caller` and the functions `fns`, meets RFC
9293, answers every call by `AnswerOk`, and does for the stack what the head of this file says. -/
def StackCalls
    (takes : ∀ {M Bf Rn Rw Ow : Type}, memory.Memory M Bf Rn Rw Ow →
      fictionet_core.layer.Takes (Tcp M Bf Rn Rw Ow) Bl Ab Rf Ur fictionet_core.layer.NoUnit Rd Nr Unit)
    (settle : Settle) (caller : Caller) (fns : Fns) : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow) (_ : TcpStorageLaws mem)
    (_ : Counts mem),
    ∃ Rel : TcpInit M Bf Rn Rw Ow → HostRel M Bf Rn Rw Ow,
      Starts (startTcp mem) Rel ∧
      ∀ c, MeetsRfc (takes mem) (callsBy mem c.deviceMtu.val (settle mem) (caller mem)) (formOf mem c)
          tcpReadingWithSettle TcpProtoSpec.maxIpPayload tcpBack (fun _ _ => True) (Rel c)
          (arrivalEvidence := some (tcpArrivalEvidence c.deviceMtu.val)) ∧
        ∀ s l h, Rel c s l h → Answered mem (caller mem) c s l ∧ ReadsOk mem (fns mem) (takes mem) c s l ∧
          PlaceCallsOk mem (fns mem) (takes mem) c (Rel c) s l h ∧
          BelowOk mem (fns mem) (takes mem) c (Rel c) s l h

/-- A port drawn from the dynamic range, each as likely as any other: "49152-65535" (RFC 6335 6), "min_ephemeral
+ (random() % num_ephemeral)" (RFC 6056 3.3.1). -/
def EphemeralPort (draws : U32 → Result U16) : Prop :=
  ∀ draw, ∃ port, draws draw = ok port ∧ port.val = 49152 + draw.val % 16384

end TcpLayerAcceptance
