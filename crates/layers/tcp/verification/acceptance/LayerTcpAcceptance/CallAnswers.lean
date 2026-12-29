import LayerTcpAcceptance.SettleAnswers
import TcpProtoSpec.TcpAuditR3Witnesses.Core

/-! # What a call of the application must be answered

The release theorem lets TCP refuse a call with an error that has no cause: every OPEN and SEND "for
want of resources", and any call on a name it does not hold with any error. It lets a RECEIVE give
fewer octets than are ready. `CallAnswers takes settle caller` is its statement (`ReleaseWith`) with
the answers of the calls `caller` fixed, in every state they reach and under every reading of the
log (RFC 9293 3.9.1, 3.10.1 to 3.10.6):

* a call on a name the application does not hold (`NameHeld`): "connection does not exist";
* SEND, RECEIVE, CLOSE, ABORT, RELEASE, SET, STATUS on a name it holds: `NamedAnswer`. A RECEIVE gives
  the octets ready, up to the count asked for, and an error only when none is ready;
* an OPEN: refused with an error exactly when that error has a cause (`ActiveCause`, `PassiveCause`).

`CallAnswers tcpTakes Tcp.settle inPlaceCall` is what must be proved. What a STATUS says is not here,
nor the calls by place. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpTop
open fictionet_interface_streams.tcp (TcpHostAnswer TcpHostCall TcpError)

set_option autoImplicit false

namespace TcpLayerAcceptance

/-! ## The name -/

/-- The host gave the name `nm` with an OPEN. -/
def NameGiven (l : List TcpSettleEv) (nm : Nat) : Prop :=
  ∃ x ∈ subLog nm (toHostLog (project l)), x.ev.isOpen = true

/-- The application holds the name `nm`: the host gave it, the application did not abort or release
it, its place was not settled, and no later OPEN took the place. -/
def NameHeld (l : List TcpSettleEv) (nm : Nat) : Prop :=
  NameGiven l nm ∧ ¬ RecordGivenUp (subLog nm (toHostLog (project l))) ∧
    ¬ SettledBefore l (project l).length nm ∧
    ∀ later, NameGiven l later → nameRow later = nameRow nm → later ≤ nm

/-! ## The connection -/

/-- The state of a name's connection: CLOSED ("i.e., TCB does not exist"), LISTEN, or a later one. -/
inductive Stands where
  | closed
  | listens
  | connected

def standsOf : Lookup.Records Address → Stands
  | ⟨[], []⟩ => .closed
  | ⟨[], _ :: _⟩ => .listens
  | ⟨_ :: _, _⟩ => .connected

/-- The log of the name's last connection: the last with an event. A reading may end with a new log
that has none. -/
def lastLog (cs : List (Inc Msg)) : Option (Inc Msg) := (cs.filter fun c => !c.log.isEmpty).getLast?

section Answers

variable {Message : Type}

/-- The octets one connection can have acknowledged and still take a SEND: TCP counts them on from
the ISS in 2^62 positions and keeps three sequence cycles free. -/
def streamEnd : Nat := 2 ^ 62 - 3 * 2 ^ 32 - 4

/-- SEND of `count` octets with a send buffer of `buffer` octets (RFC 9293 3.10.2). "error:
insufficient resources" needs a cause: with the octets not yet acknowledged they do not fit, or the
connection's positions are used up. -/
def SendAnswer (buffer : Nat) (a : Agreed) (tr : List (Entry Message)) (count : Nat)
    (answer : TcpHostAnswer) : Stands → Prop
  | .closed => answer = .Refused .ConnectionDoesNotExist
  | .listens => answer = .Refused .RemoteSocketUnspecified
  | .connected =>
    let acked := ackedStreamOffset a (proj tr)
    let queued := written tr - acked
    if tr.any Entry.closeCall then answer = .Refused .ConnectionClosing
    else (answer = .Taken ∧ queued + count ≤ buffer) ∨
      (answer = .Refused .InsufficientResources ∧
        (buffer < queued + count ∨ streamEnd ≤ acked + buffer))

/-- The octets received in order that RECEIVE has not given yet. -/
def ready (a : Agreed) (tr : List (Entry Message)) : Nat :=
  rcvdData a (proj tr) - (receivedStream tr).length

/-- RECEIVE of up to `count` octets (RFC 9293 3.10.3). The octets ready come first, in every state.
With none, the peer's FIN is "error: connection closing"; an open connection has nothing yet; and
one that ended says how, or that there is none where nothing is left to say. -/
def ReceiveAnswer (a : Agreed) (tr : List (Entry Message)) (count : Nat) (answer : TcpHostAnswer)
    (stands : Stands) : Prop :=
  if 0 < ready a tr then ∃ n, answer = .Received n ∧ n.val = min count (ready a tr)
  else if (peerFinSeq a (proj tr)).isSome then answer = .Refused .ConnectionClosing
  else match stands with
    | .closed =>
      (∃ told why, answer = .Refused told ∧ tcpErrorMatches told why ∧ EndReportOk a tr why) ∨
        (answer = .Refused .ConnectionDoesNotExist ∧ NothingLeft a tr)
    | _ => ∃ n, answer = .Received n ∧ n.val = 0

/-- CLOSE (RFC 9293 3.10.4): a second one is "error: connection closing". -/
def CloseAnswer (tr : List (Entry Message)) (answer : TcpHostAnswer) : Stands → Prop
  | .closed => answer = .Refused .ConnectionDoesNotExist
  | _ => answer = if tr.any Entry.closeCall then .Refused .ConnectionClosing else .Taken

/-- ABORT (RFC 9293 3.10.5). It may find that the time of a TIME-WAIT is over (`over`): then the
connection does not exist. -/
def AbortAnswer (a : Agreed) (tr : List (Entry Message)) (over : Nat → Prop)
    (answer : TcpHostAnswer) : Stands → Prop
  | .closed => answer = .Refused .ConnectionDoesNotExist
  | _ => answer = .Taken ∨
    (answer = .Refused .ConnectionDoesNotExist ∧ timeWait a (proj tr) = true ∧
      over (twAnchor a (proj tr) + 2 * mslMs))

/-- RELEASE and SET. -/
def TakenUnlessClosed (answer : TcpHostAnswer) : Stands → Prop
  | .closed => answer = .Refused .ConnectionDoesNotExist
  | _ => answer = .Taken

/-- STATUS (RFC 9293 3.10.6): refused only in CLOSED. -/
def StatusAnswer (answer : TcpHostAnswer) : Stands → Prop
  | .closed => answer = .Refused .ConnectionDoesNotExist
  | _ => ∃ status, answer = .Status status

/-- The answer to a call on the name of a connection with the log `tr`. A SEND is of the `sent` octets
that come with the call: the host is told that number, not the count of the call
(`inPlaceCall`). -/
def NamedAnswer (buffer : Nat) (a : Agreed) (tr : List (Entry Message)) (over : Nat → Prop)
    (stands : Stands) (sent : Nat) (answer : TcpHostAnswer) : TcpHostCall → Prop
  | .SendWritten _ _ _ => SendAnswer buffer a tr sent answer stands
  | .ReceiveRead _ count => ReceiveAnswer a tr count.val answer stands
  | .Close _ => CloseAnswer tr answer stands
  | .Abort _ => AbortAnswer a tr over answer stands
  | .Release _ | .Set _ _ => TakenUnlessClosed answer stands
  | .Status _ => StatusAnswer answer stands
  | .OpenActive .. | .OpenPassive .. => False

end Answers

/-! ## OPEN -/

/-- The place has a connection past LISTEN. -/
def PlaceConnected (cs : Nat → List (Inc Msg)) (l : List TcpSettleEv) (slot : Nat) : Prop :=
  ∃ nm ∈ names (toHostLog (project l)), nameRow nm = slot ∧
    (recordAt cs (toHostLog (project l)) nm).tcbs ≠ []

/-- The place is in LISTEN. -/
def PlaceListens (cs : Nat → List (Inc Msg)) (l : List TcpSettleEv) (slot : Nat) : Prop :=
  ∃ nm ∈ names (toHostLog (project l)), nameRow nm = slot ∧
    (recordAt cs (toHostLog (project l)) nm).listening ≠ []

/-- No room for a new connection in the place (RFC 9293 3.10.1): it holds no row (`filled`), or its
last connection still owes a report, or the last of the host's names was given. -/
def NoRoom (filled : Bool) (l : List TcpSettleEv) (slot : Nat) : Prop :=
  filled = false ∨ ReportWaits l slot ∨ ∃ nm ∈ names (toHostLog (project l)), nm % 2 ^ 64 = 2 ^ 64 - 1

/-- A SYN,ACK with a cookie for the pair is not sent yet. -/
def CookieWaits (l : List TcpSettleEv) (p : Lookup.Pair Address) : Prop :=
  ∃ owed, owedState (project l) = some owed ∧ ∃ r ∈ owed.replies, r.syn = true ∧ r.pair = p

/-- A reset goes before a SYN of the same pair. The resets not sent yet of the place's last connection and of other
aborted connections of the pair do not all fit in the host's `ring` places. -/
def ResetsStuck (ring : Nat) (l : List TcpSettleEv) (slot : Nat) (p : Lookup.Pair Address) : Prop :=
  ∃ owed, owedState (project l) = some owed ∧ ∃ first : List (Nat × QueuedReply), first.Sublist owed.aborts ∧
    (∀ r ∈ first, nameRow r.1 = slot ∨ r.2.pair = p) ∧ ring < owed.replies.length + first.length

/-- The causes to refuse an active OPEN of the pair `p` in the place `slot` (RFC 9293 3.10.1,
3.9.1.1). TCP chooses no local port: an OPEN from port 0 is refused (`rfc/tcp/DEVIATIONS.md`, the
entry on it). In LISTEN it is refused, where the RFC changes the connection from passive to active
(`rfc/tcp/DEVIATIONS.md`, the entry on an active OPEN and a listener). -/
inductive ActiveCause (cs : Nat → List (Inc Msg)) (filled : Bool) (ring : Nat)
    (l : List TcpSettleEv) (slot : Nat) (p : Lookup.Pair Address) : TcpError → Prop where
  | localPort (none_ : p.localSocket.port = 0) : ActiveCause cs filled ring l slot p .ConnectionIllegal
  | port (none_ : p.remoteSocket.port = 0) : ActiveCause cs filled ring l slot p .RemoteSocketUnspecified
  | address (none_ : ∃ net, network p = some net ∧ net.remoteUnspecified = true) :
      ActiveCause cs filled ring l slot p .RemoteSocketUnspecified
  | versions (mixed : network p = none) : ActiveCause cs filled ring l slot p .InvalidRemote
  | group (one : ∃ net, network p = some net ∧ net.remoteGroup = true) :
      ActiveCause cs filled ring l slot p .InvalidRemote
  | connected (here : PlaceConnected cs l slot) :
      ActiveCause cs filled ring l slot p .ConnectionAlreadyExists
  | taken (elsewhere : p ∈ (held cs (toHostLog (project l))).tcbs) :
      ActiveCause cs filled ring l slot p .ConnectionAlreadyExists
  /-- A refusal of this host's own, which no rule of the RFC asks for (`rfc/tcp/DEVIATIONS.md`). -/
  | cookie (waits : CookieWaits l p) : ActiveCause cs filled ring l slot p .ConnectionAlreadyExists
  | room (no : NoRoom filled l slot) : ActiveCause cs filled ring l slot p .InsufficientResources
  | resets (stuck : ResetsStuck ring l slot p) : ActiveCause cs filled ring l slot p .InsufficientResources
  | listens (here : PlaceListens cs l slot) :
      ActiveCause cs filled ring l slot p .InsufficientResources

/-- The causes to refuse a passive OPEN in the place `slot` (RFC 9293 3.10.1). -/
inductive PassiveCause (cs : Nat → List (Inc Msg)) (filled : Bool) (ring : Nat)
    (l : List TcpSettleEv) (slot : Nat) : TcpError → Prop where
  | listens (here : PlaceListens cs l slot) :
      PassiveCause cs filled ring l slot .RemoteSocketUnspecified
  | connected (here : PlaceConnected cs l slot) :
      PassiveCause cs filled ring l slot .ConnectionAlreadyExists
  | room (no : NoRoom filled l slot) : PassiveCause cs filled ring l slot .InsufficientResources
  | reset (stuck : ResetStuck ring l slot) : PassiveCause cs filled ring l slot .InsufficientResources

/-- An OPEN in the place `slot` gives a name of the place when nothing refuses it, and else an error
that has a cause. -/
def OpenAnswer (slot : Usize) (cause : TcpError → Prop) : TcpHostAnswer → Prop
  | .Named who => who.row = slot ∧ ∀ why, ¬ cause why
  | .Refused why => cause why
  | _ => False

/-- An active OPEN from port 0 is not named: it has a cause to be refused. -/
theorem open_from_port_zero_refused {cs : Nat → List (Inc Msg)} {filled : Bool} {ring : Nat}
    {l : List TcpSettleEv} {slot : Usize} {p : Lookup.Pair Address} {who} (none_ : p.localSocket.port = 0) :
    ¬ OpenAnswer slot (ActiveCause cs filled ring l slot.val p) (.Named who) :=
  fun named => named.2 _ (.localPort none_)

/-- From any other port the OPEN is not "illegal for this process". -/
theorem open_from_a_port_legal {cs : Nat → List (Inc Msg)} {filled : Bool} {ring : Nat}
    {l : List TcpSettleEv} {slot : Usize} {p : Lookup.Pair Address} (some_ : p.localSocket.port ≠ 0) :
    ¬ OpenAnswer slot (ActiveCause cs filled ring l slot.val p) (.Refused .ConnectionIllegal) :=
  fun cause => by cases cause; exact some_ ‹_›

/-! ## The statement -/

/-- The octets of the send buffer the caller gave the place `slot`. -/
def SendBuffer {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (c : TcpInit M Bf Rn Rw Ow) (slot : Usize) (octets : Nat) : Prop :=
  ∃ row room, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row c.arenas.rows slot =
      ok (some row) ∧
    mem.coreconvertAsRefSelf_BufferSliceU8Inst.as_ref row.send_buffer.storage = ok room ∧
    room.val.length = octets

/-- The call's time, or one the host has seen, is at or past `t`. -/
def Reached (l : List TcpSettleEv) (now : U64) (t : Nat) : Prop :=
  t ≤ now.val ∨ ∃ e ∈ project l, ∃ seen, CallsEv.time e = some seen ∧ t ≤ seen

/-- The answer to the call `asked` at `now` on a host started from `c`, its log `l` read as `cs`. `filled` says
whether a place holds a row, and `ring` is how many resets the host can hold. -/
def AnswerOk {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow) (c : TcpInit M Bf Rn Rw Ow)
    (l : List TcpSettleEv) (cs : Nat → List (Inc Msg)) (filled : Usize → Bool) (ring : Nat)
    (now : U64) (asked : HostQ) (answer : TcpHostAnswer) : Prop :=
  let named (who : fictionet_interface_streams.tcp.TcpName) : Prop :=
    (¬ NameHeld l (tcpNameId who) → answer = .Refused .ConnectionDoesNotExist) ∧
    (NameHeld l (tcpNameId who) → ∃ last buffer,
      lastLog (cs (tcpNameId who)) = some last ∧ SendBuffer mem c who.row buffer ∧
      NamedAnswer buffer last.agreed (entries last.log) (Reached l now)
        (standsOf (recordAt cs (toHostLog (project l)) (tcpNameId who))) asked.2.length
        answer asked.1)
  match asked.1 with
  | .OpenActive slot la lp ra rp =>
    OpenAnswer slot (ActiveCause cs (filled slot) ring l slot.val
      ⟨⟨tcpToAddr la, UInt16.ofNat lp.val⟩, ⟨tcpToAddr ra, UInt16.ofNat rp.val⟩⟩) answer
  | .OpenPassive slot _ _ => OpenAnswer slot (PassiveCause cs (filled slot) ring l slot.val) answer
  | .SendWritten who _ _ | .ReceiveRead who _ | .Close who | .Release who | .Abort who
  | .Status who | .Set who _ => named who

/-- A caller of the host's calls, on any storage. -/
abbrev Caller := ∀ {M Bf Rn Rw Ow : Type}, memory.Memory M Bf Rn Rw Ow →
  Tcp M Bf Rn Rw Ow → U64 → HostQ → Result (HostA × Tcp M Bf Rn Rw Ow)

/-- TCP's API with `settle` for its settlement and `caller` for the calls of the application. -/
def callsBy {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow) (deviceMtu : U32)
    (settle : Tcp M Bf Rn Rw Ow → Usize → Result (Bool × Tcp M Bf Rn Rw Ow))
    (caller : Tcp M Bf Rn Rw Ow → U64 → HostQ → Result (HostA × Tcp M Bf Rn Rw Ow)) :
    Api (Tcp M Bf Rn Rw Ow) TcpSettleCall TcpSettleAnswer :=
  { settlesBy mem deviceMtu settle with
    call := fun s now q =>
      match q with
      | .inl asked => do
          let (answer, s') ← caller s now asked
          ok (.inl answer, s')
      | q => (settlesBy mem deviceMtu settle).call s now q }

/-- The layer `takes`, with the settlement `settle` and the calls `caller`, meets RFC 9293, and every
call is answered by `AnswerOk`. -/
def CallAnswers
    (takes : ∀ {M Bf Rn Rw Ow : Type}, memory.Memory M Bf Rn Rw Ow →
      fictionet_core.layer.Takes (Tcp M Bf Rn Rw Ow) Bl Ab Rf Ur fictionet_core.layer.NoUnit Rd Nr Unit)
    (settle : Settle) (caller : Caller) : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow) (_ : TcpStorageLaws mem)
    (_ : Counts mem),
    ∃ Rel : TcpInit M Bf Rn Rw Ow → Tcp M Bf Rn Rw Ow → List TcpSettleEv → List LayerEvSettle → Prop,
      Starts (startTcp mem) Rel ∧
      ∀ c, MeetsRfc (takes mem) (callsBy mem c.deviceMtu.val (settle mem) (caller mem))
          (settleForm (c.host mem) c.key c.cookieKey c.deviceMtu.val) tcpReadingWithSettle
          TcpProtoSpec.maxIpPayload tcpBack (fun _ _ => True) (Rel c)
          (arrivalEvidence := some (tcpArrivalEvidence c.deviceMtu.val)) ∧
        ∀ s l h, Rel c s l h → ∀ now call octets answer read s',
          tcpAdmits c.deviceMtu.val (call, octets) →
          caller mem s now (call, octets) = ok ((answer, read), s') →
          ∀ filled ring,
            (∀ slot, ∃ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows slot =
              ok row ∧ filled slot = row.isSome) →
            mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok ring →
            ∀ cs, Reads c l cs → AnswerOk mem c l cs filled ring.val.length now (call, octets) answer

/-! ## Wrong hosts -/

/-- Every OPEN is refused for want of resources; the other calls run. -/
def refusesOpens : Caller := fun mem s now asked =>
  match asked.1 with
  | .OpenActive .. | .OpenPassive .. => ok ((.Refused .InsufficientResources, []), s)
  | _ => inPlaceCall mem s now asked

/-- Every CLOSE is refused for want of resources; the other calls run. -/
def refusesCloses : Caller := fun mem s now asked =>
  match asked.1 with
  | .Close _ => ok ((.Refused .InsufficientResources, []), s)
  | _ => inPlaceCall mem s now asked

private theorem no_names : names (toHostLog (project [])) = [] := rfl

/-- A new host with a free place must open it, so one that refuses every OPEN is not TCP. -/
theorem refused_opens_refused : ¬ CallAnswers tcpTakes Tcp.settle refusesOpens := by
  intro claim
  obtain ⟨Rel, starts, meets⟩ := claim heapMem heap_laws heap_counts
  obtain ⟨s, row, made, found⟩ := heap_first_row
  obtain ⟨o, given, start⟩ := starts heapInit
  have start := start s (Library.ok_inj (given.symm.trans made))
  obtain ⟨cs, reads⟩ := reads_nil heapInit
  obtain ⟨ring, -, holds, -⟩ := heap_laws.owed s.owed
  have rows : ∀ slot, ∃ row, heapMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows slot =
      ok row := fun slot =>
    let ⟨value, _, read, _⟩ := heap_laws.read_row_mut s.rows slot
    ⟨value, read⟩
  choose rowAt readRow using rows
  have cause : PassiveCause cs (rowAt 0#usize).isSome ring.val.length [] 0 .InsufficientResources :=
    (meets heapInit).2 s [] [] start 0#u64 (.OpenPassive 0#usize 80#u16 .Any) (Slice.new U8)
      (.Refused .InsufficientResources) [] s trivial rfl (fun slot => (rowAt slot).isSome) ring
      (fun slot => ⟨rowAt slot, readRow slot, rfl⟩) holds cs reads
  have here : rowAt 0#usize = some row := Library.ok_inj ((readRow 0#usize).symm.trans found)
  cases cause with
  | room no =>
    rcases no with empty | waits | ⟨nm, inside, -⟩
    · rw [here] at empty; cases empty
    · obtain ⟨reports, none_, r, inside, -⟩ := waits
      obtain rfl : reports = [] := (Option.some.inj none_).symm
      cases inside
    · rw [no_names] at inside; cases inside
  | reset stuck =>
    obtain ⟨owed, none_, ⟨r, inside, -⟩, -⟩ := stuck
    obtain rfl : owed = OwedState.empty := (Option.some.inj none_).symm
    cases inside

/-- A name the host never gave is no connection, and no other error says so. -/
theorem refused_closes_refused : ¬ CallAnswers tcpTakes Tcp.settle refusesCloses := by
  intro claim
  obtain ⟨Rel, starts, meets⟩ := claim topMem top_laws top_counts
  obtain ⟨o, given, start⟩ := starts topInit
  have start := start topHost (Library.ok_inj (given.symm.trans top_starts))
  obtain ⟨cs, reads⟩ := reads_nil topInit
  have answered := (meets topInit).2 topHost [] [] start 0#u64
    (.Close { row := 0#usize, generation := 1#u64 }) (Slice.new U8) (.Refused .InsufficientResources)
    [] topHost trivial rfl (fun _ => false) (sl1 owedRst) (fun _ => ⟨none, rfl, rfl⟩) rfl cs reads
  have gone := answered.1 fun ⟨⟨x, inside, _⟩, _⟩ => nomatch inside
  cases gone

/-! ## RECEIVE on written-out logs

A connection takes two octets, acknowledges them and does not read them. -/

section Receive

open TcpAuditR3Witnesses

private def twoReady : List (Entry Unit) :=
  [.user 0 (.openActive (some addr1) false none), .sent openSyn sMore, .received peerSynAck rMore,
    .sent synAckAck sMore, .received (mkRx 15 5001 1001 fAck 5001 (data := [65, 66])) rMore,
    .sent (mkTx 16 1001 5003 fAck) sMore]

private theorem two_ready : ready agreed twoReady = 2 := by decide +kernel

/-- What is ready must be given, up to the count. -/
theorem receive_gives_the_octets_ready : ReceiveAnswer agreed twoReady 5 (.Received 2#usize) .connected ∧
    ReceiveAnswer agreed twoReady 1 (.Received 1#usize) .connected := by
  constructor <;> simp only [ReceiveAnswer, two_ready] <;> exact ⟨_, rfl, rfl⟩

/-- A RECEIVE that gives fewer, that gives none, or that refuses, is refused. -/
theorem short_receive_refused :
    ¬ ReceiveAnswer agreed twoReady 5 (.Received 1#usize) .connected ∧
    ¬ ReceiveAnswer agreed twoReady 5 (.Received 0#usize) .connected ∧
    ∀ why, ¬ ReceiveAnswer agreed twoReady 5 (.Refused why) .connected := by
  simp only [ReceiveAnswer, two_ready]
  refine ⟨?_, ?_, fun why => ?_⟩ <;> rintro ⟨n, same, count⟩
  · cases same; exact absurd count (by decide)
  · cases same; exact absurd count (by decide)
  · cases same

/-- A SEND of ten octets into an empty buffer of 512 is taken: "insufficient resources" is refused. -/
theorem send_with_room_refusal_refused :
    ¬ SendAnswer 512 agreed twoReady 10 (.Refused .InsufficientResources) .connected ∧
    SendAnswer 512 agreed twoReady 10 .Taken .connected := by
  have open_ : twoReady.any Entry.closeCall = false := by decide +kernel
  have acked : ackedStreamOffset agreed (proj twoReady) = 0 := by decide +kernel
  have none_ : written twoReady = 0 := by decide +kernel
  simp only [SendAnswer, open_, acked, none_]
  refine ⟨?_, .inl ⟨trivial, by decide⟩⟩
  rintro (⟨other, -⟩ | ⟨-, full | spent⟩)
  · cases other
  · exact absurd full (by decide)
  · exact absurd spent (by decide)

end Receive

end TcpLayerAcceptance
