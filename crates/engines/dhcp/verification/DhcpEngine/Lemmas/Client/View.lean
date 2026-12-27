import DhcpEngine.Effect.Client.Base
import DhcpEngine.Effect.Send.Message
import Queue
import DhcpEngine.Record.Client.Pol

/-! # The DHCP client's runs, as the RFC spec reads them

A run of the translated client (`crates/engines/dhcp/src/lib.rs`) is a sequence of
`Client.step` calls from `Client.new`. Each call is cut into stages the way
the code is written: the call's own work (a received message, a probe
result, a command, the clock moving, an output taken), then the timers the
pump runs (`Client.pump`, at most three rounds). A stage the RFC sees is one
`Dhcp.ClientRunStep`:

* a received message, unless the client is stopped, is `.recv m false now`;
* a probe result for the address under check is `.checked inUse now`;
* `Boot` and `NetworkChanged` are `.begin r now`, `r` the lease the client
  then remembers; `Inform a` is `.startInform a now`; `RenewEarly` is
  `.timeT1 now`; `Release` is `.release now`;
* a timer is the event its kind names (`eventOf`): expiry, T2, T1, the
  choice of an offer, a start, a retransmission, a give-up.

Every message a stage queues is a datagram of that step: its RFC message
(`DhcpEngineSend.sendToMessage`), its octets (`Send.encode`, `bytesOf`) and
its addressing (`DhcpEngineSend.sendToDest`). The spec state of a step is
the client's state read through `stateOf`, with four fields the client
keeps no copy of (`Ghost`): the destination of the last initialization
message, whether its exchange has broadcast, the addresses a DHCPNAK took
from INIT-REBOOT, and the offers received (the client keeps those its
preferences accept). They change as the spec's steps change them
(`ghostNext`).

The random words of the run (`srcOf`) are the entropy source's: the word at
the index a step draws its 'xid' from, and the bounded draw each
retransmission delay is timed by. The strategy is `pol`: 4 s doubled up to
64 s, less 1 s, plus the draw (RFC 2131 §4.1); 'xid's are the words
themselves.

`MeetsRfc` is the top theorem's statement: for every lawful memory, every
configuration `Client.new` accepts and every entropy source, a run whose
clock never passes the moment the client asked to be woken at (`Timely`)
cuts into stages whose trace `Dhcp.ClientRunOk` allows; the strategy meets
`Dhcp.ClientRandomMust`; and after every call no deadline of the spec is
overdue (`DueBy`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)

namespace DhcpClientView

variable {B M V D W S E : Type}

/-- The items a queue holds, oldest first: under `QueueProofs.Holds q xs`,
`xs`. -/
def itemsOf {T : Type} {N : Usize} (q : fictionet_core.queue.Queue T N) : List T :=
  (List.range q.len.val).filterMap fun k =>
    (q.slots.val[QueueProofs.pos N.val q.head.val k]?).join

/-- The size of the buffer a send is encoded into. -/
def sendBufferBytes : Nat := 1500

/-- The zeroed buffer a send is encoded into. -/
def sendBuffer : Slice U8 :=
  Slice.from (List.replicate sendBufferBytes 0#u8)
    (by rw [List.length_replicate, sendBufferBytes]; scalar_tac)

/-- The octets of `send` (`Send.encode` into `sendBuffer`); none when the
encoder refuses. -/
def bytesOf (cfg : ClientConfig) (vals : Slice U8) (send : Send) : Dhcp.Bytes :=
  match (Send.encode send cfg vals sendBuffer).match with
  | .ok (some n, out) => ofBytes (out.val.take n.val)
  | _ => []

/-- The four spec fields the client keeps no copy of. -/
structure Ghost where
  /-- The destination of the last initialization message (`lastDst`). -/
  lastDst : Dhcp.IPv4
  /-- Whether this exchange has used the broadcast address
  (`broadcastTried`). -/
  broadcastTried : Bool
  /-- The addresses a DHCPNAK took from INIT-REBOOT (`noReuse`). -/
  noReuse : List Dhcp.IPv4
  /-- The selectable DHCPOFFERs received since the DHCPDISCOVER
  (`offers`). -/
  offers : List Dhcp.Message

/-- The ghost fields of the client `Client.new` makes. -/
def ghost0 : Ghost := ⟨Dhcp.limitedBroadcast, false, [], []⟩

/-- One stage of a call: the state before, the RFC event it is if any, the
state after. -/
structure Stage (C : Type) where
  before : C
  event : Option Dhcp.ClientEvent
  after : C

/-- A message in no client step (a fallback for payloads that do not decode,
which the client never holds). -/
def noMessage : Dhcp.Message := Dhcp.Examples.discoverMessage

section Client

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- The values arena. -/
def valsOf (c : Client B M V D W S OFFERS OUT) : Slice U8 :=
  match (inst.coreconvertAsRefSelf_ValuesSliceU8Inst.as_ref c.arenas.values).match with
  | .ok v => v
  | _ => Slice.from [] (by scalar_tac)

/-- The RFC message a received payload carries (`Dhcp.decode`). -/
def msgOf (r : Received B) : Dhcp.Message :=
  match (asRef.as_ref r.payload).match with
  | .ok sl =>
    match Dhcp.decode (ofBytes sl.val) with
    | .ok rd => rd.msg
    | .error _ => noMessage
  | _ => noMessage

/-- Whether a phase uses the leased address (BOUND, RENEWING, REBINDING). -/
def usesLease : Phase → Bool
  | .Bound | .Renewing | .Rebinding => true
  | _ => false

/-- Whether a phase keeps the offers received (SELECTING, REQUESTING). -/
def holdsOffers : Phase → Bool
  | .Selecting | .Requesting => true
  | _ => false

/-- The client's state as the RFC spec reads it. In the phases that use the
lease the remembered lease is the lease (every step into them sets both). -/
def stateOf (c : Client B M V D W S OFFERS OUT) (g : Ghost) : Dhcp.ClientState where
  phase := phaseOf c.phase
  xid := ofU32 c.xid
  sentAt := c.request_at.val
  processStartedAt := c.started_at.val
  discoverSecs := ofU16 c.discover_secs
  discoverDst := ofU32 c.discover_destination
  offers := if holdsOffers c.phase then g.offers else []
  chosen := c.chosen.map fun o => msgOf asRef o.message
  lease := c.lease.map leaseOf
  remembered := if usesLease c.phase then c.lease.map leaseOf else c.remembered.map leaseOf
  informAddr := c.inform_address.map ofU32
  unicastLeft := 0
  lastDst := g.lastDst
  broadcastTried := g.broadcastTried
  clientId := (DhcpEngineSend.clientIdOf c.config (valsOf inst c).val).map ofBytes
  htype := ofU8 c.config.htype
  hw := ofBytes (DhcpEngineSend.hwOf c.config)
  noReuse := g.noReuse
  checking := c.candidate.map leaseOf
  minLease := c.config.lease_seconds_min.val

/-- The sends a stage queued: the `Send` outputs after the ones the queue
held before. -/
def sendsIn (c c' : Client B M V D W S OFFERS OUT) : List Send :=
  ((itemsOf c'.outputs).drop (itemsOf c.outputs).length).filterMap fun o =>
    match o with
    | .Send s => some s
    | _ => none

/-- What a send is, in a step from `s` on event `e` (the `ClientSend` the
spec's step for that event names). -/
def labelOf (s : Dhcp.ClientState) (e : Dhcp.ClientEvent) (send : Send) : Dhcp.ClientSend :=
  let dst := ofU32 send.destination
  match e with
  | .boot none _ => .discover dst
  | .boot (some l) _ => .requestInitReboot l.addr
  | .startInform a _ => .inform a
  | .select o _ => .requestSelecting o s.discoverSecs s.discoverDst false
  | .timeT1 _ => match s.lease with
    | some l => .requestRenewing l.addr l.server
    | none => .discover dst
  | .timeT2 _ => match s.lease with
    | some l => .requestRebinding l.addr
    | none => .discover dst
  | .retransmit _ =>
    match s.phase with
    | .requesting => match s.chosen with
      | some o => .requestSelecting o s.discoverSecs dst true
      | none => .discover dst
    | .rebooting => match s.remembered with
      | some l => .requestInitReboot l.addr
      | none => .discover dst
    | .renewing => match s.lease with
      | some l => .requestRenewing l.addr l.server
      | none => .discover dst
    | .rebinding => match s.lease with
      | some l => .requestRebinding l.addr
      | none => .discover dst
    | .informing => match s.informAddr with
      | some a => .inform a
      | none => .discover dst
    | _ => .discover dst
  | .checked _ _ => match s.checking with
    | some l => .decline l.addr l.server
    | none => .discover dst
  | .release _ => match s.lease with
    | some l => .release l.addr l.server
    | none => .discover dst
  | _ => .discover dst

/-- The datagrams of a step from `s` on `e` that queued `sends`. -/
def outsOf (cfg : ClientConfig) (vals : Slice U8) (s : Dhcp.ClientState) (e : Dhcp.ClientEvent)
    (sends : List Send) : List (Dhcp.ClientSend × Dhcp.Message × Dhcp.Bytes × Dhcp.Dest) :=
  sends.map fun send =>
    (labelOf s e send, DhcpEngineSend.sendToMessage cfg vals.val send, bytesOf cfg vals send,
      DhcpEngineSend.sendToDest send)

/-- Whether a send starts or retransmits an initialization exchange. -/
def initSend : Dhcp.ClientSend → Bool
  | .discover _ | .requestSelecting .. | .requestInitReboot _ | .inform _ => true
  | _ => false

/-- The ghost fields after a step from `s` (with ghost `g`) on `e` to the
client state `c'`, sending `out`: as the spec's steps set `lastDst`,
`broadcastTried`, `noReuse` and `offers`. -/
noncomputable def ghostNext (g : Ghost) (s : Dhcp.ClientState) (e : Dhcp.ClientEvent)
    (c' : Client B M V D W S OFFERS OUT)
    (out : List (Dhcp.ClientSend × Dhcp.Message × Dhcp.Bytes × Dhcp.Dest)) : Ghost :=
  let sent := (out.filter fun x => initSend x.1).getLast?
  let lastDst := match sent with
    | some x => (x.2.2).2.dstIp
    | none => g.lastDst
  let broadcastTried := match sent with
    | some x =>
      if e.isRetransmit then g.broadcastTried || (x.2.2).2.dstIp == Dhcp.limitedBroadcast
      else (x.2.2).2.dstIp == Dhcp.limitedBroadcast
    | none => g.broadcastTried
  let noReuse :=
    match e with
    | .recv m _ _ =>
      if s.phase = .rebooting ∧ phaseOf c'.phase = .init ∧ m.msgType = some .nak then
        (s.remembered.map (·.addr)).toList ++ g.noReuse
      else g.noReuse
    | .checked false _ =>
      match s.checking with
      | some l => if s.phase = .requesting then g.noReuse.filter (· ≠ l.addr) else g.noReuse
      | none => g.noReuse
    | _ => g.noReuse
  let offers :=
    match e with
    | .boot _ _ => []
    | .recv m _ _ =>
      @ite _ (s.phase = .selecting ∧ s.matches m ∧ Dhcp.selectableOffer m)
        (Classical.propDecidable _) (g.offers ++ [m]) g.offers
    | .retransmit _ => if s.phase = .selecting ∧ ofU32 c'.xid ≠ s.xid then [] else g.offers
    | _ => g.offers
  ⟨lastDst, broadcastTried, noReuse, offers⟩

/-- The RFC event a due timer is, at the client's clock: a choice takes the
first offer kept. -/
def eventOf (c : Client B M V D W S OFFERS OUT) (t : Timer) : Option Dhcp.ClientEvent :=
  let now := c.now.val
  match t with
  | .Expire | .CandidateExpire => some (.expire now)
  | .Rebind => some (.timeT2 now)
  | .Renew => some (.timeT1 now)
  | .Choose =>
    match c.offers.val[0]? with
    | some (some o) => some (.select (msgOf asRef o.message) now)
    | _ => none
  | .Start =>
    match c.phase with
    | .InitReboot => some (.boot (c.remembered.map leaseOf) now)
    | _ => some (.boot none now)
  | .Retry => some (.retransmit now)
  | .GiveUp => some (.giveUp now)

/-- The pump from `c` with `fuel` rounds left ends at `c'`, running the
stages `ss` (`Client.pump`: a round fires the due timer; the pump stops when
none is due or the due one waits for room, or after three rounds). -/
inductive Pumped (entropy : E) :
    Nat → Client B M V D W S OFFERS OUT → Client B M V D W S OFFERS OUT →
      List (Stage (Client B M V D W S OFFERS OUT)) → Prop
  | spent (c) : Pumped entropy 0 c c []
  | idle (fuel c) : Client.fire asRef cl inst EInst c entropy = ok (false, c) →
      Pumped entropy (fuel + 1) c c []
  | fired (fuel c c₁ c' rest t) : Client.timer asRef cl inst c = ok (some t) →
      Client.fire asRef cl inst EInst c entropy = ok (true, c₁) →
      Pumped entropy fuel c₁ c' rest →
      Pumped entropy (fuel + 1) c c' (⟨c, eventOf asRef c t, c₁⟩ :: rest)

/-- The event of a consumed command, `c₁` the state the command left. -/
def commandEvent (cmd : Command B) (c c₁ : Client B M V D W S OFFERS OUT) : Dhcp.ClientEvent :=
  let now := c.now.val
  match cmd with
  | .Boot _ | .NetworkChanged =>
    match c₁.phase with
    | .InitReboot => .begin (c₁.remembered.map leaseOf) now
    | _ => .begin none now
  | .Inform a => .startInform (ofU32 a) now
  | .RenewEarly => .timeT1 now
  | .Release => .release now

/-- Whether `a` is a probe result for the address under check. -/
def ChecksAddress (c : Client B M V D W S OFFERS OUT) (a : Action B) : Prop :=
  match a with
  | .Probe addr _ => ∃ l, c.candidate = some l ∧ l.configuration.address = addr
  | _ => True

/-- The call did nothing: a refused tick, a message refused or handed back,
a probe that was busy, refused or not for the address under check, a busy
or refused command, an empty or refused drain. -/
def Untaken (c : Client B M V D W S OFFERS OUT) (a : Action B) (o : Observation B) : Prop :=
  match a with
  | .Tick _ => o = .Refused
  | .Receive _ => o ≠ .Consumed
  | .Probe _ _ => o ≠ .Consumed ∨ ¬ ChecksAddress c a
  | .Command _ => o ≠ .Consumed
  | .Drain => o = .Output none ∨ o = .Refused

/-- The stages of the call `a` from `c`, observed `o`, ending at `c'`: the
call's own stage, then the pump's; none for a call that did nothing. -/
def StagesOf (entropy : E) (c : Client B M V D W S OFFERS OUT) (a : Action B)
    (o : Observation B) (c' : Client B M V D W S OFFERS OUT)
    (ss : List (Stage (Client B M V D W S OFFERS OUT))) : Prop :=
  (Untaken c a o ∧ ss = [] ∧ c' = c) ∨
  match a with
  | .Tick ms =>
    o = .Consumed ∧ ∃ n rest, n.val = c.now.val + ms.val ∧
      Pumped asRef cl inst EInst entropy 3 { c with now := n } c' rest ∧
      ss = ⟨c, none, { c with now := n }⟩ :: rest
  | .Receive m =>
    o = .Consumed ∧ ∃ c₁ rest, Client.input asRef cl inst EInst c entropy m = ok c₁ ∧
      Pumped asRef cl inst EInst entropy 3 c₁ c' rest ∧
      ss = ⟨c, (match c.phase with
        | .Stopped => none
        | _ => some (.recv (msgOf asRef m) false c.now.val)), c₁⟩ :: rest
  | .Probe addr r =>
    o = .Consumed ∧ (∃ l, c.candidate = some l ∧ l.configuration.address = addr) ∧
      ∃ c₁ rest,
        (match r with
          | .Clear => Client.bind asRef cl inst c = ok c₁
          | .InUse => Client.decline asRef cl inst EInst c entropy = ok c₁) ∧
        Pumped asRef cl inst EInst entropy 3 c₁ c' rest ∧
        ss = ⟨c, some (.checked (match r with | .Clear => false | .InUse => true) c.now.val), c₁⟩ ::
          rest
  | .Command cmd =>
    o = .Consumed ∧ ∃ c₁ rest, Client.apply asRef cl inst EInst c entropy cmd = ok (.Consumed, c₁) ∧
      Pumped asRef cl inst EInst entropy 3 c₁ c' rest ∧
      ss = ⟨c, some (commandEvent cmd c c₁), c₁⟩ :: rest
  | .Drain =>
    (∃ x, o = .Output (some x)) ∧ ∃ q x ra rest,
      fictionet_core.queue.Queue.pop c.outputs = ok (some x, q) ∧
      Pumped asRef cl inst EInst entropy 3 { c with outputs := q, release_ahead := ra } c' rest ∧
      ss = ⟨c, none, { c with outputs := q, release_ahead := ra }⟩ :: rest

/-- The steps of `ss` from ghost `g`, each with the stage it came from, and
the ghost after. -/
noncomputable def stepsOf (g : Ghost) :
    List (Stage (Client B M V D W S OFFERS OUT)) →
      List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT)) × Ghost
  | [] => ([], g)
  | st :: rest =>
    match st.event with
    | none => stepsOf g rest
    | some e =>
      let s := stateOf asRef inst st.before g
      let out := outsOf st.before.config (valsOf inst st.before) s e
        (sendsIn st.before st.after)
      let g' := ghostNext g s e st.after out
      let r : Dhcp.ClientRunStep := ⟨s, e, stateOf asRef inst st.after g', out⟩
      let next := stepsOf g' rest
      ((r, st) :: next.1, next.2)

/-- The trace of the first `n` calls, each step with its stage, and the
ghost after them. -/
noncomputable def traceOf (stages : Nat → List (Stage (Client B M V D W S OFFERS OUT))) :
    Nat → List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT)) × Ghost
  | 0 => ([], ghost0)
  | n + 1 =>
    let pre := traceOf stages n
    let next := stepsOf asRef inst pre.2 (stages n)
    (pre.1 ++ next.1, next.2)

/-- The bounded draw `Client.schedule_retry` takes at entropy index `i`. -/
def drawAt (entropy : E) (i : Nat) : UInt32 :=
  match (EInst.bounded entropy (⟨BitVec.ofNat 64 i⟩ : U64) 2000#u64).match with
  | .ok x => UInt32.ofNat (min x.val 2000)
  | _ => 0

/-- The word the entropy source gives at index `i`. -/
def wordAt (entropy : E) (i : U64) : UInt32 :=
  match (EInst.word entropy i).match with
  | .ok w => UInt32.ofNat w.val
  | _ => 0

/-- The retransmission count and start of the unanswered exchange after the
first `j + 1` steps of `tr`. -/
def contextAt (tr : List Dhcp.ClientRunStep) (j : Nat) : Option (Nat × Nat) :=
  (Dhcp.clientRetryContext (tr.take (j + 1))).map fun x => (x.1, x.2.1)

/-- The random words of a trace (`Dhcp.RandomSource`): step `i` draws its
'xid' at the entropy index it starts from; the delay before retransmission
`count` of the exchange started at step `start` is timed by the draw of the
step that made that the outstanding retransmission (the first step after
which the exchange's context is `(start, count)`), which the step takes at
the last entropy index it uses (`Client.schedule_retry` is its last draw). -/
def srcOf (entropy : E) (tr : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT))) :
    Dhcp.RandomSource where
  xid i := match tr[i]? with
    | some (_, st) => wordAt EInst entropy st.before.entropy_index
    | none => 0
  jitter start count :=
    match (List.range tr.length).find? (fun j =>
        contextAt (tr.map (·.1)) j == some (start, count)) with
    | some j => match tr[j]? with
      | some (_, st) => drawAt EInst entropy (st.after.entropy_index.val - 1)
      | none => 0
    | none => 0

/-- The run's clock never passes the moment the client asked to be woken
at: a tick moves it at most to `Client.wake`. -/
def Timely (c : Client B M V D W S OFFERS OUT) (a : Action B) : Prop :=
  match a with
  | .Tick ms => ∀ w, Client.wake asRef cl inst c = ok (some w) → c.now.val + ms.val ≤ w.val
  | _ => True

/-- No deadline of the spec is overdue at the clock `now`, after the trace
`tr`: in BOUND T1, in RENEWING T2, while the address is in use or under
check its expiry are still ahead, and an unanswered initialization
exchange's retransmission deadline (`Dhcp.ClientRetryDeadlineMust`) has not
passed. -/
def DueBy (src : Dhcp.RandomSource) (tr : List Dhcp.ClientRunStep) (now : Nat) : Prop :=
  ∀ r ∈ tr.getLast?,
    (∀ l, r.s'.lease = some l →
      (r.s'.phase = .bound → ∀ t, l.t1 = some t → now < t) ∧
      (r.s'.phase = .renewing → ∀ t, l.t2 = some t → now < t) ∧
      (r.s'.usesAddress = true → ∀ t, l.expiry = some t → now < t)) ∧
    (∀ l t, r.s'.checking = some l → l.expiry = some t → now < t) ∧
    (r.s'.retryWaiting = true → ∀ start count sent,
      Dhcp.clientRetryContext tr = some (start, count, sent) →
      now ≤ sent + pol count (src.jitter start count))

end Client

/-- A received message as the code can hold one: `Received::new` built it
from its payload. `Received`'s fields are private in the Rust crate, so
`Received::new` is the only way a caller gets one; its `reading` is then
the payload's decoding. -/
def Built {B : Type} (asRef : core.convert.AsRef B (Slice U8)) (m : Received B) : Prop :=
  ∃ p, Received.new asRef p = ok (some m)

/-- A clone of a payload holds the same octets. The client keeps a clone of
the DHCPOFFER it selects (`Client::choose`), and the RFC reads that copy. -/
def CloneLaw {B : Type} (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) :
    Prop :=
  ∀ b b', cl.clone b = ok b' → asRef.as_ref b' = asRef.as_ref b

/-- The top theorem's statement: every run of the translated client from
`Client.new`, on every configuration it accepts, every lawful memory, every
payload type whose clones hold the same octets (`CloneLaw`) and every
entropy source, whose received messages are built by `Received::new` (the
only way the crate makes one) and whose clock never passes the client's
wake moment,
cuts into stages (`StagesOf`, the way the code runs) whose trace
`Dhcp.ClientRunOk` allows with the random words of the run and the strategy
`pol`, which meets `Dhcp.ClientRandomMust`; after every call no deadline of
the spec is overdue. -/
def MeetsRfc {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
    (inst : Memory M V D W S) (EInst : Entropy E) : Prop :=
  Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_ScratchSliceU8Inst
      inst.coreconvertAsMutSelf_ScratchSliceU8Inst →
  Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_ValuesSliceU8Inst
      inst.coreconvertAsMutSelf_ValuesSliceU8Inst →
  CloneLaw asRef cl →
  Dhcp.ClientRandomMust pol id ∧
  ∀ (config : ClientConfig) (arenas : Arenas M V D W S) (c0 : Client B M V D W S OFFERS OUT),
    Client.new OFFERS OUT asRef cl inst config arenas = ok (some c0) →
    ∀ (entropy : E) (n : Nat) (st : Nat → Client B M V D W S OFFERS OUT)
      (act : Nat → Action B) (obs : Nat → Observation B),
      st 0 = c0 →
      (∀ i < n, Client.step asRef cl inst EInst (st i) entropy (act i) = ok (obs i, st (i + 1))) →
      (∀ i < n, Timely asRef cl inst (st i) (act i)) →
      (∀ i < n, ∀ m, act i = .Receive m → Built asRef m) →
      ∃ stages : Nat → List (Stage (Client B M V D W S OFFERS OUT)),
        (∀ i < n, StagesOf asRef cl inst EInst entropy (st i) (act i) (obs i) (st (i + 1))
          (stages i)) ∧
        let tr := (traceOf asRef inst stages n).1
        Dhcp.ClientRunOk (ofU8 config.htype) (ofBytes (DhcpEngineSend.hwOf config))
          (config.known_server.map ofU32) (srcOf EInst entropy tr) pol id (tr.map (·.1)) ∧
        ∀ k ≤ n, DueBy (srcOf EInst entropy tr) ((traceOf asRef inst stages k).1.map (·.1))
          (st k).now.val

end DhcpClientView
