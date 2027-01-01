import DhcpEngine.Lemmas.Client.View
import DhcpEngine.Effect.Client.Encode.Accept

/-! # The invariant of a DHCP client run

`Inv config vals entropy c g T` relates the translated client `c`
(`crates/engines/dhcp/src/lib.rs`), the ghost fields `g` the client keeps no copy
of, and the steps `T` the run has made so far, each with the stage it came
from (`DhcpClientView.stepsOf`). It holds at every stage boundary: after a
call's own stage and after every round of the pump.

* The configuration is the one the builder stored: a known server is a host
  address, its lists read as `vals`, and its messages fit (`Accepted`).
* The output queue holds `itemsOf inst c.outputs`, with room for every output the
  code pushes without checking for room first (`unchecked`: the lease
  timers' sends and the expiry notice).
* `Shape`: the fields each phase sets.
* The run so far: its last step ends in the client's state read through
  `stateOf`, at or before the clock; its last picked 'xid' is the client's;
  an unanswered exchange is the one the client retransmits, at the moment
  `pol` gives (`retry`); and no deadline of the last state is passed, other
  than at the moment of the last step itself (`DueLe`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)
open DhcpAddress (num)

namespace DhcpClientView

/-! ## Rules across the messages of a run -/

/-- The 'client identifier' option every message of the run carries
(`DhcpEngineSend.sendToMessage`, option 61). -/
def sessionCid (config : ClientConfig) (vals : Slice U8) : Option Dhcp.Bytes :=
  (DhcpEngineSend.clientIdOf config vals.val).map DhcpEngineSend.specBytes

/-- The 'parameter request list' every DHCPDISCOVER and DHCPREQUEST of the
run carries (option 55, `Prl.Configured`). -/
def sessionPrl (config : ClientConfig) (vals : Slice U8) : Option Dhcp.Bytes :=
  config.prl.map fun sp => DhcpEngineSend.specBytes (DhcpEngineSend.spanOctets vals.val sp)

/-- A message carries the run's client identifier, and if it is a
DHCPDISCOVER or DHCPREQUEST, the run's parameter request list. -/
def SessionFacts (cid prl : Option Dhcp.Bytes) (m : Dhcp.Message) : Prop :=
  m.opts 61 = cid ∧ (m.msgType = some .discover ∨ m.msgType = some .request → m.opts 55 = prl)

/-- Messages that all carry the same client identifier and parameter request
list meet `Dhcp.ClientSessionMust`. -/
theorem session_must_of (cid prl : Option Dhcp.Bytes) (msgs : List Dhcp.Message)
    (h : ∀ m ∈ msgs, SessionFacts cid prl m) : Dhcp.ClientSessionMust msgs := by
  intro i j _ hi hj
  have ha := h _ (List.getElem_mem hi)
  have hb := h _ (List.getElem_mem hj)
  refine ⟨ha.1.trans hb.1.symm, fun hd l hl hbt => ?_⟩
  rw [hb.2 hbt, ← ha.2 (Or.inl hd), hl]

/-! ## Deadlines -/

/-- No deadline of the last state of `tr` has passed at the clock `now`:
the `≤` form of `DueBy`, which holds at every stage boundary (a tick may
stop the clock at a deadline before the pump runs). A lease's T1, T2 and
expiry may also lie behind the last step's own time (a DHCPACK may give a
T1 already past), as `Dhcp.ClientDeadlineMust` allows. -/
def DueLe (src : Dhcp.RandomSource) (tr : List Dhcp.ClientRunStep) (now : Nat) : Prop :=
  ∀ r ∈ tr.getLast?,
    (∀ l, r.s'.lease = some l →
      (r.s'.phase = .bound → ∀ t, l.t1 = some t → now ≤ max r.e.time t) ∧
      (r.s'.phase = .renewing → ∀ t, l.t2 = some t → now ≤ max r.e.time t) ∧
      (r.s'.usesAddress = true → ∀ t, l.expiry = some t → now ≤ max r.e.time t)) ∧
    (∀ l t, r.s'.checking = some l → l.expiry = some t → now ≤ max r.e.time t) ∧
    (r.s'.retryWaiting = true → ∀ start count sent,
      Dhcp.clientRetryContext tr = some (start, count, sent) →
      now ≤ sent + pol count (src.jitter start count))

section Inv

variable {B M O Q V W S E : Type}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S) (OUT : Nat) (EInst : Entropy E)

/-- The outputs the code can push without checking for room first, from
this state on: the sends of T1 and T2 and the notice of the expiry, which
the pump runs whatever the queue holds (`Client.fire`). -/
def unchecked (c : Client B M O Q V W S) : Nat :=
  match c.lease with
  | none => 0
  | some _ =>
    match c.phase with
    | .Bound => 3
    | .Renewing => 2
    | _ => 1

/-- A lease's times are in order (RFC 2131 §4.4.5: "T1 MUST be earlier
than T2, which, in turn, MUST be earlier than the time at which the
client's lease will expire"). -/
def TimesOk (l : Lease B) : Prop :=
  Dhcp.LeaseTimesOk (leaseOf l).t1 (leaseOf l).t2 (leaseOf l).expiry

/-- A held DHCPOFFER as the RFC reads it: `Received::new` built its message,
and the fields the code keeps from its reading (`xid`, `yiaddr`, the
server identifier it collected) are the decoded message's. -/
def OfferMsgOk (o : Offer B) : Prop :=
  Built asRef o.message ∧
    (msgOf asRef o.message).xid = ofU32 o.message.reading.header.xid ∧
    (msgOf asRef o.message).yiaddr = ofU32 o.message.reading.header.yiaddr ∧
    (msgOf asRef o.message).serverId = some (ofU32 (num o.server))

/-- Whether the exchange has sent to the limited broadcast address, as
`Client.broadcast_tried` computes it. -/
def triedOf (c : Client B M O Q V W S) : Bool :=
  c.known_tried ||
    match c.phase with
    | .Requesting => decide (c.discover_destination = DhcpAddress.broadcast)
    | _ => c.config.known_server.isNone

/-- What the client waits for besides a retransmission of its first exchange is not past: the pause
before it starts or sends again for its lease, and the end of the window in which it collects
offers, which runs only while it keeps one. -/
structure Waits (c : Client B M O Q V W S) : Prop where
  pause : c.phase = .Init ∨ c.phase = .InitReboot ∨ c.phase = .Renewing ∨ c.phase = .Rebinding →
    ∀ t, c.next_at = some t → c.now.val ≤ t.val
  window : c.phase = .Selecting → ∀ t, c.choose_at = some t →
    0 < c.offer_count.val ∧ c.now.val ≤ t.val

/-- A stopped client holds no lease, remembered lease, candidate, offers, or
chosen offer. -/
structure StoppedClean (c : Client B M O Q V W S) : Prop where
  lease : c.lease = none
  remembered : c.remembered = none
  candidate : c.candidate = none
  offer_count : c.offer_count = 0#usize
  chosen : c.chosen = none

/-- The fields each phase sets. -/
structure Shape (c : Client B M O Q V W S) : Prop where
  /-- Only BOUND, RENEWING and REBINDING hold a lease. -/
  lease_phase : c.lease.isSome = true → usesLease c.phase = true
  /-- A lease under check is held only in REQUESTING or REBOOTING, with
  nothing to retransmit. -/
  candidate_phase : c.candidate.isSome = true →
    (c.phase = .Requesting ∨ c.phase = .Rebooting) ∧ c.next_at = none
  lease_times : ∀ l, c.lease = some l → TimesOk l
  candidate_times : ∀ l, c.candidate = some l → TimesOk l
  remembered_times : ∀ l, c.remembered = some l → TimesOk l
  /-- The exchange started no later than the clock. -/
  started_le : c.started_at.val ≤ c.now.val
  /-- The time the lease counts from is not after the clock. -/
  request_le : c.request_at.val ≤ c.now.val
  /-- INIT and INIT-REBOOT hold no exchange (`Client.restart`). -/
  init_clean : c.phase = .Init ∨ c.phase = .InitReboot →
    c.chosen = none ∧ c.inform_address = none ∧ c.known_tried = false ∧ c.candidate = none
  /-- REBOOTING holds no offer. -/
  reboot_offers : c.phase = .Rebooting → c.offer_count = 0#usize ∧ c.chosen = none
  /-- The phases that use the lease hold no offer. -/
  lease_clean : usesLease c.phase = true → c.offer_count = 0#usize ∧ c.chosen = none
  /-- A stopped client holds nothing. -/
  stopped_clean : c.phase = .Stopped → StoppedClean c
  /-- What each waiting phase retransmits is set. -/
  requesting_chosen : c.phase = .Requesting → c.chosen.isSome = true
  rebooting_remembered : c.phase = .Rebooting → c.remembered.isSome = true
  renewing_lease : c.phase = .Renewing ∨ c.phase = .Rebinding → c.lease.isSome = true
  informing_address : c.phase = .Informing → c.inform_address.isSome = true
  /-- An INFORM address only in INFORMING or INFORMED. -/
  inform_phase : c.inform_address.isSome = true → c.phase = .Informing ∨ c.phase = .Informed
  /-- INIT-REBOOT and REBOOTING only while no DHCPNAK refused a remembered
  address. -/
  reboot_ok : c.phase = .InitReboot ∨ c.phase = .Rebooting → c.reboot_rejected = false
  /-- In SELECTING a retransmitted DHCPDISCOVER went to the limited
  broadcast address. -/
  known_dst : c.phase = .Selecting → c.known_tried = true →
    c.discover_destination = DhcpAddress.broadcast
  /-- Every server a lease names is a host address (RFC 2131 §4.1, unicast
  requests go to it). -/
  server_host : ∀ l, c.lease = some l ∨ c.remembered = some l ∨ c.candidate = some l →
    Dhcp.hostAddress (ofU32 (num l.server)) = true
  /-- The outstanding 'xid' is the last the client picked. -/
  xid_last : c.phase = .Selecting ∨ c.phase = .Requesting ∨ c.phase = .Rebooting ∨
    c.phase = .Renewing ∨ c.phase = .Rebinding ∨ c.phase = .Informing →
    c.last_xid = some c.xid
  /-- Every offer held in SELECTING is a selectable DHCPOFFER of the
  outstanding DHCPDISCOVER. -/
  offer_rows : c.phase = .Selecting → ∀ k < c.offer_count.val, ∃ o,
    (rowsOf inst c.offers)[k]? = some (some o) ∧ OfferMsgOk asRef o ∧
      Dhcp.selectableOffer (msgOf asRef o.message) ∧ o.message.reading.header.xid = c.xid
  /-- The chosen offer is a selectable DHCPOFFER. -/
  chosen_ok : ∀ o, c.chosen = some o →
    OfferMsgOk asRef o ∧ Dhcp.selectableOffer (msgOf asRef o.message)

/-- The invariant of a run (see the module comment). `T` is the run so far,
each step with its stage; `vals` the values arena's octets. -/
structure Inv (config : ClientConfig) (vals : Slice U8) (entropy : E)
    (c : Client B M O Q V W S) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M O Q V W S))) : Prop where
  config_eq : c.config = config
  values : inst.coreconvertAsRefSelf_ValuesSliceU8Inst.as_ref c.values = ok vals
  /-- A known server is a host address (RFC 2131 §4.4.4). -/
  known : ∀ a, config.known_server = some a → Dhcp.hostAddress (ofU32 (num a)) = true
  queue : Queued inst OUT c.outputs (itemsOf inst c.outputs)
  queue_room : (itemsOf inst c.outputs).length + unchecked c ≤ OUT
  shape : Shape asRef inst c
  /-- The configuration's messages fit and encode. -/
  accepted : DhcpClientEncode.Accepted config vals.val
  /-- Before the first step the client has not started. -/
  start : T = [] → c.phase = .Stopped ∧ c.lease = none ∧ c.candidate = none ∧ g = ghost0
  /-- The last step ends in the client's state, at or before its clock. -/
  last_state : ∀ r ∈ (T.map (·.1)).getLast?,
    r.s' = stateOf asRef inst c g ∧ r.e.time ≤ c.now.val
  /-- The last 'xid' picked since the client last started is the client's. -/
  last_xid : Dhcp.lastXid (T.map (·.1)) = c.last_xid.map ofU32
  /-- An unanswered initialization exchange is retransmitted at the moment
  `pol` gives with the draw `srcOf` names for it. -/
  retry : ∀ start count sent,
    Dhcp.clientRetryContext (T.map (·.1)) = some (start, count, sent) →
    c.tries.val = count + 1 ∧ c.candidate = none ∧
    ∃ t, c.next_at = some t ∧ t.val = sent + pol count ((srcOf EInst entropy T).jitter start count)
  due : DueLe (srcOf EInst entropy T) (T.map (·.1)) c.now.val
  /-- The scratch arena holds a whole message (`Builder.build_in` checks
  `layout`'s `dhcp::MAX_MESSAGE` octets; the receive path keeps its length). -/
  scratch_room : ∀ sc, inst.coreconvertAsRefSelf_ScratchSliceU8Inst.as_ref c.scratch = ok sc →
    65507 ≤ sc.val.length
  /-- No address is barred from INIT-REBOOT while no DHCPNAK refused one. -/
  no_reuse : c.reboot_rejected = false → g.noReuse = []
  /-- In a waiting phase the spec's `broadcastTried` is the code's. -/
  tried : c.phase = .Selecting ∨ c.phase = .Requesting ∨ c.phase = .Rebooting ∨
    c.phase = .Informing → g.broadcastTried = triedOf c
  /-- In SELECTING every offer kept is one of the offers received. -/
  collected : c.phase = .Selecting → ∀ k < c.offer_count.val, ∀ o,
    (rowsOf inst c.offers)[k]? = some (some o) → msgOf asRef o.message ∈ g.offers
  /-- A waiting client has an outstanding exchange. -/
  ctx_some : (stateOf asRef inst c g).retryWaiting = true →
    (Dhcp.clientRetryContext (T.map (·.1))).isSome = true
  /-- The clock never passes `LIMIT` (`Client.advance` refuses to). -/
  now_le : c.now.val ≤ 2 ^ 62
  waits : Waits c

variable {OUT}

/-- In INIT-REBOOT and REBOOTING no address is barred from reuse. -/
theorem Inv.reboot_addr {config : ClientConfig} {vals : Slice U8} {entropy : E}
    {c : Client B M O Q V W S} {g : Ghost}
    {T : List (Dhcp.ClientRunStep × Stage (Client B M O Q V W S))}
    (h : Inv asRef inst OUT EInst config vals entropy c g T)
    (hp : c.phase = .InitReboot ∨ c.phase = .Rebooting) (a : Dhcp.IPv4) : a ∉ g.noReuse := by
  rw [h.no_reuse (h.shape.reboot_ok hp)]
  simp

end Inv

/-! # What each stage of a DHCP client call must do

Each local operation is cut into stages (`DhcpClientView.CallSpec`): the
call's own stage, then the pump's rounds. Each kind of stage has one
contract here, a named `Prop`:

* own stages: `TickOk` (the clock moves; no step), `ReceiveOk`
  (`Client.input`), `ProbeOk` (`Client.bind` / `Client.decline` on the lease
  under check), `CommandOk` (`Client.apply`), `DrainOk` (an output taken; no
  step);
* pump rounds, one per timer kind: `ExpireOk`, `CandidateExpireOk`,
  `RebindOk`, `RenewOk`, `ChooseOk`, `StartOk`, `RetryOk`, `GiveUpOk`;
* `IdleOk`: a client with no timer to fire (`Quiet`) has no deadline of the
  spec overdue (`DueBy`).

A stage from `c` with `Inv` keeps `Inv` for the trace extended by the step
the stage is, if any, and that step meets `StepOk` at its index: the step
is a `Dhcp.ClientStepOk` step, its messages carry the run's client
identifier and parameter request list, its 'xid's meet `Dhcp.XidMust`, it
meets `Dhcp.ClientRetryDeadlineMust`, the first step of a run is a start,
and each step starts where the one before ended, no earlier, meeting
`Dhcp.ClientDeadlineMust`. Each own stage also leaves a client whose pump
ends within its three rounds with no timer to fire (`Settles 3`), and every
stage but a tick keeps the clock and draws at most four words
(`Grow`). `StageContracts` bundles the contracts; `meets_rfc_of`
(`DhcpEngineClientRunTop`) proves the top theorem from them. -/


section Stage

variable {B M O Q V W S E : Type}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S) (OUT : Nat) (EInst : Entropy E)

/-- The laws of the memory the top theorem assumes. -/
def Lawful (inst : Memory M B O Q V W S) : Prop :=
  DhcpEngineSend.OffersLawful inst ∧
  Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_ScratchSliceU8Inst
      inst.coreconvertAsMutSelf_ScratchSliceU8Inst ∧
  Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_ValuesSliceU8Inst
      inst.coreconvertAsMutSelf_ValuesSliceU8Inst

/-- The counters at a stage boundary of a call that `Client.within` let
run: at most four stages have each drawn at most four words and counted at
most four tries since. -/
def Fresh (c : Client B M O Q V W S) : Prop :=
  c.now.val ≤ 2 ^ 62 ∧ c.entropy_index.val ≤ 2 ^ 62 + 12 ∧ c.tries.val ≤ 2 ^ 62 + 12

/-- A stage other than a tick keeps the clock, draws at most four words and
counts at most four tries. -/
def Grow (c c₁ : Client B M O Q V W S) : Prop :=
  c₁.now = c.now ∧ c₁.entropy_index.val ≤ c.entropy_index.val + 4 ∧
    c₁.tries.val ≤ c.tries.val + 4

/-- What the step at index `i` of the run `T` must meet. -/
structure StepOk (config : ClientConfig) (vals : Slice U8) (entropy : E)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M O Q V W S))) (i : Nat)
    (hi : i < T.length) : Prop where
  step : Dhcp.ClientStepOk (ofU8 config.htype) (ofBytes (DhcpEngineSend.hwOf config))
    (config.known_server.map DhcpEngineSend.ipOf) T[i].1.s T[i].1.e T[i].1.s' T[i].1.out
  session : ∀ x ∈ T[i].1.out, SessionFacts (sessionCid config vals) (sessionPrl config vals) x.2.1
  xid : Dhcp.XidMust id ((srcOf EInst entropy T).xid i) (Dhcp.lastXid ((T.map (·.1)).take i))
    T[i].1
  retry : Dhcp.ClientRetryDeadlineMust (srcOf EInst entropy T) pol ((T.map (·.1)).take i) T[i].1
  head : i = 0 → T[i].1.e.isStart = true ∧ T[i].1.s.lease = none ∧
    (T[i].1.s.phase = .init ∨ T[i].1.s.phase = .initReboot)
  link : ∀ j (hj : j < T.length), j + 1 = i →
    T[j].1.s' = T[i].1.s ∧ Dhcp.ClientDeadlineMust T[j].1.e.time T[i].1 ∧
      T[j].1.e.time ≤ T[i].1.e.time

/-- No timer to fire: none is due, or the due one waits for output room. -/
def Quiet (entropy : E) (c : Client B M O Q V W S) : Prop :=
  Client.fire asRef cl inst EInst c entropy = ok (false, c)

/-- The pump from `c` ends within `k` rounds with no timer to fire. -/
def Settles (entropy : E) : Nat → Client B M O Q V W S → Prop
  | 0, c => Quiet asRef cl inst EInst entropy c
  | k + 1, c => Quiet asRef cl inst EInst entropy c ∨
    ∀ t c₁, Client.timer asRef cl inst c = ok (some t) →
      Client.fire asRef cl inst EInst c entropy = ok (true, c₁) → Settles entropy k c₁

/-- After the stage `st`, from ghost `g` and run `T`: `Inv` for the run
extended by the stage's step, if any, and `StepOk` for that step. -/
def StageConcl (config : ClientConfig) (vals : Slice U8) (entropy : E) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M O Q V W S)))
    (st : Stage (Client B M O Q V W S)) : Prop :=
  Inv asRef inst OUT EInst config vals entropy st.after (stepsOf asRef inst g [st]).2
      (T ++ (stepsOf asRef inst g [st]).1) ∧
    ∀ i (hi : i < (T ++ (stepsOf asRef inst g [st]).1).length), T.length ≤ i →
      StepOk EInst config vals entropy (T ++ (stepsOf asRef inst g [st]).1) i hi

/-- The clock moves by `ms` (`Client.advance` after `Client.within`): no step;
the run is timely, so the pump that follows settles. -/
def TickOk : Prop :=
  Lawful inst →
  ∀ (config : ClientConfig) (vals : Slice U8) (entropy : E) (c : Client B M O Q V W S)
    (g : Ghost) (T : List (Dhcp.ClientRunStep × Stage (Client B M O Q V W S)))
    (ms n : U64),
    Inv asRef inst OUT EInst config vals entropy c g T → Fresh c →
    n.val = c.now.val + ms.val → n.val ≤ 2 ^ 62 →
    Timely c (.Tick ms) →
    Inv asRef inst OUT EInst config vals entropy { c with now := n } g T ∧
      Settles asRef cl inst EInst entropy 3 { c with now := n }

/-- A received message (`Client.input`, after `Client.within` and
`Client.room`). -/
def ReceiveOk : Prop :=
  Lawful inst →
  ∀ (config : ClientConfig) (vals : Slice U8) (entropy : E) (c c₁ : Client B M O Q V W S)
    (g : Ghost) (T : List (Dhcp.ClientRunStep × Stage (Client B M O Q V W S)))
    (m : Received B),
    Inv asRef inst OUT EInst config vals entropy c g T → Fresh c →
    Client.within asRef cl inst c = ok true → Client.room asRef cl inst c = ok true →
    Quiet asRef cl inst EInst entropy c → Built asRef m →
    Client.input asRef cl inst EInst c entropy m = ok c₁ →
    StageConcl asRef inst OUT EInst config vals entropy g T
      ⟨c, (match c.phase with
        | .Stopped => none
        | _ => some (.recv (msgOf asRef m) false c.now.val)), c₁⟩ ∧
      Grow c c₁ ∧ Settles asRef cl inst EInst entropy 3 c₁

/-- The result of the check of the address under check (`Client.bind` when
it is clear, `Client.decline` when it is in use, after `Client.within` and
`Client.output_room`). -/
def ProbeOk : Prop :=
  Lawful inst →
  ∀ (config : ClientConfig) (vals : Slice U8) (entropy : E) (c c₁ : Client B M O Q V W S)
    (g : Ghost) (T : List (Dhcp.ClientRunStep × Stage (Client B M O Q V W S)))
    (l : Lease B) (r : ProbeResult),
    Inv asRef inst OUT EInst config vals entropy c g T → Fresh c →
    Client.within asRef cl inst c = ok true → Client.output_room asRef cl inst c = ok true →
    Quiet asRef cl inst EInst entropy c →
    c.candidate = some l →
    (match r with
      | .Clear => Client.bind asRef cl inst c = ok c₁
      | .InUse => Client.decline asRef cl inst EInst c entropy = ok c₁) →
    StageConcl asRef inst OUT EInst config vals entropy g T
      ⟨c, some (.checked (match r with | .Clear => false | .InUse => true) c.now.val), c₁⟩ ∧
      Grow c c₁ ∧ Settles asRef cl inst EInst entropy 3 c₁

/-- A command the client takes (`Client.apply` answering `Consumed`, after
`Client.within` and `Client.output_room`). -/
def CommandOk : Prop :=
  Lawful inst →
  ∀ (config : ClientConfig) (vals : Slice U8) (entropy : E) (c c₁ : Client B M O Q V W S)
    (g : Ghost) (T : List (Dhcp.ClientRunStep × Stage (Client B M O Q V W S)))
    (cmd : Command B),
    Inv asRef inst OUT EInst config vals entropy c g T → Fresh c →
    Client.within asRef cl inst c = ok true → Client.output_room asRef cl inst c = ok true →
    Quiet asRef cl inst EInst entropy c →
    Client.apply asRef cl inst EInst c entropy cmd = ok (.Consumed, c₁) →
    StageConcl asRef inst OUT EInst config vals entropy g T
      ⟨c, some (commandEvent cmd c c₁), c₁⟩ ∧
      Grow c c₁ ∧ Settles asRef cl inst EInst entropy 3 c₁

/-- An output taken (`Client.give` after `Client.within`): no step. -/
def DrainOk : Prop :=
  Lawful inst →
  ∀ (config : ClientConfig) (vals : Slice U8) (entropy : E) (c : Client B M O Q V W S)
    (g : Ghost) (T : List (Dhcp.ClientRunStep × Stage (Client B M O Q V W S)))
    (x : Output B) (q : fictionet_core.queue.Ring (Output B) Q) (ra : Usize),
    Inv asRef inst OUT EInst config vals entropy c g T → Fresh c →
    Client.within asRef cl inst c = ok true →
    fictionet_core.queue.Ring.pop inst.coreconvertAsRefSelf_OutputsSliceOptionOutputInst
        inst.coreconvertAsMutSelf_OutputsSliceOptionOutputInst c.outputs = ok (some x, q) →
    (if c.release_ahead > 0#usize then c.release_ahead - 1#usize else ok c.release_ahead) = ok ra →
    Inv asRef inst OUT EInst config vals entropy { c with outputs := q, release_ahead := ra } g T ∧
      Settles asRef cl inst EInst entropy 3 { c with outputs := q, release_ahead := ra }

/-- One round of the pump firing the timer `t` (`Client.fire` answering
true). -/
def RoundOk (t : Timer) : Prop :=
  Lawful inst →
  ∀ (config : ClientConfig) (vals : Slice U8) (entropy : E) (c c₁ : Client B M O Q V W S)
    (g : Ghost) (T : List (Dhcp.ClientRunStep × Stage (Client B M O Q V W S))),
    Inv asRef inst OUT EInst config vals entropy c g T → Fresh c →
    Client.timer asRef cl inst c = ok (some t) →
    Client.fire asRef cl inst EInst c entropy = ok (true, c₁) →
    StageConcl asRef inst OUT EInst config vals entropy g T ⟨c, eventOf asRef inst c t, c₁⟩ ∧
      Grow c c₁

/-- The lease expires (`Timer.Expire`). -/
def ExpireOk : Prop := RoundOk (OUT := OUT) asRef cl inst EInst .Expire
/-- The lease under check expires (`Timer.CandidateExpire`). -/
def CandidateExpireOk : Prop := RoundOk (OUT := OUT) asRef cl inst EInst .CandidateExpire
/-- T2 in RENEWING (`Timer.Rebind`). -/
def RebindOk : Prop := RoundOk (OUT := OUT) asRef cl inst EInst .Rebind
/-- T1 in BOUND (`Timer.Renew`). -/
def RenewOk : Prop := RoundOk (OUT := OUT) asRef cl inst EInst .Renew
/-- The collection of offers ends (`Timer.Choose`). -/
def ChooseOk : Prop :=
  CloneLaw asRef cl → RoundOk (OUT := OUT) asRef cl inst EInst .Choose
/-- The start from INIT or INIT-REBOOT (`Timer.Start`). -/
def StartOk : Prop := RoundOk (OUT := OUT) asRef cl inst EInst .Start
/-- A retransmission (`Timer.Retry`). -/
def RetryOk : Prop := RoundOk (OUT := OUT) asRef cl inst EInst .Retry
/-- An exchange given up (`Timer.GiveUp`). -/
def GiveUpOk : Prop := RoundOk (OUT := OUT) asRef cl inst EInst .GiveUp

/-- A client with no timer to fire has no deadline of the spec overdue, and wakes no earlier than
now. -/
def IdleOk : Prop :=
  Lawful inst →
  ∀ (config : ClientConfig) (vals : Slice U8) (entropy : E) (c : Client B M O Q V W S)
    (g : Ghost) (T : List (Dhcp.ClientRunStep × Stage (Client B M O Q V W S))),
    Inv asRef inst OUT EInst config vals entropy c g T →
    Quiet asRef cl inst EInst entropy c →
    DueBy (srcOf EInst entropy T) (T.map (·.1)) c.now.val ∧
      ∀ w, DhcpClientTimers.wakeOf c = some w → c.now.val ≤ w.val

/-- Every stage contract. -/
structure StageContracts : Prop where
  tick : TickOk (OUT := OUT) asRef cl inst EInst
  receive : ReceiveOk (OUT := OUT) asRef cl inst EInst
  probe : ProbeOk (OUT := OUT) asRef cl inst EInst
  command : CommandOk (OUT := OUT) asRef cl inst EInst
  drain : DrainOk (OUT := OUT) asRef cl inst EInst
  expire : ExpireOk (OUT := OUT) asRef cl inst EInst
  candidateExpire : CandidateExpireOk (OUT := OUT) asRef cl inst EInst
  rebind : RebindOk (OUT := OUT) asRef cl inst EInst
  renew : RenewOk (OUT := OUT) asRef cl inst EInst
  choose : ChooseOk (OUT := OUT) asRef cl inst EInst
  start : StartOk (OUT := OUT) asRef cl inst EInst
  retry : RetryOk (OUT := OUT) asRef cl inst EInst
  giveUp : GiveUpOk (OUT := OUT) asRef cl inst EInst
  idle : IdleOk (OUT := OUT) asRef cl inst EInst

end Stage

end DhcpClientView
