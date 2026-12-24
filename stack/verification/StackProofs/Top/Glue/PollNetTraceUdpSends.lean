import StackProofs.Top.Glue.PollNetTraceUdpCalls
import StackProofs.Top.Glue.PollNetTraceUdpSendAccept
import StackProofs.Top.Glue.PollPublicUdpSplitSendState

/-! # The step of a bind the layer heard, and of a datagram it queued

`PublicCall.UdpMadeOf call model next seen`: for `bindUdp` that reached the layer, and for `udpSendSlice` and
`udpSendWritten` that answered yes, the model after the call and what it showed. The native part is read off
the run: the row the handle names, the layer's bind and its answer, and the datagram with the octets, the
ends and the settings it was queued with. These calls refused by the table itself are in
`PublicCall.UdpCallsOf` (PollNetTraceUdpCalls.lean): they add nothing.

NOT FIXED HERE, under an exists: UDP's own events. A bind's event names the configuration in force and the
host state of the model (`cfg`, `q`), and a send's says whether the model knew of the datagram at once
(`run`, `added`) and where it stands (`queue`, `pos`). `PublicReached` holds these under an exists. `Valid` and
`PublicReached`, which stand beside this step wherever it is used, say that UDP's log is a run of the RFC
model with them. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open fictionet_interface_datagrams_with_ports (BindOutcome BindRequest)
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

/-- The call and the answer of a bind at UDP's upper side. -/
def selectedBindItems (slot : Usize) (req : BindRequest) (answer : BindOutcome) (out : Slice U8) :
    List UdpPullHistoryItem :=
  [.above (.call (.inl (.Bind req, out))),
   .up (.answer (.inl (some (.Bound answer (boundHandle slot answer)), out)))]

/-- The model's event of a bind. -/
noncomputable def selectedBindEvent (c : Cfg) (q : Udp.Host.RunWithResolution) (req : BindRequest)
    (answer : Udp.Host.BindOutcome) : Udp.Host.Ev Msg :=
  let selection := ephemeralDrawOf c.ephemeralKey q.udp.ephemeralBinds q.udp.host.ports (bindOf req)
  .step (.bind (hostAddressesOf c) ephemeralFacts selection (bindOf req) (some c.slotCount)) (.bind answer)

/-- What a bind makes of the queued entries: those of its row are checked again. -/
def bindSourceEntries (c : Cfg) (slot : Usize) (answer : BindOutcome)
    (entries : List PublicSourceEntry) : List PublicSourceEntry :=
  match answer with
  | .Bound _ => entries.map (.onRow slot (·.rechecked c.s4 c.s6 c.addrs))
  | .Refused _ => entries

/-- The same for the rows of the datagrams accepted so far. -/
def bindSourceAccepted (c : Cfg) (slot : Usize) (answer : BindOutcome)
    (accepted : List PublicUdpOrdinalEntry) : List PublicUdpOrdinalEntry :=
  match answer with
  | .Bound _ => accepted.map (.mapSource (.onRow slot (·.rechecked c.s4 c.s6 c.addrs)))
  | .Refused _ => accepted

/-- The send a taken `send_written` made: the reservation of its entry, from its row, with
the octets that lie in the run. -/
def udpWrittenSend {U P : Type} (slot : Usize) (row : Socket U P) (entry : sockets.UdpEntry) (octets : List U8) :
    PublicUdpSend :=
  ⟨slot, ⟨⟨entry.pending.remote, entry.pending.port⟩, some entry.pending.local⟩, row.port, octets, entry.hop_limit,
    entry.df_mode, entry.pending.local, entry.pending.source⟩

variable {p : PublicProfile}

/-- The step of a bind the layer answered `answer`. -/
def UdpBindMade (m : PublicModel p) (slot : Usize) (req : BindRequest) (answer : BindOutcome) (next : PublicModel p)
    (seen : List (PublicObservation p)) : Prop :=
  ∃ (cfg : Cfg) (q : Udp.Host.RunWithResolution) (reply : Udp.Host.BindOutcome),
    let run := [RetainedUdpEvent.configured (.pull (.base (.ordinary (selectedBindEvent cfg q req reply))))]
    let items := selectedBindItems slot req answer (Slice.new U8)
    next = { m with
      udp := { m.udp with
        ordinary := m.udp.ordinary ++ run
        log := m.udp.log ++ items.map fun item => .model (PublicUdpHistoryItem.layerEvent item)
        entries := bindSourceEntries cfg slot answer m.udp.entries }
      accepted := bindSourceAccepted cfg slot answer m.accepted } ∧
      seen = udpRanSeen run items

/-- The step of the datagram `s`, queued last on its row. -/
def UdpSendMade (m : PublicModel p) (s : PublicUdpSend) (next : PublicModel p) (seen : List (PublicObservation p)) :
    Prop :=
  ∃ run added pos queue, UdpSendEvents s added ∧ PublicUdpOrdinalPosition.Holds queue s ∧
    next = m.udpQueued s pos run added queue ∧ seen = udpSendSeen run added

/-- The step of a bind the layer heard, or of a datagram that was queued. -/
def PublicCall.UdpMadeOf {before after : p.State} :
    PublicCall p before after → PublicModel p → PublicModel p → List (PublicObservation p) → Prop
  | .bindUdp handle _ endpoint _ _ _, m, next, seen => ∃ slot row answer table,
      UdpBindEnters p.udp before.sockets.udp handle slot row ∧
      Udp.bind_at (udpMemOf p.udp) before.sockets.udp.udp slot
        { address := endpoint.address, port := endpoint.port, remote := none } = ok (answer, table) ∧
      UdpBindMade m slot { address := endpoint.address, port := endpoint.port, remote := none } answer next seen
  | .udpSendSlice handle _ data to_ (.Ok _) _ _, m, next, seen => ∃ slot row entry loc sc,
      UdpReadySendInput p.udp before.sockets.udp handle data to_ slot row entry loc sc ∧
      UdpSendMade m (publicUdpSendOf slot row entry to_ data loc sc) next seen
  | .udpSendWritten handle _ (.Ok _) _ _, m, next, seen => ∃ slot entry row es met pay,
      UdpSplitEntryAt p.udp before.sockets.udp handle slot entry ∧
      (udpRowsOf p.udp).row before.sockets.udp.udp.rows slot = ok (some row) ∧
      View (udpMemOf p.udp).coreconvertAsRefSelf_MetaSliceMetaInst
        (udpMemOf p.udp).coreconvertAsRefSelf_PayloadSliceU8Inst row.tx es met pay ∧
      UdpSendMade m (udpWrittenSend slot row entry (octetsOf pay.val (udpSplitMeta row entry))) next seen
  | _, _, _, _ => False

variable {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
  {seen : List (PublicObservation p)}

theorem PublicCall.UdpMadeOf.no_poll (made : call.UdpMadeOf m next seen) : call.isPoll = false := by
  cases call <;> first | rfl | exact (made : False).elim

/-- Such a call leaves the logs of Link, IP and TCP as they were, and shows nothing of them. -/
theorem PublicCall.UdpMadeOf.others (made : call.UdpMadeOf m next seen) :
    next.tcpLog = m.tcpLog ∧ PublicObservation.linkSteps seen = [] ∧ PublicObservation.ipSteps seen = [] := by
  have sent {s : PublicUdpSend} (made : UdpSendMade m s next seen) :
      next.tcpLog = m.tcpLog ∧ PublicObservation.linkSteps seen = [] ∧ PublicObservation.ipSteps seen = [] := by
    obtain ⟨run, added, _, _, _, _, rfl, rfl⟩ := made
    obtain ⟨link, _, ip, _⟩ := udpSendSeen_others (p := p) run added
    exact ⟨rfl, link, ip⟩
  cases call with
  | bindUdp =>
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩ := made
    obtain ⟨link, _, ip, _⟩ := udpRan_seen_others (p := p) _ _
    exact ⟨rfl, link, ip⟩
  | udpSendSlice _ _ _ _ answer =>
    cases answer with
    | Ok _ => obtain ⟨_, _, _, _, _, _, made⟩ := made; exact sent made
    | Err _ => exact made.elim
  | udpSendWritten _ _ answer =>
    cases answer with
    | Ok _ => obtain ⟨_, _, _, _, _, _, _, _, _, made⟩ := made; exact sent made
    | Err _ => exact made.elim
  | _ => exact made.elim

/-- What UDP logged in such a call: the items of a bind, or the events of the one datagram that was queued. -/
theorem PublicCall.UdpMadeOf.udps (made : call.UdpMadeOf m next seen) :
    (∃ items : List UdpPullHistoryItem,
      PublicObservation.udps seen = items.map fun item => .model (PublicUdpHistoryItem.layerEvent item)) ∨
    ∃ s, UdpSendEvents s (PublicObservation.udps seen) := by
  have sent {s : PublicUdpSend} (made : UdpSendMade m s next seen) :
      ∃ s, UdpSendEvents s (PublicObservation.udps seen) := by
    obtain ⟨run, added, _, _, events, _, _, rfl⟩ := made
    exact ⟨s, by rw [(udpSendSeen_udp (p := p) run added).2]; exact events⟩
  cases call with
  | bindUdp =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := made
    exact .inl ⟨_, (udpRan_seen_udp (p := p) _ _).2⟩
  | udpSendSlice _ _ _ _ answer =>
    cases answer with
    | Ok _ => obtain ⟨_, _, _, _, _, _, made⟩ := made; exact .inr (sent made)
    | Err _ => exact made.elim
  | udpSendWritten _ _ answer =>
    cases answer with
    | Ok _ => obtain ⟨_, _, _, _, _, _, _, _, _, made⟩ := made; exact .inr (sent made)
    | Err _ => exact made.elim
  | _ => exact made.elim

#print axioms PublicCall.UdpMadeOf.others
#print axioms PublicCall.UdpMadeOf.udps

end StackGlue.Poll
