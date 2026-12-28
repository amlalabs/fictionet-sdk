import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Glue.PollNetTraceSettingCalls
import StackProofs.Top.Glue.PollNetTraceUdpCalls
import StackProofs.Top.Glue.PollNetTraceUdpSendPushes
import StackProofs.Top.Glue.PollPublicUdpBindTable

/-! # The step of a bind, and of a datagram that was queued

`PublicCall.UdpMadeOf call model next seen`: for `bindUdp`, and for `udpSendSlice` and `udpSendWritten` that
answered yes, the model after the call and what it showed. The native part is read off the run: for a bind the step
of the copy of the interface's settings before it, with IP's addresses read again, the row the handle names, the
layer's bind and its answer, and for a send the datagram with the octets, the ends and the settings it was queued
with. A send refused by the table itself is in `PublicCall.UdpCallsOf` (PollNetTraceUdpCalls.lean): it adds nothing.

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
  ∃ run added pos queue, UdpSendEvents s added ∧ queue.Holds s ∧
    next = m.udpQueued s pos run added queue ∧ seen = udpSendSeen run added

/-- The step of a bind on the table `table`: nothing where the table refused it by itself, else the bind that the
layer heard. -/
def UdpBindStep (table : p.UdpTable) (handle : sockets.UdpHandle) (endpoint : sockets.ListenEndpoint)
    (m next : PublicModel p) (seen : List (PublicObservation p)) : Prop :=
  (next = m ∧ seen = [] ∧ ∀ slot row, ¬ UdpBindEnters p.udp table handle slot row) ∨
  ∃ slot row answer final, UdpBindEnters p.udp table handle slot row ∧
    Udp.bind_at (udpMemOf p.udp) table.udp slot { address := endpoint.address, port := endpoint.port, remote := none } =
      ok (answer, final) ∧
    UdpBindMade m slot { address := endpoint.address, port := endpoint.port, remote := none } answer next seen

/-- The step of a bind, on the table that the copy of the interface's settings leaves, or of a datagram that was
queued. -/
def PublicCall.UdpMadeOf {before after : p.State} :
    PublicCall p before after → PublicModel p → PublicModel p → List (PublicObservation p) → Prop
  | .bindUdp handle _ endpoint _ _ _, m, next, seen => ∃ read copied mid first rest,
      UdpBindTable before read copied ∧ SettingsCopied read.stack before m mid first ∧
      UdpBindStep copied handle endpoint mid next rest ∧ seen = first ++ rest
  | .udpSendSlice handle _ data to_ (.Ok ()) _ ran, m, next, seen => ∃ s,
      UdpPushReceipt.Sends before (.slice handle data to_
        (StackEffect.udp_view_send_slice p.udp ▸ ran)) s ∧ UdpSendMade m s next seen
  | .udpSendWritten handle _ (.Ok ()) _ ran, m, next, seen => ∃ s,
      UdpPushReceipt.Sends before (.written handle
        (StackEffect.udp_view_send_written p.udp ▸ ran)) s ∧ UdpSendMade m s next seen
  | _, _, _, _ => False

variable {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
  {seen : List (PublicObservation p)}

/-- What a bind shows is UDP's alone, and TCP's log stays. -/
theorem UdpBindStep.udpRan {table : p.UdpTable} {handle : sockets.UdpHandle} {endpoint : sockets.ListenEndpoint}
    (step : UdpBindStep table handle endpoint m next seen) :
    next.tcpLog = m.tcpLog ∧ ∃ run items, seen = udpRanSeen run items := by
  rcases step with ⟨rfl, rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩
  · exact ⟨rfl, [], [], rfl⟩
  · exact ⟨rfl, _, _, rfl⟩

theorem PublicCall.UdpMadeOf.hands_nothing_up (made : call.UdpMadeOf m next seen) : call.handsUp = false := by
  cases call <;> first | rfl | exact (made : False).elim

/-- UDP took the interface's settings and then a bind, or a datagram was queued. -/
theorem PublicCall.UdpMadeOf.step (made : call.UdpMadeOf m next seen) :
    (∃ stack table handle endpoint mid first rest, SettingsCopied stack before m mid first ∧
      UdpBindStep table handle endpoint mid next rest ∧ seen = first ++ rest) ∨
      ∃ s, UdpSendMade m s next seen := by
  cases call with
  | bindUdp =>
    obtain ⟨_, _, _, _, _, _, settings, step, is_⟩ := made
    exact .inl ⟨_, _, _, _, _, _, _, settings, step, is_⟩
  | udpSendSlice _ _ _ _ answer | udpSendWritten _ _ answer =>
    cases answer with
    | Ok result => cases result; exact .inr ⟨_, made.choose_spec.2⟩
    | Err _ => exact (made : False).elim
  | _ => exact (made : False).elim

/-- Such a call leaves the logs of Link, IP and TCP as they were, and shows nothing of them. -/
theorem PublicCall.UdpMadeOf.others (made : call.UdpMadeOf m next seen) :
    next.tcpLog = m.tcpLog ∧ PublicObservation.linkSteps seen = [] ∧ PublicObservation.ipSteps seen = [] := by
  rcases made.step with ⟨_, _, _, _, _, _, _, ⟨tcp, links, ips, _⟩, step, rfl⟩ | ⟨_, run, added, _, _, _, _, rfl, rfl⟩
  · obtain ⟨log, run, items, rfl⟩ := step.udpRan
    obtain ⟨link, _, ip, _⟩ := udpRan_seen_others (p := p) run items
    exact ⟨log.trans tcp, by rw [PublicObservation.linkSteps_append, links, link]; rfl,
      by rw [PublicObservation.ipSteps_append, ips, ip]; rfl⟩
  · obtain ⟨link, _, ip, _⟩ := udpSendSeen_others (p := p) run added
    exact ⟨rfl, link, ip⟩

#print axioms PublicCall.UdpMadeOf.others

end StackGlue.Poll
