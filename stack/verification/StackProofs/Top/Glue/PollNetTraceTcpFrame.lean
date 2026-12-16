import StackProofs.Top.Glue.PollNetTraceFrame
import StackProofs.Top.Glue.PollTcpSendInPlaceRefusalsCore

/-! # Calls that reach the TCP layer

A call on the TCP table is, for the layer, a list of host calls with their answers.
`TcpHostRan` is that list. `PublicReached.tcpRan` gives the reached state after it:
the TCP history goes on by exactly those calls, and the other layers stay. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer LayerEvSettle tcpHostApiWithSettleOn)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type}

/-- The host calls of one public call, in order, with what TCP answered. `rows` is a
native write back that reads the same, and `room` one that wrote in free room alone. -/
inductive TcpHostRan (mem : fictionet_layer_tcp.memory.Memory TM B G C O)
    (laws : TcpLayerTopInv.TcpStorageLaws mem) (deviceMtu : U32) :
    fictionet_layer_tcp.Tcp TM B G C O → List (TcpSettleCall × TcpSettleAnswer) →
      fictionet_layer_tcp.Tcp TM B G C O → Prop where
  | nil (host : fictionet_layer_tcp.Tcp TM B G C O) : TcpHostRan mem laws deviceMtu host [] host
  | call {host next last : fictionet_layer_tcp.Tcp TM B G C O} {now : U64} {question : TcpSettleCall}
      {answer : TcpSettleAnswer} {more : List (TcpSettleCall × TcpSettleAnswer)}
      (admitted : (tcpHostApiWithSettleOn mem deviceMtu).admits host question)
      (ran : (tcpHostApiWithSettleOn mem deviceMtu).call host now question = ok (answer, next))
      (rest : TcpHostRan mem laws deviceMtu next more last) :
      TcpHostRan mem laws deviceMtu host ((question, answer) :: more) last
  | rows {host last : fictionet_layer_tcp.Tcp TM B G C O} {rows : C} {more : List (TcpSettleCall × TcpSettleAnswer)}
      (same : RowsAgree mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst rows host.rows)
      (rest : TcpHostRan mem laws deviceMtu { host with rows } more last) :
      TcpHostRan mem laws deviceMtu host more last
  | room {host last : fictionet_layer_tcp.Tcp TM B G C O} {rows : C} {more : List (TcpSettleCall × TcpSettleAnswer)}
      (held : TcpLayerTopFrameSendHeld.RowsHeld mem laws host rows)
      (rest : TcpHostRan mem laws deviceMtu { host with rows } more last) :
      TcpHostRan mem laws deviceMtu host more last

/-- What the calls add to the TCP history. -/
def tcpHostEvents (calls : List (TcpSettleCall × TcpSettleAnswer)) : List LayerEvSettle :=
  calls.flatMap fun (question, answer) => [.above (.call question), .up (.answer answer)]

theorem TcpHostRan.related {mem : fictionet_layer_tcp.memory.Memory TM B G C O}
    {laws : TcpLayerTopInv.TcpStorageLaws mem} {config : fictionet_layer_tcp.memory.Config}
    {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {host last : fictionet_layer_tcp.Tcp TM B G C O} {calls : List (TcpSettleCall × TcpSettleAnswer)}
    (ran : TcpHostRan mem laws deviceMtu host calls last) {log : List TcpLayerTopJoin.TcpSettleEv} {events : List LayerEvSettle}
    (live : TcpLayerTopJoin.OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu host log events) :
    ∃ steps, TcpLayerTopJoin.OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu last (log ++ steps)
      (events ++ tcpHostEvents calls) := by
  induction ran generalizing log events with
  | nil host => exact ⟨[], by simpa [tcpHostEvents] using live⟩
  | call admitted ran _ ih =>
    obtain ⟨_, _, _, native, after, _, _⟩ :=
      (TcpLayerTopJoin.tcp_meets_open_resolution_with_settle (laws := laws) (config := config) (key := key)
        (cookieKey := cookieKey)).call _ _ admitted live
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans native)
    obtain ⟨steps, done⟩ := ih after
    exact ⟨_, by simpa [tcpHostEvents, List.append_assoc] using done⟩
  | rows same _ ih => exact ih (openResolutionRelWithSettle_of_rowsAgree same live)
  | room held _ ih => exact ih (openResolutionRelWithSettle_of_rowsHeld held live)

/-- A host call crosses nothing below TCP. -/
private theorem lifted_app_events (calls : List (TcpSettleCall × TcpSettleAnswer)) {Ab' Rq' Ur' Rf' Q' A' : Type}
    (fa : _ → Ab') (fr : _ → Rq') (fu : _ → Ur') (ff : _ → Rf') (fq : TcpSettleCall → Q') (fx : TcpSettleAnswer → A') :
    came ((tcpHostEvents calls).map (Ev.lift fa fr fu ff fq fx)) = [] ∧
      downs ((tcpHostEvents calls).map (Ev.lift fa fr fu ff fq fx)) = [] := by
  induction calls with
  | nil => exact ⟨rfl, rfl⟩
  | cons head rest ih => exact ih

private theorem app_events_below (calls : List (TcpSettleCall × TcpSettleAnswer)) :
    arrivals (tcpHostEvents calls) = [] ∧ faileds (tcpHostEvents calls) = [] := by
  induction calls with
  | nil => exact ⟨rfl, rfl⟩
  | cons head rest ih => exact ih

variable {p : PublicProfile} {before : p.State} {model : PublicModel p}

/-- What the calls show. -/
def tcpRanSeen (steps : List TcpLayerTopJoin.TcpSettleEv) (calls : List (TcpSettleCall × TcpSettleAnswer)) :
    List (PublicObservation p) :=
  steps.map .tcpStep ++ (tcpHostEvents calls).map .tcp

section Seen

open PublicObservation

variable (steps : List TcpLayerTopJoin.TcpSettleEv) (calls : List (TcpSettleCall × TcpSettleAnswer))

private theorem seen_tcp : tcpSteps (tcpRanSeen (p := p) steps calls) = steps ∧
    tcps (tcpRanSeen (p := p) steps calls) = tcpHostEvents calls := by
  constructor <;> simp [tcpRanSeen, tcpSteps, tcps, List.filterMap_map]

private theorem seen_others : linkSteps (tcpRanSeen (p := p) steps calls) = [] ∧
    links (tcpRanSeen (p := p) steps calls) = [] ∧ ipSteps (tcpRanSeen (p := p) steps calls) = [] ∧
    ips (tcpRanSeen (p := p) steps calls) = [] ∧ udpSteps (tcpRanSeen (p := p) steps calls) = [] ∧
    udps (tcpRanSeen (p := p) steps calls) = [] ∧ udpEnds (tcpRanSeen (p := p) steps calls) = [] ∧
    deviceLinkFrames (tcpRanSeen (p := p) steps calls) = [] ∧ device (tcpRanSeen (p := p) steps calls) = [] ∧
    framesRead (tcpRanSeen (p := p) steps calls) = [] ∧ framesOverLimit (tcpRanSeen (p := p) steps calls) = [] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [tcpRanSeen, linkSteps, links, ipSteps, ips, udpSteps, udps, udpEnds, deviceLinkFrames, device, framesRead,
      framesOverLimit]

end Seen

/-- A call on the TCP table whose host calls are `calls`, on a host that reads the
interface's device MTU. -/
theorem PublicCall.Steps.tcpRan {next : p.TcpTable} {call : PublicCall p before (before.withTcp next)}
    (device : call.DeviceCalls []) (reached : PublicReached p before model)
    {calls : List (TcpSettleCall × TcpSettleAnswer)}
    (ran : TcpHostRan p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer model.base.mtu
      (tcpAtMtu before.sockets.tcp.host model.base.mtu) calls (tcpAtMtu next.host model.base.mtu))
    (mtu : next.host.device_mtu = before.sockets.tcp.host.device_mtu ∨ next.host.device_mtu = model.base.mtu)
    (ip : call.IpCalls [] := by exact rfl) :
    call.Steps model := by
  obtain ⟨steps, live⟩ := ran.related reached.tcp
  obtain ⟨linkSteps, links, ipSteps, ips, udpSteps, udps, ends, deviceFrames, none_, read, over⟩ :=
    seen_others (p := p) steps calls
  refine ⟨{ model with
      tcpLog := model.tcpLog ++ steps, tcpEvents := model.tcpEvents ++ tcpHostEvents calls },
    tcpRanSeen steps calls, ⟨?_, none_ ▸ device, ⟨[], ip, .none _ _⟩, ?_, ?_, ?_, ?_⟩, ⟨?_, live, ?_, ?_, ?_⟩⟩
  · obtain ⟨tcpSteps, tcps⟩ := seen_tcp (p := p) steps calls
    constructor <;> simp only [linkSteps, links, ipSteps, ips, udpSteps, udps, ends, tcpSteps, tcps, List.append_nil,
      IpOwedPoint.GoesOn.refl]
  · rw [links, deviceFrames]; rfl
  · intro _ here; simp [tcpRanSeen] at here
  · intro _ here; rw [read] at here; cases here
  · intro _ here; rw [over] at here; cases here
  · exact { reached.lower with }
  · have udp := reached.udp.withTcp next
    exact ⟨udp.carrier, udp.aligned, udp.ledger, udp.rooms⟩
  · obtain ⟨lower, ip, _, udp, crossed, H, below, written, linked, merge⟩ := reached.crossed
    refine ⟨lower, ip, live.1, udp, crossed, _, below, written, ?_, .first (tcpHostEvents calls) merge ?_ ?_⟩
    · constructor
      · rw [linked.1, came_append, (lifted_app_events calls _ _ _ _ _ _).1, List.append_nil]
      · rw [linked.2, downs_append, (lifted_app_events calls _ _ _ _ _ _).2, List.append_nil]
    · intro b here; rw [(app_events_below calls).1] at here; cases here
    · exact (app_events_below calls).2
  · rcases mtu with same | set
    · exact reached.synced.imp same.trans id
    · exact .inl set

#print axioms TcpHostRan.related
#print axioms PublicCall.Steps.tcpRan

end StackGlue.Poll
