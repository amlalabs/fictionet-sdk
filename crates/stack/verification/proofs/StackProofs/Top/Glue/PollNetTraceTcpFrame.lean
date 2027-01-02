import StackProofs.Top.Glue.PollNetTraceTcpGrown
import TcpLayer.Top.Calls.RanRecord
import StackProofs.Top.Glue.PollPublicOnClock

/-! # Calls that reach the TCP layer

A call on the TCP table is, for the layer, a list of host calls with their answers
(`TcpTop.CallsRan`). `PublicCall.Steps.tcpRan` gives the reached state after it:
the TCP history goes on by exactly those calls, and the other layers stay. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer LayerEvSettle tcpHostApiWithSettleOn)

set_option autoImplicit false

namespace StackGlue.Poll

/-- A host call crosses nothing below TCP. -/
private theorem lifted_app_events (calls : List (TcpSettleCall × TcpSettleAnswer)) {Ab' Rq' Ur' Rf' Q' A' : Type}
    (fa : _ → Ab') (fr : _ → Rq') (fu : _ → Ur') (ff : _ → Rf') (fq : TcpSettleCall → Q') (fx : TcpSettleAnswer → A') :
    came ((TcpTop.callEvents calls).map (Ev.lift fa fr fu ff fq fx)) = [] ∧
      downs ((TcpTop.callEvents calls).map (Ev.lift fa fr fu ff fq fx)) = [] := by
  induction calls with
  | nil => exact ⟨rfl, rfl⟩
  | cons head rest ih => exact ih

private theorem app_events_below (calls : List (TcpSettleCall × TcpSettleAnswer)) :
    arrivals (TcpTop.callEvents calls) = [] ∧ faileds (TcpTop.callEvents calls) = [] := by
  induction calls with
  | nil => exact ⟨rfl, rfl⟩
  | cons head rest ih => exact ih

variable {p : PublicProfile} {before : p.State} {model : PublicModel p}

/-- What the calls show. -/
def tcpRanSeen (steps : List TcpLayerTopJoin.TcpSettleEv) (calls : List (TcpSettleCall × TcpSettleAnswer)) :
    List (PublicObservation p) :=
  steps.map .tcpStep ++ (TcpTop.callEvents calls).map .tcp

section Seen

open PublicObservation

variable (steps : List TcpLayerTopJoin.TcpSettleEv) (calls : List (TcpSettleCall × TcpSettleAnswer))

private theorem seen_tcp : tcpSteps (tcpRanSeen (p := p) steps calls) = steps ∧
    tcps (tcpRanSeen (p := p) steps calls) = TcpTop.callEvents calls := by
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

/-- TCP's log has the steps of the calls. -/
theorem tcpRanSeen_tcpSteps : tcpSteps (tcpRanSeen (p := p) steps calls) = steps := (seen_tcp steps calls).1

/-- TCP's events are the host calls with their answers. -/
theorem tcpRanSeen_tcps : tcps (tcpRanSeen (p := p) steps calls) = TcpTop.callEvents calls := (seen_tcp steps calls).2

/-- Neither Link's nor IP's log has a step in it. -/
theorem tcpRanSeen_lower :
    linkSteps (tcpRanSeen (p := p) steps calls) = [] ∧ ipSteps (tcpRanSeen (p := p) steps calls) = [] :=
  let ⟨noLink, _, noIp, _⟩ := seen_others (p := p) steps calls
  ⟨noLink, noIp⟩

/-- Nor does UDP's. -/
theorem tcpRanSeen_udps : udps (tcpRanSeen (p := p) steps calls) = [] :=
  let ⟨_, _, _, _, _, noUdp, _⟩ := seen_others (p := p) steps calls
  noUdp

end Seen

/-- The model after the host calls `calls`, with the steps `steps` of TCP's own log. -/
abbrev PublicModel.tcpRan (model : PublicModel p) (steps : List TcpLayerTopJoin.TcpSettleEv)
    (calls : List (TcpSettleCall × TcpSettleAnswer)) : PublicModel p :=
  { model with tcpLog := model.tcpLog ++ steps, tcpEvents := model.tcpEvents ++ TcpTop.callEvents calls }

/-- A call on the TCP table whose host calls are `calls`, on a host that reads the
interface's device MTU: the step it made. The table may grow before them (`larger`). The interface may change where the model does not read it.
With no host call, TCP's log gets no step. The steps are on the clock of the TCP table. -/
theorem tcpRanOn_made {larger next : p.TcpTable} {more : Bool} {iface : p.Iface}
    {onDevice : List (PublicDeviceEvent p.D) → Prop} {onIp : List (IpStepMade p.ip p.TransportTurn) → Prop}
    (lower : PublicLowerReached p iface model) (device : onDevice []) (reached : PublicReached p before model)
    (grown : StackEffect.TcpTableGrown p.tcp before.sockets.tcp larger more)
    {opens : Usize → Prop} {calls : List (TcpSettleCall × TcpSettleAnswer)}
    (ran : TcpTop.CallsRan p.tcp.fictionet_layer_tcpmemoryMemoryInst model.base.mtu opens
      larger.now (tcpAtMtu larger.host model.base.mtu) calls (tcpAtMtu next.host model.base.mtu))
    (mtu : next.host.device_mtu = larger.host.device_mtu ∨ next.host.device_mtu = model.base.mtu)
    (ip : onIp []) :
    ∃ steps, (calls = [] → steps = []) ∧ TcpTop.CallsOnRecord model.tcpLog calls steps ∧
      Stamped model.tcpRules model.tcpLog before.sockets.tcp.now (model.tcpLog ++ steps) ∧
      PublicTextStood model before.sockets.tcp.host next.host steps ∧
      PublicStepValid p before onDevice onIp model (model.tcpRan steps calls) (tcpRanSeen steps calls) ∧
      PublicReached p { before.withTcp next with ifaceState := iface } (model.tcpRan steps calls) := by
  obtain ⟨steps, live, quiet, onRecord, texts, -, timed⟩ := ran.stepped_left (reached.tcp.grown grown)
  rw [congrArg (·.now) grown.fields] at timed
  obtain ⟨linkSteps, links, ipSteps, ips, udpSteps, udps, ends, deviceFrames, none_, read, over⟩ :=
    seen_others (p := p) steps calls
  refine ⟨steps, quiet, onRecord, timed _ (.refl _ _),
    (reached.grown_texts grown).trans rfl (List.append_nil _).symm (reached.tcp.grown grown) texts, .stepless ?_ (none_ ▸ device) ip rfl rfl rfl rfl
    List.prefix_rfl links ?_ ?_ ?_ ?_, reached.of_same_link rfl rfl rfl ?_ live ?_ ?_ ?_⟩
  · obtain ⟨tcpSteps, tcps⟩ := seen_tcp (p := p) steps calls
    constructor <;> simp only [linkSteps, links, ipSteps, ips, udpSteps, udps, ends, tcpSteps, tcps, List.append_nil,
      UdpLedgerKept.refl]
    exact UdpRowsMade.same
  · rw [links, deviceFrames]; rfl
  · intro _ here; simp [tcpRanSeen] at here
  · intro _ here; rw [read] at here; cases here
  · intro _ here; rw [over] at here; cases here
  · exact { lower with }
  · have udp := reached.udp.withTcp next
    exact { udp with }
  · obtain ⟨lower, ip, _, udp, stays, crossed, H, below, written, linked, merge, answered⟩ := reached.crossed
    refine ⟨lower, ip, live.1.1, udp, stays, crossed, _, below, written, ?_, .first (TcpTop.callEvents calls) merge ?_ ?_,
      answered.on_first (lifted_app_events calls _ _ _ _ _ _)⟩
    · constructor
      · rw [linked.1, came_append, (lifted_app_events calls _ _ _ _ _ _).1, List.append_nil]
      · rw [linked.2, downs_append, (lifted_app_events calls _ _ _ _ _ _).2, List.append_nil]
    · intro b here; rw [(app_events_below calls).1] at here; cases here
    · exact (app_events_below calls).2
  · exact reached.synced.imp_left fun was => mtu.elim (·.trans ((congrArg (·.device_mtu) grown.host).trans was)) id

end StackGlue.Poll
