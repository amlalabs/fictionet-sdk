import StackProofs.Top.Glue.PollLinkDeviceFramesEgress

/-! # Exact Link/device receipts at native scheduler branches -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpSockets" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- The transport and lower calls supply their precise Link/device suffixes;
bookkeeping and native UDP report pulls keep both histories. -/
structure EgressNativeLinkDeviceLaws
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp : Bool) (live : State → List PollLinkEv → Prop) : Prop where
  clock : ∀ {start : State} {tick : U64} {history : List PollLinkEv},
    Stack.impl.last_now start.ifaceState.stack = ok tick → live start history →
    live {start with sockets := {start.sockets with tcp := {start.sockets.tcp with now := tick}}} history
  lower : EgressLowerLinkDeviceStep driver now live
  /-- The reassemblies past their deadline end when the device refuses a frame of the drain. -/
  expire : ∀ {start : State} {ip : StackEffect.StackIp R MB} {history : List PollLinkEv},
    fictionet_layer_ip.Ip.expire (StackEffect.Tx.ipMem R MB) start.ifaceState.stack.ip start.ifaceState.stack.last_now = ok ip →
    live start history → live (start.withIp ip) history
  turn : ∀ {start : State} {s' : iface.InterfaceOf R MB} {dev' : D}
    {set' : Sockets} {tcpDue udpMay changed marked : Bool} {went : iface.Went}
    {history : List PollLinkEv},
    iface.egress.InterfaceOf.turn isIp driver tcp udp start.ifaceState now start.dev
      start.sockets (tcpDue, udpMay) changed = ok (went, s', dev', set', marked) →
    live start history → EgressLinkDeviceReached driver now live start ⟨s', dev', set'⟩ history
  pull : ∀ {start : State} {after : UdpSockets} {tick : U64} {history : List PollLinkEv} {handed : Bool},
    Stack.impl.last_now start.ifaceState.stack = ok tick →
    sockets.udp.UdpSockets.pull_all udp start.sockets.udp tick = ok (handed, after) →
    live start history → live {start with sockets := {start.sockets with udp := after}} history
  textWaits : ∀ {history : List PollLinkEv}, TextWaitsKept tcp (live · history)
  sweep : ∀ {start : State} {set : Sockets} {swept : Bool} {history : List PollLinkEv},
    sockets.upper.SocketSet.finish_egress_poll tcp udp start.sockets = ok (swept, set) →
    live start history → live {start with sockets := set} history

variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp udpEmpty tcpIdle : Bool}
variable {live : EgressState R MB D TM UM TE UE B G C O U P Rows Addr → List PollLinkEv → Prop}

/-- One round retains the exact transport write followed by the actual lower
step and renewed drain on Retry. A following UDP pull adds no device frame. -/
theorem egress_round_link_device_of_native_calls
    (laws : EgressNativeLinkDeviceLaws driver now tcp udp isIp live)
    {start : State} {before : Bool} {result : EgressAdvance State} {history : List PollLinkEv}
    (run : egressRound isIp udpEmpty tcpIdle driver now tcp udp start before = ok result)
    (initial : live start history) :
    match result with
    | .next next _ => EgressLinkDeviceReached driver now live start next history
    | .stop out _ _ => EgressLinkDeviceReached driver now live start out history := by
  unfold egressRound egressRoundBody at run
  obtain ⟨tick, readClock, run⟩ := Library.bind_ok_inv run
  obtain ⟨due, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨udpState, waits⟩, waiting, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  have udpEq : udpState = start.sockets.udp := by
    cases udpEmpty with
    | true =>
      simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at waiting
      exact waiting.1.symm
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at waiting
      obtain ⟨_, _, waiting⟩ := Library.bind_ok_inv waiting
      simp only [ok.injEq, Prod.mk.injEq] at waiting
      exact waiting.1.symm
  subst udpState
  have clockReady := laws.clock readClock initial
  by_cases active : (due || waits) = true
  · rw [ite_eq_left active] at run
    obtain ⟨⟨went, iface1, dev1, sockets1, _⟩, turned, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    have reached := laws.turn turned clockReady
    cases went with
    | Sent | Full =>
      cases Library.ok_inj run
      exact reached
    | Nothing =>
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      exact reached
    | Retry =>
      obtain ⟨⟨lower, stack2, dev2⟩, lowerRun, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      have afterLower := reached.then fun _ turnLive =>
        laws.lower (base := iface1) lowerRun turnLive
      cases lower with
      | Retry | Nothing =>
        cases Library.ok_inj run
        exact afterLower
      | Full =>
        obtain ⟨_, pulled, run⟩ := Library.bind_ok_inv run
        rcases pullAfterRetry_cases pulled with ⟨_, rfl⟩ | ⟨_, _, _, _, clock, pull, rfl⟩
        · (cases Library.ok_inj run; exact afterLower)
        · (cases Library.ok_inj run; exact afterLower.then fun _ live => EgressLinkDeviceReached.withoutFrames rfl (laws.pull clock pull live))
      | Sent =>
        obtain ⟨⟨continues, iface3, dev3, _⟩, drained, run⟩ := Library.bind_ok_inv run
        simp only [Std.uncurry_apply_pair] at run
        have drain := lower_drain_to_run drained
        have frame : {iface1 with stack := iface3.stack} = iface3 := by
          have same := Library.ok_inj ((lower_drain_of_run drain).symm.trans drained)
          exact congrArg (fun r => r.2.1) same
        have afterDrain : EgressLinkDeviceReached driver now live start ⟨iface3, dev3, sockets1⟩
            history := by
          rw [← frame]
          exact afterLower.then fun _ lowerLive =>
            lowerDrain_link_device_reached laws.lower drain (base := iface1) lowerLive
        obtain ⟨_, pulled, run⟩ := Library.bind_ok_inv run
        rcases pullAfterRetry_cases pulled with ⟨_, rfl⟩ | ⟨_, _, _, _, clock, pull, rfl⟩
        · cases continues <;> (cases Library.ok_inj run; exact afterDrain)
        · cases continues <;> (cases Library.ok_inj run; exact afterDrain.then fun _ live => EgressLinkDeviceReached.withoutFrames rfl (laws.pull clock pull live))
  · rw [ite_eq_right active] at run
    cases Library.ok_inj run
    exact EgressLinkDeviceReached.withoutFrames rfl clockReady

theorem udp_pulled_link_device_of_native_calls
    (laws : EgressNativeLinkDeviceLaws driver now tcp udp isIp live)
    {start : State} {set : Sockets} {history : List PollLinkEv}
    (run : udpPulled udp start = ok set) (initial : live start history) :
    live {start with sockets := set} history := by
  obtain ⟨_, _, _, clock, pulled, rfl⟩ := udpPulled_ran run
  exact laws.pull clock pulled initial

theorem EgressNativeLinkDeviceLaws.toIteration
    (laws : EgressNativeLinkDeviceLaws driver now tcp udp isIp live) :
    EgressLinkDeviceLaws driver now tcp udp isIp udpEmpty live where
  lower := laws.lower
  expire := laws.expire
  round := by
    intro idle start before result history run initial
    cases result <;> exact egress_round_link_device_of_native_calls laws run initial
  pull := by
    intro start set history run initial
    exact udp_pulled_link_device_of_native_calls laws run initial
  textWaits := laws.textWaits
  sweep := laws.sweep

#print axioms egress_round_link_device_of_native_calls
#print axioms udp_pulled_link_device_of_native_calls
#print axioms EgressNativeLinkDeviceLaws.toIteration

end StackGlue.Poll
