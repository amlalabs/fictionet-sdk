import StackProofs.Effect.SocketViewCalls
import StackProofs.Effect.Iface.TellsSockets
import StackProofs.Top.Glue.PollNetTraceStepAddTcp
import StackProofs.Top.Glue.PollNetTraceStepLearnNeighbour4
import StackProofs.Top.Glue.PollNetTraceHandsUp
import StackProofs.Top.Glue.PollPublicTcpReportReadsAgain
import StackProofs.Top.Glue.PollPublicPollJoinSocketsSlowSync
import StackProofs.Top.Glue.PollPublicUdpCheckedBindSync
import StackProofs.Top.Glue.PollReturnsTcpTable
import StackProofs.Top.Glue.PublicCallSets
import StackProofs.Top.Glue.PollEntryAddressedConfig

/-! # Text that waited through a call counts its wait as before

For every public call (`PublicCall.Saw.texts`). A poll, a list of addresses that is taken and a call on the TCP table say so
themselves. Of the others,
`apply_routes`, `set_any_ip` and `learn_neighbour4` tell TCP that it may send, and the rest leave TCP's host alone. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
  {seen : List (PublicObservation p)} {steps : List TcpLayerTopJoin.TcpSettleEv}

private theorem sync_texts (reached : PublicReached p before m) {s : p.Iface} (mtu : s.cx.device_ip_mtu = m.base.mtu)
    {synced : p.Sockets} (ran : iface.InterfaceOf.sync_sockets p.link.mem p.ip.mem p.tcp p.udp s before.sockets = ok synced) :
    PublicTextStood m before.sockets.tcp.host synced.tcp.host steps := by
  obtain ⟨needs, -, sync⟩ := public_sync_sockets_of_run ran
  cases needs with
  | false =>
    obtain rfl := Library.ok_inj sync
    exact .same rfl
  | true =>
    obtain ⟨_, _, _, slow⟩ := sync_sockets_slow_factor sync
    obtain ⟨live, texts⟩ := reached.tcp.synced mtu slow
    obtain ⟨⟨_, _, top, _⟩, _⟩ := id live
    rw [List.append_nil] at texts
    rw [PublicTextStood, tcpAtMtu_self top.clock_inv.device_mtu_eq]
    exact texts.later steps

private theorem unblocked_texts (reached : PublicReached p before m) {told : p.Sockets}
    (ran : (socketUpper p.tcp p.udp).unblocked before.sockets = ok told) :
    PublicTextStood m before.sockets.tcp.host told.tcp.host steps := by
  obtain ⟨host, _, clears, _, rfl⟩ := StackEffect.socket_unblocked_ran ran
  obtain ⟨_, own, run, -⟩ := tcp_unblocked_at_mtu (one := before.sockets.tcp) reached.tcp.1
  obtain rfl := Library.ok_inj (clears.symm.trans own)
  exact (TcpTop.TextStood.of_call (fun rel' timed => timed.of_unblocked reached.tcp.1 run rel')
    fun _ _ from_ => from_.of_unblocked p.storage.tcpLayer run).later steps

/-- A call that is no poll and makes no host call of TCP, and does not set the stack, leaves TCP's host. -/
private theorem PublicCall.host_kept
    (other : call.layerFree = true ∨ (∃ record, call.UdpCallsOf m record) ∨ call.UdpMadeOf m next seen ∨
      call.SettingOf m next seen) (still : call.setsStack = false) : after.sockets.tcp.host = before.sockets.tcp.host := by
  cases call with
  | addTcp _ _ ran => exact (add_tcp_keeps_host ran).2
  | takeTcpIcmpError handle _ _ _ ran =>
    rw [StackEffect.tcp_view_take_icmp_error] at ran
    obtain ⟨_, _, again, read⟩ := tcpSockets_take_icmp_error_returns p.storage.tcpEntries before.sockets.tcp handle
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans again)
    rcases read.same_or_written with rfl | ⟨_, _, _, written, _⟩
    · rfl
    · exact congrArg (·.host) written.frame
  | takeAbandoned handle _ _ _ ran =>
    rw [StackEffect.tcp_view_take_abandoned] at ran
    obtain ⟨_, _, again, read⟩ := tcpSockets_take_abandoned_returns p.storage.tcpEntries before.sockets.tcp handle
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans again)
    rcases read.same_or_written with rfl | ⟨_, _, _, written, _⟩
    · rfl
    · exact congrArg (·.host) written.frame
  | addUdp _ _ ran =>
    unfold sockets.SocketSet.add_udp at ran
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    rw [← (Library.ok_pair_inj ran).2]
  | bindUdp _ _ _ _ _ ran =>
    obtain ⟨_, _, _, -, -, -, rfl⟩ := StackEffect.bind_udp_iff.mp ran
    rfl
  | tcpPeekSlice _ _ _ _ _ _ ran =>
    exact (StackEffect.tcpSockets_peek_slice_effect.mp (StackEffect.tcp_view_peek_slice p.tcp ▸ ran)).host
  | removeUdp _ _ _ _ ran => exact congrArg (·.host) (remove_udp_tcp ran)
  | permitBootstrap _ _ _ _ ran => exact congrArg (·.host) (permit_ipv4_bootstrap_tcp ran)
  | endBootstrap _ _ _ _ ran => exact congrArg (·.host) (end_ipv4_bootstrap_tcp ran)
  | _ => first
    | rfl
    | exact nomatch (show true = false from still)
    | simp [PublicCall.layerFree, PublicCall.UdpCallsOf, PublicCall.UdpMadeOf, PublicCall.SettingOf] at other

/-- A call that is no poll and makes no host call of TCP. -/
private theorem PublicCall.texts (reached : PublicReached p before m)
    (other : call.layerFree = true ∨ (∃ record, call.UdpCallsOf m record) ∨ call.UdpMadeOf m next seen ∨
      call.SettingOf m next seen) : PublicTextStood m before.sockets.tcp.host after.sockets.tcp.host steps := by
  cases call with
  | setAnyIp _ _ _ ran =>
    obtain ⟨-, same, syncs⟩ := StackEffect.set_any_ip_ran ran
    exact sync_texts reached ((congrArg (·.cx.device_ip_mtu) same).trans reached.lower.deviceMtu) syncs
  | applyRoutes _ _ waits ran =>
    obtain ⟨due, syncs⟩ := StackEffect.apply_routes_ran waits ran
    exact sync_texts reached ((congrArg (·.device_ip_mtu) (routes_due_keeps_context due)).trans reached.lower.deviceMtu) syncs
  | setIpAddrs _ answer _ _ ran =>
    cases answer with
    | true => simp [PublicCall.layerFree, PublicCall.UdpCallsOf, PublicCall.UdpMadeOf, PublicCall.SettingOf] at other
    | false =>
      obtain ⟨_, -, ⟨-, -, rfl⟩ | ⟨no, -⟩⟩ := StackEffect.set_ip_addrs_ran ran
      · exact .same rfl
      · cases no
  | learnNeighbour4 _ _ _ _ ran => exact unblocked_texts reached (interface_learn_neighbour4_told ran)
  | _ => first
    | exact .same (PublicCall.host_kept other rfl)
    | exact .same rfl
    | simp [PublicCall.layerFree, PublicCall.UdpCallsOf, PublicCall.UdpMadeOf, PublicCall.SettingOf] at other

/-- A call that does not set the stack made its host calls of TCP, or leaves TCP's host. -/
theorem PublicCall.Saw.tcp_or_kept (saw : call.Saw m next seen) (still : call.setsStack = false) :
    (∃ calls opens, call.TcpCallsOf calls ∧
      TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens before.sockets.tcp calls after.sockets.tcp) ∨
      after.sockets.tcp.host = before.sockets.tcp.host := by
  cases saw with
  | tcp _ calls named _ _ _ _ _ ran => exact .inl ⟨calls, _, named, ran⟩
  | poll _ polls => cases call <;> first | exact nomatch (show false = true from polls) | exact nomatch (show true = false from still)
  | receiveLimit | taken => cases still
  | nothing _ free => exact .inr (PublicCall.host_kept (m := m) (next := m) (seen := []) (.inl free) still)
  | udp _ _ record named =>
    exact .inr (PublicCall.host_kept (m := m) (next := m) (seen := []) (.inr (.inl ⟨record, named⟩)) still)
  | made _ _ _ _ named => exact .inr (PublicCall.host_kept (.inr (.inr (.inl named))) still)
  | setting _ _ _ _ named => exact .inr (PublicCall.host_kept (.inr (.inr (.inr named))) still)

/-- **Every call.** -/
theorem PublicCall.Saw.texts (saw : call.Saw m next seen) (reached : PublicReached p before m) :
    PublicTextStood m before.sockets.tcp.host after.sockets.tcp.host (PublicObservation.tcpSteps seen) := by
  cases saw with
  | tcp _ calls _ steps _ _ _ _ _ texts => rwa [tcpRanSeen_tcpSteps steps calls]
  | poll _ _ _ _ _ kept => exact kept.texts
  | taken _ _ _ gave tells => exact (gave.transports tells.kept.transports).texts
  | receiveLimit => exact .same rfl
  | nothing _ free => exact PublicCall.texts (next := m) (seen := []) reached (.inl free)
  | udp _ _ record named => exact PublicCall.texts (next := m) (seen := []) reached (.inr (.inl ⟨record, named⟩))
  | made _ _ _ _ named => exact PublicCall.texts reached (.inr (.inr (.inl named)))
  | setting _ _ _ _ named => exact PublicCall.texts reached (.inr (.inr (.inr named)))

#print axioms PublicCall.Saw.texts
#print axioms PublicCall.Saw.tcp_or_kept

end StackGlue.Poll
