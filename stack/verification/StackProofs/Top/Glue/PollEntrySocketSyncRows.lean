import StackProofs.Top.Glue.PollEntrySocketSyncReplay
import StackProofs.Top.Glue.PollTcpPrepareRows

/-! Replay socket synchronization under the reached TCP row view. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Calls Machines.Storage
open StackDriven.Prepare (transportsTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- Socket synchronization carries each TCP table through the native MTU and
unblocking writes while sharing the observed UDP configuration and reports. -/
theorem sync_sockets_slow_reaches_by_rows_of_lift
    {deviceMtu : U32} {Q A : Type} {api : Api Layers Q A} {initial joined : Layers}
    {s : iface.InterfaceOf R MB} {ss ss' : Socks} {control : Control}
    (rows : RowsLawful TcpRows)
    (embed : ∀ {before after}, PollReach tcp udp (openPollApi tcp udp deviceMtu) before after →
      PollReach tcp udp api before after)
    {allowTcp : Bool}
    (prior : PollReach tcp udp (chainSocketSyncApi tcp udp api allowTcp) initial joined)
    (related : RelatedByRows TcpRows s ss control joined)
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss')
    (admission : allowTcp = true ∨ s.cx.device_ip_mtu = ss.tcp.host.device_mtu := by
      exact .inl rfl) :
    ∃ final, PollReach tcp udp (chainSocketSyncApi tcp udp api allowTcp) initial final ∧
      RelatedByRows TcpRows s ss' control final := by
  obtain ⟨addrs, pre, sized, drained, checked, mtuHost, steps⟩ := sync_sockets_slow_factor run
  have mtu := steps.setDeviceMtu
  unfold fictionet_layer_tcp.Tcp.set_device_mtu at mtu
  have mtuEq := Library.ok_inj mtu
  have pair := steps.unblocked s.stack.turn control.holder
  change (do
    let t ← (tcpLayer Tcp).unblocked mtuHost
    let u ← (udpLayer Udp).unblocked checked
    ok (⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
      s.stack.turn, control.holder⟩ : TransportPair TM UM B G C O U P Rows Addr)) = _ at pair
  obtain ⟨t, tcpUnblocked, pair⟩ := Library.bind_ok_inv pair
  obtain ⟨u, udpUnblocked, pair⟩ := Library.bind_ok_inv pair
  have pairEq := Library.ok_inj pair
  have sameTcp : t = ss'.tcp.host := congrArg (fun pair : TransportPair TM UM B G C O U P Rows Addr => pair.first) pairEq
  have sameUdp : u = ss'.udp.udp := congrArg (fun pair : TransportPair TM UM B G C O U P Rows Addr => pair.second) pairEq
  rw [sameTcp] at tcpUnblocked
  rw [sameUdp] at udpUnblocked
  change fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
    Udp checked = ok ss'.udp.udp at udpUnblocked
  have inputRows : RowsAgree TcpRows mtuHost.rows joined.upper.first.rows := by
    rw [← mtuEq]
    exact related.1
  obtain ⟨written, joinedUnblocked, rowsAgree⟩ := tcp_unblocked_rows rows inputRows tcpUnblocked
  let beforeView : Socks := { ss with tcp := { ss.tcp with host := { ss.tcp.host with
    rows := joined.upper.first.rows } } }
  let afterView : Socks := { ss' with tcp := { ss'.tcp with host := { ss'.tcp.host with rows := written } } }
  have exactView : Related s beforeView control joined := related.2
  have observed : SyncSocketsSlowSteps tcp udp s beforeView afterView addrs pre sized drained checked
      { mtuHost with rows := joined.upper.first.rows } := by
    refine ⟨steps.setAddresses, steps.preDrain, steps.preDrainEmpty, steps.setSizes, steps.postDrain,
      steps.postDrainEmpty, steps.checkSources, ?_, ?_⟩
    · unfold fictionet_layer_tcp.Tcp.set_device_mtu
      rw [← mtuEq]
    · intro turn holder
      change (do
        let t ← (tcpLayer Tcp).unblocked { mtuHost with rows := joined.upper.first.rows }
        let u ← (udpLayer Udp).unblocked checked
        ok (⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
          turn, holder⟩ : TransportPair TM UM B G C O U P Rows Addr)) = _
      simp only [Std.bind_tc_eq, joinedUnblocked, udpUnblocked, Std.bind_ok, afterView]
  have reached := sync_sockets_slow_steps_reach_with_sync_admission
    (ss := beforeView) (ss' := afterView) admission embed prior exactView observed
  exact ⟨_, reached, rowsAgree, rfl⟩

#print axioms sync_sockets_slow_reaches_by_rows_of_lift

end StackGlue.Poll
