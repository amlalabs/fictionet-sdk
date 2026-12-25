import StackProofs.Top.Glue.PollReportMarks
import StackProofs.Top.Glue.PollPublicPollJoinSocketsSync
import StackProofs.Top.Glue.PollPublicPollJoinSocketsBootstrapRead
import StackProofs.Top.Glue.PollPublicPollJoinSocketsUdpRan
import StackProofs.Top.Glue.PollPublicPollJoinSocketsRooms
import StackProofs.Top.Glue.PollNetTraceSettings
import StackProofs.Top.Glue.PollNetTraceTcpSince

/-! # The law of `sync_sockets_slow`

TCP gets the device MTU and may send again. UDP takes the interface's sources and
sizes. Its datagrams stay queued: the pull at a socket's turn refuses one that cannot go. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- TCP after the sync: the interface's device MTU, and what `unblocked` leaves, with the time its text waits from. -/
theorem PublicTcpReached.synced {s : p.Iface} {ss ss' : p.Sockets} {m : PublicModel p}
    (tcp : PublicTcpReached p ss.tcp m) (mtu : s.cx.device_ip_mtu = m.base.mtu) {addrs' uChecked tMtu}
    (steps : SyncSocketsSlowSteps p.tcp p.udp s ss ss' addrs' uChecked tMtu) :
    TcpSinceRel p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer m.base.tcpCfg m.base.tcpKey
      m.base.cookieKey m.base.mtu (tcpAtMtu ss.tcp.host m.base.mtu) m.tcpLog ss'.tcp.host (m.tcpLog ++ []) (m.tcpEvents ++ []) := by
  unfold PublicTcpReached at tcp
  have set_ := steps.setDeviceMtu
  unfold fictionet_layer_tcp.Tcp.set_device_mtu at set_
  obtain rfl := Library.ok_inj set_
  rw [← mtu] at tcp ⊢
  have pair := steps.unblocked .First .First
  change (do
    let t ← (tcpLayer p.tcp.fictionet_layer_tcpmemoryMemoryInst).unblocked _
    let u ← (udpLayer p.udp.fictionet_layer_udpmemoryMemoryInst).unblocked uChecked
    ok (⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL, .First, .First⟩ :
      TransportPair p.TM p.UM p.B p.G p.C p.O p.U p.P p.Rows p.Addr)) = _ at pair
  obtain ⟨t, ran, pair⟩ := Library.bind_ok_inv pair
  obtain ⟨_, _, pair⟩ := Library.bind_ok_inv pair
  obtain rfl : t = ss'.tcp.host :=
    congrArg (fun x : TransportPair p.TM p.UM p.B p.G p.C p.O p.U p.P p.Rows p.Addr => x.first) (Library.ok_inj pair)
  obtain ⟨host, again, after⟩ := (tcp_since_meets_rfc
    (laws := p.storage.tcpLayer) (config := m.base.tcpCfg) (key := m.base.tcpKey) (cookieKey := m.base.cookieKey)
    (deviceMtu := s.cx.device_ip_mtu)).unblocked ⟨tcp, .refl⟩
  obtain rfl : host = ss'.tcp.host := Library.ok_inj (again.symm.trans ran)
  simpa using after

theorem public_slow_sync_law (p : PublicProfile) : PublicSlowSyncLaw p := by
  intro before next run m at_
  obtain ⟨_, _, _, steps⟩ := sync_sockets_slow_factor run
  obtain ⟨live, texts⟩ := at_.tcp.synced at_.lower.deviceMtu steps
  have nothing {a b c : p.State} (first : b.dev = a.dev) (second : c.dev = b.dev) (x y : List (PublicDeviceEvent p.D))
      (left : PublicNoDevice a b x) (right : PublicNoDevice b c y) : PublicNoDevice a c (x ++ y) :=
    ⟨by rw [left.1, right.1]; rfl, second.trans first⟩
  have kept := sync_sockets_slow_kept run
  have mtu : next.tcp.host.device_mtu = m.base.mtu := by
    obtain ⟨⟨_, _, top, _⟩, _⟩ := id live; exact top.clock_inv.device_mtu_eq
  -- TCP first, then UDP, then the generation of the set.
  have tcp := at_.tcpStep (next := next.tcp) mtu (items := []) (fun _ no => nomatch no) (fun _ no => nomatch no) live
    (by rw [List.append_nil]; exact Stamped.refl _ _)
    (told := SocketsMarked (before.withTcp next.tcp).sockets)
    (fun marks => marks.elim (SocketMarksKept.marked ⟨id, kept.touched, kept.reported⟩) fun ⟨_, no, _⟩ =>
      (List.not_mem_nil no).elim) (.of_entries kept.tcpEntries) (by rwa [PublicTextStood, tcpAtMtu_self mtu])
  refine tcp.then (fun m₁ at₁ ⟨base₁, same₁, alone₁⟩ => ?_) (nothing (b := before.withTcp next.tcp) rfl rfl)
  obtain ⟨_, _, _, on⟩ := at₁.udpSince
  obtain ⟨_, _, _, _, _, _, _, _, done, logged, shown, ⟨_, rfl, silent⟩, sizes⟩ :=
    on.synced (ss := before.sockets) at₁.lower.sourcesValid at₁.lower.sizesCopied run
  have synced₁ : PublicSynced p ((before.withTcp next.tcp).withUdp next.udp) m₁ :=
    ⟨by rw [base₁]; exact mtu, by change PayloadsAt _ (udpSizes next.udp.udp); rw [sizes]; exact at₁.lower.sizesCopied⟩
  refine (at₁.udpStep (next := next.udp) synced₁ (items := []) (fun _ no => nomatch no) done logged ?_ ?_
      (told := SocketsMarked ((before.withTcp next.tcp).withUdp next.udp).sockets)
      (fun marks => marks.elim id fun ⟨_, no⟩ => (List.not_mem_nil no).elim)
      (.of_entries kept.udpEntries fun _ => rfl)).then
      (fun m₂ at₂ ⟨synced₂, same₂, alone₂⟩ => ?_)
    (nothing (b := (before.withTcp next.tcp).withUdp next.udp) rfl rfl)
  · exact (udpSyncSlow_aged p.storage.udpLayer run).steady.occupied at₁.udp.carrier.table p.storage.udpLayer.rows
  · exact (udpSyncSlow_aged p.storage.udpLayer run).rooms p.storage.udpEntries at₁.udp.rooms
  · have quiet : PublicPollKept ((before.withTcp next.tcp).withUdp next.udp) (before.withSockets next) [] m₂ :=
      .of_none rfl rfl ⟨⟨kept.arrived, id, id⟩, rfl, rfl⟩
    refine ⟨m₂, [], .refl m₂, ⟨rfl, rfl⟩, rfl, (fun _ here => nomatch here), (fun _ here => nomatch here),
      (fun _ here => nomatch here), rfl, quiet, .same rfl rfl rfl rfl,
      at₂.sameTables synced₂ rfl rfl, synced₂, same₁.trans same₂, _, _, alone₁.trans alone₂, shown, silent⟩

#print axioms public_slow_sync_law

end StackGlue.Poll
