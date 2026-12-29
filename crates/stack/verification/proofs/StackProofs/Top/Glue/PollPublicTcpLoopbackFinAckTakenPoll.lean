import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinThirdReached
import StackProofs.Top.Glue.PollPublicTcpLoopbackQuietEgress
import StackProofs.Lemmas.StandardMessages

/-! # The public poll in which the client takes the ACK of its FIN and nothing is sent

In the drained end the server has closed by then and its FIN goes out in this poll. Here the
server's program has not closed yet. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpEffect

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => standardMessages
private abbrev udpSockMem := vecUdpSocketsMemory .Off

/-- From the ingress of the ACK, which left the client in FIN-WAIT-2. The scan clears the mark
that the arrival set, finds nothing to send in any row, and the device stays empty. -/
theorem bare_ip_loopback_tcp_fin_ack_taken_poll
    {ifc : ifaceOn! lm R0 MB0} {ss : AppVecSockets} {pkt : Slice U8}
    {server after : LoopbackTcpRow} {extra : Option LoopbackTcpRow} (receivedHost : AppVecTcpHost)
    (receive : iface.ingress.InterfaceOf.receive_frames true false lm.mem bareIpLoopbackDevice vecTcpSocketsMemory
      udpSockMem ifc loopbackZeroInstant ⟨[pkt], none⟩ (tableClocked ss 0#u64) =
        ok (true, ifc, ⟨[], none⟩, loopbackPeerFinReceivedSockets ss receivedHost))
    (rows : receivedHost.rows = loopbackTcpRowsOf server { after with owes := true } extra)
    (clock : receivedHost.clock = 0#u64) (micros : receivedHost.micros = 0#u64)
    (turn : receivedHost.turn = 1#usize)
    (owed : receivedHost.owed_len = 0#usize) (deferred : receivedHost.deferred_mask = 0#u8)
    (reports : receivedHost.reports_owed = false) (prepared : receivedHost.prepared = .Nothing)
    (clientFields : LoopbackFinWaitTwoQuietFields { after with owes := true })
    (serverWake : 0#u64 < server.incarnation.timers.wake) (serverQuiet : server.owes = false)
    (spareQuiet : ∀ spare, extra = some spare → 0#u64 < spare.incarnation.timers.wake ∧ spare.owes = false)
    (quiet : BareIpLoopbackStackQuiet ifc.stack)
    (pending : ss.tcp.pending = false) (room : ss.tcp.room_given = false)
    (now : ifc.now = loopbackZeroInstant) (unchanged : ifc.changed = false)
    (synced : ss.config_gen = ifc.stack.config_gen) (fine : ss.tcp.host.micros = 0#u64)
    (udpErr : ss.udp.udp.send_error = none) (udpCount : ss.udp.count = 0#usize)
    (reportsBefore : ss.tcp.host.reports_owed = false) (udpQuiet : ss.udp_quiet = true) :
    Nonempty (LoopbackTcpEchoFifthPoll ifc ss pkt
      { receivedHost with rows := loopbackTcpRowsOf server { after with owes := false } extra }
      server { after with owes := false } extra) := by
  let client : LoopbackTcpRow := { after with owes := false }
  let hostAfter : AppVecTcpHost := { receivedHost with rows := loopbackTcpRowsOf server client extra }
  have serverAt : hostAfter.rows.slice.val[(0#usize).val]? = some server := by cases extra <;> rfl
  have clientAt : hostAfter.rows.slice.val[(1#usize).val]? = some client := by cases extra <;> rfl
  have quiet0 := loopback_tcp_row_prepare_quiet_at hostAfter server 0#usize serverAt
    (loopback_restore_tcp_row hostAfter.rows 0#usize server serverAt) clock serverWake serverQuiet
  have quiet1 := loopback_tcp_row_prepare_quiet_at hostAfter client 1#usize clientAt
    (loopback_restore_tcp_row hostAfter.rows 1#usize client clientAt) clock clientFields.wake rfl
  have quiet2 : extra.isSome = true → Tcp.offer vecTcpMemory hostAfter 2#usize 0#u64 = ok (none, hostAfter) := by
    cases extra with
    | none => intro h; cases h
    | some spare =>
      intro _
      have at2 : hostAfter.rows.slice.val[(2#usize).val]? = some spare := rfl
      exact loopback_tcp_row_prepare_quiet_at hostAfter spare 2#usize at2
        (loopback_restore_tcp_row hostAfter.rows 2#usize spare at2) clock
        (spareQuiet spare rfl).1 (spareQuiet spare rfl).2
  have scan := (loopback_fin_ack_prepare_normalize receivedHost server { after with owes := true } extra rows
    clock rfl owed deferred turn clientFields).trans
      (loopback_echo_prepare_after_ack hostAfter server client extra false rfl owed deferred turn prepared
        quiet0 quiet2 quiet1)
  let received := loopbackPeerFinReceivedSockets ss receivedHost
  let pulled : AppVecSockets := { received with udp_quiet := true }
  let beforeFinish : AppVecSockets := { pulled with tcp := { pulled.tcp with
    host := hostAfter, now := 0#u64, input := false, touched := true } }
  let socketsAfter : AppVecSockets :=
    { beforeFinish with
      tcp := { beforeFinish.tcp with touched := false, called := false, reported := false }
      arrived_changed := false }
  have pull := bare_ip_loopback_pull_phase_quiet ifc received quiet reports udpErr udpCount
  have finish := finish_egress_poll_no_pending beforeFinish rfl room pending
  have egress := bare_ip_loopback_egress_quiet_after ifc pulled socketsAfter hostAfter
    (beforeFinish.arrived_changed || (beforeFinish.tcp.called || beforeFinish.tcp.reported)) quiet rfl rfl scan reports finish
  have prePull : iface.InterfaceOf.pull_phase lm.mem vecTcpSocketsMemory udpSockMem ifc
      (tableClocked ss 0#u64) =
      ok (true, ifc, tableClocked ss 0#u64) := by
    have hEq : { tableClocked ss 0#u64 with udp_quiet := true } =
        tableClocked ss 0#u64 :=
      (show ∀ s : AppVecSockets, s.udp_quiet = true → { s with udp_quiet := true } = s from
        fun s h => by cases s; dsimp only at h; subst h; rfl) (tableClocked ss 0#u64) udpQuiet
    have h := bare_ip_loopback_pull_phase_quiet ifc (tableClocked ss 0#u64) quiet reportsBefore udpErr udpCount
    rwa [hEq] at h
  have poll := bare_ip_loopback_poll_synced ifc ifc ifc ifc ⟨[pkt], none⟩ ⟨[], none⟩ ⟨[], none⟩
    ss _ received pulled socketsAfter true true .SocketStateChanged quiet now unchanged synced fine prePull receive pull egress
  exact ⟨⟨socketsAfter, poll, quiet,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, room, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, prepared, rfl, micros⟩,
    rfl, rfl⟩⟩

#print axioms bare_ip_loopback_tcp_fin_ack_taken_poll

end StackGlue.Poll
