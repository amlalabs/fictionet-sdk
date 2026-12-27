import StackProofs.Top.Accept.ReadsTcpStatusEnds
import StackProofs.Top.Accept.ReadsTcpStatusLog
import StackProofs.Top.Accept.ReadsTcpStatusUnread
import StackProofs.Top.Accept.SizesHeld
import StackProofs.Top.Glue.PollPublicSocketObservationsTcpUnopened

/-! # The status of a TCP socket

`tcpStatus_shown`: an answered status is read off the row of the connection the socket names, or the socket opened
none and it is `tcpStatusUnopened`. `tcpStatusOf`: so it is what the documentation says of each field, and the arm
`tcpStatus` of `ReadsTrue` holds (`ReadsTcpRefused` has its refusal). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {m : PublicModel p} {n : Nat}
  {s : Settings} {g : Program} {r : Records} {handle : sockets.TcpHandle} {status : sockets.tcp.TcpStatus}

/-- What an answered status is read off. -/
inductive TcpShown (p : PublicProfile) (before : p.State) (g : Program) (handle : sockets.TcpHandle)
    (status : sockets.tcp.TcpStatus) : Prop where
  | connection {nm : TcpName} {entry row} (hasNm : g.nm handle = some nm)
      (seen : TcpSeen p before g handle nm entry row status)
  | unopened (hasNone : g.nm handle = none) (is : status = tcpStatusUnopened before.sockets.tcp)

theorem tcpStatus_shown (stands : StandsWith codeOffsets s n before m g r) (minted : handle.tag ≠ 0#u64)
    (ran : sockets.tcp.TcpSockets.status p.tcp before.sockets.tcp handle = ok (.Ok status)) :
    TcpShown p before g handle status := by
  cases hasNm : g.nm handle with
  | some nm =>
    obtain ⟨entry, row, seen⟩ := tcpStatus_seen stands minted hasNm ran
    exact .connection hasNm seen
  | none =>
    refine .unopened hasNm ?_
    obtain ⟨slot, entry, place⟩ := tcpStatus_at ran
    obtain ⟨es, read, here⟩ := place.entryAt
    have socket := stands.program.tcp handle entry
      ⟨minted, ⟨es, read, by rw [← place.place]; exact here⟩, place.tag⟩
    have never : entry.opened = none := Option.map_eq_none_iff.mp (socket.nm.symm.trans hasNm)
    obtain ⟨value, _, rowAt, _⟩ := p.storage.tcpLayer.read_row_mut before.sockets.tcp.host.rows slot
    have is := tcpSockets_status_unopened p.storage.tcpLayer place never rowAt fun row some_ => by
      subst some_
      have there := TcpLayerTopJoin.slotSome_of_read p.storage.tcpLayer stands.reached.tcpLive.count rowAt
      have held := stands.table.named es read slot entry row here socket.named there
      rw [never] at held
      exact ⟨stands.reached.tcpLive.unopened slot row there held.generation, (TcpTop.row_wf_of_rel
        (tcpRel_of_reached stands.reached stands.records stands.holds) rowAt).1⟩
    exact core.result.Result.Ok.inj (Library.ok_inj (ran.symm.trans is))

theorem tcpStatusOf (stands : StandsWith codeOffsets s n before m g r) (sizes : SizesHeld s before)
    (minted : handle.tag ≠ 0#u64)
    (ran : sockets.tcp.TcpSockets.status p.tcp before.sockets.tcp handle = ok (.Ok status)) :
    TcpStatusOf codeOffsets s r g handle status := by
  cases tcpStatus_shown stands minted ran with
  | connection hasNm seen =>
    exact {
      state := tcpStatus_state stands hasNm seen
      isOpen := tcpStatus_isOpen seen.said
      isListening := tcpStatus_isListening seen.said
      isActive := tcpStatus_isActive seen.said
      maySend := tcpStatus_maySend stands hasNm seen
      mayRecv := tcpStatus_mayRecv seen.said
      canSend := tcpStatus_canSend stands hasNm seen
      canRecv := tcpStatus_canRecv stands hasNm seen
      receives := seen.said.recv_capacity.trans sizes.tcpReceive
      sends := seen.said.send_capacity.trans sizes.tcpSend
      ready := tcpStatus_ready stands hasNm seen
      queued := tcpStatus_queued stands hasNm seen
      ends := tcpStatus_ends stands hasNm seen
      listen := tcpStatus_listen seen.said seen.socket }
  | unopened hasNone is =>
    subst is
    constructor <;> simp [tcpStatusUnopened, hasNone, sizes.tcpReceive, sizes.tcpSend]

/-- `status` of a TCP socket the program has. -/
theorem readsTrue_tcpStatus (stands : StandsWith codeOffsets s n before m g r) (sizes : SizesHeld s before)
    (minted : handle.tag ≠ 0#u64)
    (ran : sockets.tcp.TcpSockets.status p.tcp before.sockets.tcp handle = ok (.Ok status)) (step : Step) :
    ReadsTrue codeOffsets s r g step (.tcpStatus handle (.Ok status)) := by
  obtain ⟨_, entry, place⟩ := tcpStatus_at ran
  obtain ⟨es, read, here⟩ := place.entryAt
  exact ⟨(stands.program.tcps handle).mpr ⟨entry, minted, ⟨es, read, by rw [← place.place]; exact here⟩, place.tag⟩,
    tcpStatusOf stands sizes minted ran⟩

#print axioms readsTrue_tcpStatus

end StackAccept
