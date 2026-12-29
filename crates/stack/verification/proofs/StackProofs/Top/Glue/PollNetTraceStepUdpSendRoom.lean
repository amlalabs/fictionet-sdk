import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Glue.PollNetTraceUdpSendAccept
import StackProofs.Top.Glue.PollNetTraceUdpSaw
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeFrame
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceLateFill
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceLateFillHistory

/-! # `udpSendRoom` keeps a reached state

It accepts no datagram. What its caller writes lies outside every queued one. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-- The entries still stand for the rows after `send_room`, whatever it answers. -/
theorem UdpSendRoomCall.occupied {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (rowsLaw : Machines.Storage.RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    {before after : sockets.udp.UdpSockets UM UE U P Rows Addr} {handle : sockets.UdpHandle} {len : Usize}
    {to_ : sockets.udp.UdpTo} {written : Slice U8} {answer : core.result.Result (Slice U8) sockets.udp.UdpSendError}
    {im : IpMemory} {st : stackOn! lm im} (call : UdpSendRoomCall udp before st handle len to_ written answer after) {capacity : Usize}
    (table : UdpSocketOccupiedTable udp before capacity) (minted : handle.tag ≠ 0#u64) :
    UdpSocketOccupiedTable udp after capacity := by
  cases call with
  | invalidHandle | noRow => exact table
  | ends _ _ _ kept | source _ _ _ _ kept | full _ _ _ _ kept =>
    exact (UdpTableSteady.of_rows (by rw [kept.frame]) (by rw [kept.frame]) (by rw [kept.frame])
      kept.rows.aged (by rw [kept.frame]; exact ⟨rfl, rfl⟩)).occupied table rowsLaw
  | room selected _ _ _ _ _ rows entries frame =>
    exact UdpSlotWritten.occupied ⟨entries, rows.other⟩ table (by rw [frame]) (by rw [frame]) rows.count
      (selected.named table minted) rfl rfl rfl

theorem UdpSendRoomCall.report_slot {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {before after : sockets.udp.UdpSockets UM UE U P Rows Addr} {im : IpMemory} {st : stackOn! lm im}
    {handle : sockets.UdpHandle} {len : Usize}
    {to_ : sockets.udp.UdpTo} {written : Slice U8} {answer : core.result.Result (Slice U8) sockets.udp.UdpSendError}
    (call : UdpSendRoomCall udp before st handle len to_ written answer after) : UdpCallKept before after := by
  cases call with
  | invalidHandle | noRow => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | ends _ _ _ kept | source _ _ _ _ kept | full _ _ _ _ kept => rw [kept.frame]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | room _ _ _ _ _ _ _ _ frame => rw [frame]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `udpSendRoom` moves a reached state to a reached state. -/
theorem PublicCall.udpSendRoom_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {handle : sockets.UdpHandle} {minted : handle.tag ≠ 0#u64} {len : Usize} {to_ : sockets.udp.UdpTo}
    {answer : core.result.Result (Slice U8) sockets.udp.UdpSendError} {back : core.result.Result
    (Slice U8) sockets.udp.UdpSendError → p.UdpTable} {written : Slice U8}
    (ran : sockets.calls.UdpCallsMutAUdpSockets.send_room p.udp p.link.mem p.ip.mem before.sockets.udp before.ifaceState handle len to_ = ok (answer, back))
      (length : ∀ lent, answer = .Ok lent → written.length = lent.length) :
    (PublicCall.udpSendRoom (p := p) (before := before) handle minted len to_ answer back written ran length :
      PublicCall p before (before.withUdp (back (loanReturned answer written)))).StepsSaw model := by
  rw [StackEffect.udp_view_send_room] at ran
  have same_ : loanReturned answer written = udpRoomReturned answer written := by cases answer <;> rfl
  have call := udpSockets_send_room_call p.storage.udpLayer p.storage.udpEntries ran written length
  rw [← same_] at call
  exact .udpRan (run := []) (items := []) rfl reached rfl (fun _ here => nomatch here)
    (call.occupied p.storage.udpLayer.rows reached.udp.carrier.table minted)
    (call.rooms_made p.storage.udpEntries reached.udp.rooms)
    call.report_slot
    fun q tagged st => ⟨q, by simpa using st.filled p.storage.udpLayer (call.filled length)⟩

#print axioms PublicCall.udpSendRoom_steps

end StackGlue.Poll
