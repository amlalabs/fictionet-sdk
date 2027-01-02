import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Accept.StandsSameState
import StackProofs.Top.Accept.TellsUdpCalls
import StackProofs.Top.Accept.UdpReadRefused

/-! # `Tells` for the RECEIVEs of a UDP socket

`recv` and `recv_slice` take the first datagram of the socket's queue, the one shown before while it was not taken, and
their record says so. Why one is refused is in UdpReadRefused.lean.

`TellsCall` for these two calls, whatever they answer. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {g : Program} {n : Nat} {r : Records}
  {m : PublicModel p} {seen : List (PublicObservation p)} {items : List UdpItem} {handle : sockets.UdpHandle}
  {most : Nat}

private theorem tellsUdp_taken (stands : StandsWith o s n before m g r) (minted : handle.tag ≠ 0#u64)
    {d : List U8 × sockets.udp.UdpTo} {options : List U8} (head : UdpHeadIs before.sockets.udp handle d options)
    (fits : d.1.length ≤ most)
    (record : ∃ record, UdpRecvTaken p.udp before.sockets.udp handle record ∧ seen = record.seen)
    (read : UdpItemsOf (PublicObservation.udps seen) items) (r' : Records) (addressing : iface.Addressing) {clock : Nat}
    {denied : Denied → Prop} :
    ∃ told, TellsUdp s r' addressing clock denied [] (udpCalls (ordinaryIn items)) g told (.udpTaken handle most (.Ok d)) := by
  have of_ := stands.program.udp_shown_of head
  obtain ⟨_, ⟨slot, _, _, _, _, _, _, _, _, _, copied, found, record, rfl⟩, rfl⟩ := record
  obtain ⟨rfl, rfl⟩ := head.unique ⟨_, _, _, _, _, _, _, found, rfl, rfl⟩
  have ⟨port, bound⟩ := udp_head_bound stands stands.names minted found
  rw [items_of_ran read]
  obtain ⟨src, from_, dst, data⟩ := UdpLayerTop.receive_tells record.tells
  refine ⟨_, rfl, fits, ⟨slot, port, copied, _, bound, ?_, of_, data, src, from_, congrArg some dst⟩, rfl⟩
  rw [← received_octets record, ← received_options record]
  exact udpCalls_receive ..

private theorem tellsUdp_untaken {e : sockets.udp.UdpRecvError}
    (record : ∃ record, record = UdpRecord.ran [] [] ∧ seen = record.seen)
    (read : UdpItemsOf (PublicObservation.udps seen) items) (refused : TellsReadRefused s r g handle most e)
    (addressing : iface.Addressing) {clock : Nat} {denied : Denied → Prop} :
    ∃ told, TellsUdp s (r.and (recordsSeen seen items)) addressing clock denied [] (udpCalls (ordinaryIn items)) g told
      (.udpTaken handle most (.Err e)) := by
  obtain ⟨_, rfl, rfl⟩ := record
  obtain rfl := no_items read rfl
  change ∃ told, TellsUdp s (r.and {}) addressing clock denied [] [] g told _
  rw [Records.and_nothing]
  exact ⟨g, rfl, rfl, rfl, refused⟩

theorem tellsCall_udpRecv (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result (Slice U8 × sockets.udp.UdpTo) sockets.udp.UdpRecvError) (now : p.UdpTable)
    (ran : sockets.calls.UdpCallsMutAUdpSockets.recv p.udp before.sockets.udp handle = ok (answer, now)) :
    TellsCall o s (PublicCall.udpRecv (p := p) (before := before) handle minted answer now ran) := by
  rw [StackEffect.udp_view_recv] at ran
  refine tellsCall_udp rfl fun stands saw _ _ _ read => ?_
  have record := (saw.udp_record rfl rfl).resolve_right id
  cases answer with
  | Ok shown =>
    obtain ⟨_, _, _, _, _, _, _, _, head, -, -, value, peer⟩ := native_udp_recv_of_run p.storage.udpLayer
      (stands.reached.udp.carrier.rows.readable p.storage.udpLayer) ran
    exact tellsUdp_taken stands minted ⟨_, _, _, _, _, _, _, head, Prod.ext value peer, rfl⟩ shown.1.property record read _ _
  | Err _ => exact tellsUdp_untaken record read (udpRecv_refused stands minted ran _) _

theorem tellsCall_udpRecvSlice (minted : handle.tag ≠ 0#u64) (out filled : Slice U8)
    (answer : core.result.Result (Usize × sockets.udp.UdpTo) sockets.udp.UdpRecvError) (now : p.UdpTable)
    (ran : sockets.calls.UdpCallsMutAUdpSockets.recv_slice p.udp before.sockets.udp handle out = ok (answer, now, filled)) :
    TellsCall o s
      (PublicCall.udpRecvSlice (p := p) (before := before) handle minted out answer now filled ran) := by
  rw [StackEffect.udp_view_recv_slice] at ran
  refine tellsCall_udp rfl fun stands saw _ _ _ read => ?_
  have record := (saw.udp_record rfl rfl).resolve_right id
  cases answer with
  | Ok shown =>
    obtain ⟨_, _, _, _, _, _, _, _, head, -, -, sized, fits, value, peer⟩ := native_udp_recv_slice_of_run
      p.storage.udpLayer (stands.reached.udp.carrier.rows.readable p.storage.udpLayer) ran
    refine tellsUdp_taken stands minted ⟨_, _, _, _, _, _, _, head, Prod.ext ?_ peer, rfl⟩
      ((List.length_take_le ..).trans fits) record read _ _
    rw [value, sized, List.take_left' rfl]
  | Err _ => exact tellsUdp_untaken record read (udpRecvSlice_refused stands minted ran) _

#print axioms tellsCall_udpRecv
#print axioms tellsCall_udpRecvSlice

end StackAccept
