import StackProofs.Top.Accept.TellsCalls
import StackProofs.Top.Accept.UdpHeadShown
import StackProofs.Top.Accept.UdpReadRefused

/-! # `Tells` for `peek`, `peek_options` and `peek_slice` of a UDP socket

What is shown is of the first datagram in the socket's queue: one a RECEIVE may give, and the one shown before while it was
not taken. Why a peek is refused is in UdpReadRefused.lean.

`TellsCall` for these calls, whatever they answer. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {g : Program} {n : Nat} {r : Records}
  {m : PublicModel p} {handle : sockets.UdpHandle}

private theorem tellsUdp_head (stands : StandsWith o s n before m g r) (minted : handle.tag ≠ 0#u64)
    {d : List U8 × sockets.udp.UdpTo} (head : ∃ options, UdpHeadIs before.sockets.udp handle d options) {most : Nat}
    (fits : d.1.length ≤ most) (addressing : iface.Addressing) {clock : Nat} {denied : Denied → Prop} :
    TellsUdp s r addressing clock denied [] [] g { g with next := put g.next handle { g.next handle with datagram := some d } }
      (.udpShown handle most (.Ok d)) := by
  obtain ⟨options, head⟩ := head
  have ⟨slot, port, bound, may⟩ := receivable_shown stands minted head
  exact ⟨rfl, rfl, fits, ⟨slot, port, options, bound, may, stands.program.udp_shown_of head⟩, rfl⟩

theorem tellsCall_udpPeek (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result (Slice U8 × sockets.udp.UdpTo) sockets.udp.UdpRecvError)
    (ran : sockets.udp_calls.UdpSockets.peek p.udp before.sockets.udp handle = ok answer) :
    TellsCall o s (PublicCall.udpPeek (p := p) (before := before) handle minted answer ran) := by
  refine tellsCall_quiet (fun saw => (saw.of_free rfl).1) (fun _ => trivial) fun {n m g r} step stands => ?_
  rw [Records.and_nothing]
  cases answer with
  | Err _ => exact ⟨g, rfl, ⟨rfl, rfl, rfl, udpPeek_refused stands minted ran _⟩, nofun⟩
  | Ok shown =>
    exact ⟨_, rfl, tellsUdp_head stands minted (udpPeek_head stands.reached ran rfl) shown.1.property _, nofun⟩

theorem tellsCall_udpPeekOptions (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result (Slice U8) sockets.udp.UdpRecvError)
    (ran : sockets.udp_calls.UdpSockets.peek_options p.udp before.sockets.udp handle = ok answer) :
    TellsCall o s (PublicCall.udpPeekOptions (p := p) (before := before) handle minted answer ran) := by
  refine tellsCall_quiet (fun saw => (saw.of_free rfl).1) (fun _ => trivial) fun {n m g r} step stands => ?_
  rw [Records.and_nothing]
  cases answer with
  | Err _ => exact ⟨g, rfl, ⟨rfl, rfl, rfl, udpPeekOptions_refused stands minted ran _⟩, nofun⟩
  | Ok _ =>
    obtain ⟨d, options, head, is⟩ := udpPeekOptions_head stands.reached ran rfl
    have ⟨slot, port, bound, may⟩ := receivable_shown stands minted head
    exact ⟨_, rfl, ⟨rfl, rfl, ⟨slot, port, d.1, options, d.2, bound, may, stands.program.udp_shown_of head, is⟩, rfl⟩, nofun⟩

theorem tellsCall_udpPeekSlice (minted : handle.tag ≠ 0#u64) (out filled : Slice U8)
    (answer : core.result.Result (Usize × sockets.udp.UdpTo) sockets.udp.UdpRecvError)
    (ran : sockets.udp_calls.UdpSockets.peek_slice p.udp before.sockets.udp handle out = ok (answer, filled)) :
    TellsCall o s (PublicCall.udpPeekSlice (p := p) (before := before) handle minted out answer filled ran) := by
  refine tellsCall_quiet (fun saw => (saw.of_free rfl).1) (fun _ => trivial) fun {n m g r} step stands => ?_
  rw [Records.and_nothing]
  cases answer with
  | Err _ => exact ⟨g, rfl, ⟨rfl, rfl, rfl, udpPeekSlice_refused stands minted ran⟩, nofun⟩
  | Ok shown =>
    refine ⟨_, rfl, tellsUdp_head stands minted (udpPeekSlice_head stands.reached ran rfl) ?_ _, nofun⟩
    cases UdpPeekSliceRead.of_run p.storage.udpEntries p.storage.udpLayer stands.reached.udpQueuesRead ran with
    | copied _ _ _ _ _ fits counted _ => exact (List.length_take_le ..).trans (counted ▸ fits)

#print axioms tellsCall_udpPeek
#print axioms tellsCall_udpPeekOptions
#print axioms tellsCall_udpPeekSlice

end StackAccept
