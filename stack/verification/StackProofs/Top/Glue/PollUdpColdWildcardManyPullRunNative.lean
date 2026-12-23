import StackProofs.Top.Glue.PollEntryPrefixPullRuns

/-! # How a UDP drain ends

`UdpSockets.pull_all` stops only after a pull that answers `Nothing`, and such a
pull finds the `send_error` slot empty and leaves it empty. So the drain never
leaves a SEND error owed, and `pull_transports` calls no drain only when none is
owed. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O UM UE U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- A pull that answers `Nothing` found no SEND error owed and leaves none. -/
theorem udp_pull_nothing_no_error (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {u u' : fictionet_layer_udp.Udp UM U P Rows Addr} {now : U64}
    (run : (udpLayerTakes mem).pull u now = ok (.Nothing, u')) :
    u.send_error = none ∧ u'.send_error = none := by
  dsimp only [udpLayerTakes,
    fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple] at run
  unfold fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull at run
  cases free : u.send_error with
  | some why =>
    simp only [free] at run
    split at run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases (Library.ok_pair_inj run).1
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases (Library.ok_pair_inj run).1
  | none =>
    refine ⟨rfl, ?_⟩
    simp only [free] at run
    obtain ⟨⟨s1, chosen⟩, select, run⟩ := Library.bind_ok_inv run
    have free1 : s1.send_error = none := by
      split at select
      · obtain ⟨_, _, select⟩ := Library.bind_ok_inv select
        cases (Library.ok_pair_inj select).1; exact free
      · obtain ⟨⟨_, s2⟩, deferred, select⟩ := Library.bind_ok_inv select
        cases (Library.ok_pair_inj select).1
        unfold fictionet_layer_udp.Udp.next_sender_maybe_deferred at deferred
        split at deferred
        · obtain ⟨s3, clear, deferred⟩ := Library.bind_ok_inv deferred
          obtain ⟨_, _, deferred⟩ := Library.bind_ok_inv deferred
          cases (Library.ok_pair_inj deferred).2
          unfold fictionet_layer_udp.Udp.clear_deferred at clear
          obtain ⟨_, _, clear⟩ := Library.bind_ok_inv clear
          obtain ⟨_, _, clear⟩ := Library.bind_ok_inv clear
          rw [← Library.ok_inj clear]; exact free
        · obtain ⟨_, _, deferred⟩ := Library.bind_ok_inv deferred
          cases (Library.ok_pair_inj deferred).2; exact free
    cases chosen with
    | none => cases (Library.ok_pair_inj run).2; exact free1
    | some i =>
      obtain ⟨head, _, run⟩ := Library.bind_ok_inv run
      cases head with
      | none => cases (Library.ok_pair_inj run).2; exact free1
      | some m =>
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        split at run
        · cases (Library.ok_pair_inj run).2; exact free1
        · generalize answer : fictionet_core.layer.Pulled.Nothing = p at run
          cases UdpLayerSim.unsendable_to_run mem run with
          | deferred _ wait =>
            unfold fictionet_layer_udp.Udp.deferred_chosen at wait
            obtain ⟨_, _, wait⟩ := Library.bind_ok_inv wait
            split at wait
            · obtain ⟨⟨_, _⟩, _, wait⟩ := Library.bind_ok_inv wait
              obtain ⟨_, _, wait⟩ := Library.bind_ok_inv wait
              obtain ⟨_, _, wait⟩ := Library.bind_ok_inv wait
              split at wait <;> (cases Library.ok_inj wait; exact free1)
            · cases Library.ok_inj wait; exact free1
          | checked _ drop _ =>
            cases drop with
            | kept => exact free1
            | dropped _ => simp [UdpLayerSim.answerOf] at answer; split at answer <;> cases answer

/-- What a drain loop has shown about its result. -/
private abbrev EndsIdle (udp : sockets.UdpMemory UM UE U P Rows Addr) (now : U64)
    (out : sockets.udp.UdpSockets UM UE U P Rows Addr) : Prop :=
  ∃ u, (udpLayerTakes udp.fictionet_layer_udpmemoryMemoryInst).pull u now = ok (.Nothing, out.udp)

private theorem pull_once_false {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : sockets.udp.UdpSockets UM UE U P Rows Addr} {now : U64}
    (run : sockets.udp.UdpSockets.pull_once udp s now = ok (false, s')) : EndsIdle udp now s' := by
  obtain ⟨p, native, answers, _⟩ := pull_once_inv run
  cases p with
  | Nothing => exact ⟨_, native⟩
  | _ => cases answers

/-- The last pull of a drain answers `Nothing`. -/
theorem udp_pull_all_last (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s out : sockets.udp.UdpSockets UM UE U P Rows Addr} {now : U64} {handed : Bool}
    (run : sockets.udp.UdpSockets.pull_all udp s now = ok (handed, out)) :
    ∃ u, (udpLayerTakes udp.fictionet_layer_udpmemoryMemoryInst).pull u now = ok (.Nothing, out.udp) :=
  let ⟨_, _, taken⟩ := StackEffect.udpSockets_pull_all_taken run
  let ⟨_, once⟩ := taken.ends
  pull_once_false once

/-- `pull_all` leaves no SEND error owed. -/
theorem udp_pull_all_no_error (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s out : sockets.udp.UdpSockets UM UE U P Rows Addr} {now : U64} {handed : Bool}
    (run : sockets.udp.UdpSockets.pull_all udp s now = ok (handed, out)) : out.udp.send_error = none :=
  let ⟨_, last⟩ := udp_pull_all_last udp run
  (udp_pull_nothing_no_error _ last).2

/-- No SEND error is owed after a transport pull, and one that leaves the UDP
sockets alone found none owed. -/
theorem socket_pull_transports_no_error
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {before after : Socks} {now : U64}
    (run : sockets.upper.SocketSet.pull_transports tcp udp before now = ok after) :
    after.udp.udp.send_error = none ∧
    (after.udp_quiet = true → before.udp.udp.send_error = none) := by
  unfold sockets.upper.SocketSet.pull_transports at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨quiet, waits, run⟩ := Library.bind_ok_inv run
  cases quiet with
  | true =>
    have free : before.udp.udp.send_error = none := by
      cases owed : before.udp.udp.send_error with
      | none => rfl
      | some _ => simp [owed, core.option.Option.is_none] at waits
    cases Library.ok_inj run
    exact ⟨free, fun _ => free⟩
  | false =>
    obtain ⟨⟨handed, _⟩, drain, run⟩ := Library.bind_ok_inv run
    have free := udp_pull_all_no_error udp drain
    cases handed <;> (cases Library.ok_inj run; exact ⟨free, fun h => by cases h⟩)

#print axioms udp_pull_nothing_no_error
#print axioms udp_pull_all_last
#print axioms socket_pull_transports_no_error

end StackGlue.Poll
