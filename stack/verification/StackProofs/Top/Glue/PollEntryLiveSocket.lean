import StackProofs.Top.Glue.PollEntryLiveUdp

/-! Socket scheduler facts on delivery, including the ICMP entry write,
a fresh TCP input and a notification that the lower layers can send. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P D A : Type}


local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P D A

structure PrefixSockets
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P D A)
    (now : U64) (ss : Socks) : Prop where
  cache : ∀ tick : U64, now.val ≤ tick.val → tick ≤ facade.MAX_INSTANT_MS →
    TcpDueCacheOk tcp ss.tcp tick
  ready : PrefixUdp udp.fictionet_layer_udpmemoryMemoryInst ss.udp.count ss.udp.udp

namespace PrefixSockets

variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P D A}
  {now : U64} {ss after : sockets.SocketSet TM UM TE B G C O UE U P D A}
  (rows : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
  (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)

local notation "Ready" => PrefixSockets tcp udp now

include rows entries in
private theorem cold (live : Ready ss) {tick record answer}
    (run : sockets.upper.SocketSet.arrive_udp_cold tcp udp ss tick record = ok (answer, after)) :
    Ready after := by
  unfold sockets.upper.SocketSet.arrive_udp_cold at run
  obtain ⟨⟨a, u⟩, read, run⟩ := Library.bind_ok_inv run
  have ready := PrefixUdp.arrive rows live.ready (tick := tick) read
  cases a with
  | Done | Held | Refused =>
    cases (Library.ok_pair_inj run).2
    exact ⟨live.cache, ready⟩
  | Up report =>
    cases report <;> try (cases (Library.ok_pair_inj run).2; exact ⟨live.cache, ready⟩)
    rename_i slot _ error
    obtain ⟨_, read, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, _, noted, _⟩ := socket_note_icmp_eq udp entries { ss.udp with udp := u }
      slot error.message
    rw [noted] at read
    cases Library.ok_inj read
    cases (Library.ok_pair_inj run).2
    exact ⟨live.cache, ready⟩

include rows entries in
private theorem datagram (live : Ready ss) {tick record answer}
    (run : sockets.upper.SocketSet.arrive_udp tcp udp ss tick record = ok (answer, after)) :
    Ready after := by
  cases record with
  | ProbeDue => exact cold rows entries live run
  | Upward record =>
    cases record with
    | Error => exact cold rows entries live run
    | Transport =>
      unfold sockets.upper.SocketSet.arrive_udp at run
      obtain ⟨⟨_, acquiring⟩, _, run⟩ := Library.bind_ok_inv run
      cases acquiring with
      | true => exact cold rows entries live run
      | false =>
        obtain ⟨⟨a, u⟩, read, run⟩ := Library.bind_ok_inv run
        have ready := PrefixUdp.take rows live.ready (UdpEffect.take_to_run read)
        cases a <;> (cases (Library.ok_pair_inj run).2; exact ⟨live.cache, ready⟩)

include rows entries in
theorem arrive (live : Ready ss) {tick record answer}
    (run : (socketUpper tcp udp).arrive ss tick record = ok (answer, after)) :
    Ready after := by
  change sockets.SocketSet.Insts.Fictionet_stackUpper.arrive tcp udp ss tick record = ok (answer, after) at run
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.arrive at run
  obtain ⟨number, _, run⟩ := Library.bind_ok_inv run
  split at run
  · unfold sockets.tcp.TcpSockets.mark_input at run
    rw [Std.bind_ok] at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨a, _⟩, _, run⟩ := Library.bind_ok_inv run
    cases a <;> (cases (Library.ok_pair_inj run).2; exact ⟨fun _ _ _ => .inl (by simp), live.ready⟩)
  · split at run
    · exact datagram rows entries live run
    · cases (Library.ok_pair_inj run).2
      exact live

include rows in
theorem unblocked_of_udp (ready : PrefixUdp udp.fictionet_layer_udpmemoryMemoryInst ss.udp.count ss.udp.udp)
    (run : (socketUpper tcp udp).unblocked ss = ok after) :
    Ready after := by
  change sockets.SocketSet.Insts.Fictionet_stackUpper.unblocked tcp udp ss = ok after at run
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.unblocked sockets.upper.SocketSet.unblocked_cold
    sockets.tcp.TcpSockets.mark_input at run
  rw [Std.bind_ok] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, clear, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  unfold sockets.udp.UdpSockets.unblock at clear
  split at clear
  · unfold sockets.udp.UdpSockets.unblock_cold at clear
    obtain ⟨_, unblock, clear⟩ := Library.bind_ok_inv clear
    cases Library.ok_inj clear
    exact ⟨fun _ _ _ => .inl (by simp), PrefixUdp.unblocked rows ready unblock⟩
  · cases Library.ok_inj clear
    exact ⟨fun _ _ _ => .inl (by simp), ready⟩

include rows in
theorem unblocked (live : Ready ss)
    (run : (socketUpper tcp udp).unblocked ss = ok after) :
    Ready after :=
  unblocked_of_udp rows live.ready run

theorem learned (live : Ready ss) {lesson}
    (run : (socketUpper tcp udp).too_big_taken ss = ok (lesson, after)) :
    Ready after := by
  change sockets.SocketSet.Insts.Fictionet_stackUpper.too_big_taken tcp udp ss = ok (lesson, after) at run
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.too_big_taken
    fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLearnsTooBig.learned
    fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLearnsTooBig.learned at run
  simp only [Std.bind_ok, uncurry_apply_pair] at run
  split at run
  · cases (Library.ok_pair_inj run).2
    exact ⟨live.cache, ⟨live.ready.unchosen, live.ready.readable, live.ready.empty⟩⟩
  · cases (Library.ok_pair_inj run).2
    exact ⟨live.cache, live.ready⟩

#print axioms arrive
#print axioms unblocked
#print axioms learned

end PrefixSockets
end StackGlue.Poll
