import StackProofs.Top.Glue.PollEntryPrefixPull
import StackProofs.Top.Glue.SocketIcmp
import StackProofs.Top.Driven.Rel

/-! A resolution failure reaches both transports. The socket callback
drains UDP send errors before notifying the pair that it can send again. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack Machines.Calls
open StackDriven.Prepare (networkTakes transportsTakes linkTakes ipTakes linkTold ipLearns)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P D A : Type}
variable (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P D A)

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P D A
local notation "UdpSockets" => sockets.udp.UdpSockets UM UE U P D A
local notation "Hosts" => TransportPair TM UM B G C O U P D A
local notation "Udp" => fictionet_layer_udp.Udp UM U P D A
local notation "UdpMem" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "PairOps" => transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst UdpMem

private def failureSockets (out : U32 × D × Usize × Usize × U32 × U128 × A × Usize × Usize ×
    Option fictionet_interface_datagrams.SendRefusal × Usize × Array U8 32#usize ×
    U64 × U64 × fictionet_layer_udp.BootstrapMode UM × Option fictionet_interface_datagrams.TooBig ×
    UE × Usize × Usize × Usize × Usize × Usize × Bool) : UdpSockets :=
  let (set, rows, turn, chosen, src4, src6, addrs, max4, max6, err, slot, key, binds, stamp,
    mode, tooBig, entries, count, queueEntries, queueBytes, maxPayload4, maxPayload6, _) := out
  ⟨set, ⟨rows, turn, chosen, src4, src6, addrs, max4, max6, err, slot, key, binds, stamp, mode, tooBig⟩,
    entries, count, queueEntries, queueBytes, maxPayload4, maxPayload6⟩

private theorem failure_loop_drain
    (law : Machines.Storage.SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) (now : U64) :
    ∀ (us : UdpSockets) (b : Bool) out,
      sockets.upper.SocketSet.report_failed_v6_loop tcp udp us b now = ok out →
      UdpSendErrorDrain UdpMem now us.udp (failureSockets out).udp ∧ (failureSockets (U := U) (P := P) out).count = us.count := by
  apply sockets.upper.SocketSet.report_failed_v6_loop.fixpoint_induct tcp udp now
    (motive := fun loop => ∀ us b out, loop us b = ok out →
      UdpSendErrorDrain UdpMem now us.udp (failureSockets out).udp ∧ (failureSockets (U := U) (P := P) out).count = us.count)
  · exact Loop.answers_admissible2 _
  · intro loop ih us b out run
    dsimp only at run
    split at run
    · rename_i pending
      obtain ⟨why, err⟩ := Option.isSome_iff_exists.mp pending
      obtain ⟨⟨p, next⟩, pull, run⟩ := Library.bind_ok_inv run
      have once : ∃ had, sockets.udp.pull_once UdpMem us.udp now = ok (had, next) := by
        unfold sockets.udp.pull_once
        rw [pull, Std.bind_ok]
        cases p <;> exact ⟨_, rfl⟩
      obtain ⟨_, once⟩ := once
      suffices tail : UdpSendErrorDrain UdpMem now next (failureSockets out).udp ∧
          (failureSockets (U := U) (P := P) out).count = us.count from ⟨.step err once tail.1, tail.2⟩
      have rest := ih { us with udp := next } b out
      cases p with
      | Taken | Nothing => exact rest run
      | Up report =>
        cases report with
        | IpResult handle result =>
          cases handle with
          | none => exact rest run
          | some slot =>
            cases result with
            | Sent => exact rest run
            | Refused refusal =>
              cases refusal with
              | AddressUnreachable6 =>
                obtain ⟨_, _, _, note, _⟩ := socket_note_icmp_eq udp law { us with udp := next }
                  slot fictionet_interface_datagrams.IcmpMessage.ADDRESS_UNREACHABLE6
                obtain ⟨_, read, run⟩ := Library.bind_ok_inv run
                rw [note] at read
                cases Library.ok_inj read
                exact ih _ true out run
              | _ => exact rest run
        | _ => exact rest run
    · rename_i empty
      cases Library.ok_inj run
      exact ⟨.done (by simpa [core.option.Option.is_some] using empty), rfl⟩

abbrev socketPair (s : Socks) (turn holder : layer.Turn) : Hosts :=
  ⟨s.tcp.host, fictionet_layer_tcp.PROTOCOL, s.udp.udp, fictionet_layer_udp.PROTOCOL, turn, holder⟩

/-- The resolution callback preserves the number of named UDP sockets
through every report, including writes to a socket's ICMP entry. -/
theorem socket_failed_v6_fields
    (law : Machines.Storage.SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {s after : Socks} {now hop : U64}
    (run : (socketUpper tcp udp).failed_v6 s now hop = ok after) :
    ∃ failed : Udp,
      fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6
        tcp.fictionet_layer_tcpmemoryMemoryInst s.tcp.host now hop = ok after.tcp.host ∧
      fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6
        UdpMem s.udp.udp now hop = ok failed ∧
      UdpSendErrorDrain UdpMem now failed after.udp.udp ∧ after.udp.count = s.udp.count := by
  change sockets.SocketSet.Insts.Fictionet_stackUpper.failed_v6 tcp udp s now hop = ok after at run
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.failed_v6 sockets.upper.SocketSet.report_failed_v6 at run
  obtain ⟨t, tcpStep, run⟩ := Library.bind_ok_inv run
  obtain ⟨u, udpStep, run⟩ := Library.bind_ok_inv run
  obtain ⟨out, loop, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  exact ⟨u, tcpStep, udpStep, failure_loop_drain tcp udp law now _ _ out loop⟩

/-- Project the exact socket callback to the pair's resolution failure and
a finite drain. Writing ICMP to the socket entry keeps the UDP layer. -/
theorem socket_failed_v6_drain
    (law : Machines.Storage.SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {s after : Socks} (turn holder : layer.Turn) {now hop : U64}
    (run : (socketUpper tcp udp).failed_v6 s now hop = ok after) :
    ∃ failed : Udp,
      (PairOps).LayerInst.failed_v6 (socketPair s turn holder) now hop =
        ok { socketPair after turn holder with second := failed } ∧
      UdpSendErrorDrain UdpMem now failed after.udp.udp := by
  obtain ⟨u, tcpStep, udpStep, drain, _⟩ := socket_failed_v6_fields tcp udp law run
  refine ⟨u, ?_, drain⟩
  dsimp only [transportsTakes, socketPair,
    layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
    layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable]
  unfold layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.failed_v6
  simp only [tcpStep, udpStep, Std.bind_ok]

#print axioms socket_failed_v6_fields
#print axioms socket_failed_v6_drain

end StackGlue.Poll
