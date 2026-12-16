import StackProofs.Top.Glue.PollEntryPrefixArrive
import StackProofs.Top.Glue.PollReceiveLoopFrame
import IpLayer.Top.Rfc.RunsLatestKept

/-! # A socket set's refusal carries the record it was handed

Read from the native callback alone, for every socket state: TCP takes every
arrival, UDP refuses only the datagram it was given, and a record for no
transport is refused whole. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams

set_option autoImplicit false

namespace StackGlue.Poll

section Layers

variable {M B E R O U P A : Type}
local notation "Record" => Up (Datagram (Slice U8)) (Errored (Slice U8))

/-- TCP answers every arrival `Done`. -/
theorem tcp_arrive_done (mem : fictionet_layer_tcp.memory.Memory M B E R O)
    {before after : fictionet_layer_tcp.Tcp M B E R O} {now : U64} {record : Record} {answer : _}
    (run : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
      mem before now record = ok (answer, after)) : answer = .Done := by
  rw [TcpEffect.Tcp.takes_arrive_mtu_eq] at run
  cases record with
  | Upward up =>
    cases up with
    | Transport _ d =>
      dsimp only at run
      cases delivery : d.delivery with
      | Unicast =>
        rw [delivery] at run
        obtain ⟨group, _, run⟩ := Library.bind_ok_inv run
        cases group with
        | true =>
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          exact (Library.ok_pair_inj run).1.symm
        | false =>
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          exact (Library.ok_pair_inj run).1.symm
      | Broadcast | Multicast =>
        rw [delivery] at run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        exact (Library.ok_pair_inj run).1.symm
    | Error _ _ =>
      dsimp only at run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      exact (Library.ok_pair_inj run).1.symm
  | ProbeDue _ _ =>
    dsimp only at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    exact (Library.ok_pair_inj run).1.symm

/-- UDP never refuses an ICMP error. -/
private theorem udp_report_not_refused (mem : fictionet_layer_udp.memory.Memory M U P R A)
    {udp : fictionet_layer_udp.Udp M U P R A} {error : Errored (Slice U8)} {why}
    (run : fictionet_layer_udp.Udp.report mem udp error = ok (.Refused why)) : False := by
  unfold fictionet_layer_udp.Udp.report at run
  split at run
  · cases Library.ok_inj run
  · iterate 4 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨control, v4⟩, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨quoted, other⟩, _, run⟩ := Library.bind_ok_inv run
    change (if (v4 != other) = true then ok layer.Arrival.Done else _) = ok (.Refused why) at run
    split at run
    · cases Library.ok_inj run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · cases Library.ok_inj run
      · obtain ⟨⟨source, destination⟩, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨own, _, run⟩ := Library.bind_ok_inv run
        change (if own = true then _ else ok layer.Arrival.Done) = ok (.Refused why) at run
        split at run
        · change (if _ < 4#usize then ok layer.Arrival.Done else _) = ok (.Refused why) at run
          split at run
          · cases Library.ok_inj run
          · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
            split at run
            · cases Library.ok_inj run
            · iterate 12 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
              obtain ⟨slot, _, run⟩ := Library.bind_ok_inv run
              cases slot with
              | none => cases Library.ok_inj run
              | some _ =>
                obtain ⟨row, _, run⟩ := Library.bind_ok_inv run
                cases row with
                | none => cases Library.ok_inj run
                | some _ =>
                  iterate 4 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
                  cases Library.ok_inj run
        · cases Library.ok_inj run

/-- UDP refuses only a transport datagram, and the refusal holds that datagram. -/
theorem udp_arrive_refusal_holds (mem : fictionet_layer_udp.memory.Memory M U P R A)
    {before after : fictionet_layer_udp.Udp M U P R A} {now : U64} {record : Record} {why}
    (run : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
      mem before now record = ok (.Refused why, after)) :
    ∃ protocol, record = .Upward (.Transport protocol why.datagram) := by
  cases UdpEffect.arrive_to_run run with
  | transport taken =>
    cases taken with
    | acquiring_branch _ acquiring => cases acquiring
    | unmatched_refused => exact ⟨_, rfl⟩
  | error reported _ => exact (udp_report_not_refused mem reported).elim

end Layers

variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- A socket callback for a UDP record ran UDP's own arrival, on its short path
too. -/
private theorem socket_arrive_udp_ran {before after : Socks} {now : U64} {record refusal}
    (routed : Up.Insts.Fictionet_coreLayerRouted.protocol record = ok fictionet_layer_udp.PROTOCOL)
    (run : sockets.SocketSet.Insts.Fictionet_stackUpper.arrive tcp udp before now record =
      ok (refusal, after)) :
    ∃ answer next, fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
      udp.fictionet_layer_udpmemoryMemoryInst before.udp.udp now record = ok (answer, next) := by
  have different : fictionet_layer_udp.PROTOCOL ≠ fictionet_layer_tcp.PROTOCOL := by
    simp only [fictionet_layer_udp.PROTOCOL, fictionet_layer_tcp.PROTOCOL]
    decide
  have cold : ∀ {out}, sockets.upper.SocketSet.arrive_udp_cold tcp udp before now record = ok out →
      ∃ answer next, fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
        udp.fictionet_layer_udpmemoryMemoryInst before.udp.udp now record = ok (answer, next) := by
    intro out run
    unfold sockets.upper.SocketSet.arrive_udp_cold at run
    obtain ⟨⟨answer, next⟩, native, _⟩ := Library.bind_ok_inv run
    exact ⟨answer, next, native⟩
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.arrive at run
  simp only [routed, different, Std.bind_ok, ↓reduceIte] at run
  cases record with
  | ProbeDue => exact cold run
  | Upward record =>
    cases record with
    | Error => exact cold run
    | Transport protocol d =>
      obtain ⟨packet, endpoints, trafficClass, delivery, sourceClass, start, stop, specific,
        link, replyAllowed, broadcast, sourceBroadcast, outside, anycast⟩ := d
      cases specific
      all_goals
        simp only [sockets.upper.SocketSet.arrive_udp, Std.bind_ok, uncurry_apply_pair,
          Bool.false_eq_true, ↓reduceIte] at run
        first
        | exact cold run
        | obtain ⟨⟨answer, next⟩, native, _⟩ := Library.bind_ok_inv run
          exact ⟨answer, next, native⟩

/-- The refusal the native socket set answers IP holds the record IP handed it. -/
theorem socket_arrive_refusal_holds {before after : Socks} {now : U64} {record why}
    (run : (socketUpper tcp udp).arrive before now record = ok (some why, after)) :
    RfcFormIpReading.ipBackUp why record := by
  obtain ⟨number, routed⟩ := upward_protocol_total record
  by_cases isUdp : number = fictionet_layer_udp.PROTOCOL
  · subst number
    change sockets.SocketSet.Insts.Fictionet_stackUpper.arrive tcp udp before now record = _ at run
    obtain ⟨answer, next, native⟩ := socket_arrive_udp_ran tcp udp routed run
    rw [socket_arrive_udp_eq tcp udp before now record answer next routed native] at run
    cases answer with
    | Done | Held => cases (Library.ok_pair_inj run).1
    | Up report =>
      cases report with
      | Icmp =>
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        cases (Library.ok_pair_inj run).1
      | _ => cases (Library.ok_pair_inj run).1
    | Refused reason =>
      cases (Library.ok_pair_inj run).1
      obtain ⟨protocol, rfl⟩ := udp_arrive_refusal_holds _ native
      exact .inr ⟨protocol, reason.datagram, rfl, rfl⟩
  · change sockets.SocketSet.Insts.Fictionet_stackUpper.arrive tcp udp before now record = _ at run
    unfold sockets.SocketSet.Insts.Fictionet_stackUpper.arrive at run
    simp only [routed, isUdp, ↓reduceIte, Std.bind_ok] at run
    split at run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨answer, _⟩, native, run⟩ := Library.bind_ok_inv run
      obtain rfl := tcp_arrive_done _ native
      cases (Library.ok_pair_inj run).1
    · cases (Library.ok_pair_inj run).1
      exact .inl rfl

#print axioms tcp_arrive_done
#print axioms udp_arrive_refusal_holds
#print axioms socket_arrive_refusal_holds

end StackGlue.Poll
