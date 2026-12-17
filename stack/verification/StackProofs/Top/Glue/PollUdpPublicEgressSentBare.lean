import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressOrdinaryIpSent

/-! # The two readings of one bare-IP UDP step that sent

`BareUdpStepSent` and `IpUdpSent` read the same native run. They name the same
SEND, the same prepared UDP state and the same datagram. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

theorem BareUdpStepSent.same_values {driver : device.Device D} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D} {set set' : Sockets}
    {v : IpUdpValues D UM U P Rows Addr}
    (bare : BareUdpStepSent driver udp s s' ts set set' dev dev')
    (sent : IpUdpSent driver udp s s' ts dev dev' set set' v) :
    v.unit = bare.offer ∧ v.prepared = bare.prepared ∧ v.wire = bare.udpBytes := by
  obtain ⟨some_, prepared⟩ := Library.ok_pair_inj (sent.prepare.symm.trans bare.prepare)
  have unit := Option.some.inj some_
  have ready : fictionet_layer_ip.Host.header_for (ipMem R MB) s.stack.ip.host bare.offer.requested =
      ok (.Now bare.header) := by
    have ranHeader := bare.headerRead
    unfold tx.Stack.tx_ip_header at ranHeader
    obtain ⟨carried, _, ranHeader⟩ := Library.bind_ok_inv ranHeader
    obtain ⟨answer, read, ranHeader⟩ := Library.bind_ok_inv ranHeader
    change fictionet_layer_ip.Host.header_for (ipMem R MB) s.stack.ip.host bare.offer.requested = ok answer at read
    rw [read]
    cases carried with
    | true => exact ranHeader
    | false => cases answer <;> simp [Std.bind_ok] at ranHeader
  have header : v.header = bare.header := by
    have own := sent.ipHeader
    rw [unit, ready] at own
    injection Library.ok_inj own with same_
    exact same_.symm
  have size : bare.total.val = bare.header.len.val + bare.offer.len.val := Counted.uscalar_add_ok bare.size
  have total : v.total = bare.total := UScalar.eq_of_val_eq (by rw [sent.size, size, header, unit])
  have buffer : v.buf = bare.buffer := by
    have lent := bare.loan
    unfold iface.egress.lent at lent
    rw [← total, sent.transmit] at lent
    simp only [Std.bind_ok, uncurry_apply_pair] at lent
    split at lent
    · exact Option.some.inj (Library.ok_pair_inj lent).1
    · cases (Library.ok_pair_inj lent).1
  have room : bare.total.val ≤ bare.buffer.length := by rw [← total, ← buffer]; exact sent.room
  have body : v.body = bare.payload := by
    obtain ⟨body, put, run, read, _⟩ := Machines.Calls.index_range_mut bare.buffer bare.header.len bare.total
      ⟨by omega, room⟩
    have opened := bare.sliced
    rw [Slice.index_mut_SliceIndexRangeUsizeSliceInst, run] at opened
    obtain ⟨same, _⟩ := Library.ok_pair_inj opened
    apply Slice.ext
    rw [sent.body, ← same, read, List.slice, List.drop_take, buffer, total, header]
  have emit := sent.emit
  rw [prepared, body] at emit
  exact ⟨unit, prepared, (Library.ok_pair_inj (emit.symm.trans bare.emit)).2⟩

#print axioms BareUdpStepSent.same_values

end StackGlue.Poll
