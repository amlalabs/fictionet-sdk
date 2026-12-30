import IpLayer.Effect.Host.IdentificationLifetime
import IpLayer.Effect.Identification4
import StackProofs.Effect.Tx.Memory
import StackProofs.Lemmas.Driven.IpMemory
import StackProofs.Lemmas.StackMemory
import IpLayer.Lemmas.Queue.Front
import IpLayer.Lemmas.Queue.Pop
import IpLayer.Lemmas.Queue.SlotPush
import IpLayer.Lemmas.Host.IsDirect4Loop

/-! The original stable ID of the exact native IP owed-head callback. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_packets fictionet_interface_datagrams
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory}

structure NativeOwedHead {Id : Type} [BEq Id]
    (pending : List (Id × StackBoundary.Frame)) (hd : layer.Header (Frame U32))
    (id : Id) (packet : StackBoundary.Frame) (rest : List (Id × StackBoundary.Frame)) : Prop where
  selected : pending = (id, packet) :: rest
  bytes : hd.len.val = packet.bytes.length
  requestBytes : hd.requested.bytes.val = packet.bytes.length
  nextHop : addrOf hd.requested.next_hop = packet.nextHop
  tos : hd.requested.tos.val = packet.tos
  least : hd.least.val = 0
  gone : rest.lookup id = none
  other : ∀ key, key ≠ id → rest.lookup key = pending.lookup key

/-- The actual request from the ring selects its physical head. The remaining
lookup uses the same stable IDs, even for byte-identical pending packets. -/
theorem native_owed_front_id {Id : Type} [BEq Id] [LawfulBEq Id]
    {s : StackEffect.StackIp im} {hd : layer.Header (Frame U32)}
    (pending : List (Id × StackBoundary.Frame))
    (owed : Owes (ipMem im) s.host.icmp (pending.map Prod.snd))
    (unique : (pending.map Prod.fst).Nodup)
    (front : icmp.Icmp.front (ipMem im) s.host.icmp = ok (some hd)) :
    ∃ id packet rest, NativeOwedHead pending hd id packet rest := by
  obtain ⟨answer, ran, empty, selected⟩ := front_spec (ipMem im) s.host.icmp _ owed
  have same := Result.ok.injEq.mp (ran.symm.trans front)
  subst answer
  cases pending with
  | nil => cases empty rfl
  | cons entry rest =>
    obtain ⟨id, packet⟩ := entry
    obtain ⟨actual, headerEq, length, hop, bytes, tos, least⟩ := selected packet (rest.map Prod.snd) rfl
    obtain rfl := Option.some.inj headerEq
    have fresh : id ∉ rest.map Prod.fst := (List.nodup_cons.mp unique).1
    refine ⟨id, packet, rest, rfl, length, bytes, hop, tos, least, ?_, ?_⟩
    · apply List.lookup_eq_none_iff.mpr
      intro entry member
      have differs : id ≠ entry.1 := fun eq => fresh (List.mem_map.mpr ⟨entry, member, eq.symm⟩)
      simpa using differs
    · intro key other
      have unequal : (key == id) = false := by simpa using other
      simp only [List.lookup_cons, unequal]

/-- A successful IP emit writes the selected head as currently stored and
pops exactly that occurrence. A later device send is a separate crossing. -/
theorem native_owed_emit_id {Id : Type} [BEq Id] [LawfulBEq Id]
    {s after : StackEffect.StackIp im} {hd : layer.Header (Frame U32)}
    {before written : Slice U8} {now : U64}
    (pending : List (Id × StackBoundary.Frame))
    (owed : Owes (ipMem im) s.host.icmp (pending.map Prod.snd))
    (unique : (pending.map Prod.fst).Nodup)
    (front : icmp.Icmp.front (ipMem im) s.host.icmp = ok (some hd))
    (fits : before.length = hd.len.val)
    (emit : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit
      (ipMem im) s now before = ok (after, written)) :
    ∃ id packet rest,
      NativeOwedHead pending hd id packet rest ∧
      Owes (ipMem im) after.host.icmp (rest.map Prod.snd) ∧
      written.length = packet.bytes.length ∧ wire written.val = packet.bytes ∧
      after.host.now.val = max s.host.now.val (min now.val (U64.max - 1)) ∧
      after = { s with host := { s.host with
        now := after.host.now, icmp := after.host.icmp, ident4 := after.host.ident4 } } := by
  obtain ⟨id, packet, rest, head⟩ := native_owed_front_id pending owed unique front
  have aligned : Owes (ipMem im) s.host.icmp (packet :: rest.map Prod.snd) := by
    rw [head.selected] at owed
    exact owed
  obtain ⟨ring, out, popped⟩ :=
    pop_into_spec (ipMem im) StackDriven.ipMem_laws s.host.icmp packet (rest.map Prod.snd) before aligned (fits.trans head.bytes)
  obtain ⟨clock, ticked, tick⟩ := host_tick_val (ipMem im) s.host now
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit at emit
  rw [tick.run, bind_ok, tick.host_eq] at emit
  obtain ⟨life, lifetime, -⟩ := identification_lifetime_spec (ipMem im) { s.host with now := clock }
  obtain ⟨_, hold, -⟩ := IpLayerId4.left_spec s.host.ident4 clock life
  simp only [Std.uncurry_apply_pair, lifetime, hold, popped.run, bind_ok] at emit
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.injEq.mp emit).symm
  exact ⟨id, packet, rest, head, popped.owes, popped.out_length, popped.out_wire, tick.eff_val, rfl⟩

/-- A successful native unsent callback removes the selected head without
writing packet bytes, and the rest of its datagram with it. The remaining clock and state are as the call writes. -/
theorem native_owed_unsent_id {Id : Type} [BEq Id] [LawfulBEq Id]
    {s after : StackEffect.StackIp im} {hd : layer.Header (Frame U32)}
    {now : U64} {why : SendRefusal}
    (pending : List (Id × StackBoundary.Frame))
    (owed : Owes (ipMem im) s.host.icmp (pending.map Prod.snd))
    (unique : (pending.map Prod.fst).Nodup)
    (front : icmp.Icmp.front (ipMem im) s.host.icmp = ok (some hd))
    (unsent : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent
      (ipMem im) s now why = ok after) :
    ∃ id packet rest,
      NativeOwedHead pending hd id packet rest ∧
      Owes (ipMem im) after.host.icmp ((rest.map Prod.snd).dropWhile FictionetSpec.Ip.Host.Whole.laterFragment) ∧
      after = { s with host := { s.host with icmp := after.host.icmp } } := by
  obtain ⟨id, packet, rest, head⟩ := native_owed_front_id pending owed unique front
  have aligned : Owes (ipMem im) s.host.icmp (packet :: rest.map Prod.snd) := by
    rw [head.selected] at owed
    exact owed
  obtain ⟨ring, popped⟩ := pop_spec (ipMem im) s.host.icmp packet (rest.map Prod.snd) aligned
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent at unsent
  change (icmp.Icmp.pop (ipMem im) s.host.icmp >>= fun ring' =>
    ok { s with host := { s.host with icmp := ring' } }) = ok after at unsent
  rw [popped.run, bind_tc_ok] at unsent
  have written := (Result.ok.injEq.mp unsent).symm
  subst after
  exact ⟨id, packet, rest, head, popped.owes, rfl⟩

end StackGlue.Poll
