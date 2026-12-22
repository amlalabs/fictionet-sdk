import StackProofs.Top.Glue.PollPublicMulticastApplicationState
import IpLayer.Top.Multicast.WriteIgmpPacket
import StackProofs.Lemmas.Driven.IpMemory
import IpLayer.Lemmas.Queue.SlotPush

/-! IP's control ring in the stack's own arrays: the place it hands out, and what one written and
counted message changes. -/

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_layer_ip
open FictionetSpec.Ip IpLayerWire IpLayerQueue
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The place handed out is the next slot's octets, and writing it back changes only those. -/
private theorem slot_place {ip : StackDriven.IpState R MB} {frames : List StackBoundary.Frame}
    (owes : Owes (ipMem R MB) ip.host.icmp frames)
    (half : ip.host.icmp.count.val + ip.host.icmp.count.val ≤ Usize.max)
    (room : ip.host.icmp.len.val < ip.host.icmp.count.val) {place : Slice U8}
    {back : Option (Slice U8) → _}
    (run : icmp.Icmp.slot (ipMem R MB) ip.host.icmp = ok (some place, back)) :
    nextControlSlot ip * ip.host.icmp.size.val + ip.host.icmp.size.val ≤
        ip.host.icmp.bytes.val.length ∧
      place.val = (ip.host.icmp.bytes.val.drop (nextControlSlot ip * ip.host.icmp.size.val)).take
        ip.host.icmp.size.val ∧
      ∀ written : Slice U8, written.val.length = ip.host.icmp.size.val →
        ∃ bytes : Std.Array U8 MB, back (some written) = { ip.host.icmp with bytes := bytes } ∧
          bytes.val = ip.host.icmp.bytes.val.take (nextControlSlot ip * ip.host.icmp.size.val) ++
            written.val ++ ip.host.icmp.bytes.val.drop
              (nextControlSlot ip * ip.host.icmp.size.val + ip.host.icmp.size.val) := by
  obtain ⟨at', hat, -, hroom⟩ := next_spec (ipMem R MB) ip.host.icmp owes.count_pos owes.start_lt
    owes.len_le half
  obtain ⟨atv, atlt⟩ := hroom room
  have atv' : at'.val = nextControlSlot ip := atv
  have ne : at' ≠ ip.host.icmp.count := fun e => by rw [e] at atlt; omega
  obtain ⟨ms, bs, slices⟩ := owes.slices
  obtain rfl : ip.host.icmp.bytes.to_slice = bs := Result.ok_injective slices.bytes_ref
  have arena := slices.byte_room
  have mul : (at'.val + 1) * ip.host.icmp.size.val ≤
      ip.host.icmp.count.val * ip.host.icmp.size.val := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at mul
  have byteLen : ip.host.icmp.bytes.to_slice.length = ip.host.icmp.bytes.val.length := by
    simp [Array.to_slice, Slice.length]
  have arenaMax := owes.arena_bound
  obtain ⟨fr, hfr, frv⟩ := ok_of_spec (UScalar.mul_spec (x := at') (y := ip.host.icmp.size)
    (by scalar_tac))
  obtain ⟨en, hen, env⟩ := ok_of_spec (UScalar.add_spec (x := fr) (y := ip.host.icmp.size)
    (by scalar_tac))
  obtain ⟨sl, idxBack, hidx, post⟩ := range_index_mut_ok ip.host.icmp.bytes.to_slice
    { start := fr, «end» := en } (by scalar_tac) (by dsimp only; omega)
  have frv' : fr.val = nextControlSlot ip * ip.host.icmp.size.val := by rw [frv, atv']
  unfold icmp.Icmp.slot at run
  rw [hat, bind_ok] at run
  simp only [ne, ↓reduceIte] at run
  rw [hfr, bind_ok] at run
  have borrow : Array.Insts.CoreConvertAsMutSlice.as_mut ip.host.icmp.bytes =
      ok (ip.host.icmp.bytes.to_slice, fun s => Array.from_slice ip.host.icmp.bytes s) := rfl
  simp only [borrow, hen, hidx, bind_ok, uncurry_apply_pair,
    Slice.index_mut_SliceIndexRangeUsizeSliceInst] at run
  obtain ⟨place_eq, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  obtain rfl := Option.some.inj place_eq
  have fits : fr.val + ip.host.icmp.size.val ≤ ip.host.icmp.bytes.val.length := by omega
  refine ⟨by omega, ?_, fun written len => ?_⟩
  · rw [post.val_eq]
    simp only [List.slice, env, frv', Array.val_to_slice]
    congr 1; omega
  · refine ⟨_, rfl, ?_⟩
    have wb : (idxBack written).val = ip.host.icmp.bytes.val.take fr.val ++ written.val ++
        ip.host.icmp.bytes.val.drop (fr.val + written.val.length) := by
      rw [post.back_eq]
      rw [Array.val_to_slice]
      dsimp only
      rw [List.setSlice!, Nat.min_eq_left (by omega), List.take_length]
    have wlen : (idxBack written).val.length = MB.val := by
      rw [wb]
      have : ip.host.icmp.bytes.val.length = MB.val := ip.host.icmp.bytes.property
      simp only [List.length_append, List.length_take, List.length_drop]
      omega
    rw [Array.from_slice_val _ _ wlen, wb, frv', len]

/-- Counting a message in changes the next slot's record and the length. -/
private theorem push_place {ip : StackDriven.IpState R MB} {frames : List StackBoundary.Frame}
    (owes : Owes (ipMem R MB) ip.host.icmp frames)
    (half : ip.host.icmp.count.val + ip.host.icmp.count.val ≤ Usize.max)
    (room : ip.host.icmp.len.val < ip.host.icmp.count.val) {bytes : Std.Array U8 MB}
    {n : Usize} {hop : fictionet_core.addresses.Address} {ring : _}
    (run : icmp.Icmp.push (ipMem R MB) { ip.host.icmp with bytes := bytes } n hop = ok ring) :
    ∃ (queue : Std.Array icmp.Message 4#usize) (len : Usize),
      ring = { ip.host.icmp with bytes := bytes, queue := queue, len := len } ∧
      nextControlSlot ip < ip.host.icmp.queue.val.length ∧
      len.val = ip.host.icmp.len.val + 1 ∧
      queue.val = ip.host.icmp.queue.val.set (nextControlSlot ip) ⟨n, hop⟩ := by
  obtain ⟨at', hat, -, hroom⟩ := next_spec (ipMem R MB) ip.host.icmp owes.count_pos owes.start_lt
    owes.len_le half
  obtain ⟨atv, atlt⟩ := hroom room
  have atv' : at'.val = nextControlSlot ip := atv
  have ne : at' ≠ ip.host.icmp.count := fun e => by rw [e] at atlt; omega
  obtain ⟨ms, bs, slices⟩ := owes.slices
  obtain rfl : ip.host.icmp.queue.to_slice = ms := Result.ok_injective slices.queue_ref
  have messages := slices.message_room
  have queueLen : ip.host.icmp.queue.to_slice.length = ip.host.icmp.queue.val.length := by
    simp [Array.to_slice, Slice.length]
  obtain ⟨updated, hupd, updv⟩ := ok_of_spec (Slice.update_spec ip.host.icmp.queue.to_slice at'
    (⟨n, hop⟩ : icmp.Message) (by omega))
  obtain ⟨len, hlen, lenv⟩ := ok_of_spec (UScalar.add_spec (x := ip.host.icmp.len) (y := 1#usize)
    (by scalar_tac))
  have hat' : icmp.Icmp.next (ipMem R MB) { ip.host.icmp with bytes := bytes } = ok at' := by
    unfold icmp.Icmp.next at hat ⊢; exact hat
  unfold icmp.Icmp.push at run
  rw [hat', bind_ok] at run
  simp only [ne, ↓reduceIte] at run
  have borrow : Array.Insts.CoreConvertAsMutSlice.as_mut ip.host.icmp.queue =
      ok (ip.host.icmp.queue.to_slice, fun s => Array.from_slice ip.host.icmp.queue s) := rfl
  simp only [borrow, hupd, hlen, bind_ok, uncurry_apply_pair] at run
  have updVal : updated.val = ip.host.icmp.queue.val.set at'.val ⟨n, hop⟩ := by
    rw [updv]; simp [Slice.set, Slice.setAtNat, Array.to_slice]
  refine ⟨_, len, (Result.ok_injective run).symm, by omega, lenv, ?_⟩
  rw [Array.from_slice_val _ _ (by rw [updVal, List.length_set]; exact ip.host.icmp.queue.property),
    updVal, atv']

/-- The ring hands out a place when it is not full, and a message written at its front and counted
in is the last one owed. Nothing else of the ring changes. -/
theorem control_append {ip : StackDriven.IpState R MB} {frames : List StackBoundary.Frame}
    (owes : Owes (ipMem R MB) ip.host.icmp frames)
    (half : ip.host.icmp.count.val + ip.host.icmp.count.val ≤ Usize.max)
    (room : ip.host.icmp.len.val < ip.host.icmp.count.val) :
    ∃ place back, icmp.Icmp.slot (ipMem R MB) ip.host.icmp = ok (some place, back) ∧
      place.length = ip.host.icmp.size.val ∧
      ∀ (octets : List UInt8) (written : Slice U8) (n : Usize)
        (hop : fictionet_core.addresses.Address),
        n.val = octets.length → octets.length ≤ ip.host.icmp.size.val →
        IpLayerMulticast.PacketWritten octets place written →
        ∃ ring, icmp.Icmp.push (ipMem R MB) (back (some written)) n hop = ok ring ∧
          Owes (ipMem R MB) ring (frames ++ [⟨addrOf hop, octets, 0⟩]) ∧
          ∀ ip' : StackDriven.IpState R MB, ip'.host.icmp = ring →
            ControlAppended ip ip' hop octets := by
  obtain ⟨place, back, post⟩ := slot_push (ipMem R MB) StackDriven.ipMem_laws ip.host.icmp frames
    owes half room
  refine ⟨place, back, post.run, post.slot_length, fun octets written n hop nv fits put => ?_⟩
  have writtenLen : written.length = ip.host.icmp.size.val := put.length_eq.trans post.slot_length
  obtain ⟨ring, pushed⟩ := (post.write_back written writtenLen).push n hop (by omega)
  obtain ⟨within, placeVal, backTo⟩ := slot_place owes half room post.run
  obtain ⟨bytes, backEq, bytesVal⟩ := backTo written writtenLen
  have run := pushed.run
  rw [backEq] at run
  obtain ⟨queue, len, rfl, slotLt, lenv, queueVal⟩ := push_place owes half room run
  refine ⟨_, pushed.run, ?_, ?_⟩
  · have := pushed.owes
    rwa [nv, show (wire (written.val.take octets.length)) = octets from put.front] at this
  · intro ip' same
    have bytesSplit : bytes.val =
        ip.host.icmp.bytes.val.take (nextControlSlot ip * ip.host.icmp.size.val) ++
          (written.val.take octets.length ++ ip.host.icmp.bytes.val.drop
            (nextControlSlot ip * ip.host.icmp.size.val + octets.length)) := by
      rw [bytesVal, List.append_assoc]
      congr 1
      conv_lhs => rw [← List.take_append_drop octets.length written.val]
      rw [List.append_assoc, put.rest, placeVal, List.drop_take, List.drop_drop]
      congr 1
      have tail : ip.host.icmp.bytes.val.drop
          (nextControlSlot ip * ip.host.icmp.size.val + ip.host.icmp.size.val) =
          (ip.host.icmp.bytes.val.drop
            (nextControlSlot ip * ip.host.icmp.size.val + octets.length)).drop
            (ip.host.icmp.size.val - octets.length) := by
        rw [List.drop_drop]; congr 1; omega
      rw [tail, List.take_append_drop]
    have headLen : (ip.host.icmp.bytes.val.take
        (nextControlSlot ip * ip.host.icmp.size.val)).length =
          nextControlSlot ip * ip.host.icmp.size.val := by
      rw [List.length_take]; omega
    have frontLen : (written.val.take octets.length).length = octets.length := by
      rw [List.length_take]
      have : written.val.length = ip.host.icmp.size.val := writtenLen
      omega
    constructor
    · exact room
    · exact fits
    · rw [same]
    · rw [same]
    · rw [same]
    · rw [same]; exact lenv
    · exact ⟨n, nv, by rw [same]; show queue.val[_]? = _; rw [queueVal, List.getElem?_set_self slotLt]⟩
    · rw [same]
      show ((bytes.val.drop _).take _).map _ = _
      rw [bytesSplit, List.drop_left' headLen, List.take_left' frontLen]
      exact put.front
    · intro slot other
      rw [same]
      show queue.val[slot]? = _
      rw [queueVal, List.getElem?_set_ne (Ne.symm other)]
    · intro k outside
      rw [same]
      show bytes.val[k]? = _
      rw [bytesSplit]
      rcases outside with before | past
      · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt before]
      · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
          List.getElem?_drop, headLen, frontLen]
        congr 1; omega

end StackGlue.Poll
