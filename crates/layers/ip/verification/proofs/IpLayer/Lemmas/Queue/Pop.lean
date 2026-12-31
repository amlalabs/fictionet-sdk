import IpLayer.Lemmas.Queue.Begun
import IpLayer.Lemmas.Queue.Head
import IpLayer.Lemmas.Queue.PhysicalMessage
import IpLayer.Lemmas.Queue.SetMessage

/-! # The packet that goes next leaves the ring (`icmp::Icmp::pop_into`), or its message does (`icmp::Icmp::pop`) -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerQueue

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- What `Icmp.pop` leaves: the ring `q'` owes `rest`, with the same `count` and `size`, and holds fewer messages. -/
structure PopPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (rest : List StackBoundary.Frame)
    (q' : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  run : icmp.Icmp.pop mem q = ok q'
  owes : Owes mem q' rest
  count_eq : q'.count = q.count
  most_eq : q'.most = q.most
  size_eq : q'.size = q.size
  fewer : q'.len.val < q.len.val

/-- `Icmp.drop_message` frees the first place. -/
theorem Holds.drop_message {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {m : OwedMessage} {held : List OwedMessage}
    (holds : Holds mem q (m :: held)) {ms : Slice icmp.Message} {bs : Slice U8}
    (slices : HoldsSlices mem q (m :: held) ms bs) :
    ∃ q', icmp.Icmp.drop_message mem q = ok q' ∧
      Holds mem q' held ∧ q'.count = q.count ∧ q'.most = q.most ∧ q'.size = q.size := by
  have start := holds.start_lt
  have most := holds.len_le
  have length := holds.held_len
  rw [List.length_cons] at length
  obtain ⟨one, add, one_val⟩ := ok_of_spec (Usize.add_spec (x := q.start) (y := 1#usize) (by scalar_tac))
  obtain ⟨fewer, sub, fewer_val⟩ := ok_of_spec (Usize.sub_spec (x := q.len) (y := 1#usize) (by scalar_tac))
  obtain ⟨next, wrap, next_val⟩ : ∃ next : Usize, (if one < q.count then ok one else ok 0#usize) = ok next ∧
      next.val = (q.start.val + 1) % q.count.val := by
    split
    next below => exact ⟨one, rfl, by rw [Nat.mod_eq_of_lt (by scalar_tac)]; scalar_tac⟩
    next past => exact ⟨0#usize, rfl, by rw [show q.start.val + 1 = q.count.val by scalar_tac, Nat.mod_self]; rfl⟩
  refine ⟨{ q with start := next, len := fewer }, by simp only [icmp.Icmp.drop_message, add, bind_ok, wrap, sub], ?_, rfl, rfl, rfl⟩
  exact { holds with
    start_lt := by rw [next_val]; exact Nat.mod_lt _ holds.count_pos
    len_le := by scalar_tac
    held_len := by scalar_tac
    sound := fun m there => holds.sound m (List.mem_cons_of_mem _ there)
    begun := fun m there => holds.begun m (List.mem_of_mem_tail there)
    slices := ⟨ms, bs, { slices with
      slots := fun i hi => by
        have := slices.slots (i + 1) (by simpa using hi)
        simpa [next_val, Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 i] using this }⟩ }

/-- `Icmp.pop` drops the first message: the frame that goes next, and with it the rest of its datagram. -/
theorem pop_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (f : StackBoundary.Frame) (rest : List StackBoundary.Frame)
    (h : Owes mem q (f :: rest)) :
    ∃ q', PopPost mem q (rest.dropWhile laterFragment) q' := by
  obtain ⟨held, holds, frames⟩ := h
  cases held with
  | nil => simp at frames
  | cons m held =>
    obtain ⟨_, _, _, slices, place⟩ := holds.head
    rw [List.flatMap_cons, m.frames_cons, List.cons_append, List.cons.injEq] at frames
    obtain ⟨rfl, rfl⟩ := frames
    obtain ⟨q', step, left, count, most, size⟩ := holds.drop_message slices
    have some_ : q.len > 0#usize := by have := place.some_; scalar_tac
    exact ⟨q', by rw [icmp.Icmp.pop, ite_eq_left some_, step],
      ⟨held, left, OwedMessage.drop_rest holds.sound holds.begun⟩, count, most, size,
      by rw [← left.held_len, ← holds.held_len]; exact Nat.lt_succ_self _⟩

/-- `Icmp.advance` takes the frame that went off the ring. -/
private theorem advance_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (laws : MemLaws mem)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (f : StackBoundary.Frame) (rest : List StackBoundary.Frame)
    (h : Owes mem q (f :: rest)) :
    ∃ q', icmp.Icmp.advance mem q = ok q' ∧ Owes mem q' rest ∧ q'.count = q.count ∧ q'.most = q.most ∧ q'.size = q.size := by
  obtain ⟨held, holds, frames⟩ := h
  cases held with
  | nil => simp at frames
  | cons m held =>
    obtain ⟨ms, bs, r, slices, place⟩ := holds.head
    rw [List.flatMap_cons, m.frames_cons, List.cons_append, List.cons.injEq] at frames
    obtain ⟨rfl, rfl⟩ := frames
    have sound := holds.sound m (by simp)
    obtain ⟨q', step, left, count, most, size⟩ := holds.drop_message slices
    by_cases whole : r.piece = 0#usize
    · have piece : m.piece = 0 := by rw [place.message]; exact congrArg UScalar.val whole
      refine ⟨q', ?_, ⟨held, left, by simp [OwedMessage.after, piece]⟩, count, most, size⟩
      rw [← step]
      simp [icmp.Icmp.advance, slices.queue_ref, place.read, whole]
    · have piece : m.piece ≠ 0 := by rw [place.message]; exact fun zero => whole (UScalar.eq_of_val_eq zero)
      have kept := sound
      replace sound := sound.way
      rw [ite_eq_right piece] at sound
      have waiting := sound.waiting
      have longest := sound.most.trans m.longest_le
      obtain ⟨header, front, data, run, header_val, -, data_val⟩ :=
        next_fragment_spec (place.message ▸ sound) (place.message ▸ place.long)
      rw [← place.message] at header_val data_val
      have gone_val : r.gone.val = m.gone := by rw [place.message]; rfl
      have left_val : m.left = m.bytes.length - m.header - m.gone := rfl
      have length := place.long
      obtain ⟨gone, add, sum⟩ := ok_of_spec (Usize.add_spec (x := r.gone) (y := data) (by scalar_tac))
      obtain ⟨stop, add', sum'⟩ := ok_of_spec (Usize.add_spec (x := header) (y := gone) (by scalar_tac))
      have start : icmp.Icmp.advance mem q = if stop < r.len then (do
            let (s, back) ← mem.coreconvertAsMutSelf_MessagesSliceMessageInst.as_mut q.queue
            let s ← Slice.update s q.start { r with gone := gone }
            ok { q with queue := back s }) else ok q' := by
        rw [← step]
        simp only [icmp.Icmp.advance, slices.queue_ref, bind_ok, place.read, run,
          add, add', bne_iff_ne, ne_eq, whole, not_false_eq_true, ↓reduceIte, uncurry]
      by_cases last : m.left ≤ m.piece
      · refine ⟨q', ?_, ⟨held, left, by simp [OwedMessage.after, last]⟩, count, most, size⟩
        rw [start, ite_eq_right (by scalar_tac)]
      · have rest : messageAt { r with gone := gone } bs q.size.val q.start.val = m.rest := by
          have moved : gone.val = m.gone + m.piece := by omega
          rw [place.message] at moved ⊢
          simp only [OwedMessage.rest, messageAt] at moved ⊢
          rw [moved]
          rfl
        obtain ⟨queue, write, holds'⟩ := holds.set laws slices (i := 0) (by simp) (place := q.start)
          (by rw [Nat.add_zero, Nat.mod_eq_of_lt holds.start_lt]) (r' := { r with gone := gone }) place.size
          (by rw [rest]; exact kept.after _ (by simp [OwedMessage.after, piece, last])) nofun
        refine ⟨{ q with queue := queue }, ?_, ⟨_, holds', ?_⟩, rfl, rfl, rfl⟩
        · rw [start, ite_eq_left (by scalar_tac)]
          obtain ⟨_, lend, write⟩ := Library.bind_ok_inv write
          obtain ⟨_, update, write⟩ := Library.bind_ok_inv write
          obtain rfl := Library.ok_inj write
          simp only [lend, bind_ok, uncurry, update]
        · rw [rest]
          simp [OwedMessage.after, piece, last]

/-- `Icmp.first_bytes` reads the octets of the first message in place. -/
theorem HeadPlace.first_bytes {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {m : OwedMessage} {held : List OwedMessage}
    {ms : Slice icmp.Message} {bs : Slice U8} {r : icmp.Message} (place : HeadPlace mem q m ms bs r)
    (holds : Holds mem q held) (slices : HoldsSlices mem q held ms bs) :
    ∃ sl, icmp.Icmp.first_bytes mem q = ok sl ∧ wire sl.val = m.bytes := by
  rw [place.message]
  exact message_bytes_spec mem q ms bs slices.queue_ref slices.bytes_ref slices.message_room slices.byte_room
    holds.arena_bound q.start holds.start_lt r place.stored place.size

/-- What `Icmp.pop_into` leaves: `out'` holds the head frame's octets and the ring `q'` owes
`rest`, with the same `count` and `size`. -/
structure PopIntoPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (f : StackBoundary.Frame) (rest : List StackBoundary.Frame)
    (out : Slice U8) (q' : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (out' : Slice U8) : Prop where
  run : icmp.Icmp.pop_into mem q out = ok (q', out')
  out_length : out'.length = f.bytes.length
  out_wire : wire out'.val = f.bytes
  owes : Owes mem q' rest
  count_eq : q'.count = q.count
  most_eq : q'.most = q.most
  size_eq : q'.size = q.size

/-- The next fragment of the message in a place is written as that fragment. -/
theorem write_fragment_spec {r : icmp.Message} {bs whole out : Slice U8} {size k : Nat}
    (cut : (messageAt r bs size k).Fragmented) (read : wire whole.val = (messageAt r bs size k).bytes)
    (long : (messageAt r bs size k).bytes.length = r.len.val)
    (room : out.length = (messageAt r bs size k).fragment.bytes.length) :
    ∃ out', icmp.write_fragment r whole out = ok out' ∧ wire out'.val = (messageAt r bs size k).fragment.bytes := by
  have waiting := cut.waiting
  have most := cut.most.trans (OwedMessage.longest_le _)
  have length : whole.length = r.len.val := by rw [← long, ← read, wire_length]
  rw [cut.fragment_length, OwedMessage.left, long] at room
  rw [long] at waiting most
  have total : min ((messageAt r bs size k).left) (messageAt r bs size k).piece =
      min (r.len.val - (messageAt r bs size k).header - r.gone.val) r.piece.val := by rw [OwedMessage.left, long]; rfl
  obtain ⟨taken, take, judged⟩ := ok_of_spec (IpLayerV4.taken_spec whole)
  rw [read] at judged
  rcases hop : r.hop with a | a
  · have four : (messageAt r bs size k).nextHop.length = 4 := by simp [messageAt, frameAt, hop, addrOf]
    have header : (messageAt r bs size k).header = 20 := by simp [OwedMessage.header, four]
    have datagram := cut.datagram.resolve_right (by omega)
    cases taken with
    | none => exact absurd ⟨datagram.2.1, datagram.2.2.1⟩ judged
    | some h =>
      rw [header] at waiting room total
      rw [ite_eq_left four] at room
      obtain ⟨out', run, octets⟩ := write_fragment4 hop take length (long ▸ cut.most4 four) waiting cut.piece8 room
      refine ⟨out', run, octets.trans ?_⟩
      rw [OwedMessage.fragment, ite_eq_left four, total, read]
      rfl
  · have not4 : (messageAt r bs size k).nextHop.length ≠ 4 := by simp [messageAt, frameAt, hop, addrOf]
    have header : (messageAt r bs size k).header = 40 := by simp [OwedMessage.header, not4]
    have version := (cut.datagram.resolve_left (fun four => not4 four.1)).2.1
    cases taken with
    | some h =>
      have four := judged.well_formed.2.1
      rw [read] at four
      exact absurd (four.symm.trans version) (by decide)
    | none =>
      obtain ⟨fixed, parse, parsed⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read Ipv6Walk.C whole)
      rw [← wire_eq, read] at parsed
      cases fixed with
      | none =>
        rcases parsed with ⟨short, -⟩ | ⟨-, bad⟩
        · omega
        · exact absurd version bad.2
      | some f =>
        rw [header] at waiting room total
        rw [ite_eq_right not4] at room
        obtain ⟨out', run, octets⟩ := write_fragment6 hop take parse length most waiting room (by
          have small := cut.small
          omega)
        refine ⟨out', run, octets.trans ?_⟩
        rw [OwedMessage.fragment, ite_eq_right not4, total, read]
        rfl

/-- `Icmp.pop_into` writes the head frame's octets into `out` (when `out.length = f.bytes.length`)
and pops the ring. -/
theorem pop_into_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (laws : MemLaws mem)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (f : StackBoundary.Frame) (rest : List StackBoundary.Frame)
    (out : Slice U8) (h : Owes mem q (f :: rest)) (hout : out.length = f.bytes.length) :
    ∃ q' out', PopIntoPost mem q f rest out q' out' := by
  obtain ⟨q', step, owes, count_eq, most_eq, size_eq⟩ := advance_spec mem laws q f rest h
  obtain ⟨held, holds, frames⟩ := h
  cases held with
  | nil => simp at frames
  | cons m held =>
    obtain ⟨ms, bs, r, slices, place⟩ := holds.head
    rw [List.flatMap_cons, m.frames_cons, List.cons_append, List.cons.injEq] at frames
    obtain ⟨rfl, -⟩ := frames
    have sound := holds.sound m (by simp)
    obtain ⟨n, next, n_val⟩ := next_len_spec (place.message ▸ sound) (place.message ▸ place.long)
    rw [← place.message] at n_val
    obtain ⟨whole, first, octets⟩ := place.first_bytes holds slices
    have fits : Slice.len out = n := UScalar.eq_of_val_eq (hout.trans n_val.symm)
    obtain ⟨out', wrote, wrote_wire⟩ : ∃ out', (if r.piece = 0#usize then do
            let s1 ← icmp.Icmp.first_bytes mem q
            core.slice.Slice.copy_from_slice core.marker.CopyU8 out s1
          else do
            let s1 ← icmp.Icmp.first_bytes mem q
            icmp.write_fragment r s1 out) = ok out' ∧ wire out'.val = m.first.bytes := by
      simp only [first, bind_ok]
      by_cases same : r.piece = 0#usize
      · have piece : m.piece = 0 := by rw [place.message]; exact congrArg UScalar.val same
        rw [OwedMessage.first, ite_eq_left piece] at hout ⊢
        obtain ⟨_, copy, rfl⟩ := ok_of_spec (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 out whole
          (by rw [hout, ← octets, wire_length]))
        exact ⟨_, by rw [ite_eq_left same]; exact copy, octets⟩
      · have piece : m.piece ≠ 0 := by rw [place.message]; exact fun zero => same (UScalar.eq_of_val_eq zero)
        replace sound := sound.way
        rw [ite_eq_right piece] at sound
        rw [OwedMessage.first, ite_eq_right piece] at hout ⊢
        have long := place.long
        rw [ite_eq_right same]
        rw [place.message] at sound octets hout long ⊢
        exact write_fragment_spec sound octets long hout
    refine ⟨q', out', ?_, by rw [← wrote_wire, wire_length], wrote_wire, owes, count_eq, most_eq, size_eq⟩
    simp only [icmp.Icmp.pop_into, place.some_, ↓reduceIte, slices.queue_ref, bind_ok, place.read, next, fits, wrote,
      step]

/-- However long `out` is, the frame that went is off the ring. -/
theorem pop_into_ran {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (laws : MemLaws mem)
    {q q' : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {f : StackBoundary.Frame} {rest : List StackBoundary.Frame}
    {out out' : Slice U8} (h : Owes mem q (f :: rest)) (ran : icmp.Icmp.pop_into mem q out = ok (q', out')) :
    Owes mem q' rest := by
  obtain ⟨_, step, owes, -⟩ := advance_spec mem laws q f rest h
  have some_ : q.len ≠ 0#usize := fun none =>
    List.cons_ne_nil f rest (h.nil_iff.mpr (congrArg UScalar.val none))
  rw [icmp.Icmp.pop_into, ite_eq_right some_] at ran
  iterate 4 obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, moved, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran
  exact Library.ok_inj (step.symm.trans moved) ▸ owes

end IpLayerQueue
