import FictionetLayerUdp
import Library

/-! # Effect of `Udp::emit_fragment`

`emit_fragment` writes the next fragment of the datagram at the front of the
chosen socket's send queue into `out`, and clears the choice. The fragment
starts `fragment.offset` octets into the datagram (UDP header and data) and is
as long as `out`.

It writes nothing, and changes nothing but the choice, when no socket is
chosen, its queue is empty, or the fragment does not fit what is left of the
datagram: it starts at or past the end, is empty, runs past the end, is a
first fragment shorter than the UDP header, has a source and destination of
different families, or starts inside the header (`Refused`).

Otherwise (`Wrote`) a first fragment (offset 0) gets the UDP header, whose
Length and Checksum cover all of the data, and the data that fits
(`datagram::write_prefix`); a later one gets the data from its offset on. The
fragment that ends the datagram pops it and moves the turn past the socket
(`last`); any other records where the next fragment starts (`more`).

`emit_fragment_effect` states a run as `EmitFragmentRun`. It is the only proof
that unfolds `Udp.emit_fragment`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- The layer once a call leaves the rows `t` and no datagram chosen. -/
def unchosen (s : Udp X M P R AD) (t : R) : Udp X M P R AD :=
  { s with rows := t, chosen := core.num.Usize.MAX }

/-- The send queue `q` with the next fragment of its front datagram starting
`offset` octets in. -/
def advanced (q : Queue M P) (fragment : SendProgress) (offset : Usize) : Queue M P :=
  { q with fragment := some { fragment with offset } }

/-- The source port of the datagram `m` queued on `socket`: the one the send
named, or the socket's own port. -/
def sourcePort (socket : Socket M P) (m : Meta) : U16 :=
  match m.entry with
  | .Outbound sp _ _ _ _ => sp
  | .Datagram _ _ _ => socket.port

/-- A fragment as long as `out` starting `fragment.offset` octets into a
datagram of `length` octets lies inside it: it starts before the end, is not
empty, and ends at or before the end. -/
inductive Within (fragment : SendProgress) (out : Slice U8) (length : Usize) : Prop
  | mk {room : Usize} (before : ¬ fragment.offset ≥ length)
      (nonempty : core.slice.Slice.is_empty out = ok false)
      (left : length - fragment.offset = ok room)
      (fits : ¬ Slice.len out > room)

/-- What a fragment that fits writes into `out` from the datagram `m` queued
on `socket`. -/
inductive Wrote (socket : Socket M P) (m : Meta) (fragment : SendProgress) (out : Slice U8) :
    Slice U8 → Prop
  /-- The first fragment: the UDP header and the data that fits. -/
  | first {d out' : Slice U8} {a : fictionet_proto_udp.datagram.Addresses}
      (data : Queue.front_data mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        mem.coreconvertAsMutSelf_PayloadSliceU8Inst socket.tx = ok d)
      (start : fragment.offset = 0#usize)
      (header : ¬ Slice.len out < HEADER)
      (addresses : udp_addresses fragment.source m.remote = ok (some a))
      (prefix_ : fictionet_proto_udp.datagram.write_prefix a (sourcePort socket m) m.port d out =
        ok out') :
      Wrote socket m fragment out out'
  /-- A later fragment: the data from its offset on. -/
  | later {d piece out' : Slice U8} {first last : Usize}
      (data : Queue.front_data mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        mem.coreconvertAsMutSelf_PayloadSliceU8Inst socket.tx = ok d)
      (start : fragment.offset ≠ 0#usize)
      (header : ¬ fragment.offset < HEADER)
      (from_ : fragment.offset - HEADER = ok first)
      (to_ : first + Slice.len out = ok last)
      (index : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) d
        { start := first, «end» := last } = ok piece)
      (copy : core.slice.Slice.copy_from_slice core.marker.CopyU8 out piece = ok out') :
      Wrote socket m fragment out out'

/-- Why a fragment from `socket`'s send queue writes nothing. -/
inductive Refused (socket : Socket M P) (fragment : SendProgress) (out : Slice U8) : Prop
  /-- No datagram is queued. -/
  | empty
      (front : Queue.front mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        mem.coreconvertAsMutSelf_PayloadSliceU8Inst socket.tx = ok none)
  /-- The fragment starts at or past the end of the datagram. -/
  | past {m : Meta} {length : Usize}
      (front : Queue.front mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        mem.coreconvertAsMutSelf_PayloadSliceU8Inst socket.tx = ok (some m))
      (length_ : HEADER + m.len = ok length)
      (past : fragment.offset ≥ length)
  /-- The fragment is empty. -/
  | nothing {m : Meta} {length : Usize}
      (front : Queue.front mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        mem.coreconvertAsMutSelf_PayloadSliceU8Inst socket.tx = ok (some m))
      (length_ : HEADER + m.len = ok length)
      (before : ¬ fragment.offset ≥ length)
      (empty : core.slice.Slice.is_empty out = ok true)
  /-- The fragment runs past the end of the datagram. -/
  | long {m : Meta} {length room : Usize}
      (front : Queue.front mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        mem.coreconvertAsMutSelf_PayloadSliceU8Inst socket.tx = ok (some m))
      (length_ : HEADER + m.len = ok length)
      (before : ¬ fragment.offset ≥ length)
      (nonempty : core.slice.Slice.is_empty out = ok false)
      (left : length - fragment.offset = ok room)
      (over : Slice.len out > room)
  /-- A first fragment shorter than the UDP header. -/
  | short {m : Meta} {length : Usize} {d : Slice U8}
      (front : Queue.front mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        mem.coreconvertAsMutSelf_PayloadSliceU8Inst socket.tx = ok (some m))
      (length_ : HEADER + m.len = ok length)
      (within : Within fragment out length)
      (data : Queue.front_data mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        mem.coreconvertAsMutSelf_PayloadSliceU8Inst socket.tx = ok d)
      (start : fragment.offset = 0#usize)
      (short : Slice.len out < HEADER)
  /-- A first fragment whose source and destination are of different families. -/
  | families {m : Meta} {length : Usize} {d : Slice U8}
      (front : Queue.front mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        mem.coreconvertAsMutSelf_PayloadSliceU8Inst socket.tx = ok (some m))
      (length_ : HEADER + m.len = ok length)
      (within : Within fragment out length)
      (data : Queue.front_data mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        mem.coreconvertAsMutSelf_PayloadSliceU8Inst socket.tx = ok d)
      (start : fragment.offset = 0#usize)
      (header : ¬ Slice.len out < HEADER)
      (addresses : udp_addresses fragment.source m.remote = ok none)
  /-- A later fragment that starts inside the UDP header. -/
  | inHeader {m : Meta} {length : Usize} {d : Slice U8}
      (front : Queue.front mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        mem.coreconvertAsMutSelf_PayloadSliceU8Inst socket.tx = ok (some m))
      (length_ : HEADER + m.len = ok length)
      (within : Within fragment out length)
      (data : Queue.front_data mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        mem.coreconvertAsMutSelf_PayloadSliceU8Inst socket.tx = ok d)
      (start : fragment.offset ≠ 0#usize)
      (inside : fragment.offset < HEADER)

/-- The runs of `emit_fragment`. -/
inductive EmitFragmentRun (s : Udp X M P R AD) (fragment : SendProgress) (out : Slice U8) :
    Udp X M P R AD × Slice U8 → Prop
  /-- No socket is chosen: nothing is written. -/
  | noRow {back : Option (Socket M P) → R}
      (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows s.chosen =
        ok (none, back)) :
      EmitFragmentRun s fragment out (unchosen s (back none), out)
  /-- The fragment is refused: nothing is written. -/
  | refused {socket : Socket M P} {back : Option (Socket M P) → R}
      (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows s.chosen =
        ok (some socket, back))
      (refused : Refused mem socket fragment out) :
      EmitFragmentRun s fragment out (unchosen s (back (some socket)), out)
  /-- The fragment ends the datagram: it is popped and the turn moves on. -/
  | last {socket : Socket M P} {back : Option (Socket M P) → R} {m : Meta}
      {length offset turn : Usize} {out' : Slice U8} {q : Queue M P}
      (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows s.chosen =
        ok (some socket, back))
      (front : Queue.front mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        mem.coreconvertAsMutSelf_PayloadSliceU8Inst socket.tx = ok (some m))
      (length_ : HEADER + m.len = ok length)
      (within : Within fragment out length)
      (wrote : Wrote mem socket m fragment out out')
      (next : fragment.offset + Slice.len out' = ok offset)
      (whole : offset = length)
      (pop : Queue.pop mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        mem.coreconvertAsMutSelf_PayloadSliceU8Inst socket.tx = ok q)
      (turn_ : s.chosen + 1#usize = ok turn) :
      EmitFragmentRun s fragment out
        ({ unchosen s (back (some { socket with tx := q })) with turn }, out')
  /-- More of the datagram follows: where its next fragment starts is kept. -/
  | more {socket : Socket M P} {back : Option (Socket M P) → R} {m : Meta}
      {length offset : Usize} {out' : Slice U8}
      (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows s.chosen =
        ok (some socket, back))
      (front : Queue.front mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        mem.coreconvertAsMutSelf_PayloadSliceU8Inst socket.tx = ok (some m))
      (length_ : HEADER + m.len = ok length)
      (within : Within fragment out length)
      (wrote : Wrote mem socket m fragment out out')
      (next : fragment.offset + Slice.len out' = ok offset)
      (part : offset ≠ length) :
      EmitFragmentRun s fragment out
        (unchosen s (back (some { socket with tx := advanced socket.tx fragment offset })), out')

/-- Rewrites one call by its answer and steps past its bind. -/
local macro "step " h:term : tactic =>
  `(tactic| (rw [$h:term, bind_ok]; try simp only [uncurry_apply_pair]))

/-- A run gives `emit_fragment`'s answer. -/
theorem emit_fragment_of_run {s : Udp X M P R AD} {fragment : SendProgress} {out : Slice U8}
    {r : Udp X M P R AD × Slice U8} (run : EmitFragmentRun mem s fragment out r) :
    Udp.emit_fragment mem s fragment out = ok r := by
  unfold Udp.emit_fragment
  cases run with
  | noRow row =>
    step row
    rfl
  | refused row refused =>
    step row
    cases refused with
    | empty front =>
      step front
      rfl
    | past front length_ past =>
      step front
      step length_
      simp only [eq_true past, ↓reduceIte]
      rfl
    | nothing front length_ before empty =>
      step front
      step length_
      simp only [eq_false before, ↓reduceIte]
      step empty
      simp only [↓reduceIte]
      rfl
    | long front length_ before nonempty left over =>
      step front
      step length_
      simp only [eq_false before, ↓reduceIte]
      step nonempty
      simp only [Bool.false_eq_true, ↓reduceIte]
      step left
      simp only [eq_true over, ↓reduceIte]
      rfl
    | short front length_ within data start short =>
      obtain ⟨before, nonempty, left, fits⟩ := within
      step front
      step length_
      simp only [eq_false before, ↓reduceIte]
      step nonempty
      simp only [Bool.false_eq_true, ↓reduceIte]
      step left
      simp only [eq_false fits, ↓reduceIte]
      step data
      simp only [eq_true start, eq_true short, ↓reduceIte]
      rfl
    | @families m length d front length_ within data start header addresses =>
      obtain ⟨before, nonempty, left, fits⟩ := within
      step front
      step length_
      simp only [eq_false before, ↓reduceIte]
      step nonempty
      simp only [Bool.false_eq_true, ↓reduceIte]
      step left
      simp only [eq_false fits, ↓reduceIte]
      step data
      simp only [eq_true start, eq_false header, ↓reduceIte]
      cases m.entry <;> simp only [bind_ok] <;> step addresses <;> rfl
    | inHeader front length_ within data start inside =>
      obtain ⟨before, nonempty, left, fits⟩ := within
      step front
      step length_
      simp only [eq_false before, ↓reduceIte]
      step nonempty
      simp only [Bool.false_eq_true, ↓reduceIte]
      step left
      simp only [eq_false fits, ↓reduceIte]
      step data
      simp only [eq_false start, eq_true inside, ↓reduceIte]
      rfl
  | @last socket back m length offset turn out' q row front length_ within wrote next whole pop
      turn_ =>
    obtain ⟨before, nonempty, left, fits⟩ := within
    step row
    step front
    step length_
    simp only [eq_false before, ↓reduceIte]
    step nonempty
    simp only [Bool.false_eq_true, ↓reduceIte]
    step left
    simp only [eq_false fits, ↓reduceIte]
    cases wrote with
    | first data start header addresses prefix_ =>
      step data
      simp only [eq_true start, eq_false header, ↓reduceIte]
      obtain ⟨port, hport⟩ : ∃ port, sourcePort socket m = port := ⟨_, rfl⟩
      rw [hport] at prefix_
      unfold sourcePort at hport
      cases he : m.entry <;> simp only [he] at hport <;> subst hport <;>
        simp only [bind_ok] <;>
        (step addresses; step prefix_; step next; simp only [eq_true whole, ↓reduceIte]; step pop; step turn_; rfl)
    | later data start header from_ to_ index copy =>
      step data
      simp only [eq_false start, eq_false header, ↓reduceIte]
      step from_
      step to_
      step index
      step copy
      step next
      simp only [eq_true whole, ↓reduceIte]
      step pop
      step turn_
      rfl
  | @more socket back m length offset out' row front length_ within wrote next part =>
    obtain ⟨before, nonempty, left, fits⟩ := within
    step row
    step front
    step length_
    simp only [eq_false before, ↓reduceIte]
    step nonempty
    simp only [Bool.false_eq_true, ↓reduceIte]
    step left
    simp only [eq_false fits, ↓reduceIte]
    cases wrote with
    | first data start header addresses prefix_ =>
      step data
      simp only [eq_true start, eq_false header, ↓reduceIte]
      obtain ⟨port, hport⟩ : ∃ port, sourcePort socket m = port := ⟨_, rfl⟩
      rw [hport] at prefix_
      unfold sourcePort at hport
      cases he : m.entry <;> simp only [he] at hport <;> subst hport <;>
        simp only [bind_ok] <;>
        (step addresses; step prefix_; step next; simp only [eq_false part, ↓reduceIte]; rfl)
    | later data start header from_ to_ index copy =>
      step data
      simp only [eq_false start, eq_false header, ↓reduceIte]
      step from_
      step to_
      step index
      step copy
      step next
      simp only [eq_false part, ↓reduceIte]
      rfl

/-- `emit_fragment`'s answer is one of its runs. -/
theorem emit_fragment_to_run {s : Udp X M P R AD} {fragment : SendProgress} {out : Slice U8}
    {r : Udp X M P R AD × Slice U8} (h : Udp.emit_fragment mem s fragment out = ok r) :
    EmitFragmentRun mem s fragment out r := by
  unfold Udp.emit_fragment at h
  obtain ⟨⟨o, back⟩, row, h⟩ := Library.bind_ok_inv h
  rcases o with _ | socket <;> simp only [uncurry_apply_pair] at h
  · simp only [Result.ok.injEq] at h
    subst h
    exact .noRow row
  obtain ⟨o1, front, h⟩ := Library.bind_ok_inv h
  rcases o1 with _ | m
  · simp only [Result.ok.injEq] at h
    subst h
    exact .refused row (.empty front)
  obtain ⟨length, length_, h⟩ := Library.bind_ok_inv h
  by_cases past : fragment.offset ≥ length
  · simp only [past, ↓reduceIte, Result.ok.injEq] at h
    subst h
    exact .refused row (.past front length_ past)
  simp only [past, ↓reduceIte] at h
  obtain ⟨b, empty, h⟩ := Library.bind_ok_inv h
  cases b
  rotate_left
  · simp only [↓reduceIte, Result.ok.injEq] at h
    subst h
    exact .refused row (.nothing front length_ past empty)
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨room, left, h⟩ := Library.bind_ok_inv h
  by_cases over : Slice.len out > room
  · simp only [over, ↓reduceIte, Result.ok.injEq] at h
    subst h
    exact .refused row (.long front length_ past empty left over)
  simp only [over, ↓reduceIte] at h
  have within : Within fragment out length := .mk past empty left over
  obtain ⟨d, data, h⟩ := Library.bind_ok_inv h
  by_cases start : fragment.offset = 0#usize
  · simp only [eq_true start, ↓reduceIte] at h
    by_cases short : Slice.len out < HEADER
    · simp only [short, ↓reduceIte, Result.ok.injEq] at h
      subst h
      exact .refused row (.short front length_ within data start short)
    simp only [short, ↓reduceIte] at h
    obtain ⟨port, hport, h⟩ := Library.bind_ok_inv h
    have eport : port = sourcePort socket m := by
      unfold sourcePort
      cases he : m.entry <;> simp only [he, Result.ok.injEq] at hport <;> exact hport.symm
    subst eport
    obtain ⟨o2, addresses, h⟩ := Library.bind_ok_inv h
    rcases o2 with _ | a
    · simp only [Result.ok.injEq] at h
      subst h
      exact .refused row (.families front length_ within data start short addresses)
    obtain ⟨out', prefix_, h⟩ := Library.bind_ok_inv h
    have wrote : Wrote mem socket m fragment out out' := .first data start short addresses prefix_
    obtain ⟨offset, next, h⟩ := Library.bind_ok_inv h
    by_cases whole : offset = length
    · simp only [eq_true whole, ↓reduceIte] at h
      obtain ⟨q, pop, h⟩ := Library.bind_ok_inv h
      obtain ⟨turn, turn_, h⟩ := Library.bind_ok_inv h
      simp only [Result.ok.injEq] at h
      subst h
      exact .last row front length_ within wrote next whole pop turn_
    · simp only [whole, ↓reduceIte, Result.ok.injEq] at h
      subst h
      exact .more row front length_ within wrote next whole
  · simp only [start, ↓reduceIte] at h
    by_cases inside : fragment.offset < HEADER
    · simp only [inside, ↓reduceIte, Result.ok.injEq] at h
      subst h
      exact .refused row (.inHeader front length_ within data start inside)
    simp only [inside, ↓reduceIte] at h
    obtain ⟨first, from_, h⟩ := Library.bind_ok_inv h
    obtain ⟨last, to_, h⟩ := Library.bind_ok_inv h
    obtain ⟨piece, index, h⟩ := Library.bind_ok_inv h
    obtain ⟨out', copy, h⟩ := Library.bind_ok_inv h
    have wrote : Wrote mem socket m fragment out out' := .later data start inside from_ to_ index copy
    obtain ⟨offset, next, h⟩ := Library.bind_ok_inv h
    by_cases whole : offset = length
    · simp only [eq_true whole, ↓reduceIte] at h
      obtain ⟨q, pop, h⟩ := Library.bind_ok_inv h
      obtain ⟨turn, turn_, h⟩ := Library.bind_ok_inv h
      simp only [Result.ok.injEq] at h
      subst h
      exact .last row front length_ within wrote next whole pop turn_
    · simp only [whole, ↓reduceIte, Result.ok.injEq] at h
      subst h
      exact .more row front length_ within wrote next whole

/-- `emit_fragment`'s answers are its runs. -/
theorem emit_fragment_effect (s : Udp X M P R AD) (fragment : SendProgress) (out : Slice U8)
    (r : Udp X M P R AD × Slice U8) :
    Udp.emit_fragment mem s fragment out = ok r ↔ EmitFragmentRun mem s fragment out r :=
  ⟨emit_fragment_to_run mem, emit_fragment_of_run mem⟩

end UdpLayerSim
