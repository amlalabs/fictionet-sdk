import IpLayer.Lemmas.MessageBytes
import IpLayer.Lemmas.Queue.Index
import IpLayer.Inv.Row
import FictionetLayerIp.Groups.icmp_Icmp_move_message_loop
import FictionetLayerIp.Groups.icmp_Icmp_move_to_front_loop

/-! # A message moves back over free octets

`move_message` takes the next message to the end of the ones already kept: `Part.move`. Every loop that closes gaps in the
queue is a run of such steps. `move_to_front_spec`: after `move_to_front` the messages are the same and all free octets lie behind the
last. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerReroute

set_option autoImplicit false

namespace IpLayerQueue

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The octets `s` are `bs` with the first `j` from `source` on written from `target` on. -/
def Copied (bs s : Slice U8) (source target j : Nat) : Prop :=
  s.length = bs.length ∧
    ∀ p, s.val[p]? = if target ≤ p ∧ p < target + j then bs.val[p - target + source]? else bs.val[p]?

/-- The byte loop of `move_message`, from octet `j` on: octets move back, the first one first, so that none is written
before it is read. -/
theorem move_message_loop_spec {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (laws : MemLaws mem)
    {source target len : Usize} {bs : Slice U8} (fits : source.val + len.val ≤ bs.length) (back : target.val ≤ source.val)
    (t : Mb) (s : Slice U8) (j : Usize) (inside : j.val ≤ len.val)
    (read : mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref t = ok s)
    (copied : Copied bs s source.val target.val j.val) :
    ∃ t' s', icmp.Icmp.move_message_loop mem t target source len j = ok t' ∧
      mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref t' = ok s' ∧
      Copied bs s' source.val target.val len.val ∧ Written mem t t' := by
  have whole := bs.property
  rw [icmp.Icmp.move_message_loop]
  by_cases more : j < len
  · have more' : j.val < len.val := more
    obtain ⟨length, octets⟩ := copied
    obtain ⟨i, add, iv⟩ := ok_of_spec (Usize.add_spec (x := source) (y := j) (by simp only [Slice.length] at fits; omega))
    obtain ⟨b, get, bv⟩ := ok_of_spec (Slice.index_usize_spec s i (by omega))
    obtain ⟨write, lent, reads⟩ := laws.write read
    obtain ⟨i', add', iv'⟩ := ok_of_spec (Usize.add_spec (x := target) (y := j) (by simp only [Slice.length] at fits; omega))
    obtain ⟨s2, set, s2v⟩ := ok_of_spec (Slice.update_spec s i' b (by omega))
    obtain ⟨j', next, jv⟩ := ok_of_spec (Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac))
    have s2v' : s2.val = s.val.set i'.val b := by rw [s2v]; simp [Slice.set, Slice.setAtNat]
    have length2 : s2.length = s.length := by simp only [Slice.length, s2v', List.length_set]
    have moved : bs.val[source.val + j.val]? = some b := by
      have at_ := octets (source.val + j.val)
      rw [ite_eq_right (by omega)] at at_
      rw [← at_, ← iv, bv, List.getElem?_eq_getElem]
    obtain ⟨t', s', run, read', copied', written⟩ := move_message_loop_spec laws fits back (write s2) s2 j' (by scalar_tac)
      (reads s2 length2).1 ⟨length2.trans length, fun p => by
        rw [s2v', List.getElem?_set, octets]
        have : j'.val = j.val + 1 := by scalar_tac
        by_cases here : i'.val = p
        · subst here
          rw [ite_eq_left rfl, ite_eq_left (by simp only [Slice.length] at length fits; omega), ite_eq_left (by omega), ← moved]
          congr 1
          omega
        · rw [ite_eq_right here]
          by_cases before : target.val ≤ p ∧ p < target.val + j.val
          · rw [ite_eq_left before, ite_eq_left (by omega)]
          · rw [ite_eq_right before, ite_eq_right (by omega)]⟩
    exact ⟨t', s', by simp only [more, ↓reduceIte, read, bind_ok, add, get, lent, uncurry_apply_pair, add', set, next, run],
      read', copied', (reads s2 length2).2.trans written⟩
  · obtain rfl : j = len := UScalar.eq_of_val_eq (le_antisymm inside (Nat.le_of_not_lt more))
    exact ⟨t, s, by simp, read, copied, .rfl⟩
termination_by len.val - j.val
decreasing_by scalar_tac

/-- The queue while a loop goes over it: its first places hold the messages `kept`, their octets from `front` on; from the
`i`-th place on it holds the messages `rest`, their octets from `next` on. -/
structure Part (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (i front next : Nat) (kept rest : List OwedMessage) (ms : Slice icmp.Message) (bs : Slice U8) : Prop where
  queue : mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref q.queue = ok ms
  bytes : mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref q.bytes = ok bs
  places : q.count.val ≤ ms.length
  before : Row ms bs q.start.val q.count.val 0 front kept
  after : Row ms bs q.start.val q.count.val i next rest
  behind : kept.length ≤ i
  most : i + rest.length ≤ q.count.val
  gap : front + octets kept ≤ next

/-- The next message moves behind the ones kept, in its place `to_` and in the octets from `at_` on. -/
theorem Part.move {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (laws : MemLaws mem)
    {q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {i front next : Nat} {kept rest : List OwedMessage} {m : OwedMessage}
    {ms : Slice icmp.Message} {bs : Slice U8} (part : Part mem q i front next kept (m :: rest) ms bs)
    {from_ to_ at_ : Usize} (source : from_.val = (q.start.val + i) % q.count.val)
    (target : to_.val = (q.start.val + kept.length) % q.count.val) (end_ : at_.val = front + octets kept) :
    ∃ stop queue bytes ms' bs', icmp.Icmp.move_message mem q from_ to_ at_ = ok (stop, { q with queue, bytes }) ∧
      stop.val = front + octets (kept ++ [m]) ∧ Written mem q.bytes bytes ∧
      Part mem { q with queue, bytes } (i + 1) front (next + m.bytes.length) (kept ++ [m]) rest ms' bs' := by
  obtain ⟨r, stored, offset, fits, rfl, after⟩ := part.after
  have most := part.most
  have behind := part.behind
  have gap := part.gap
  have places := part.places
  simp only [List.length_cons] at most
  have positive : 0 < q.count.val := by omega
  have sourceIn : from_.val < q.count.val := source ▸ Nat.mod_lt _ positive
  have targetIn : to_.val < q.count.val := target ▸ Nat.mod_lt _ positive
  have length := messageAt_length (offset ▸ fits)
  rw [← source, List.getElem?_eq_getElem (by simp only [Slice.length] at places; omega), Option.some.injEq] at stored
  obtain ⟨r', get, same⟩ := ok_of_spec (Slice.index_usize_spec ms from_ (by omega))
  obtain rfl : r' = r := same.trans stored
  obtain ⟨write, lent, reads⟩ := laws.mutM q.queue ms part.queue
  obtain ⟨old, getTo, _⟩ := ok_of_spec (Slice.index_usize_spec ms to_ (by omega))
  have entry : Slice.index_mut_usize ms to_ = ok (old, Slice.set ms to_) := by simp [Slice.index_mut_usize, getTo]
  obtain ⟨ms', set⟩ : ∃ ms', Slice.set ms to_ { r' with offset := at_ } = ms' := ⟨_, rfl⟩
  have msv' : ms'.val = ms.val.set to_.val { r' with offset := at_ } := by rw [← set]; simp [Slice.set, Slice.setAtNat]
  have msLength : ms'.length = ms.length := by simp only [Slice.length, msv', List.length_set]
  have back : at_.val ≤ r'.offset.val := by omega
  obtain ⟨stop, add, stopv⟩ := ok_of_spec (Usize.add_spec (x := at_) (y := r'.len) (by
    have := bs.property; simp only [Slice.length] at fits; omega))
  obtain ⟨bytes, bs', moved, read, copied, written⟩ : ∃ bytes bs',
      (if at_ != r'.offset then icmp.Icmp.move_message_loop mem q.bytes at_ r'.offset r'.len 0#usize else ok q.bytes) = ok bytes ∧
      mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref bytes = ok bs' ∧
      Copied bs bs' r'.offset.val at_.val r'.len.val ∧ Written mem q.bytes bytes := by
    by_cases stays : at_ = r'.offset
    · refine ⟨q.bytes, bs, by simp [stays], part.bytes, ⟨rfl, fun p => ?_⟩, .rfl⟩
      split
      · congr 1; have := congrArg UScalar.val stays; omega
      · rfl
    · obtain ⟨bytes, bs', run, read, copied, written⟩ := move_message_loop_spec laws (offset ▸ fits) back q.bytes bs 0#usize
        (Nat.zero_le _) part.bytes ⟨rfl, fun p => by simp⟩
      exact ⟨bytes, bs', by simp [stays, run], read, copied, written⟩
  obtain ⟨bsLength, same⟩ := copied
  have other {j : Nat} (inside : j < q.count.val) (different : j ≠ kept.length) :
      ms'.val[(q.start.val + j) % q.count.val]? = ms.val[(q.start.val + j) % q.count.val]? := by
    rw [msv', List.getElem?_set_ne]
    rw [target]
    exact fun eq => different (ring_index_inj _ _ _ _ inside (by omega) eq.symm)
  refine ⟨stop, write ms', bytes, ms', bs', ?_, by simp [length]; omega, written, {
    queue := reads ms' msLength, bytes := read, places := msLength ▸ places
    before := (row_append _ _).2 ⟨part.before.kept (fun j inside => ?_) (fun p _ last => ?_) bsLength.ge, ?_⟩
    after := length ▸ after.kept (fun j inside => other (by omega) (by omega)) (fun p first _ => ?_) bsLength.ge
    behind := by simp; omega
    most := by simp only []; omega
    gap := by simp [length]; omega }⟩
  · simp only [icmp.Icmp.move_message, part.queue, bind_ok, get, lent, uncurry_apply_pair, entry, add]
    split at moved
    · rename_i moves
      simp only [moves, ↓reduceIte, moved, bind_ok, set]
    · rename_i stays
      obtain rfl := Library.ok_inj moved
      simp only [stays, Bool.false_eq_true, ↓reduceIte, set]
  · simpa using other (j := j) (by omega) (by omega)
  · rw [same, ite_eq_right (by omega)]
  · refine ⟨{ r' with offset := at_ }, ?_, end_, bsLength ▸ (by simp only [] at *; omega), ?_, trivial⟩
    · rw [Nat.zero_add, ← target, msv', List.getElem?_set_self (by simp only [Slice.length] at places; omega)]
    · exact (messageAt_same at_ fun j inside => by
        rw [same, ite_eq_left (by omega)]; congr 1; omega).symm
  · rw [same, ite_eq_right (by omega)]

end IpLayerQueue
