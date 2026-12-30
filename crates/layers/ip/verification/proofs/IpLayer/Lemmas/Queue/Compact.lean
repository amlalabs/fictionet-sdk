import IpLayer.Lemmas.Queue.PhysicalMessage
import IpLayer.Lemmas.Queue.Index
import FictionetLayerIp.Groups.icmp_Icmp_move_message_loop

/-! Stable physical compaction of an ICMP ring. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerQueue IpLayerReroute
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerDropTo

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- What the byte loop of `move_message` leaves after `j` octets: the target run's first `j`
octets are the source run's, every other octet as it was. -/
def Copied (bs s : Slice U8) (source target j : Nat) : Prop :=
  s.length = bs.length ∧
    ∀ p, s.val[p]? = if target ≤ p ∧ p < target + j then bs.val[p - target + source]? else bs.val[p]?

/-- What the byte loop of `Icmp::move_message` leaves: the byte arena `t'` reads back as `s'`,
the target run copied in full. -/
structure MoveMessageLoopPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (m : icmp.Message) (source target : Usize) (bs : Slice U8) (t : Mb) (j : Usize)
    (t' : Mb) (s' : Slice U8) : Prop where
  run : icmp.Icmp.move_message_loop mem t m source target j = ok t'
  bytes_ref : mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref t' = ok s'
  copied : Copied bs s' source.val target.val m.len.val

/-- The byte loop of `Icmp::move_message`, from octet `j` on. -/
theorem move_message_loop_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ml : MemLaws mem)
    (m : icmp.Message) (source target : Usize) (bs : Slice U8)
    (hsrc : source.val + m.len.val ≤ bs.length) (htgt : target.val + m.len.val ≤ bs.length)
    (hdisj : source.val + m.len.val ≤ target.val ∨ target.val + m.len.val ≤ source.val) :
    ∀ (n : Nat) (t : Mb) (s : Slice U8) (j : Usize), m.len.val - j.val ≤ n → j.val ≤ m.len.val →
      mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref t = ok s →
      Copied bs s source.val target.val j.val →
      ∃ t' s', MoveMessageLoopPost mem m source target bs t j t' s' := by
  have hmax : bs.length ≤ Usize.max := bs.property
  intro n
  induction n with
  | zero =>
    intro t s j hn hj hs hc
    have hjl : j.val = m.len.val := by omega
    refine ⟨t, s, { run := ?_, bytes_ref := hs, copied := by rw [← hjl]; exact hc }⟩
    rw [icmp.Icmp.move_message_loop]
    have : ¬ j < m.len := fun h => by have := (UScalar.lt_equiv _ _).mp h; omega
    simp [this]
  | succ n ih =>
    intro t s j hn hj hs hc
    by_cases hjlt : j < m.len
    · have hjl : j.val < m.len.val := (UScalar.lt_equiv _ _).mp hjlt
      obtain ⟨hsl, hsv⟩ := hc
      obtain ⟨i, hi, hiv⟩ := ok_of_spec (UScalar.add_spec (x := source) (y := j)
        (by rw [UScalar.max_USize_eq]; omega))
      have hiv' : i.val = source.val + j.val := hiv
      have hil : i.val < s.length := by omega
      obtain ⟨b, hb, hbv⟩ := ok_of_spec (Slice.index_usize_spec s i (by simpa [Slice.length] using hil))
      obtain ⟨back, hmut, href⟩ := ml.mutB t s hs
      obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.add_spec (x := target) (y := j)
        (by rw [UScalar.max_USize_eq]; omega))
      have hi1v' : i1.val = target.val + j.val := hi1v
      have hi1l : i1.val < s.length := by omega
      obtain ⟨s2, hs2, hs2v⟩ := ok_of_spec (Slice.update_spec s i1 b hi1l)
      have hs2val : s2.val = s.val.set i1.val b := by
        rw [hs2v]; simp [Slice.set, Slice.setAtNat]
      have hs2l : s2.length = s.length := by
        simp only [Slice.length]; rw [hs2val, List.length_set]
      obtain ⟨j1, hj1, hj1v⟩ := ok_of_spec (UScalar.add_spec (x := j) (y := 1#usize)
        (by rw [UScalar.max_USize_eq]; show j.val + 1 ≤ Usize.max; omega))
      have hj1v' : j1.val = j.val + 1 := hj1v
      -- the octet read is the source's own: the source run is not written
      have hbsrc : s.val[i.val]? = some b := by
        rw [hbv, List.getElem?_eq_getElem (by simpa [Slice.length] using hil)]
      have hbsrc' : bs.val[source.val + j.val]? = some b := by
        have hout : ¬ (target.val ≤ source.val + j.val ∧ source.val + j.val < target.val + j.val) := by
          omega
        rw [← hbsrc, hsv, hiv', ite_eq_right hout]
      have hc2 : Copied bs s2 source.val target.val j1.val := by
        refine ⟨by rw [hs2l, hsl], ?_⟩
        intro p
        rw [hs2val, hj1v']
        by_cases hp : p = i1.val
        · subst hp
          rw [List.getElem?_set_self (by simpa [Slice.length] using hi1l)]
          have : target.val ≤ i1.val ∧ i1.val < target.val + (j.val + 1) := by omega
          rw [ite_eq_left this, hi1v']
          rw [show target.val + j.val - target.val + source.val = source.val + j.val by omega, hbsrc']
        · rw [List.getElem?_set_ne (Ne.symm hp), hsv]
          by_cases hin : target.val ≤ p ∧ p < target.val + j.val
          · have hin' : target.val ≤ p ∧ p < target.val + (j.val + 1) := by omega
            rw [ite_eq_left hin, ite_eq_left hin']
          · have hin' : ¬ (target.val ≤ p ∧ p < target.val + (j.val + 1)) := by omega
            rw [ite_eq_right hin, ite_eq_right hin']
      obtain ⟨t', s', hloopPost⟩ :=
        ih (back s2) s2 j1 (by omega) (by omega) (href s2 hs2l) hc2
      have hloop := hloopPost.run; have hs' := hloopPost.bytes_ref; have hc' := hloopPost.copied
      refine ⟨t', s', { run := ?_, bytes_ref := hs', copied := hc' }⟩
      rw [icmp.Icmp.move_message_loop]
      simp only [hjlt, ↓reduceIte, hs, bind_ok, hi, hb, hmut, uncurry_apply_pair, hi1, hs2, hj1]
      exact hloop
    · have hjl : j.val = m.len.val := by
        have : ¬ j.val < m.len.val := fun h => hjlt ((UScalar.lt_equiv _ _).mpr h)
        omega
      refine ⟨t, s, { run := ?_, bytes_ref := hs, copied := by rw [← hjl]; exact hc }⟩
      rw [icmp.Icmp.move_message_loop]
      simp [hjlt]

/-- Places of size `size` below `count` do not overlap. -/
theorem places_apart (a b size : Nat) (hab : a ≠ b) :
    a * size + size ≤ b * size ∨ b * size + size ≤ a * size := by
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · left
    have := Nat.mul_le_mul_right size (show a + 1 ≤ b by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; exact this
  · right
    have := Nat.mul_le_mul_right size (show b + 1 ≤ a by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; exact this

/-- A place's run lies in the byte arena. -/
theorem place_fits (a size count len : Nat) (ha : a < count) (hl : count * size ≤ len) :
    a * size + size ≤ len := by
  have := Nat.mul_le_mul_right size (show a + 1 ≤ count by omega)
  rw [Nat.add_mul, Nat.one_mul] at this; omega

/-- The arenas behind the loop's state: `ms` and `bs` hold the ring's places; the first
`pre.length` places from `start` hold `pre`, the places from `i` on hold `post`. -/
structure PartArenas
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (i : Nat) (pre post : List OwedMessage)
    (ms : Slice icmp.Message) (bs : Slice U8) : Prop where
  messages_ref : mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref q.queue = ok ms
  bytes_ref : mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref q.bytes = ok bs
  message_room : q.count.val ≤ ms.length
  byte_room : q.count.val * q.size.val ≤ bs.length
  slots_pre : ∀ (k : Nat) (hk : k < pre.length),
      ∃ m, ms.val[(q.start.val + k) % q.count.val]? = some m ∧
        m.len.val ≤ q.size.val ∧ pre[k] = messageAt m bs q.size.val ((q.start.val + k) % q.count.val)
  slots_post : ∀ (k : Nat) (hk : k < post.length),
      ∃ m, ms.val[(q.start.val + (i + k)) % q.count.val]? = some m ∧
        m.len.val ≤ q.size.val ∧
        post[k] = messageAt m bs q.size.val ((q.start.val + (i + k)) % q.count.val)

/-- The loop's state: the first `pre.length` places from `start` hold `pre`, the places from `i`
on hold `post`. -/
structure Part
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (i : Nat) (pre post : List OwedMessage) : Prop where
  count_pos : 0 < q.count.val
  start_lt : q.start.val < q.count.val
  len_le : q.len.val ≤ q.count.val
  arena_bound : q.count.val * q.size.val ≤ Usize.max
  size_ge : 40 ≤ q.size.val
  size_le : q.size.val ≤ 65576
  pre_le : pre.length ≤ i
  cursor_end : i + post.length = q.len.val
  sound : ∀ m ∈ pre ++ post, m.Sound
  begun : ∀ m ∈ (pre ++ post).tail, m.gone = 0
  arenas : ∃ (ms : Slice icmp.Message) (bs : Slice U8), PartArenas mem q i pre post ms bs

section
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- Before the first message is looked at, all are to come. -/
theorem _root_.IpLayerQueue.Holds.part {held : List OwedMessage} (holds : Holds mem q held) : Part mem q 0 [] held := by
  obtain ⟨ms, bs, slices⟩ := holds.slices
  exact {
    count_pos := holds.count_pos, start_lt := holds.start_lt, len_le := holds.len_le, arena_bound := holds.arena_bound
    size_ge := holds.size_ge, size_le := holds.size_le, pre_le := le_rfl, sound := holds.sound, begun := holds.begun
    cursor_end := (Nat.zero_add _).trans holds.held_len
    arenas := ⟨ms, bs, {
      messages_ref := slices.queue_ref, bytes_ref := slices.bytes_ref, message_room := slices.message_room
      byte_room := slices.byte_room
      slots_pre := fun k hk => absurd hk (Nat.not_lt_zero k)
      slots_post := fun k hk => by simpa using slices.slots k hk }⟩ }

/-- After the last one, the ring holds those kept. -/
theorem Part.done {i : Nat} {pre : List OwedMessage} (part : Part mem q i pre []) {kept : Usize}
    (length : kept.val = pre.length) : Holds mem { q with len := kept } pre := by
  obtain ⟨ms, bs, slices⟩ := part.arenas
  have before := part.pre_le
  have last := part.cursor_end
  have room := part.len_le
  exact {
    count_pos := part.count_pos, start_lt := part.start_lt, arena_bound := part.arena_bound
    size_ge := part.size_ge, size_le := part.size_le
    len_le := by simp only [List.length_nil] at last ⊢; omega
    held_len := length.symm
    sound := by simpa using part.sound
    begun := by simpa using part.begun
    slices := ⟨ms, bs, {
      queue_ref := slices.messages_ref, bytes_ref := slices.bytes_ref, message_room := slices.message_room
      byte_room := slices.byte_room, slots := slices.slots_pre }⟩ }

/-- The next message is left out. -/
theorem Part.skip {i : Nat} {pre post : List OwedMessage} {m : OwedMessage} (part : Part mem q i pre (m :: post)) :
    Part mem q (i + 1) pre post := by
  obtain ⟨ms, bs, slices⟩ := part.arenas
  have last := part.cursor_end
  simp only [List.length_cons] at last
  exact { part with
    pre_le := part.pre_le.trans (Nat.le_succ i)
    cursor_end := by omega
    sound := fun m there => part.sound m (by simp only [List.mem_append, List.mem_cons] at there ⊢; tauto)
    begun := fun m there => part.begun m
      (((List.sublist_cons_self ..).append_left pre).tail.subset there)
    arenas := ⟨ms, bs, { slices with
      slots_post := fun k hk => by
        have slot := slices.slots_post (k + 1) (Nat.succ_lt_succ hk)
        rwa [show i + (k + 1) = i + 1 + k by omega] at slot }⟩ }

/-- The place of the next message and what the loop reads there. -/
structure Next (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (i : Usize) (m : OwedMessage) (ms : Slice icmp.Message) (bs : Slice U8) (place : Usize)
    (r : icmp.Message) : Prop where
  run : icmp.Icmp.place mem q i = ok place
  at_ : place.val = (q.start.val + i.val) % q.count.val
  inside : place.val < q.count.val
  queue : mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref q.queue = ok ms
  bytes : mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref q.bytes = ok bs
  message_room : q.count.val ≤ ms.length
  byte_room : q.count.val * q.size.val ≤ bs.length
  read : Slice.index_usize ms place = ok r
  stored : ms.val[place.val]? = some r
  fits : r.len.val ≤ q.size.val
  message : m = messageAt r bs q.size.val place.val

theorem Part.next {i : Usize} {pre post : List OwedMessage} {m : OwedMessage} (part : Part mem q i.val pre (m :: post))
    (twice : q.count.val + q.count.val ≤ Usize.max) : ∃ ms bs place r, Next mem q i m ms bs place r := by
  obtain ⟨ms, bs, slices⟩ := part.arenas
  have last := part.cursor_end
  have room := part.len_le
  simp only [List.length_cons] at last
  obtain ⟨place, run, at_⟩ := place_spec mem q i part.start_lt (by omega) twice
  have inside : place.val < q.count.val := at_ ▸ Nat.mod_lt _ part.count_pos
  obtain ⟨r, stored, fits, message⟩ := slices.slots_post 0 (by simp)
  rw [Nat.add_zero, ← at_] at stored
  rw [List.getElem_cons_zero, Nat.add_zero, ← at_] at message
  obtain ⟨r', read, same⟩ := ok_of_spec (Slice.index_usize_spec ms place (inside.trans_le slices.message_room))
  rw [List.getElem?_eq_getElem (inside.trans_le slices.message_room), Option.some.injEq, ← same] at stored
  exact ⟨ms, bs, place, r, run, at_, inside, slices.messages_ref, slices.bytes_ref,
    slices.message_room, slices.byte_room, stored ▸ read,
    by rw [List.getElem?_eq_getElem (inside.trans_le slices.message_room), ← same, stored], fits, message⟩

end

/-- The compacted prefix already contains the chosen packet at its end.
Changing that packet's hop retains all packet octets and other ring places. -/
theorem part_write_last_hop_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (laws : MemLaws mem)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (cursor : Nat)
    (pre : List OwedMessage) (packet : OwedMessage)
    (post : List OwedMessage) (part : Part mem q cursor (pre ++ [packet]) post)
    (place : Usize) (physical : place.val = (q.start.val + pre.length) % q.count.val)
    (hop : fictionet_core.addresses.Address)
    (sound : ({ packet with nextHop := addrOf hop } : OwedMessage).Sound) :
    ∃ queue',
      (do
        let (writable, writeArena) ← mem.coreconvertAsMutSelf_MessagesSliceMessageInst.as_mut q.queue
        let (stored, writePlace) ← Slice.index_mut_usize writable place
        ok (writeArena (writePlace { stored with hop := hop }))) = ok queue' ∧
      Part mem { q with queue := queue' } cursor
        (pre ++ [{ packet with nextHop := addrOf hop }]) post := by
  have positive := part.count_pos; have start := part.start_lt; have len := part.len_le
  have arenaBound := part.arena_bound; have size := part.size_le; have kept := part.pre_le
  have cursorEnd := part.cursor_end
  obtain ⟨ms, bs, harenas⟩ := part.arenas
  have hms := harenas.messages_ref; have hbs := harenas.bytes_ref
  have messageRoom := harenas.message_room; have byteRoom := harenas.byte_room
  have slotsPre := harenas.slots_pre; have slotsPost := harenas.slots_post
  have preLt : pre.length < q.count.val := by simp at kept; omega
  have last : pre.length < (pre ++ [packet]).length := by simp
  obtain ⟨message, readMessage, messageFits, packetEq⟩ := slotsPre pre.length last
  rw [← physical] at readMessage packetEq
  simp only [List.getElem_append_right (Nat.le_refl pre.length), Nat.sub_self,
    List.getElem_cons_zero] at packetEq
  have inBounds : place.val < ms.length := by
    rw [physical]
    exact lt_of_lt_of_le (Nat.mod_lt _ positive) messageRoom
  obtain ⟨queue', ms', hwritePost⟩ :=
    write_message_hop_spec mem laws q.queue ms hms place inBounds message readMessage hop
  have write := hwritePost.run; have readBack := hwritePost.read_back
  have sameLength := hwritePost.same_length; have metadata := hwritePost.slots_eq
  refine ⟨queue', write,
      { count_pos := positive, start_lt := start, len_le := len, arena_bound := arenaBound,
        size_ge := part.size_ge, size_le := size, pre_le := by simpa using kept, cursor_end := cursorEnd,
        sound := fun m there => by
          simp only [List.mem_append, List.mem_singleton] at there
          rcases there with (early | rfl) | late
          · exact part.sound m (by simp [early])
          · exact sound
          · exact part.sound m (by simp [late]),
        begun := by
          have before := part.begun
          cases pre with
          | nil => exact before
          | cons => simpa [or_imp, forall_and] using before,
        arenas := ⟨ms', bs,
          { messages_ref := readBack, bytes_ref := hbs,
            message_room := by rw [sameLength]; exact messageRoom, byte_room := byteRoom,
            slots_pre := ?_, slots_post := ?_ }⟩ }⟩
  · intro index inside
    by_cases earlier : index < pre.length
    · obtain ⟨m, read, fits, frame⟩ :=
        slotsPre index (by simp; omega)
      have different : (q.start.val + index) % q.count.val ≠ place.val := by
        rw [physical]
        intro same
        exact (show index ≠ pre.length by omega)
          (ring_index_inj q.start.val q.count.val index pre.length (by omega) preLt same)
      refine ⟨m, ?_, fits, ?_⟩
      · rw [metadata, List.getElem?_set_ne (Ne.symm different)]
        exact read
      · rw [List.getElem_append_left earlier] at frame ⊢
        exact frame
    · have atLast : index = pre.length := by simp at inside; omega
      subst index
      refine ⟨{ message with hop := hop }, ?_, messageFits, ?_⟩
      · rw [← physical, metadata, List.getElem?_set_self (by simpa only [Slice.length] using inBounds)]
      · rw [List.getElem_append_right (Nat.le_refl pre.length)]
        simp only [Nat.sub_self, List.getElem_cons_zero]
        rw [← physical, packetEq]
        rfl
  · intro index inside
    obtain ⟨m, read, fits, frame⟩ := slotsPost index inside
    have different : (q.start.val + (cursor + index)) % q.count.val ≠ place.val := by
      rw [physical]
      intro same
      have cursorGt : pre.length < cursor := by simp at kept; omega
      exact (show cursor + index ≠ pre.length by omega)
        (ring_index_inj q.start.val q.count.val (cursor + index) pre.length
          (by omega) preLt same)
    refine ⟨m, ?_, fits, frame⟩
    rw [metadata, List.getElem?_set_ne (Ne.symm different)]
    exact read


private theorem messageAt_congr {m : icmp.Message} {bs bs' : Slice U8} {size k k' : Nat}
    (octets : (bs.val.drop (k * size)).take m.len.val = (bs'.val.drop (k' * size)).take m.len.val) :
    messageAt m bs size k = messageAt m bs' size k' := by
  simp only [messageAt, frameAt, octets]

/-- The arenas after `Icmp::move_message from to` (`ms'`, `bs'`): place `to` holds the message
`m` of place `from`, its octets with it; every other place is as it was. -/
structure MovedArenas
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ms : Slice icmp.Message) (bs : Slice U8)
    (fr tgt : Usize) (m : icmp.Message) (Q : Ms) (B : Mb)
    (ms' : Slice icmp.Message) (bs' : Slice U8) : Prop where
  messages_ref : mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref Q = ok ms'
  bytes_ref : mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref B = ok bs'
  message_length : ms'.length = ms.length
  byte_length : bs'.length = bs.length
  messages_eq : ms'.val = ms.val.set tgt.val m
  message_moved : messageAt m bs' q.size.val tgt.val = messageAt m bs q.size.val fr.val
  messages_kept : ∀ (p : Nat) (m' : icmp.Message), p < q.count.val → p ≠ tgt.val → m'.len.val ≤ q.size.val →
          messageAt m' bs' q.size.val p = messageAt m' bs q.size.val p

/-- What `Icmp::move_message from to` leaves: the ring with metadata `Q` and octets `B`. -/
structure MoveMessagePost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ms : Slice icmp.Message) (bs : Slice U8)
    (fr tgt : Usize) (m : icmp.Message) (Q : Ms) (B : Mb) : Prop where
  run : icmp.Icmp.move_message mem q fr tgt = ok { q with queue := Q, bytes := B }
  arenas : ∃ (ms' : Slice icmp.Message) (bs' : Slice U8), MovedArenas mem q ms bs fr tgt m Q B ms' bs'

/-- `Icmp::move_message from to`: place `to` holds the message of place `from`, its octets with it;
every other place is as it was. -/
theorem move_message_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ml : MemLaws mem)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ms : Slice icmp.Message) (bs : Slice U8)
    (hms : mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref q.queue = ok ms)
    (hbs : mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref q.bytes = ok bs)
    (hmsl : q.count.val ≤ ms.length) (hbsl : q.count.val * q.size.val ≤ bs.length)
    (fr tgt : Usize) (hfr : fr.val < q.count.val) (htg : tgt.val < q.count.val) (hne : fr.val ≠ tgt.val)
    (m : icmp.Message) (hm : ms.val[fr.val]? = some m) (hml : m.len.val ≤ q.size.val) :
    ∃ (Q : Ms) (B : Mb), MoveMessagePost mem q ms bs fr tgt m Q B := by
  have hfrl : fr.val < ms.length := by omega
  obtain ⟨m1, hm1, hm1v⟩ := ok_of_spec (Slice.index_usize_spec ms fr (by simpa [Slice.length] using hfrl))
  have hm1m : m1 = m := by
    have := List.getElem?_eq_getElem (show fr.val < ms.val.length by simpa [Slice.length] using hfrl)
    rw [this] at hm; rw [hm1v]; exact Option.some.inj hm
  subst hm1m
  obtain ⟨backM, hmutM, hrefM⟩ := ml.mutM q.queue ms hms
  have htol : tgt.val < ms.length := by omega
  obtain ⟨ms', hupd, hms'eq⟩ := ok_of_spec (Slice.update_spec ms tgt m1 htol)
  have hms'v : ms'.val = ms.val.set tgt.val m1 := by
    rw [hms'eq]; simp [Slice.set, Slice.setAtNat]
  have hms'l : ms'.length = ms.length := by
    simp only [Slice.length]; rw [hms'v, List.length_set]
  have hfrsz : fr.val * q.size.val + q.size.val ≤ bs.length := place_fits _ _ _ _ hfr hbsl
  have htosz : tgt.val * q.size.val + q.size.val ≤ bs.length := place_fits _ _ _ _ htg hbsl
  obtain ⟨source, hsource, hsourcev⟩ := ok_of_spec (UScalar.mul_spec (x := fr) (y := q.size)
    (by rw [UScalar.max_USize_eq]; have := bs.property; simp only [Slice.length] at hfrsz; omega))
  obtain ⟨target, htarget, htargetv⟩ := ok_of_spec (UScalar.mul_spec (x := tgt) (y := q.size)
    (by rw [UScalar.max_USize_eq]; have := bs.property; simp only [Slice.length] at htosz; omega))
  have hsv : source.val = fr.val * q.size.val := hsourcev
  have htv : target.val = tgt.val * q.size.val := htargetv
  have hapart := places_apart fr.val tgt.val q.size.val hne
  obtain ⟨t, s', hloopPost⟩ :=
    move_message_loop_spec mem ml m1 source target bs (by omega) (by omega) (by omega)
      (m1.len.val - 0) q.bytes bs 0#usize (by simp) (by simp) hbs
      ⟨rfl, fun p => by simp⟩
  have hloop := hloopPost.run; have hs' := hloopPost.bytes_ref; have hc' := hloopPost.copied
  obtain ⟨hs'l, hs'v⟩ := hc'
  refine ⟨backM ms', t,
      { run := ?_,
        arenas := ⟨ms', s',
          { messages_ref := hrefM ms' hms'l, bytes_ref := hs', message_length := hms'l,
            byte_length := hs'l, messages_eq := hms'v, message_moved := ?_, messages_kept := ?_ }⟩ }⟩
  · unfold icmp.Icmp.move_message
    simp only [hms, bind_ok, hm1, hmutM, uncurry_apply_pair, hupd, hsource, htarget, hloop]
  · refine messageAt_congr (List.ext_getElem? ?_)
    intro k
    simp only [List.getElem?_take, List.getElem?_drop]
    split_ifs with hk
    · rw [hs'v, ite_eq_left (by rw [htv]; omega)]
      congr 1
      rw [htv, hsv]; omega
    · rfl
  · intro p m' hp hpt hm'l
    have hpa := places_apart p tgt.val q.size.val hpt
    refine messageAt_congr (List.ext_getElem? ?_)
    intro k
    simp only [List.getElem?_take, List.getElem?_drop]
    split_ifs with hk
    · rw [hs'v, ite_eq_right (by rw [htv]; omega)]
    · rfl

/-- What placing the next unread packet at the target slot leaves, by name: the
ring's new metadata and octets and what they read back. -/
private structure CompactMoved
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (kept index sourceSlot targetSlot : Usize) (ms : Slice icmp.Message) (bs : Slice U8)
    (message : icmp.Message) (packet : OwedMessage) : Type where
  metadata : Ms
  bytes : Mb
  run : (if kept != index then icmp.Icmp.move_message mem q sourceSlot targetSlot else ok q) =
          ok { q with queue := metadata, bytes := bytes }
  ms' : Slice icmp.Message
  bs' : Slice U8
  messages_ref : mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref metadata = ok ms'
  bytes_ref : mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref bytes = ok bs'
  message_length : ms'.length = ms.length
  byte_length : bs'.length = bs.length
  target_message : ms'.val[targetSlot.val]? = some message
  target_packet : messageAt message bs' q.size.val targetSlot.val = packet
  messages_kept : (∀ j, j ≠ targetSlot.val → ms'.val[j]? = ms.val[j]?)
  packets_kept : (∀ j m, j < q.count.val → j ≠ targetSlot.val → m.len.val ≤ q.size.val →
            messageAt m bs' q.size.val j = messageAt m bs q.size.val j)

/-- Keep the next unread packet by placing it immediately after the kept
prefix, with the remaining unread suffix still in place. -/
theorem compact_front_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (laws : MemLaws mem)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (pre : List OwedMessage) (packet : OwedMessage) (post : List OwedMessage)
    (kept index sourceSlot targetSlot : Usize) (keptLength : kept.val = pre.length)
    (part : Part mem q index.val pre (packet :: post))
    (source : sourceSlot.val = (q.start.val + index.val) % q.count.val)
    (target : targetSlot.val = (q.start.val + kept.val) % q.count.val) :
    ∃ metadata bytes,
      (if kept != index then icmp.Icmp.move_message mem q sourceSlot targetSlot else ok q) =
        ok { q with queue := metadata, bytes := bytes } ∧
      Part mem { q with queue := metadata, bytes := bytes } (index.val + 1)
        (pre ++ [packet]) post := by
  have positive := part.count_pos; have start := part.start_lt; have len := part.len_le
  have arenaBound := part.arena_bound; have size := part.size_le; have keptLe := part.pre_le
  have cursorEnd := part.cursor_end
  obtain ⟨ms, bs, harenas⟩ := part.arenas
  have hms := harenas.messages_ref; have hbs := harenas.bytes_ref
  have messageRoom := harenas.message_room; have byteRoom := harenas.byte_room
  have slotsPre := harenas.slots_pre; have slotsPost := harenas.slots_post
  simp only [List.length_cons] at cursorEnd
  have indexLt : index.val < q.count.val := by omega
  have keptLt : kept.val < q.count.val := by omega
  obtain ⟨message, readMessage, messageFits, packetEq⟩ := slotsPost 0 (by simp)
  simp only [List.getElem_cons_zero, Nat.add_zero] at readMessage packetEq
  rw [← source] at readMessage packetEq
  have unread (j : Nat) (inside : j < post.length) : ∃ m,
      ms.val[(q.start.val + (index.val + 1 + j)) % q.count.val]? = some m ∧
      m.len.val ≤ q.size.val ∧
      post[j] = messageAt m bs q.size.val ((q.start.val + (index.val + 1 + j)) % q.count.val) := by
    obtain ⟨m, read, fits, frame⟩ := slotsPost (j + 1) (by simp; omega)
    rw [show index.val + 1 + j = index.val + (j + 1) by omega]
    exact ⟨m, read, fits, by simpa using frame⟩
  have otherPlace {j : Nat} (inside : j < q.count.val) (different : j ≠ kept.val) :
      (q.start.val + j) % q.count.val ≠ targetSlot.val := by
    rw [target]
    exact fun same => different (ring_index_inj q.start.val q.count.val j kept.val inside keptLt same)
  have sourceFits : sourceSlot.val < q.count.val := by rw [source]; exact Nat.mod_lt _ positive
  have targetFits : targetSlot.val < q.count.val := by rw [target]; exact Nat.mod_lt _ positive
  obtain ⟨moved⟩ : Nonempty (CompactMoved mem q kept index sourceSlot targetSlot ms bs message
      packet) := by
    by_cases same : kept = index
    · have places : targetSlot.val = sourceSlot.val := by simpa only [same, source] using target
      exact ⟨{ metadata := q.queue, bytes := q.bytes, run := by simp [same], ms' := ms, bs' := bs,
               messages_ref := hms, bytes_ref := hbs, message_length := rfl, byte_length := rfl,
               target_message := by rw [places]; exact readMessage,
               target_packet := by rw [places]; exact packetEq.symm,
               messages_kept := fun _ _ => rfl, packets_kept := fun _ _ _ _ _ => rfl }⟩
    · have apart : sourceSlot.val ≠ targetSlot.val := by
        rw [source]
        apply otherPlace indexLt
        exact fun equal => same (UScalar.eq_of_val_eq equal.symm)
      obtain ⟨metadata, bytes, hmovePost⟩ :=
        move_message_spec mem laws q ms bs hms hbs messageRoom byteRoom
          sourceSlot targetSlot sourceFits targetFits apart message readMessage messageFits
      have run := hmovePost.run
      obtain ⟨ms', bs', hmoved⟩ := hmovePost.arenas
      have hm := hmoved.messages_ref; have hb := hmoved.bytes_ref; have ml := hmoved.message_length
      have bl := hmoved.byte_length; have set := hmoved.messages_eq; have copy := hmoved.message_moved
      have rest := hmoved.messages_kept
      exact ⟨{ metadata := metadata, bytes := bytes, run := by simpa [same] using run, ms' := ms',
               bs' := bs', messages_ref := hm, bytes_ref := hb, message_length := ml, byte_length := bl,
               target_message := by
                 rw [set, List.getElem?_set_self]
                 have : targetSlot.val < ms.length := by omega
                 simpa only [Slice.length] using this,
               target_packet := copy.trans packetEq.symm,
               messages_kept := fun j distinct => by rw [set, List.getElem?_set_ne (Ne.symm distinct)],
               packets_kept := rest }⟩
  have msLength := moved.message_length; have bsLength := moved.byte_length
  have written := moved.target_message; have copied := moved.target_packet
  have otherMetadata := moved.messages_kept; have otherBytes := moved.packets_kept
  refine ⟨moved.metadata, moved.bytes, moved.run,
      { count_pos := positive, start_lt := start, len_le := len, arena_bound := arenaBound,
        size_ge := part.size_ge, size_le := size, pre_le := by simp; omega,
        cursor_end := by change index.val + 1 + post.length = q.len.val; omega,
        sound := by simpa using part.sound,
        begun := by simpa using part.begun,
        arenas := ⟨moved.ms', moved.bs',
          { messages_ref := moved.messages_ref, bytes_ref := moved.bytes_ref,
            message_room := by rw [msLength]; exact messageRoom,
            byte_room := by rw [bsLength]; exact byteRoom, slots_pre := ?_, slots_post := ?_ }⟩ }⟩
  · intro j inside
    by_cases earlier : j < pre.length
    · obtain ⟨m, read, fits, frame⟩ := slotsPre j earlier
      have different := otherPlace (by omega : j < q.count.val) (by omega : j ≠ kept.val)
      refine ⟨m, (otherMetadata _ different).trans read, fits, ?_⟩
      rw [List.getElem_append_left earlier, otherBytes _ m (Nat.mod_lt _ positive) different fits]
      exact frame
    · have last : j = pre.length := by simp at inside; omega
      subst j
      rw [List.getElem_append_right (Nat.le_refl pre.length)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      rw [← keptLength, ← target]
      exact ⟨message, written, messageFits, copied.symm⟩
  · intro j inside
    obtain ⟨m, read, fits, frame⟩ := unread j inside
    have different := otherPlace (by omega : index.val + 1 + j < q.count.val)
      (by omega : index.val + 1 + j ≠ kept.val)
    exact ⟨m, (otherMetadata _ different).trans read, fits,
      frame.trans (otherBytes _ m (Nat.mod_lt _ positive) different fits).symm⟩

end IpLayerDropTo
