import AddressOctets
import IpLayer.Lemmas.Redirect

/-! # `Icmp::drop_to`: the owed messages to a next hop the link could not resolve are dropped

This file: `Keep`, `wire_inj`, `same_hop_spec`, `Copied`, `move_message_loop_spec`, `places_apart`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReroute
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerDropTo

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- A frame the drop keeps: its next hop is not `hop`. -/
def Keep (hop : fictionet_core.addresses.Address) (f : StackBoundary.Frame) : Bool :=
  decide (f.nextHop ≠ addrOf hop)

theorem wire_inj {a b : List U8} (h : wire a = wire b) : a = b := by
  unfold wire at h
  refine (List.map_injective_iff.mpr ?_) h
  intro x y hxy
  have hb : x.bv = y.bv := by
    have := congrArg UInt8.toBitVec hxy
    simpa using this
  exact (UScalar.eq_equiv_bv_eq x y).mpr hb

/-- `same_hop` decides whether the two next hops are the same address. -/
theorem same_hop_spec (a b : fictionet_core.addresses.Address) :
    icmp.same_hop a b = ok (decide (addrOf a = addrOf b)) := by
  cases a with
  | V4 x =>
    cases b with
    | V4 y =>
      unfold icmp.same_hop
      simp only [lift, bind_ok, addrOf]
      congr 1
      refine decide_eq_decide.mpr ⟨?_, ?_⟩
      · intro h
        rw [AddressOctets.u32_from_be_bytes_inj x y h]
      · intro h
        have hv : x.val = y.val := wire_inj h
        have hxy : x = y := (Std.Array.eq_iff x y).mpr hv
        rw [hxy]
    | V6 y =>
      unfold icmp.same_hop
      simp only [addrOf]
      congr 1
      symm
      apply decide_eq_false
      intro h
      have := congrArg List.length h
      simp at this
  | V6 x =>
    cases b with
    | V4 y =>
      unfold icmp.same_hop
      simp only [addrOf]
      congr 1
      symm
      apply decide_eq_false
      intro h
      have := congrArg List.length h
      simp at this
    | V6 y =>
      unfold icmp.same_hop
      simp only [lift, bind_ok, addrOf]
      congr 1
      refine decide_eq_decide.mpr ⟨?_, ?_⟩
      · intro h
        rw [AddressOctets.u128_from_be_bytes_inj x y h]
      · intro h
        have hv : x.val = y.val := wire_inj h
        have hxy : x = y := (Std.Array.eq_iff x y).mpr hv
        rw [hxy]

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
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (i : Nat) (pre post : List StackBoundary.Frame)
    (ms : Slice icmp.Message) (bs : Slice U8) : Prop where
  messages_ref : mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref q.queue = ok ms
  bytes_ref : mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref q.bytes = ok bs
  message_room : q.count.val ≤ ms.length
  byte_room : q.count.val * q.size.val ≤ bs.length
  slots_pre : ∀ (k : Nat) (hk : k < pre.length),
      ∃ m, ms.val[(q.start.val + k) % q.count.val]? = some m ∧
        m.len.val ≤ q.size.val ∧ pre[k] = frameAt m bs q.size.val ((q.start.val + k) % q.count.val)
  slots_post : ∀ (k : Nat) (hk : k < post.length),
      ∃ m, ms.val[(q.start.val + (i + k)) % q.count.val]? = some m ∧
        m.len.val ≤ q.size.val ∧
        post[k] = frameAt m bs q.size.val ((q.start.val + (i + k)) % q.count.val)

/-- The loop's state: the first `pre.length` places from `start` hold `pre`, the places from `i`
on hold `post`. -/
structure Part
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (i : Nat) (pre post : List StackBoundary.Frame) : Prop where
  count_pos : 0 < q.count.val
  start_lt : q.start.val < q.count.val
  len_le : q.len.val ≤ q.count.val
  arena_bound : q.count.val * q.size.val ≤ Usize.max
  size_le_u32 : q.size.val ≤ U32.max
  pre_le : pre.length ≤ i
  cursor_end : i + post.length = q.len.val
  arenas : ∃ (ms : Slice icmp.Message) (bs : Slice U8), PartArenas mem q i pre post ms bs

/-- The compacted prefix already contains the chosen packet at its end.
Changing that packet's hop retains all packet octets and other ring places. -/
theorem part_write_last_hop_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (laws : MemLaws mem)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (cursor : Nat)
    (pre : List StackBoundary.Frame) (packet : StackBoundary.Frame)
    (post : List StackBoundary.Frame) (part : Part mem q cursor (pre ++ [packet]) post)
    (place : Usize) (physical : place.val = (q.start.val + pre.length) % q.count.val)
    (hop : fictionet_core.addresses.Address) :
    ∃ queue',
      (do
        let (writable, writeArena) ← mem.coreconvertAsMutSelf_MessagesSliceMessageInst.as_mut q.queue
        let (stored, writePlace) ← Slice.index_mut_usize writable place
        ok (writeArena (writePlace { stored with hop := hop }))) = ok queue' ∧
      Part mem { q with queue := queue' } cursor
        (pre ++ [{ packet with nextHop := addrOf hop }]) post := by
  have positive := part.count_pos; have start := part.start_lt; have len := part.len_le
  have arenaBound := part.arena_bound; have size := part.size_le_u32; have kept := part.pre_le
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
        size_le_u32 := size, pre_le := by simpa using kept, cursor_end := cursorEnd,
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
  frame_moved : frameAt m bs' q.size.val tgt.val = frameAt m bs q.size.val fr.val
  frames_kept : ∀ (p : Nat) (m' : icmp.Message), p < q.count.val → p ≠ tgt.val → m'.len.val ≤ q.size.val →
          frameAt m' bs' q.size.val p = frameAt m' bs q.size.val p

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
            byte_length := hs'l, messages_eq := hms'v, frame_moved := ?_, frames_kept := ?_ }⟩ }⟩
  · unfold icmp.Icmp.move_message
    simp only [hms, bind_ok, hm1, hmutM, uncurry_apply_pair, hupd, hsource, htarget, hloop]
  · unfold frameAt
    congr 2
    apply List.ext_getElem?
    intro k
    simp only [List.getElem?_take, List.getElem?_drop]
    split_ifs with hk
    · rw [hs'v, ite_eq_left (by rw [htv]; omega)]
      congr 1
      rw [htv, hsv]; omega
    · rfl
  · intro p m' hp hpt hm'l
    have hpa := places_apart p tgt.val q.size.val hpt
    unfold frameAt
    congr 2
    apply List.ext_getElem?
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
    (message : icmp.Message) (packet : StackBoundary.Frame) : Type where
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
  target_frame : frameAt message bs' q.size.val targetSlot.val = packet
  messages_kept : (∀ j, j ≠ targetSlot.val → ms'.val[j]? = ms.val[j]?)
  frames_kept : (∀ j m, j < q.count.val → j ≠ targetSlot.val → m.len.val ≤ q.size.val →
            frameAt m bs' q.size.val j = frameAt m bs q.size.val j)

/-- Keep the next unread packet by placing it immediately after the kept
prefix, with the remaining unread suffix still in place. -/
theorem compact_front_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (laws : MemLaws mem)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (pre : List StackBoundary.Frame) (packet : StackBoundary.Frame) (post : List StackBoundary.Frame)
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
  have arenaBound := part.arena_bound; have size := part.size_le_u32; have keptLe := part.pre_le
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
      post[j] = frameAt m bs q.size.val ((q.start.val + (index.val + 1 + j)) % q.count.val) := by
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
               target_frame := by rw [places]; exact packetEq.symm,
               messages_kept := fun _ _ => rfl, frames_kept := fun _ _ _ _ _ => rfl }⟩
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
      have bl := hmoved.byte_length; have set := hmoved.messages_eq; have copy := hmoved.frame_moved
      have rest := hmoved.frames_kept
      exact ⟨{ metadata := metadata, bytes := bytes, run := by simpa [same] using run, ms' := ms',
               bs' := bs', messages_ref := hm, bytes_ref := hb, message_length := ml, byte_length := bl,
               target_message := by
                 rw [set, List.getElem?_set_self]
                 have : targetSlot.val < ms.length := by omega
                 simpa only [Slice.length] using this,
               target_frame := copy.trans packetEq.symm,
               messages_kept := fun j distinct => by rw [set, List.getElem?_set_ne (Ne.symm distinct)],
               frames_kept := rest }⟩
  have msLength := moved.message_length; have bsLength := moved.byte_length
  have written := moved.target_message; have copied := moved.target_frame
  have otherMetadata := moved.messages_kept; have otherBytes := moved.frames_kept
  refine ⟨moved.metadata, moved.bytes, moved.run,
      { count_pos := positive, start_lt := start, len_le := len, arena_bound := arenaBound,
        size_le_u32 := size, pre_le := by simp; omega,
        cursor_end := by change index.val + 1 + post.length = q.len.val; omega,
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


/-- What the loop of `Icmp::drop_to` leaves: the ring with metadata `qm`, octets `qb` and
length `k` owes the kept prefix followed by the frames not to `hop`. -/
structure DropToLoopPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (hop : fictionet_core.addresses.Address)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (pre post : List StackBoundary.Frame)
    (kept i : Usize) (qm : Ms) (qb : Mb) (k : Usize) : Prop where
  run : icmp.Icmp.drop_to_loop mem q hop kept i = ok (qm, qb, q.count, q.size, q.start, k)
  owes : Owes mem { q with queue := qm, bytes := qb, len := k } (pre ++ post.filter (Keep hop))

/-- The loop of `Icmp::drop_to`, from message `i` on, the `kept` messages before it kept. -/
theorem drop_to_loop_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ml : MemLaws mem)
    (hop : fictionet_core.addresses.Address) :
    ∀ (n : Nat) (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (pre post : List StackBoundary.Frame)
      (kept i : Usize), q.len.val - i.val ≤ n → kept.val = pre.length →
      Part mem q i.val pre post → q.count.val + q.count.val ≤ Usize.max →
      ∃ (qm : Ms) (qb : Mb) (k : Usize), DropToLoopPost mem hop q pre post kept i qm qb k := by
  intro n
  induction n with
  | zero =>
    intro q pre post kept i hn hk hP hadd
    have hc := hP.count_pos; have hs := hP.start_lt; have hl := hP.len_le
    have hcs := hP.arena_bound; have hsz32 := hP.size_le_u32; have hpre := hP.pre_le
    have hpost := hP.cursor_end
    obtain ⟨ms, bs, harenas⟩ := hP.arenas
    have hms := harenas.messages_ref; have hbs := harenas.bytes_ref
    have hmsl := harenas.message_room; have hbsl := harenas.byte_room
    have hslpre := harenas.slots_pre
    have hpost0 : post = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hpost0
    have hilt : ¬ i < q.len := fun h => by have := (UScalar.lt_equiv _ _).mp h; omega
    refine ⟨q.queue, q.bytes, kept, { run := ?_, owes := ?_ }⟩
    · rw [icmp.Icmp.drop_to_loop]; simp [hilt]
    · simp only [List.filter_nil, List.append_nil]
      exact { count_pos := hc, start_lt := hs,
                              len_le := by show kept.val ≤ q.count.val; omega, arena_bound := hcs, size_le := hsz32,
                              frames_len := hk.symm,
                              slices := ⟨ms, bs, { queue_ref := hms, bytes_ref := hbs, message_room := hmsl, byte_room := hbsl, slots := hslpre }⟩ }
  | succ n ih =>
    intro q pre post kept i hn hk hP hadd
    by_cases hilt : i < q.len
    · have hil : i.val < q.len.val := (UScalar.lt_equiv _ _).mp hilt
      have hc := hP.count_pos; have hs := hP.start_lt; have hl := hP.len_le
      have hcs := hP.arena_bound; have hsz32 := hP.size_le_u32; have hpre := hP.pre_le
      have hpost := hP.cursor_end
      obtain ⟨ms, bs, harenas⟩ := hP.arenas
      have hms := harenas.messages_ref; have hbs := harenas.bytes_ref
      have hmsl := harenas.message_room; have hbsl := harenas.byte_room
      have hslpre := harenas.slots_pre; have hslpost := harenas.slots_post
      cases post with
      | nil => simp at hpost; omega
      | cons f post' =>
        obtain ⟨fr, hfr, hfrv⟩ := place_spec mem q i hs (by omega) hadd
        obtain ⟨m, hm, hml, hf⟩ := hslpost 0 (by simp)
        simp only [Nat.add_zero, List.getElem_cons_zero] at hm hf
        rw [← hfrv] at hm hf
        have hfrl : fr.val < ms.length := by
          have := (List.getElem?_eq_some_iff.mp hm).1; simpa [Slice.length] using this
        obtain ⟨m1, hm1, hm1v⟩ :=
          ok_of_spec (Slice.index_usize_spec ms fr (by simpa [Slice.length] using hfrl))
        have hm1m : m1 = m := by
          have := List.getElem?_eq_getElem (show fr.val < ms.val.length by simpa [Slice.length] using hfrl)
          rw [this] at hm; rw [hm1v]; exact Option.some.inj hm
        subst hm1m
        have hnh : f.nextHop = addrOf m1.hop := by rw [hf]; rfl
        obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize)
          (by rw [UScalar.max_USize_eq]; show i.val + 1 ≤ Usize.max; omega))
        have hi1v' : i1.val = i.val + 1 := hi1v
        have hfrc : fr.val < q.count.val := by rw [hfrv]; exact Nat.mod_lt _ hc
        -- the places of the messages still to come shift by one
        have hpost' : ∀ (k : Nat) (hk : k < post'.length),
            ∃ m, ms.val[(q.start.val + (i1.val + k)) % q.count.val]? = some m ∧
              m.len.val ≤ q.size.val ∧
              post'[k] = frameAt m bs q.size.val ((q.start.val + (i1.val + k)) % q.count.val) := by
          intro k hk'
          obtain ⟨m', hm', hm'l, hf'⟩ := hslpost (k + 1) (by simp; omega)
          rw [hi1v', show i.val + 1 + k = i.val + (k + 1) by omega]
          exact ⟨m', hm', hm'l, by simpa using hf'⟩
        by_cases hsame : addrOf m1.hop = addrOf hop
        · -- dropped
          have hP' : Part mem q i1.val pre post' :=
            { count_pos := hc, start_lt := hs, len_le := hl, arena_bound := hcs,
              size_le_u32 := hsz32, pre_le := by omega, cursor_end := by simp at hpost; omega,
              arenas := ⟨ms, bs,
                { messages_ref := hms, bytes_ref := hbs, message_room := hmsl, byte_room := hbsl,
                  slots_pre := hslpre, slots_post := hpost' }⟩ }
          obtain ⟨qm, qb, k, hloopPost⟩ := ih q pre post' kept i1 (by omega) hk hP' hadd
          have hloop := hloopPost.run; have hO := hloopPost.owes
          refine ⟨qm, qb, k, { run := ?_, owes := ?_ }⟩
          · rw [icmp.Icmp.drop_to_loop]
            simp only [hilt, ↓reduceIte, hfr, bind_ok, hms, hm1, same_hop_spec, hsame, decide_true,
              hi1]
            exact hloop
          · have hkf : Keep hop f = false := by simp [Keep, hnh, hsame]
            simpa [List.filter_cons, hkf] using hO
        · -- kept
          have hkf : Keep hop f = true := by simp [Keep, hnh, hsame]
          obtain ⟨k2, hk2, hk2v⟩ := ok_of_spec (UScalar.add_spec (x := kept) (y := 1#usize)
            (by rw [UScalar.max_USize_eq]; show kept.val + 1 ≤ Usize.max; omega))
          have hk2v' : k2.val = kept.val + 1 := hk2v
          have hfilter : pre ++ (f :: post').filter (Keep hop) = (pre ++ [f]) ++ post'.filter (Keep hop) := by
            simp [hkf]
          by_cases hki : kept = i
          · -- nothing to move: the message is already in its place
            have hkiv : kept.val = i.val := by rw [hki]
            have hP' : Part mem q i1.val (pre ++ [f]) post' := by
              refine { count_pos := hc, start_lt := hs, len_le := hl, arena_bound := hcs,
                       size_le_u32 := hsz32, pre_le := by simp; omega,
                       cursor_end := by simp at hpost; omega,
                       arenas := ⟨ms, bs,
                         { messages_ref := hms, bytes_ref := hbs, message_room := hmsl,
                           byte_room := hbsl, slots_pre := ?_, slots_post := hpost' }⟩ }
              intro k hk'
              by_cases hkp : k < pre.length
              · rw [List.getElem_append_left hkp]; exact hslpre k hkp
              · have hkeq : k = pre.length := by simp at hk'; omega
                subst hkeq
                rw [List.getElem_append_right (by omega)]
                simp only [Nat.sub_self, List.getElem_cons_zero]
                rw [← hk, hkiv, ← hfrv]
                exact ⟨m1, hm, hml, hf⟩
            obtain ⟨qm, qb, k, hloopPost⟩ :=
              ih q (pre ++ [f]) post' k2 i1 (by omega) (by simp; omega) hP' hadd
            have hloop := hloopPost.run; have hO := hloopPost.owes
            refine ⟨qm, qb, k, { run := ?_, owes := by rw [hfilter]; exact hO }⟩
            have hk2i : k2 = i1 := by
              rw [hki, hi1, ok.injEq] at hk2
              exact hk2.symm
            rw [hk2i] at hloop
            rw [icmp.Icmp.drop_to_loop]
            simp only [hilt, ↓reduceIte, hfr, bind_ok, hms, hm1, same_hop_spec, hsame, decide_false,
              Bool.false_eq_true, hki, bne_self_eq_false, hi1, uncurry_apply_pair]
            exact hloop
          · -- move the message forward to place `kept`
            have hkne : kept.val ≠ i.val := fun h => hki (UScalar.eq_of_val_eq h)
            obtain ⟨tgt, htg, htov⟩ := place_spec mem q kept hs (by omega) hadd
            have htoc : tgt.val < q.count.val := by rw [htov]; exact Nat.mod_lt _ hc
            have hne : fr.val ≠ tgt.val := by
              rw [hfrv, htov]; intro h
              exact hkne (ring_index_inj q.start.val q.count.val kept.val i.val (by omega) (by omega) h.symm)
            obtain ⟨Q, B, hmovePost⟩ :=
              move_message_spec mem ml q ms bs hms hbs hmsl hbsl fr tgt hfrc htoc hne m1 hm hml
            have hmove := hmovePost.run
            obtain ⟨ms', bs', hmoved⟩ := hmovePost.arenas
            have hms' := hmoved.messages_ref; have hbs' := hmoved.bytes_ref
            have hms'l := hmoved.message_length; have hbs'l := hmoved.byte_length
            have hms'v := hmoved.messages_eq; have hfto := hmoved.frame_moved
            have hother := hmoved.frames_kept
            have htol : tgt.val < ms.val.length := by simp only [Slice.length] at hmsl; omega
            have hP' : Part mem { q with queue := Q, bytes := B } i1.val (pre ++ [f]) post' := by
              refine { count_pos := hc, start_lt := hs, len_le := hl, arena_bound := hcs,
                       size_le_u32 := hsz32, pre_le := by simp; omega,
                       cursor_end := by simp at hpost; show i1.val + post'.length = q.len.val; omega,
                       arenas := ⟨ms', bs',
                         { messages_ref := hms', bytes_ref := hbs',
                           message_room := by rw [hms'l]; exact hmsl,
                           byte_room := by rw [hbs'l]; exact hbsl, slots_pre := ?_,
                           slots_post := ?_ }⟩ }
              · intro k hk'
                dsimp only
                by_cases hkp : k < pre.length
                · rw [List.getElem_append_left hkp]
                  obtain ⟨mk, hmk, hmkl, hfk⟩ := hslpre k hkp
                  have hpk : (q.start.val + k) % q.count.val ≠ tgt.val := by
                    rw [htov]; intro h
                    exact (show k ≠ kept.val by omega)
                      (ring_index_inj q.start.val q.count.val k kept.val (by omega) (by omega) h)
                  refine ⟨mk, ?_, hmkl, ?_⟩
                  · rw [hms'v, List.getElem?_set_ne (Ne.symm hpk)]; exact hmk
                  · rw [hfk, hother _ mk (Nat.mod_lt _ hc) hpk hmkl]
                · have hkeq : k = pre.length := by simp at hk'; omega
                  subst hkeq
                  rw [List.getElem_append_right (by omega)]
                  simp only [Nat.sub_self, List.getElem_cons_zero]
                  rw [← hk, ← htov]
                  refine ⟨m1, ?_, hml, ?_⟩
                  · rw [hms'v, List.getElem?_set_self htol]
                  · rw [hfto, hf]
              · intro k hk'
                dsimp only
                obtain ⟨mk, hmk, hmkl, hfk⟩ := hpost' k hk'
                have hpk : (q.start.val + (i1.val + k)) % q.count.val ≠ tgt.val := by
                  rw [htov]; intro h
                  exact (show i1.val + k ≠ kept.val by omega)
                    (ring_index_inj q.start.val q.count.val (i1.val + k) kept.val
                      (by simp at hpost; omega) (by omega) h)
                refine ⟨mk, ?_, hmkl, ?_⟩
                · rw [hms'v, List.getElem?_set_ne (Ne.symm hpk)]; exact hmk
                · rw [hfk, hother _ mk (Nat.mod_lt _ hc) hpk hmkl]
            obtain ⟨qm, qb, k, hloopPost⟩ :=
              ih { q with queue := Q, bytes := B } (pre ++ [f]) post' k2 i1
                (by show q.len.val - i1.val ≤ n; omega) (by simp; omega) hP' hadd
            have hloop := hloopPost.run
            refine ⟨qm, qb, k, { run := ?_, owes := by rw [hfilter]; exact hloopPost.owes }⟩
            have hbne : (kept != i) = true := by simp [bne_iff_ne, hki]
            rw [icmp.Icmp.drop_to_loop]
            simp only [hilt, ↓reduceIte, hfr, bind_ok, hms, hm1, same_hop_spec, hsame, decide_false,
              Bool.false_eq_true, hbne, htg, hmove, hk2, hi1]
            exact hloop
    · have hil : ¬ i.val < q.len.val := fun h => hilt ((UScalar.lt_equiv _ _).mpr h)
      have hc := hP.count_pos; have hs := hP.start_lt; have hl := hP.len_le
      have hcs := hP.arena_bound; have hsz32 := hP.size_le_u32; have hpre := hP.pre_le
      have hpost := hP.cursor_end
      obtain ⟨ms, bs, harenas⟩ := hP.arenas
      have hms := harenas.messages_ref; have hbs := harenas.bytes_ref
      have hmsl := harenas.message_room; have hbsl := harenas.byte_room
      have hslpre := harenas.slots_pre
      have hpost0 : post = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hpost0
      refine ⟨q.queue, q.bytes, kept, { run := ?_, owes := ?_ }⟩
      · rw [icmp.Icmp.drop_to_loop]; simp [hilt]
      · simp only [List.filter_nil, List.append_nil]
        exact { count_pos := hc, start_lt := hs,
                                len_le := by show kept.val ≤ q.count.val; omega, arena_bound := hcs, size_le := hsz32,
                                frames_len := hk.symm,
                                slices := ⟨ms, bs, { queue_ref := hms, bytes_ref := hbs, message_room := hmsl, byte_room := hbsl, slots := hslpre }⟩ }

/-- What `Icmp::drop_to hop` leaves: the ring `q'` with the same `count` and `size` owes the
frames whose next hop is not `hop`. -/
structure DropToPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (fs : List StackBoundary.Frame)
    (hop : fictionet_core.addresses.Address) (q' : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  run : icmp.Icmp.drop_to mem q hop = ok q'
  count_eq : q'.count = q.count
  size_eq : q'.size = q.size
  owes : Owes mem q' (fs.filter (Keep hop))

/-- `Icmp::drop_to hop`: the ring owes the frames whose next hop is not `hop`, in the same order,
in the same places' arenas. -/
theorem drop_to_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ml : MemLaws mem)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (fs : List StackBoundary.Frame)
    (hop : fictionet_core.addresses.Address) (hO : Owes mem q fs)
    (hadd : q.count.val + q.count.val ≤ Usize.max) :
    ∃ q' : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6, DropToPost mem q fs hop q' := by
  have hlen := hO.frames_len
  obtain ⟨ms, bs, arenas⟩ := hO.slices
  have hP : Part mem q (0#usize).val [] fs :=
    { count_pos := hO.count_pos, start_lt := hO.start_lt, len_le := hO.len_le,
      arena_bound := hO.arena_bound, size_le_u32 := hO.size_le,
      pre_le := by simp, cursor_end := by simp; omega,
      arenas := ⟨ms, bs,
        { messages_ref := arenas.queue_ref, bytes_ref := arenas.bytes_ref,
          message_room := arenas.message_room, byte_room := arenas.byte_room,
          slots_pre := fun k hk => by simp at hk,
          slots_post := fun k hk => by simpa using arenas.slots k hk }⟩ }
  obtain ⟨qm, qb, k, hloopPost⟩ :=
    drop_to_loop_spec mem ml hop q.len.val q [] fs 0#usize 0#usize (by simp) (by simp) hP hadd
  have hloop := hloopPost.run; have hO' := hloopPost.owes
  refine ⟨{ q with queue := qm, bytes := qb, len := k },
      { run := ?_, count_eq := rfl, size_eq := rfl, owes := by simpa using hO' }⟩
  unfold icmp.Icmp.drop_to
  rw [hloop]
  simp only [bind_ok, uncurry_apply_pair]

end IpLayerDropTo
