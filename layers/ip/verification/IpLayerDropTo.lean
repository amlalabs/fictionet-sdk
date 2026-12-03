import IpLayerReroute
import IpLayerSend
import IpLayerRedirect
import IpLayerFrontFitting
import AddressOctets
import Ipv6Write

/-! # `Icmp::drop_to`: the owed messages to a next hop the link could not resolve are dropped

When the link reports that it could not resolve a next hop (RFC 4861 7.2.2: "If no Neighbor
Advertisement is received after MAX_MULTICAST_SOLICIT solicitations, address resolution has
failed"), the ICMP messages this host owes to that hop can never leave. `Icmp::drop_to hop` keeps
the others, in order, moving each kept message (its octets with it) forward over the places of the
dropped ones. `drop_to_spec` says that on `Owes`: the ring after it owes exactly the frames whose
next hop is not `hop`, in the same order. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReroute
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerDropTo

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

/-- The byte loop of `Icmp::move_message`, from octet `j` on. -/
theorem move_message_loop_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (ml : MemLaws mem)
    (m : icmp.Message) (source target : Usize) (bs : Slice U8)
    (hsrc : source.val + m.len.val ≤ bs.length) (htgt : target.val + m.len.val ≤ bs.length)
    (hdisj : source.val + m.len.val ≤ target.val ∨ target.val + m.len.val ≤ source.val) :
    ∀ (n : Nat) (t : Mb) (s : Slice U8) (j : Usize), m.len.val - j.val ≤ n → j.val ≤ m.len.val →
      mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref t = ok s →
      Copied bs s source.val target.val j.val →
      ∃ t' s', icmp.Icmp.move_message_loop mem t m source target j = ok t' ∧
        mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref t' = ok s' ∧
        Copied bs s' source.val target.val m.len.val := by
  have hmax : bs.length ≤ Usize.max := bs.property
  intro n
  induction n with
  | zero =>
    intro t s j hn hj hs hc
    have hjl : j.val = m.len.val := by omega
    refine ⟨t, s, ?_, hs, by rw [← hjl]; exact hc⟩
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
      obtain ⟨t', s', hloop, hs', hc'⟩ :=
        ih (back s2) s2 j1 (by omega) (by omega) (href s2 hs2l) hc2
      refine ⟨t', s', ?_, hs', hc'⟩
      rw [icmp.Icmp.move_message_loop]
      simp only [hjlt, ↓reduceIte, hs, bind_ok, hi, hb, hmut, uncurry_apply_pair, hi1, hs2, hj1]
      exact hloop
    · have hjl : j.val = m.len.val := by
        have : ¬ j.val < m.len.val := fun h => hjlt ((UScalar.lt_equiv _ _).mpr h)
        omega
      refine ⟨t, s, ?_, hs, by rw [← hjl]; exact hc⟩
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

/-- The loop's state: the first `pre.length` places from `start` hold `pre`, the places from `i`
on hold `post`. -/
def Part {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (i : Nat) (pre post : List StackBoundary.Frame) : Prop :=
  0 < q.count.val ∧ q.start.val < q.count.val ∧ q.len.val ≤ q.count.val ∧
  q.count.val * q.size.val ≤ Usize.max ∧ q.size.val ≤ U32.max ∧
  pre.length ≤ i ∧ i + post.length = q.len.val ∧
  ∃ (ms : Slice icmp.Message) (bs : Slice U8),
    mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref q.queue = ok ms ∧
    mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref q.bytes = ok bs ∧
    q.count.val ≤ ms.length ∧ q.count.val * q.size.val ≤ bs.length ∧
    (∀ (k : Nat) (hk : k < pre.length),
      ∃ m, ms.val[(q.start.val + k) % q.count.val]? = some m ∧
        m.len.val ≤ q.size.val ∧ pre[k] = frameAt m bs q.size.val ((q.start.val + k) % q.count.val)) ∧
    (∀ (k : Nat) (hk : k < post.length),
      ∃ m, ms.val[(q.start.val + (i + k)) % q.count.val]? = some m ∧
        m.len.val ≤ q.size.val ∧
        post[k] = frameAt m bs q.size.val ((q.start.val + (i + k)) % q.count.val))

/-- The compacted prefix already contains the chosen packet at its end.
Changing that packet's hop retains all packet octets and other ring places. -/
theorem part_write_last_hop_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (laws : MemLaws mem)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (cursor : Nat)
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
  obtain ⟨positive, start, len, arenaBound, size, kept, cursorEnd, ms, bs,
    hms, hbs, messageRoom, byteRoom, slotsPre, slotsPost⟩ := part
  have preLt : pre.length < q.count.val := by simp at kept; omega
  have last : pre.length < (pre ++ [packet]).length := by simp
  obtain ⟨message, readMessage, messageFits, packetEq⟩ := slotsPre pre.length last
  rw [← physical] at readMessage packetEq
  simp only [List.getElem_append_right (Nat.le_refl pre.length), Nat.sub_self,
    List.getElem_cons_zero] at packetEq
  have inBounds : place.val < ms.length := by
    rw [physical]
    exact lt_of_lt_of_le (Nat.mod_lt _ positive) messageRoom
  obtain ⟨queue', ms', write, readBack, sameLength, metadata⟩ :=
    write_message_hop_spec mem laws q.queue ms hms place inBounds message readMessage hop
  refine ⟨queue', write, positive, start, len, arenaBound, size, by simpa using kept, cursorEnd,
    ms', bs, readBack, hbs, by rw [sameLength]; exact messageRoom, byteRoom, ?_, ?_⟩
  · intro index inside
    by_cases earlier : index < pre.length
    · obtain ⟨m, read, fits, frame⟩ :=
        slotsPre index (by simp; omega)
      have different : (q.start.val + index) % q.count.val ≠ place.val := by
        rw [physical]
        intro same
        exact (show index ≠ pre.length by omega)
          (ring_index_inj q.start.val q.count.val index pre.length start (by omega) preLt same)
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
        (ring_index_inj q.start.val q.count.val (cursor + index) pre.length start
          (by omega) preLt same)
    refine ⟨m, ?_, fits, frame⟩
    rw [metadata, List.getElem?_set_ne (Ne.symm different)]
    exact read

#print axioms part_write_last_hop_spec

/-- `Icmp::move_message from to`: place `to` holds the message of place `from`, its octets with it;
every other place is as it was. -/
theorem move_message_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (ml : MemLaws mem)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (ms : Slice icmp.Message) (bs : Slice U8)
    (hms : mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref q.queue = ok ms)
    (hbs : mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref q.bytes = ok bs)
    (hmsl : q.count.val ≤ ms.length) (hbsl : q.count.val * q.size.val ≤ bs.length)
    (fr tgt : Usize) (hfr : fr.val < q.count.val) (htg : tgt.val < q.count.val) (hne : fr.val ≠ tgt.val)
    (m : icmp.Message) (hm : ms.val[fr.val]? = some m) (hml : m.len.val ≤ q.size.val) :
    ∃ (Q : Ms) (B : Mb), icmp.Icmp.move_message mem q fr tgt = ok { q with queue := Q, bytes := B } ∧
      ∃ (ms' : Slice icmp.Message) (bs' : Slice U8),
        mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref Q = ok ms' ∧
        mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref B = ok bs' ∧
        ms'.length = ms.length ∧ bs'.length = bs.length ∧
        ms'.val = ms.val.set tgt.val m ∧
        frameAt m bs' q.size.val tgt.val = frameAt m bs q.size.val fr.val ∧
        ∀ (p : Nat) (m' : icmp.Message), p < q.count.val → p ≠ tgt.val → m'.len.val ≤ q.size.val →
          frameAt m' bs' q.size.val p = frameAt m' bs q.size.val p := by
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
  obtain ⟨t, s', hloop, hs', hc'⟩ :=
    move_message_loop_spec mem ml m1 source target bs (by omega) (by omega) (by omega)
      (m1.len.val - 0) q.bytes bs 0#usize (by simp) (by simp) hbs
      ⟨rfl, fun p => by simp⟩
  obtain ⟨hs'l, hs'v⟩ := hc'
  refine ⟨backM ms', t, ?_, ms', s', hrefM ms' hms'l, hs', hms'l, hs'l, hms'v, ?_, ?_⟩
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


/-- Keep the next unread packet by placing it immediately after the kept
prefix, with the remaining unread suffix still in place. -/
theorem compact_front_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (laws : MemLaws mem)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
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
  obtain ⟨positive, start, len, arenaBound, size, keptLe, cursorEnd, ms, bs,
    hms, hbs, messageRoom, byteRoom, slotsPre, slotsPost⟩ := part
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
    exact fun same => different (ring_index_inj q.start.val q.count.val j kept.val start inside keptLt same)
  have sourceFits : sourceSlot.val < q.count.val := by rw [source]; exact Nat.mod_lt _ positive
  have targetFits : targetSlot.val < q.count.val := by rw [target]; exact Nat.mod_lt _ positive
  obtain ⟨metadata, bytes, move, ms', bs', hms', hbs', msLength, bsLength,
      written, copied, otherMetadata, otherBytes⟩ :
      ∃ (metadata : Ms) (bytes : Mb),
        (if kept != index then icmp.Icmp.move_message mem q sourceSlot targetSlot else ok q) =
          ok { q with queue := metadata, bytes := bytes } ∧
        ∃ (ms' : Slice icmp.Message) (bs' : Slice U8),
          mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref metadata = ok ms' ∧
          mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref bytes = ok bs' ∧
          ms'.length = ms.length ∧ bs'.length = bs.length ∧
          ms'.val[targetSlot.val]? = some message ∧ frameAt message bs' q.size.val targetSlot.val = packet ∧
          (∀ j, j ≠ targetSlot.val → ms'.val[j]? = ms.val[j]?) ∧
          (∀ j m, j < q.count.val → j ≠ targetSlot.val → m.len.val ≤ q.size.val →
            frameAt m bs' q.size.val j = frameAt m bs q.size.val j) := by
    by_cases same : kept = index
    · have places : targetSlot.val = sourceSlot.val := by simpa only [same, source] using target
      refine ⟨q.queue, q.bytes, by simp [same], ms, bs, hms, hbs, rfl, rfl, ?_, ?_,
        fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩
      · rw [places]; exact readMessage
      · rw [places]; exact packetEq.symm
    · have apart : sourceSlot.val ≠ targetSlot.val := by
        rw [source]
        apply otherPlace indexLt
        exact fun equal => same (UScalar.eq_of_val_eq equal.symm)
      obtain ⟨metadata, bytes, run, ms', bs', hm, hb, ml, bl, set, copy, rest⟩ :=
        move_message_spec mem laws q ms bs hms hbs messageRoom byteRoom
          sourceSlot targetSlot sourceFits targetFits apart message readMessage messageFits
      refine ⟨metadata, bytes, by simpa [same] using run, ms', bs', hm, hb, ml, bl,
        ?_, copy.trans packetEq.symm, ?_, rest⟩
      · rw [set, List.getElem?_set_self]
        have : targetSlot.val < ms.length := by omega
        simpa only [Slice.length] using this
      · intro j distinct
        rw [set, List.getElem?_set_ne (Ne.symm distinct)]
  refine ⟨metadata, bytes, move, positive, start, len, arenaBound, size,
    by simp; omega, by change index.val + 1 + post.length = q.len.val; omega, ms', bs', hms', hbs',
    by rw [msLength]; exact messageRoom, by rw [bsLength]; exact byteRoom, ?_, ?_⟩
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

#print axioms compact_front_spec

/-- The queue keeps unchanged IPv4 frames, and rechecks each retained IPv6
packet's saved source and current route. -/
def revalidate_frame6 (gateway : U128) (addresses : List Cidr6)
    (packet : StackBoundary.Frame) : Option StackBoundary.Frame :=
  if packet.nextHop.length = 4 then some packet
  else if 40 ≤ packet.bytes.length ∧ v6Version packet.bytes = 6 then
    let source : U128 := ⟨BitVec.ofNat 128 (v6Src packet.bytes)⟩
    let destination : U128 := ⟨BitVec.ofNat 128 (v6Dst packet.bytes)⟩
    if (source = 0#u128 ∧ destination = mld.ALL_MLDV2_ROUTERS) ∨
        addresses.any (fun address => decide (address.address = source)) = true then
      (hop6Of gateway addresses destination).map fun hop =>
        { packet with nextHop := natBytes 16 hop.val }
    else none
  else none

/-- The native hop decision agrees with the queue frame read at its physical
position and with the existing IPv6 decoder and route choice. -/
theorem revalidated_frame6_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (addresses : Slice Cidr6)
    (addressRead : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok addresses)
    (addressFits : host.v6_len.val ≤ addresses.length) (noStatic : host.routes6_len = 0#usize)
    (ms : Slice icmp.Message) (bs : Slice U8)
    (hms : mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref host.icmp.queue = ok ms)
    (hbs : mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref host.icmp.bytes = ok bs)
    (messageRoom : host.icmp.count.val ≤ ms.length)
    (byteRoom : host.icmp.count.val * host.icmp.size.val ≤ bs.length)
    (arenaBound : host.icmp.count.val * host.icmp.size.val ≤ Usize.max)
    (slot : Usize) (active : slot.val < host.icmp.count.val) (message : icmp.Message)
    (metadata : ms.val[slot.val]? = some message) (size : message.len.val ≤ host.icmp.size.val)
    (now : U64) : ∃ chosen,
      Host.revalidated_owed_hop mem host slot message.hop now = ok chosen ∧
      let packet := frameAt message bs host.icmp.size.val slot.val
      chosen.map (fun hop => { packet with nextHop := addrOf hop }) =
        revalidate_frame6 host.config.gateway6 (addresses.val.take host.v6_len.val) packet := by
  let packet := frameAt message bs host.icmp.size.val slot.val
  have nextHop : packet.nextHop = addrOf message.hop := rfl
  cases family : message.hop with
  | V4 octets =>
    have length : packet.nextHop.length = 4 := by
      rw [nextHop, family]
      simp only [addrOf, wire_length, octets.property]
      rfl
    refine ⟨some (.V4 octets), ?_, ?_⟩
    · simp only [Host.revalidated_owed_hop, bind_ok, ↓reduceIte]
    · change (some { packet with nextHop := addrOf (.V4 octets) }) = revalidate_frame6 _ _ packet
      simp only [revalidate_frame6, length, ↓reduceIte]
      have same : addrOf (.V4 octets) = packet.nextHop := by rw [nextHop, family]
      rw [same]
  | V6 octets =>
    have length : packet.nextHop.length ≠ 4 := by
      rw [nextHop, family]
      simp only [addrOf, wire_length, octets.property]
      decide
    obtain ⟨saved, read, payload⟩ := message_bytes_spec mem host.icmp ms bs hms hbs
      messageRoom byteRoom arenaBound slot active message metadata size
    have exactPayload : wire saved.val = packet.bytes := payload
    let cfg : Ipv6Config := ⟨fun _ => false, fun _ => true, fun _ => 0⟩
    obtain ⟨decoded, parse, parsed⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read cfg saved)
    have result := revalidated_owed_hop_spec mem host addresses addressRead addressFits noStatic
      slot (.V6 octets) now saved decoded read parse
    obtain ⟨chosen, run, decision⟩ := ok_of_spec result
    refine ⟨chosen, run, ?_⟩
    change chosen.map (fun hop => { packet with nextHop := addrOf hop }) = revalidate_frame6 _ _ packet
    rw [decision]
    simp only [revalidate_frame6, length, ↓reduceIte]
    have parsedPayload : (saved.val.map fun x => ⟨x.bv⟩) = packet.bytes := exactPayload
    rw [parsedPayload] at parsed
    cases decoded with
    | none =>
      have invalid : ¬ (40 ≤ packet.bytes.length ∧ v6Version packet.bytes = 6) := by
        rintro ⟨enough, version⟩
        rcases parsed with ⟨short, _⟩ | ⟨_, wrong⟩
        · exact (Nat.not_lt_of_ge enough) short
        · exact wrong.2 version
      simp only [invalid, ↓reduceIte, Option.bind_none, Option.map_none]
    | some header =>
      obtain ⟨enough, version, _, _, _, source, destination⟩ := parsed
      have sourceEq : (⟨BitVec.ofNat 128 (v6Src packet.bytes)⟩ : U128) = header.source := by
        rw [← source, U128.BitVec_ofNat_val]
      have destinationEq : (⟨BitVec.ofNat 128 (v6Dst packet.bytes)⟩ : U128) = header.destination := by
        rw [← destination, U128.BitVec_ofNat_val]
      simp only [Option.bind_some, enough, version, true_and, ↓reduceIte, sourceEq, destinationEq]
      split
      · cases route : hop6Of host.config.gateway6 (addresses.val.take host.v6_len.val) header.destination with
        | none => simp only [Option.map_none]
        | some hop => simp only [Option.map_some, (addrOf_v6 hop).2]
      · simp only [Option.map_none]

#print axioms revalidated_frame6_spec

open IpLayerSend IpLayerRedirect in
/-- Each surviving frame satisfies the existing owed-frame route invariant
with the installed IPv6 addresses and gateway. -/
theorem revalidate_frame6_owed_ok (c : Config) (e4 : List Cidr4)
    (before after : List Cidr6) (g4 : List U32) (g6 : List U128)
    (redir : Option (U32 × U32 × U8 × U32)) (st : HostPaths) (paths : PathsInv c redir st)
    (gateway : U128) (packet updated : StackBoundary.Frame)
    (valid : OwedFrameOk c e4 before g4 g6 redir packet)
    (survives : revalidate_frame6 gateway after packet = some updated) :
    OwedFrameOk { c with gateway6 := gateway } e4 after g4 g6 redir updated := by
  by_cases family : packet.nextHop.length = 4
  · simp only [revalidate_frame6, family, ↓reduceIte, Option.some.injEq] at survives
    subst updated
    by_cases ipv6 : decide (packet.bytes.length ≥ 40 ∧ byteAt packet.bytes 0 / 16 = 6) = true
    · have enough := (of_decide_eq_true ipv6).1
      obtain ⟨dst, key⟩ := key6_form packet.bytes enough
      have old := (valid.2.2.2 st paths).1
      simp only [ipv6, ↓reduceIte, key] at old
      obtain ⟨hop, _, same⟩ := owedHop6 c e4 before g4 g6 redir st paths
        (source6 packet.bytes) dst (trafficClass6 packet.bytes) packet.nextHop old
      rw [same, length_natBytes] at family
      omega
    · have ipv4 : decide (packet.bytes.length ≥ 40 ∧ byteAt packet.bytes 0 / 16 = 6) = false := by
        simpa using ipv6
      obtain ⟨⟨data, meaning, _, _, _⟩, _⟩ := valid.2.2.1 ipv4
      obtain ⟨source, destination, tos, key⟩ :=
        key4_form packet.bytes (ipv4Meaning_len meaning)
      have old := (valid.2.2.2 st paths).1
      simp only [ipv4, Bool.false_eq_true, ↓reduceIte, key] at old
      obtain ⟨hop, chosen, same⟩ := owedHop4 c e4 before g4 g6 redir st paths
        source destination tos packet.nextHop old
      refine ⟨valid.1, valid.2.1, valid.2.2.1, fun current currentPaths => ?_⟩
      have route := firstHop4_of_hop4For { c with gateway6 := gateway } e4 after g4 g6
        redir current currentPaths source destination tos
      have chosenAfter :
          hop4For { c with gateway6 := gateway } e4 redir source destination tos = some hop := chosen
      rw [chosenAfter] at route
      simpa only [ipv4, Bool.false_eq_true, ↓reduceIte, key, same] using route
  · by_cases ipv6 : 40 ≤ packet.bytes.length ∧ v6Version packet.bytes = 6
    · let source : U128 := ⟨BitVec.ofNat 128 (v6Src packet.bytes)⟩
      let destination : U128 := ⟨BitVec.ofNat 128 (v6Dst packet.bytes)⟩
      simp only [revalidate_frame6, family, ipv6, ↓reduceIte] at survives
      change (if (source = 0#u128 ∧ destination = mld.ALL_MLDV2_ROUTERS) ∨
          after.any (fun address => decide (address.address = source)) = true then
        (hop6Of gateway after destination).map (fun hop => { packet with nextHop := natBytes 16 hop.val })
        else none) = some updated at survives
      split at survives
      · cases selected : hop6Of gateway after destination with
        | none => simp only [selected, Option.map_none, reduceCtorEq] at survives
        | some hop =>
          simp only [selected, Option.map_some, Option.some.injEq] at survives
          subst updated
          have version : decide (packet.bytes.length ≥ 40 ∧ byteAt packet.bytes 0 / 16 = 6) = true :=
            decide_eq_true (show 40 ≤ packet.bytes.length ∧ byteAt packet.bytes 0 / 16 = 6 from ipv6)
          have dst : destination.val = v6Dst packet.bytes := by
            change (BitVec.ofNat 128 (v6Dst packet.bytes)).toNat = _
            rw [BitVec.toNat_ofNat]
            exact Nat.mod_eq_of_lt (beNat_lt _ 24 16)
          have key : Whole.key6 packet.bytes =
              ⟨true, source6 packet.bytes, natBytes 16 destination.val, trafficClass6 packet.bytes⟩ := by
            unfold Whole.key6
            rw [IpLayerV6.destination6_eq _ ipv6.1, dst]
          refine ⟨valid.1, valid.2.1, ?_, fun current currentPaths => ?_⟩
          · intro invalid
            rw [version] at invalid
            cases invalid
          · have route := firstHop6_of_hop6 { c with gateway6 := gateway } e4 after g4 g6
              redir current currentPaths (source6 packet.bytes) destination (trafficClass6 packet.bytes)
            change (match hop6Of gateway after destination with
              | some chosen => _
              | none => _) at route
            rw [selected] at route
            simpa only [version, ↓reduceIte, key] using route
      · cases survives
    · simp only [revalidate_frame6, family, ipv6, ↓reduceIte, reduceCtorEq] at survives

#print axioms revalidate_frame6_owed_ok

private abbrev revalidateLoop {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (now : U64) (kept index : Usize) :=
  Host.revalidate_owed6_loop mem host.config host.v4 host.v4_len host.v6 host.v6_len
    host.last4 host.last6 host.limit host.limit4 host.icmp
    host.payload_max host.routes4_len host.routes6_len host.now host.last4_until
    host.last6_until host.routes4 host.routes6 host.want_wake host.redirect4_src
    host.redirect4_dst host.redirect4_tos host.redirect4_set host.redirect4_gw
    host.groups4_len host.groups6_len host.groups4 host.groups6 host.pmtu6
    host.link_mtu6 host.acquiring4 host.pmtu4 now kept index

/-- The actual revalidation loop keeps the compacted prefix followed by the
remaining packets whose current route and saved source can be used. -/
private theorem revalidate_loop_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (laws : MemLaws mem)
    (addresses : Slice Cidr6) (now : U64) :
    ∀ (remaining : Nat) (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
      (pre unread : List StackBoundary.Frame) (kept index : Usize),
      host.icmp.len.val - index.val ≤ remaining →
      kept.val = pre.length → Part mem host.icmp index.val pre unread →
      host.icmp.count.val + host.icmp.count.val ≤ Usize.max →
      mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok addresses →
      host.v6_len.val ≤ addresses.length → host.routes6_len = 0#usize →
      ∃ (metadata : Ms) (bytes : Mb) (len : Usize),
        revalidateLoop mem host now kept index =
          ok (metadata, bytes, host.icmp.count, host.icmp.size, host.icmp.start, len) ∧
        Owes mem { host.icmp with queue := metadata, bytes := bytes, len := len }
          (pre ++ unread.filterMap (revalidate_frame6 host.config.gateway6
            (addresses.val.take host.v6_len.val))) := by
  intro remaining
  induction remaining using Nat.strong_induction_on with
  | h remaining ih =>
    intro host pre unread kept index fuel keptLength part countBound addressRead addressFits noStatic
    obtain ⟨positive, start, lenLe, arenaBound, size, keptLe, cursorEnd, ms, bs,
      hms, hbs, messageRoom, byteRoom, slotsPre, slotsUnread⟩ := part
    by_cases active : index < host.icmp.len
    · have activeNat : index.val < host.icmp.len.val := active
      cases unread with
      | nil => simp at cursorEnd; omega
      | cons packet post =>
        simp only [List.length_cons] at cursorEnd
        obtain ⟨sourceSlot, sourceRun, source⟩ :=
          place_spec mem host.icmp index start (by omega) countBound
        obtain ⟨message, metadata, fits, packetEq⟩ := slotsUnread 0 (by simp)
        simp only [List.getElem_cons_zero, Nat.add_zero] at metadata packetEq
        rw [← source] at metadata packetEq
        have sourceFits : sourceSlot.val < host.icmp.count.val := by
          rw [source]; exact Nat.mod_lt _ positive
        have indexFits : sourceSlot.val < ms.val.length := by
          simp only [Slice.length] at messageRoom
          omega
        obtain ⟨m, read, stored⟩ :=
          ok_of_spec (Slice.index_usize_spec ms sourceSlot (by omega))
        have selected : m = message := by
          rw [List.getElem?_eq_getElem indexFits, Option.some.injEq] at metadata
          exact stored.trans metadata
        have readMessage : Slice.index_usize ms sourceSlot = ok message :=
          read.trans (congrArg ok selected)
        obtain ⟨hop, choose, mapped⟩ := revalidated_frame6_spec mem host addresses
          addressRead addressFits noStatic ms bs hms hbs messageRoom byteRoom arenaBound
          sourceSlot sourceFits message metadata fits now
        rw [← packetEq] at mapped
        obtain ⟨next, nextRun, nextValue⟩ := ok_of_spec
          (UScalar.add_spec (x := index) (y := 1#usize) (by have one : (1#usize).val = 1 := rfl; rw [UScalar.max_USize_eq]; omega))
        have nextCursor : next.val = index.val + 1 := nextValue
        have nextFuel : host.icmp.len.val - next.val < remaining := by omega
        cases hop with
        | none =>
          have after : Part mem host.icmp next.val pre post := by
            refine ⟨positive, start, lenLe, arenaBound, size, by omega, by omega,
              ms, bs, hms, hbs, messageRoom, byteRoom, slotsPre, ?_⟩
            intro j inside
            obtain ⟨m, read, fits, frame⟩ := slotsUnread (j + 1) (by simp; omega)
            rw [nextCursor, show index.val + 1 + j = index.val + (j + 1) by omega]
            exact ⟨m, read, fits, by simpa using frame⟩
          obtain ⟨updated, payload, count, run, owed⟩ := ih _ nextFuel host pre post kept next
            (Nat.le_refl _) keptLength after countBound addressRead addressFits noStatic
          refine ⟨updated, payload, count, ?_, ?_⟩
          · unfold revalidateLoop
            rw [Host.revalidate_owed6_loop]
            simp only [active, ↓reduceIte, sourceRun, bind_ok, hms, readMessage, choose, nextRun]
            exact run
          · simpa only [List.filterMap_cons, ← mapped, Option.map_none] using owed
        | some nextHop =>
          let retained := { packet with nextHop := addrOf nextHop }
          obtain ⟨targetSlot, targetRun, target⟩ :=
            place_spec mem host.icmp kept start (by omega) countBound
          have before : Part mem host.icmp index.val pre (packet :: post) :=
            ⟨positive, start, lenLe, arenaBound, size, keptLe, by simpa using cursorEnd,
              ms, bs, hms, hbs, messageRoom, byteRoom, slotsPre, slotsUnread⟩
          obtain ⟨moved, payload, moveRun, movedPart⟩ :=
            compact_front_spec mem laws host.icmp pre packet post kept index sourceSlot
              targetSlot keptLength before source target
          let afterMove : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe :=
            { host.icmp with queue := moved, bytes := payload }
          have targetPrefix : targetSlot.val =
              (afterMove.start.val + pre.length) % afterMove.count.val := by
            simpa only [afterMove, keptLength] using target
          obtain ⟨updated, writeRun, partAfter⟩ :=
            part_write_last_hop_spec mem laws afterMove (index.val + 1)
              pre packet post movedPart targetSlot targetPrefix nextHop
          let after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe :=
            { host with icmp := { afterMove with queue := updated } }
          obtain ⟨keptNext, keptRun, keptValue⟩ := ok_of_spec
            (UScalar.add_spec (x := kept) (y := 1#usize) (by have one : (1#usize).val = 1 := rfl; rw [UScalar.max_USize_eq]; omega))
          have keptNextLength : keptNext.val = (pre ++ [retained]).length := by
            simp; omega
          have nextPart : Part mem after.icmp next.val (pre ++ [retained]) post := by
            change Part mem { afterMove with queue := updated } next.val (pre ++ [retained]) post
            rw [nextCursor]
            exact partAfter
          obtain ⟨updatedMeta, octets, len, run, owed⟩ := ih _ nextFuel after (pre ++ [retained]) post
            keptNext next (Nat.le_refl _) keptNextLength nextPart countBound addressRead addressFits noStatic
          refine ⟨updatedMeta, octets, len, ?_, ?_⟩
          · unfold revalidateLoop
            rw [Host.revalidate_owed6_loop]
            simp only [active, ↓reduceIte, sourceRun, bind_ok, hms, readMessage, choose, targetRun,
              moveRun, keptRun, nextRun]
            obtain ⟨_, _, _, _, _, _, _, arena, _, arenaRead, _, arenaRoom, _, _, _⟩ :=
              movedPart
            have targetFits : targetSlot.val < arena.length := by
              rw [target]
              exact lt_of_lt_of_le (Nat.mod_lt _ positive) arenaRoom
            obtain ⟨writeArena, writable, _⟩ := laws.mutM moved arena arenaRead
            obtain ⟨⟨stored, writePlace⟩, positioned, _, _⟩ :=
              ok_of_spec (Slice.index_mut_usize_spec arena targetSlot targetFits)
            simp only [afterMove, writable, positioned, bind_ok, uncurry_apply_pair,
              Result.ok.injEq] at writeRun
            simp only [writable, positioned, bind_ok, uncurry_apply_pair, writeRun]
            exact run
          · simpa only [List.filterMap_cons, ← mapped, Option.map_some, List.append_assoc,
              List.singleton_append, retained] using owed
    · have empty : unread = [] := by
        apply List.eq_nil_of_length_eq_zero
        have beyond : host.icmp.len.val ≤ index.val := by exact Nat.le_of_not_gt active
        omega
      subst unread
      refine ⟨host.icmp.queue, host.icmp.bytes, kept, ?_, ?_⟩
      · unfold revalidateLoop
        rw [Host.revalidate_owed6_loop]
        simp only [active, ↓reduceIte]
      · simp only [List.filterMap_nil, List.append_nil]
        exact ⟨positive, start, by show kept.val ≤ host.icmp.count.val; omega, arenaBound, size, keptLength.symm,
          ms, bs, hms, hbs, messageRoom, byteRoom, slotsPre⟩

#print axioms revalidate_loop_spec

/-- Reconfigure the native owed FIFO in place, retaining order and using
the same memory geometry. All other host fields are carried through. -/
theorem revalidate_owed6_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (laws : MemLaws mem)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (now : U64) (addresses : Slice Cidr6)
    (addressRead : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok addresses)
    (addressFits : host.v6_len.val ≤ addresses.length) (noStatic : host.routes6_len = 0#usize)
    (fs : List StackBoundary.Frame) (owed : Owes mem host.icmp fs)
    (countBound : host.icmp.count.val + host.icmp.count.val ≤ Usize.max) :
    ∃ (updated : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe),
      Host.revalidate_owed6 mem host now = ok updated ∧
      updated = { host with icmp := updated.icmp } ∧
      updated.icmp.count = host.icmp.count ∧ updated.icmp.size = host.icmp.size ∧
      updated.icmp.start = host.icmp.start ∧
      Owes mem updated.icmp (fs.filterMap (revalidate_frame6 host.config.gateway6
        (addresses.val.take host.v6_len.val))) := by
  obtain ⟨positive, start, len, arenaBound, size, full, ms, bs, hms, hbs,
    messageRoom, byteRoom, slots⟩ := owed
  have initial : Part mem host.icmp (0#usize).val [] fs :=
    ⟨positive, start, len, arenaBound, size, by simp, by simpa using full, ms, bs, hms,
      hbs, messageRoom, byteRoom, fun _ inside => by simp at inside,
      fun j inside => by simpa using slots j inside⟩
  let effectiveNow := core.cmp.impls.OrdU64.max now host.now
  obtain ⟨metadata, bytes, kept, loop, stillOwed⟩ := revalidate_loop_spec mem laws
    addresses effectiveNow host.icmp.len.val host [] fs 0#usize 0#usize
    (by simp) (by simp) initial countBound addressRead addressFits noStatic
  refine ⟨{ host with icmp := { host.icmp with queue := metadata, bytes := bytes, len := kept } },
    ?_, rfl, rfl, rfl, rfl, ?_⟩
  · unfold Host.revalidate_owed6
    simp only [lift, bind_ok]
    unfold revalidateLoop at loop
    rw [loop]
    simp only [bind_ok, uncurry_apply_pair]
  · simpa only [List.nil_append] using stillOwed

#print axioms revalidate_owed6_spec

/-- The loop of `Icmp::drop_to`, from message `i` on, the `kept` messages before it kept. -/
theorem drop_to_loop_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (ml : MemLaws mem)
    (hop : fictionet_core.addresses.Address) :
    ∀ (n : Nat) (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (pre post : List StackBoundary.Frame)
      (kept i : Usize), q.len.val - i.val ≤ n → kept.val = pre.length →
      Part mem q i.val pre post → q.count.val + q.count.val ≤ Usize.max →
      ∃ (qm : Ms) (qb : Mb) (k : Usize),
        icmp.Icmp.drop_to_loop mem q hop kept i = ok (qm, qb, q.count, q.size, q.start, k) ∧
        Owes mem { q with queue := qm, bytes := qb, len := k } (pre ++ post.filter (Keep hop)) := by
  intro n
  induction n with
  | zero =>
    intro q pre post kept i hn hk hP hadd
    obtain ⟨hc, hs, hl, hcs, hsz32, hpre, hpost, ms, bs, hms, hbs, hmsl, hbsl, hslpre, _⟩ := hP
    have hpost0 : post = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hpost0
    have hilt : ¬ i < q.len := fun h => by have := (UScalar.lt_equiv _ _).mp h; omega
    refine ⟨q.queue, q.bytes, kept, ?_, ?_⟩
    · rw [icmp.Icmp.drop_to_loop]; simp [hilt]
    · simp only [List.filter_nil, List.append_nil]
      exact ⟨hc, hs, by show kept.val ≤ q.count.val; omega, hcs, hsz32, hk.symm, ms, bs, hms, hbs,
        hmsl, hbsl, hslpre⟩
  | succ n ih =>
    intro q pre post kept i hn hk hP hadd
    by_cases hilt : i < q.len
    · have hil : i.val < q.len.val := (UScalar.lt_equiv _ _).mp hilt
      obtain ⟨hc, hs, hl, hcs, hsz32, hpre, hpost, ms, bs, hms, hbs, hmsl, hbsl, hslpre, hslpost⟩ := hP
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
            ⟨hc, hs, hl, hcs, hsz32, by omega, by simp at hpost; omega, ms, bs, hms, hbs, hmsl, hbsl,
              hslpre, hpost'⟩
          obtain ⟨qm, qb, k, hloop, hO⟩ := ih q pre post' kept i1 (by omega) hk hP' hadd
          refine ⟨qm, qb, k, ?_, ?_⟩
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
              refine ⟨hc, hs, hl, hcs, hsz32, by simp; omega, by simp at hpost; omega, ms, bs, hms, hbs,
                hmsl, hbsl, ?_, hpost'⟩
              intro k hk'
              by_cases hkp : k < pre.length
              · rw [List.getElem_append_left hkp]; exact hslpre k hkp
              · have hkeq : k = pre.length := by simp at hk'; omega
                subst hkeq
                rw [List.getElem_append_right (by omega)]
                simp only [Nat.sub_self, List.getElem_cons_zero]
                rw [← hk, hkiv, ← hfrv]
                exact ⟨m1, hm, hml, hf⟩
            obtain ⟨qm, qb, k, hloop, hO⟩ :=
              ih q (pre ++ [f]) post' k2 i1 (by omega) (by simp; omega) hP' hadd
            refine ⟨qm, qb, k, ?_, by rw [hfilter]; exact hO⟩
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
              exact hkne (ring_index_inj q.start.val q.count.val kept.val i.val hs (by omega) (by omega) h.symm)
            obtain ⟨Q, B, hmove, ms', bs', hms', hbs', hms'l, hbs'l, hms'v, hfto, hother⟩ :=
              move_message_spec mem ml q ms bs hms hbs hmsl hbsl fr tgt hfrc htoc hne m1 hm hml
            have htol : tgt.val < ms.val.length := by simp only [Slice.length] at hmsl; omega
            have hP' : Part mem { q with queue := Q, bytes := B } i1.val (pre ++ [f]) post' := by
              refine ⟨hc, hs, hl, hcs, hsz32, by simp; omega,
                by simp at hpost; show i1.val + post'.length = q.len.val; omega, ms', bs', hms', hbs',
                by rw [hms'l]; exact hmsl, by rw [hbs'l]; exact hbsl, ?_, ?_⟩
              · intro k hk'
                dsimp only
                by_cases hkp : k < pre.length
                · rw [List.getElem_append_left hkp]
                  obtain ⟨mk, hmk, hmkl, hfk⟩ := hslpre k hkp
                  have hpk : (q.start.val + k) % q.count.val ≠ tgt.val := by
                    rw [htov]; intro h
                    exact (show k ≠ kept.val by omega)
                      (ring_index_inj q.start.val q.count.val k kept.val hs (by omega) (by omega) h)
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
                    (ring_index_inj q.start.val q.count.val (i1.val + k) kept.val hs
                      (by simp at hpost; omega) (by omega) h)
                refine ⟨mk, ?_, hmkl, ?_⟩
                · rw [hms'v, List.getElem?_set_ne (Ne.symm hpk)]; exact hmk
                · rw [hfk, hother _ mk (Nat.mod_lt _ hc) hpk hmkl]
            obtain ⟨qm, qb, k, hloop, hO⟩ :=
              ih { q with queue := Q, bytes := B } (pre ++ [f]) post' k2 i1
                (by show q.len.val - i1.val ≤ n; omega) (by simp; omega) hP' hadd
            refine ⟨qm, qb, k, ?_, by rw [hfilter]; exact hO⟩
            have hbne : (kept != i) = true := by simp [bne_iff_ne, hki]
            rw [icmp.Icmp.drop_to_loop]
            simp only [hilt, ↓reduceIte, hfr, bind_ok, hms, hm1, same_hop_spec, hsame, decide_false,
              Bool.false_eq_true, hbne, htg, hmove, hk2, hi1]
            exact hloop
    · have hil : ¬ i.val < q.len.val := fun h => hilt ((UScalar.lt_equiv _ _).mpr h)
      obtain ⟨hc, hs, hl, hcs, hsz32, hpre, hpost, ms, bs, hms, hbs, hmsl, hbsl, hslpre, _⟩ := hP
      have hpost0 : post = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hpost0
      refine ⟨q.queue, q.bytes, kept, ?_, ?_⟩
      · rw [icmp.Icmp.drop_to_loop]; simp [hilt]
      · simp only [List.filter_nil, List.append_nil]
        exact ⟨hc, hs, by show kept.val ≤ q.count.val; omega, hcs, hsz32, hk.symm, ms, bs, hms, hbs,
          hmsl, hbsl, hslpre⟩

/-- `Icmp::drop_to hop`: the ring owes the frames whose next hop is not `hop`, in the same order,
in the same places' arenas. -/
theorem drop_to_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (ml : MemLaws mem)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (fs : List StackBoundary.Frame)
    (hop : fictionet_core.addresses.Address) (hO : Owes mem q fs)
    (hadd : q.count.val + q.count.val ≤ Usize.max) :
    ∃ q' : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe,
      icmp.Icmp.drop_to mem q hop = ok q' ∧
      q'.count = q.count ∧ q'.size = q.size ∧
      Owes mem q' (fs.filter (Keep hop)) := by
  obtain ⟨hc, hs, hl, hcs, hsz32, hlen, ms, bs, hms, hbs, hmsl, hbsl, hslot⟩ := hO
  have hP : Part mem q (0#usize).val [] fs :=
    ⟨hc, hs, hl, hcs, hsz32, by simp, by simp; omega, ms, bs, hms, hbs, hmsl, hbsl,
      fun k hk => by simp at hk, fun k hk => by simpa using hslot k hk⟩
  obtain ⟨qm, qb, k, hloop, hO'⟩ :=
    drop_to_loop_spec mem ml hop q.len.val q [] fs 0#usize 0#usize (by simp) (by simp) hP hadd
  refine ⟨{ q with queue := qm, bytes := qb, len := k }, ?_, rfl, rfl, by simpa using hO'⟩
  unfold icmp.Icmp.drop_to
  rw [hloop]
  simp only [bind_ok, uncurry_apply_pair]

open IpLayerSend in
/-- `Ip::unreachable hop`: the host owes what it owed, less the messages to `hop`; nothing else
changes. -/
theorem unreachable_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q : Whole.State) (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hop : fictionet_core.addresses.Address) :
    ∃ s', Ip.unreachable mem s hop = ok s' ∧ s'.host.now = s.host.now ∧
      IpInv mem c e4 e6 g4 g6 s' { q with owed := q.owed.filter (Keep hop) } := by
  obtain ⟨i, hi, hc, hsz, hO⟩ :=
    drop_to_spec mem hinv.memLaws s.host.icmp q.owed hop hinv.owed hinv.icmpCountHalf
  refine ⟨{ s with host := { s.host with icmp := i } }, ?_, rfl, ?_⟩
  · unfold Ip.unreachable; rw [hi, bind_ok]
  · exact
      { memLaws := hinv.memLaws, cfgEq := hinv.cfgEq, cfgOk := hinv.cfgOk,
        pmax := hinv.pmax, addr4 := hinv.addr4, addr6 := hinv.addr6,
        groups4 := hinv.groups4, groups6 := hinv.groups6,
        last4 := hinv.last4, last4Redir := hinv.last4Redir,
        last6 := hinv.last6, reasm := hinv.reasm, reasmV4Ok := hinv.reasmV4Ok,
        owed := hO, icmpCountHalf := by rw [hc]; exact hinv.icmpCountHalf,
        icmpSize := by rw [hsz]; exact hinv.icmpSize,
        owedOk := fun f hf => hinv.owedOk f (List.mem_filter.mp hf).1,
        limit := hinv.limit, limit4 := hinv.limit4,
        limitNow := hinv.limitNow, paths := hinv.paths,
        sent4Atomic := hinv.sent4Atomic, heldNone := hinv.heldNone, holdNone := hinv.holdNone,
        defaults := hinv.defaults,
        frozen := hinv.frozen_of rfl rfl rfl hc rfl, sound := hinv.sound, v4Live := hinv.v4Live,
        pmtu := hinv.pmtu, pmtu4 := hinv.pmtu4, acquiring4 := hinv.acquiring4 }

end IpLayerDropTo
