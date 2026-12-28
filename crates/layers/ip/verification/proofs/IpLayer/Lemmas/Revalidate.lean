import IpLayer.Lemmas.DropTo

/-! # Revalidating the owed IPv6 messages against the current routes

This file: `revalidate_frame6`, `revalidated_frame6_spec`, `revalidateLoop`, `RevalidateLoopPost`,
`revalidate_loop_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReroute
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerDropTo

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The queue keeps unchanged IPv4 frames, and rechecks each retained IPv6
packet's saved source and current route. -/
def revalidate_frame6 (gateway : U128) (addresses : Addresses6)
    (packet : StackBoundary.Frame) : Option StackBoundary.Frame :=
  if packet.nextHop.length = 4 then some packet
  else if 40 ≤ packet.bytes.length ∧ v6Version packet.bytes = 6 then
    let source : U128 := ⟨BitVec.ofNat 128 (v6Src packet.bytes)⟩
    let destination : U128 := ⟨BitVec.ofNat 128 (v6Dst packet.bytes)⟩
    if (source = 0#u128 ∧ destination = mld.ALL_MLDV2_ROUTERS) ∨
        addresses.held.any (fun address => decide (address.address = source)) = true then
      (hop6Of gateway addresses destination).map fun hop =>
        { packet with nextHop := natBytes 16 hop.val }
    else none
  else none

/-- The native hop decision agrees with the queue frame read at its physical
position and with the existing IPv6 decoder and route choice. -/
theorem revalidated_frame6_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (laws : MemLaws mem)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (addresses : Slice Cidr6)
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
      Host.revalidated_owed_hop mem host .V6 slot message.hop now = ok chosen ∧
      let packet := frameAt message bs host.icmp.size.val slot.val
      chosen.map (fun hop => { packet with nextHop := addrOf hop }) =
        revalidate_frame6 host.config.gateway6
            ⟨addresses.val.take host.v6_len.val, configuredCidrs host.six⟩ packet := by
  let packet := frameAt message bs host.icmp.size.val slot.val
  have nextHop : packet.nextHop = addrOf message.hop := rfl
  cases family : message.hop with
  | V4 octets =>
    have length : packet.nextHop.length = 4 := by
      rw [nextHop, family]
      simp only [addrOf, wire_length, octets.property]
      rfl
    refine ⟨some (.V4 octets), ?_, ?_⟩
    · simp only [Host.revalidated_owed_hop]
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
    have result := revalidated_owed_hop_spec mem laws host addresses addressRead addressFits noStatic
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
      · cases route : hop6Of host.config.gateway6 ⟨addresses.val.take host.v6_len.val, configuredCidrs host.six⟩
          header.destination with
        | none => simp only [Option.map_none]
        | some hop => simp only [Option.map_some, (addrOf_v6 hop).2]
      · simp only [Option.map_none]


abbrev revalidateLoop
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (kept index : Usize) :=
  Host.revalidate_owed_loop mem host.config host.v4 host.v4_len host.v6 host.v6_len
    host.last4 host.last6 host.limit host.limit4 host.icmp
    host.payload_max host.routes4_len host.routes6_len host.default4 host.default6 host.now host.last4_until
    host.last6_until host.routes4 host.routes6 host.want_wake host.redirect4_src
    host.redirect4_dst host.redirect4_tos host.redirect4_set host.redirect4_gw host.redirect4_router
    host.groups4_len host.groups6_len host.groups4 host.groups6 host.pmtu6 host.path_mtu_entries host.has_pmtu4 host.has_pmtu6
    host.ident4 host.link_mtu6 host.six host.acquiring4 host.pmtu4 host.address_limits host.route_limits .V6 now kept index

/-- What the revalidation loop leaves: the ring with metadata `metadata`, octets `bytes` and
length `len` owes the compacted prefix followed by the remaining packets that still route. -/
structure RevalidateLoopPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (addresses : Slice Cidr6) (now : U64)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (pre unread : List StackBoundary.Frame)
    (kept index : Usize) (metadata : Ms) (bytes : Mb) (len : Usize) : Prop where
  run : revalidateLoop mem host now kept index =
          ok (metadata, bytes, host.icmp.count, host.icmp.size, host.icmp.start, len)
  owes : Owes mem { host.icmp with queue := metadata, bytes := bytes, len := len }
          (pre ++ unread.filterMap (revalidate_frame6 host.config.gateway6
            ⟨addresses.val.take host.v6_len.val, configuredCidrs host.six⟩))

/-- The actual revalidation loop keeps the compacted prefix followed by the
remaining packets whose current route and saved source can be used. -/
theorem revalidate_loop_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (laws : MemLaws mem)
    (addresses : Slice Cidr6) (now : U64) :
    ∀ (remaining : Nat) (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
      (pre unread : List StackBoundary.Frame) (kept index : Usize),
      host.icmp.len.val - index.val ≤ remaining →
      kept.val = pre.length → Part mem host.icmp index.val pre unread →
      host.icmp.count.val + host.icmp.count.val ≤ Usize.max →
      mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok addresses →
      host.v6_len.val ≤ addresses.length → host.routes6_len = 0#usize →
      ∃ (metadata : Ms) (bytes : Mb) (len : Usize),
        RevalidateLoopPost mem addresses now host pre unread kept index metadata bytes len := by
  intro remaining
  induction remaining using Nat.strong_induction_on with
  | h remaining ih =>
    intro host pre unread kept index fuel keptLength part countBound addressRead addressFits noStatic
    have positive := part.count_pos; have start := part.start_lt; have lenLe := part.len_le
    have arenaBound := part.arena_bound; have size := part.size_le_u32; have keptLe := part.pre_le
    have cursorEnd := part.cursor_end
    obtain ⟨ms, bs, harenas⟩ := part.arenas
    have hms := harenas.messages_ref; have hbs := harenas.bytes_ref
    have messageRoom := harenas.message_room; have byteRoom := harenas.byte_room
    have slotsPre := harenas.slots_pre; have slotsUnread := harenas.slots_post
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
        obtain ⟨hop, choose, mapped⟩ := revalidated_frame6_spec mem laws host addresses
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
            refine { count_pos := positive, start_lt := start, len_le := lenLe,
                     arena_bound := arenaBound, size_le_u32 := size, pre_le := by omega,
                     cursor_end := by omega,
                     arenas := ⟨ms, bs,
                       { messages_ref := hms, bytes_ref := hbs, message_room := messageRoom,
                         byte_room := byteRoom, slots_pre := slotsPre, slots_post := ?_ }⟩ }
            intro j inside
            obtain ⟨m, read, fits, frame⟩ := slotsUnread (j + 1) (by simp; omega)
            rw [nextCursor, show index.val + 1 + j = index.val + (j + 1) by omega]
            exact ⟨m, read, fits, by simpa using frame⟩
          obtain ⟨updated, payload, count, hloopPost⟩ := ih _ nextFuel host pre post kept next
            (Nat.le_refl _) keptLength after countBound addressRead addressFits noStatic
          have run := hloopPost.run; have owed := hloopPost.owes
          refine ⟨updated, payload, count, { run := ?_, owes := ?_ }⟩
          · unfold revalidateLoop
            rw [Host.revalidate_owed_loop]
            simp only [active, ↓reduceIte, sourceRun, bind_ok, hms, readMessage, choose, nextRun]
            exact run
          · simpa only [List.filterMap_cons, ← mapped, Option.map_none] using owed
        | some nextHop =>
          let retained := { packet with nextHop := addrOf nextHop }
          obtain ⟨targetSlot, targetRun, target⟩ :=
            place_spec mem host.icmp kept start (by omega) countBound
          have before : Part mem host.icmp index.val pre (packet :: post) :=
            { count_pos := positive, start_lt := start, len_le := lenLe, arena_bound := arenaBound,
              size_le_u32 := size, pre_le := keptLe, cursor_end := by simpa using cursorEnd,
              arenas := ⟨ms, bs,
                { messages_ref := hms, bytes_ref := hbs, message_room := messageRoom,
                  byte_room := byteRoom, slots_pre := slotsPre, slots_post := slotsUnread }⟩ }
          obtain ⟨moved, payload, moveRun, movedPart⟩ :=
            compact_front_spec mem laws host.icmp pre packet post kept index sourceSlot
              targetSlot keptLength before source target
          let afterMove : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 :=
            { host.icmp with queue := moved, bytes := payload }
          have targetPrefix : targetSlot.val =
              (afterMove.start.val + pre.length) % afterMove.count.val := by
            simpa only [afterMove, keptLength] using target
          obtain ⟨updated, writeRun, partAfter⟩ :=
            part_write_last_hop_spec mem laws afterMove (index.val + 1)
              pre packet post movedPart targetSlot targetPrefix nextHop
          let after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 :=
            { host with icmp := { afterMove with queue := updated } }
          obtain ⟨keptNext, keptRun, keptValue⟩ := ok_of_spec
            (UScalar.add_spec (x := kept) (y := 1#usize) (by have one : (1#usize).val = 1 := rfl; rw [UScalar.max_USize_eq]; omega))
          have keptNextLength : keptNext.val = (pre ++ [retained]).length := by
            simp; omega
          have nextPart : Part mem after.icmp next.val (pre ++ [retained]) post := by
            change Part mem { afterMove with queue := updated } next.val (pre ++ [retained]) post
            rw [nextCursor]
            exact partAfter
          obtain ⟨updatedMeta, octets, len, hloopPost⟩ := ih _ nextFuel after (pre ++ [retained]) post
            keptNext next (Nat.le_refl _) keptNextLength nextPart countBound addressRead addressFits noStatic
          have run := hloopPost.run; have owed := hloopPost.owes
          refine ⟨updatedMeta, octets, len, { run := ?_, owes := ?_ }⟩
          · unfold revalidateLoop
            rw [Host.revalidate_owed_loop]
            simp only [active, ↓reduceIte, sourceRun, bind_ok, hms, readMessage, choose, targetRun,
              moveRun, keptRun, nextRun]
            obtain ⟨arena, _, harenas⟩ := movedPart.arenas
            have arenaRead := harenas.messages_ref; have arenaRoom := harenas.message_room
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
      refine ⟨host.icmp.queue, host.icmp.bytes, kept, { run := ?_, owes := ?_ }⟩
      · unfold revalidateLoop
        rw [Host.revalidate_owed_loop]
        simp only [active, ↓reduceIte]
      · simp only [List.filterMap_nil, List.append_nil]
        exact ⟨positive, start, by show kept.val ≤ host.icmp.count.val; omega, arenaBound, size, keptLength.symm,
          ms, bs, hms, hbs, messageRoom, byteRoom, slotsPre⟩


end IpLayerDropTo
