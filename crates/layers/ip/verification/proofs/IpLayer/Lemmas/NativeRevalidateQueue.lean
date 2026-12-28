import IpLayer.Lemmas.Queue.Compact
import FictionetLayerIp.Groups.Host_holds4_loop

/-! Stable compaction of the literal family-scoped ICMP revalidation loop. -/

open Aeneas Aeneas.Std Result
open fictionet_core.addresses (Address)
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReroute
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerDropTo

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

abbrev nativeRevalidateLoop
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (family : reasm.Version) (now : U64) (kept index : Usize) :=
  Host.revalidate_owed_loop mem host.config host.v4 host.v4_len host.v6 host.v6_len
    host.last4 host.last6 host.limit host.limit4 host.icmp
    host.payload_max host.routes4_len host.routes6_len host.default4 host.default6 host.now host.last4_until
    host.last6_until host.routes4 host.routes6 host.want_wake host.redirect4_src
    host.redirect4_dst host.redirect4_tos host.redirect4_set host.redirect4_gw host.redirect4_router
    host.groups4_len host.groups6_len host.groups4 host.groups6 host.pmtu6 host.path_mtu_entries host.has_pmtu4 host.has_pmtu6
    host.ident4 host.link_mtu6 host.six host.acquiring4 host.pmtu4 host.address_limits host.route_limits family now kept index

/-- What the revalidation loop leaves: the ring with metadata `metadata`, octets `bytes` and
length `len` owes the compacted prefix followed by the remaining packets that still route. -/
structure NativeRevalidateLoopPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (family : reasm.Version) (now : U64)
    (pick : StackBoundary.Frame → Option Address)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (pre unread : List StackBoundary.Frame)
    (kept index : Usize) (metadata : Ms) (bytes : Mb) (len : Usize) : Prop where
  run : nativeRevalidateLoop mem host family now kept index =
          ok (metadata, bytes, host.icmp.count, host.icmp.size, host.icmp.start, len)
  owes : Owes mem { host.icmp with queue := metadata, bytes := bytes, len := len }
          (pre ++ unread.filterMap (fun packet =>
            (pick packet).map (fun hop => { packet with nextHop := addrOf hop })))

/-- The per-packet policy is determined by the literal native hop read,
using the current slot and the original host outside the ICMP ring. -/
def NativeOwedHopReads
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (family : reasm.Version) (now : U64) (pick : StackBoundary.Frame → Option Address)
    (base : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop :=
  ∀ (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6),
    host = { base with icmp := host.icmp } →
    ∀ (ms : Slice icmp.Message) (bs : Slice U8) (slot : Usize) (message : icmp.Message),
      mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref host.icmp.queue = ok ms →
      mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref host.icmp.bytes = ok bs →
      host.icmp.count.val ≤ ms.length →
      host.icmp.count.val * host.icmp.size.val ≤ bs.length →
      host.icmp.count.val * host.icmp.size.val ≤ Usize.max →
      slot.val < host.icmp.count.val →
      ms.val[slot.val]? = some message →
      message.len.val ≤ host.icmp.size.val →
      Host.revalidated_owed_hop mem host family slot message.hop now =
      ok (pick (frameAt message bs host.icmp.size.val slot.val))

/-- The actual revalidation loop keeps the compacted prefix followed by the
remaining packets whose current route and saved source can be used. -/
theorem native_revalidate_loop_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (laws : MemLaws mem)
    (family : reasm.Version) (now : U64) (pick : StackBoundary.Frame → Option Address)
    (base : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (readHop : NativeOwedHopReads mem family now pick base) :
    ∀ (remaining : Nat) (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
      (pre unread : List StackBoundary.Frame) (kept index : Usize),
      host.icmp.len.val - index.val ≤ remaining →
      kept.val = pre.length → Part mem host.icmp index.val pre unread →
      host.icmp.count.val + host.icmp.count.val ≤ Usize.max →
      host = { base with icmp := host.icmp } →
      ∃ (metadata : Ms) (bytes : Mb) (len : Usize),
        NativeRevalidateLoopPost mem family now pick host pre unread kept index metadata bytes len := by
  intro remaining
  induction remaining using Nat.strong_induction_on with
  | h remaining ih =>
    intro host pre unread kept index fuel keptLength part countBound sameHost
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
        have choose := readHop host sameHost ms bs sourceSlot message hms hbs messageRoom byteRoom arenaBound
          sourceFits metadata fits
        rw [← packetEq] at choose
        obtain ⟨next, nextRun, nextValue⟩ := ok_of_spec
          (UScalar.add_spec (x := index) (y := 1#usize) (by have one : (1#usize).val = 1 := rfl; rw [UScalar.max_USize_eq]; omega))
        have nextCursor : next.val = index.val + 1 := nextValue
        have nextFuel : host.icmp.len.val - next.val < remaining := by omega
        cases decision : pick packet with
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
            (Nat.le_refl _) keptLength after countBound sameHost
          have run := hloopPost.run; have owed := hloopPost.owes
          refine ⟨updated, payload, count, { run := ?_, owes := ?_ }⟩
          · unfold nativeRevalidateLoop
            rw [Host.revalidate_owed_loop]
            simp only [active, ↓reduceIte, sourceRun, bind_ok, hms, readMessage, choose, decision, nextRun]
            exact run
          · simpa only [List.filterMap_cons, decision, Option.map_none] using owed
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
          have sameAfter : after = { base with icmp := after.icmp } := by
            have updatedHost := congrArg (fun (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) =>
              { h with icmp := after.icmp }) sameHost
            exact updatedHost
          obtain ⟨updatedMeta, octets, len, hloopPost⟩ := ih _ nextFuel after (pre ++ [retained]) post
            keptNext next (Nat.le_refl _) keptNextLength nextPart countBound sameAfter
          have run := hloopPost.run; have owed := hloopPost.owes
          refine ⟨updatedMeta, octets, len, { run := ?_, owes := ?_ }⟩
          · unfold nativeRevalidateLoop
            rw [Host.revalidate_owed_loop]
            simp only [active, ↓reduceIte, sourceRun, bind_ok, hms, readMessage, choose, decision, targetRun,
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
          · simpa only [List.filterMap_cons, decision, Option.map_some, List.append_assoc,
              List.singleton_append, retained] using owed
    · have empty : unread = [] := by
        apply List.eq_nil_of_length_eq_zero
        have beyond : host.icmp.len.val ≤ index.val := by exact Nat.le_of_not_gt active
        omega
      subst unread
      refine ⟨host.icmp.queue, host.icmp.bytes, kept, { run := ?_, owes := ?_ }⟩
      · unfold nativeRevalidateLoop
        rw [Host.revalidate_owed_loop]
        simp only [active, ↓reduceIte]
      · simp only [List.filterMap_nil, List.append_nil]
        exact ⟨positive, start, by show kept.val ≤ host.icmp.count.val; omega, arenaBound, size, keptLength.symm,
          ms, bs, hms, hbs, messageRoom, byteRoom, slotsPre⟩


/-- The completed family pass compacts the same owed FIFO, retaining its slot
geometry. Agreement with the hop reader is required on the effective clock. -/
theorem native_revalidate_owed_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (laws : MemLaws mem)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (family : reasm.Version)
    (pick : StackBoundary.Frame → Option Address)
    (readHop : NativeOwedHopReads mem family (core.cmp.impls.OrdU64.max now host.now) pick host)
    (fs : List StackBoundary.Frame) (owed : Owes mem host.icmp fs)
    (countBound : host.icmp.count.val + host.icmp.count.val ≤ Usize.max) :
    ∃ after, Host.revalidate_owed mem host now family = ok after ∧
      after = { host with icmp := after.icmp } ∧
      after.icmp.count = host.icmp.count ∧ after.icmp.size = host.icmp.size ∧
      after.icmp.start = host.icmp.start ∧
      Owes mem after.icmp (fs.filterMap (fun packet =>
        (pick packet).map (fun hop => { packet with nextHop := addrOf hop }))) := by
  obtain ⟨ms, bs, arenas⟩ := owed.slices
  have initial : Part mem host.icmp (0#usize).val [] fs :=
    { count_pos := owed.count_pos, start_lt := owed.start_lt, len_le := owed.len_le,
      arena_bound := owed.arena_bound, size_le_u32 := owed.size_le, pre_le := by simp,
      cursor_end := by simpa using owed.frames_len,
      arenas := ⟨ms, bs,
        { messages_ref := arenas.queue_ref, bytes_ref := arenas.bytes_ref,
          message_room := arenas.message_room, byte_room := arenas.byte_room,
          slots_pre := fun _ inside => by simp at inside,
          slots_post := fun j inside => by simpa using arenas.slots j inside }⟩ }
  let effectiveNow := core.cmp.impls.OrdU64.max now host.now
  obtain ⟨metadata, bytes, kept, steps⟩ := native_revalidate_loop_spec mem laws
    family effectiveNow pick host readHop host.icmp.len.val host [] fs 0#usize 0#usize
    (by simp) (by simp) initial countBound rfl
  refine ⟨{ host with icmp := { host.icmp with queue := metadata, bytes := bytes, len := kept } },
    ?_, rfl, rfl, rfl, rfl, ?_⟩
  · unfold Host.revalidate_owed
    have loop := steps.run
    unfold nativeRevalidateLoop at loop
    simp only [lift, bind_ok]
    dsimp only [effectiveNow] at loop
    rw [loop]
    simp only [bind_ok, uncurry_apply_pair]
  · simpa only [List.nil_append] using steps.owes

/-- Carry the original occurrence through the same filtered sequence as the ring.
Rerouting rewrites only the frame hop, keeping the original identity. -/
def nativeOwedSurvivors {Id : Type} (pick : StackBoundary.Frame → Option Address)
    (pending : List (Id × StackBoundary.Frame)) : List (Id × StackBoundary.Frame) :=
  pending.filterMap fun (id, packet) =>
    (pick packet).map fun hop => (id, { packet with nextHop := addrOf hop })

theorem nativeOwedSurvivors_frames {Id : Type}
    (pick : StackBoundary.Frame → Option Address) (pending : List (Id × StackBoundary.Frame)) :
    (nativeOwedSurvivors pick pending).map Prod.snd =
      (pending.map Prod.snd).filterMap (fun packet =>
        (pick packet).map (fun hop => { packet with nextHop := addrOf hop })) := by
  induction pending with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨id, packet⟩ := head
    cases chosen : pick packet <;>
      simp only [nativeOwedSurvivors, List.filterMap_cons, List.map_cons, chosen,
        Option.map_none, Option.map_some] at ih ⊢ <;> rw [ih]

/-- The projected native FIFO and its surviving occurrence IDs come from one
execution of the family pass. -/
theorem native_revalidate_owed_occurrences {Id : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (laws : MemLaws mem)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (family : reasm.Version)
    (pick : StackBoundary.Frame → Option Address)
    (readHop : NativeOwedHopReads mem family (core.cmp.impls.OrdU64.max now host.now) pick host)
    (pending : List (Id × StackBoundary.Frame)) (owed : Owes mem host.icmp (pending.map Prod.snd))
    (countBound : host.icmp.count.val + host.icmp.count.val ≤ Usize.max)
    {after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (run : Host.revalidate_owed mem host now family = ok after) :
    Owes mem after.icmp ((nativeOwedSurvivors pick pending).map Prod.snd) := by
  obtain ⟨nativeAfter, ran, _, _, _, _, remains⟩ :=
    native_revalidate_owed_spec mem laws host now family pick readHop _ owed countBound
  have same := Result.ok_injective (run.symm.trans ran)
  rw [same, nativeOwedSurvivors_frames]
  exact remains

end IpLayerDropTo
