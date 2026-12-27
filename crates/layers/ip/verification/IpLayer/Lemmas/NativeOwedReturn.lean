import IpLayer.Lemmas.NativeRevalidateQueue
import IpLayer.Lemmas.NativeOwedPacket
import Library

/-! Invert a successful family revalidation to recover the original ordered FIFO decisions. -/

open Aeneas Aeneas.Std Result
open fictionet_core.addresses (Address)
open fictionet_layer_ip IpLayerWire IpLayerQueue IpLayerReroute

set_option autoImplicit false

namespace IpLayerDropTo

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

local notation "HostState" => Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6
local notation "Mem" => memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6

private def returnedHop (answer : Result (Option Address)) : Option Address := by
  cases answer with
  | ret hop => exact hop
  | vis _ _ => exact none
  | div => exact none

private theorem returnedHop_ok (hop : Option Address) : returnedHop (ok hop) = hop := rfl

/-- The hop projected from a successful packet decision. The compaction proof
establishes that each visited frame has a successfully decoded native result. -/
def nativeObservedHop (mem : Mem) (host : HostState) (family : reasm.Version)
    (now : U64) (frame : StackBoundary.Frame) : Option Address :=
  match nativeOwedFrameDecision mem host family now frame with
  | some answer => returnedHop answer
  | none => none

/-- The hop the IPv6 recheck gives a frame reads only what the choice of a route reads. -/
theorem nativeObservedHop6_reads (mem : Mem) {a b : HostState} (same : IpLayerHost.SameRouting a b)
    (now : U64) : nativeObservedHop mem a .V6 now = nativeObservedHop mem b .V6 now := by
  funext frame
  rw [nativeObservedHop, nativeOwedFrameDecision6_reads mem same, nativeObservedHop]

/-- A decision that is made is the hop observed. -/
theorem nativeObservedHop_eq {mem : Mem} {host : HostState} {family : reasm.Version} {now : U64}
    {frame : StackBoundary.Frame} {hop : Option Address}
    (decided : nativeOwedFrameDecision mem host family now frame = some (ok hop)) :
    nativeObservedHop mem host family now frame = hop := by
  unfold nativeObservedHop
  rw [decided]
  rfl

/-- On an actual successful return, the loop kept exactly the ordered survivors.
Each decision is read at the original host and the exact visited frame. -/
theorem native_revalidate_loop_of_run (mem : Mem) (laws : MemLaws mem)
    (family : reasm.Version) (now : U64) (base : HostState) :
    ∀ (remaining : Nat) (host : HostState)
      (pre unread : List StackBoundary.Frame) (kept index : Usize),
      host.icmp.len.val - index.val ≤ remaining →
      kept.val = pre.length → Part mem host.icmp index.val pre unread →
      host.icmp.count.val + host.icmp.count.val ≤ Usize.max →
      host = { base with icmp := host.icmp } →
      ∀ (metadata : Ms) (outBytes : Mb) (outCount outSize outStart keptLen : Usize),
      nativeRevalidateLoop mem host family now kept index =
        ok (metadata, outBytes, outCount, outSize, outStart, keptLen) →
      (∀ packet ∈ unread, ∃ hop, nativeOwedFrameDecision mem base family now packet = some (ok hop)) ∧
      outCount = host.icmp.count ∧ outSize = host.icmp.size ∧ outStart = host.icmp.start ∧
      Owes mem { host.icmp with queue := metadata, bytes := outBytes, len := keptLen }
        (pre ++ unread.filterMap (fun packet =>
          (nativeObservedHop mem base family now packet).map
            (fun hop => { packet with nextHop := addrOf hop }))) := by
  intro remaining
  induction remaining using Nat.strong_induction_on with
  | h remaining ih =>
    intro host pre unread kept index fuel keptLength part countBound sameHost metadata outBytes outCount outSize outStart keptLen returned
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
        obtain ⟨message, messageAt, fits, packetEq⟩ := slotsUnread 0 (by simp)
        simp only [List.getElem_cons_zero, Nat.add_zero] at messageAt packetEq
        rw [← source] at messageAt packetEq
        have sourceFits : sourceSlot.val < host.icmp.count.val := by
          rw [source]; exact Nat.mod_lt _ positive
        have indexFits : sourceSlot.val < ms.val.length := by
          simp only [Slice.length] at messageRoom
          omega
        obtain ⟨m, read, stored⟩ :=
          ok_of_spec (Slice.index_usize_spec ms sourceSlot (by omega))
        have selected : m = message := by
          rw [List.getElem?_eq_getElem indexFits, Option.some.injEq] at messageAt
          exact stored.trans messageAt
        have readMessage : Slice.index_usize ms sourceSlot = ok message :=
          read.trans (congrArg ok selected)
        unfold nativeRevalidateLoop at returned
        rw [Host.revalidate_owed_loop] at returned
        simp only [active, ↓reduceIte, sourceRun, bind_ok, hms, readMessage] at returned
        obtain ⟨chosen, selectedHop, returned⟩ := Library.bind_ok_inv returned
        have decideHop := native_revalidated_owed_slot_decision mem base host sameHost
          family now ms bs hms hbs messageRoom byteRoom arenaBound sourceSlot sourceFits message
          messageAt fits
        rw [← packetEq, selectedHop] at decideHop
        have decision : nativeObservedHop mem base family now packet = chosen := by
          simp [nativeObservedHop, decideHop, returnedHop_ok]
        obtain ⟨next, nextRun, nextValue⟩ := ok_of_spec
          (UScalar.add_spec (x := index) (y := 1#usize) (by have one : (1#usize).val = 1 := rfl; rw [UScalar.max_USize_eq]; omega))
        have nextCursor : next.val = index.val + 1 := nextValue
        have nextFuel : host.icmp.len.val - next.val < remaining := by omega
        cases chosen with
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
          have tail := ih _ nextFuel host pre post kept next
            (Nat.le_refl _) keptLength after countBound sameHost metadata outBytes outCount outSize outStart keptLen
            (by simpa only [nextRun, bind_ok] using returned)
          refine ⟨?_, tail.2.1, tail.2.2.1, tail.2.2.2.1, ?_⟩
          · intro frame inside
            rcases List.mem_cons.mp inside with rfl | tailMem
            · exact ⟨_, decideHop⟩
            · exact tail.1 frame tailMem
          · simpa only [List.filterMap_cons, decision, Option.map_none] using tail.2.2.2.2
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
          simp only [targetRun, bind_ok, moveRun, keptRun, nextRun] at returned
          obtain ⟨arena, _, harenas⟩ := movedPart.arenas
          have arenaRead := harenas.messages_ref
          have targetFits : targetSlot.val < arena.length := by
            rw [target]
            exact lt_of_lt_of_le (Nat.mod_lt _ positive) harenas.message_room
          obtain ⟨writeArena, writable, _⟩ := laws.mutM moved arena arenaRead
          obtain ⟨⟨stored, writePlace⟩, positioned, _, _⟩ :=
            ok_of_spec (Slice.index_mut_usize_spec arena targetSlot targetFits)
          simp only [afterMove, writable, positioned, bind_ok, uncurry_apply_pair,
            Result.ok.injEq] at writeRun
          simp only [writable, positioned, bind_ok, uncurry_apply_pair, writeRun] at returned
          have tail := ih _ nextFuel after (pre ++ [retained]) post
            keptNext next (Nat.le_refl _) keptNextLength nextPart countBound sameAfter
            metadata outBytes outCount outSize outStart keptLen returned
          refine ⟨?_, tail.2.1, tail.2.2.1, tail.2.2.2.1, ?_⟩
          · intro frame inside
            rcases List.mem_cons.mp inside with rfl | tailMem
            · exact ⟨_, decideHop⟩
            · exact tail.1 frame tailMem
          · simpa only [List.filterMap_cons, decision, Option.map_some, List.append_assoc,
            List.singleton_append, retained] using tail.2.2.2.2
    · have empty : unread = [] := by
        apply List.eq_nil_of_length_eq_zero
        have beyond : host.icmp.len.val ≤ index.val := by exact Nat.le_of_not_gt active
        omega
      subst unread
      unfold nativeRevalidateLoop at returned
      rw [Host.revalidate_owed_loop] at returned
      simp only [active, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at returned
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := returned
      refine ⟨by simp, rfl, rfl, rfl, ?_⟩
      simp only [List.filterMap_nil, List.append_nil]
      exact ⟨positive, start, by show kept.val ≤ host.icmp.count.val; omega, arenaBound, size, keptLength.symm,
        ms, bs, hms, hbs, messageRoom, byteRoom, slotsPre⟩

/-- The exact returned host preserves the ring geometry and owes the original
ordered survivors at the effective clock. Every visited frame has a successful
native decision, including the literal no-route result. -/
theorem native_revalidate_owed_of_run (mem : Mem) (laws : MemLaws mem)
    {host after : HostState} (now : U64) (family : reasm.Version)
    (fs : List StackBoundary.Frame) (owed : Owes mem host.icmp fs)
    (countBound : host.icmp.count.val + host.icmp.count.val ≤ Usize.max)
    (run : Host.revalidate_owed mem host now family = ok after) :
    let effective := core.cmp.impls.OrdU64.max now host.now
    (∀ packet ∈ fs, ∃ hop, nativeOwedFrameDecision mem host family effective packet = some (ok hop)) ∧
    after = { host with icmp := after.icmp } ∧
    after.icmp.count = host.icmp.count ∧ after.icmp.size = host.icmp.size ∧
    after.icmp.start = host.icmp.start ∧
    Owes mem after.icmp (fs.filterMap (fun packet =>
      (nativeObservedHop mem host family effective packet).map
        (fun hop => { packet with nextHop := addrOf hop }))) := by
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
  unfold Host.revalidate_owed at run
  simp only [lift, bind_ok] at run
  obtain ⟨⟨metadata, bytes, count, size, start, kept⟩, loop, run⟩ := Library.bind_ok_inv run
  obtain ⟨visited, countEq, sizeEq, startEq, survives⟩ :=
    native_revalidate_loop_of_run mem laws family (core.cmp.impls.OrdU64.max now host.now) host
      host.icmp.len.val host [] fs 0#usize 0#usize (by simp) (by simp) initial countBound rfl
      metadata bytes count size start kept loop
  subst count size start
  cases Library.ok_inj run
  exact ⟨visited, rfl, rfl, rfl, rfl, by simpa only [List.nil_append] using survives⟩

/-- Recover the surviving occurrence IDs from the actual family pass. IDs
follow the FIFO and do not depend on byte or hop equality. -/
theorem native_revalidate_owed_occurrences_of_run {Id : Type} (mem : Mem) (laws : MemLaws mem)
    {host after : HostState} (now : U64) (family : reasm.Version)
    (pending : List (Id × StackBoundary.Frame)) (owed : Owes mem host.icmp (pending.map Prod.snd))
    (countBound : host.icmp.count.val + host.icmp.count.val ≤ Usize.max)
    (run : Host.revalidate_owed mem host now family = ok after) :
    Owes mem after.icmp ((nativeOwedSurvivors
      (nativeObservedHop mem host family (core.cmp.impls.OrdU64.max now host.now)) pending).map Prod.snd) := by
  rw [nativeOwedSurvivors_frames]
  exact (native_revalidate_owed_of_run mem laws now family _ owed countBound run).2.2.2.2.2

end IpLayerDropTo
