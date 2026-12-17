import IpLayer.Lemmas.NativeOwedReturn

/-! The recheck of one family as a function on frames. A check that agrees with
the native hop decision at every occupied slot gives the whole returned ring. -/

open Aeneas Aeneas.Std Result
open fictionet_core.addresses (Address)
open fictionet_layer_ip IpLayerWire IpLayerQueue IpLayerReroute

set_option autoImplicit false

namespace IpLayerDropTo

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

local notation "HostState" => Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6
local notation "Mem" => memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6

/-- At every slot of a ring of `base`, the native decision is made, and it is
what `check` says of the frame in that slot. -/
def NativeOwedCheckReads (mem : Mem) (family : reasm.Version) (now : U64)
    (check : StackBoundary.Frame → Option StackBoundary.Frame) (base : HostState) : Prop :=
  ∀ (host : HostState), host = { base with icmp := host.icmp } →
    ∀ (ms : Slice icmp.Message) (bs : Slice U8) (slot : Usize) (message : icmp.Message),
      mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref host.icmp.queue = ok ms →
      mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref host.icmp.bytes = ok bs →
      host.icmp.count.val ≤ ms.length →
      host.icmp.count.val * host.icmp.size.val ≤ bs.length →
      host.icmp.count.val * host.icmp.size.val ≤ Usize.max →
      slot.val < host.icmp.count.val →
      ms.val[slot.val]? = some message →
      message.len.val ≤ host.icmp.size.val →
      ∃ chosen, Host.revalidated_owed_hop mem host family slot message.hop now = ok chosen ∧
        let packet := frameAt message bs host.icmp.size.val slot.val
        chosen.map (fun hop => { packet with nextHop := addrOf hop }) = check packet

private theorem observed_of_reads (mem : Mem) {family : reasm.Version} {now : U64}
    {check : StackBoundary.Frame → Option StackBoundary.Frame} {base host : HostState}
    (reads : NativeOwedCheckReads mem family now check base)
    (sameHost : host = { base with icmp := host.icmp }) (ms : Slice icmp.Message) (bs : Slice U8)
    (slot : Usize) (message : icmp.Message)
    (hms : mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref host.icmp.queue = ok ms)
    (hbs : mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref host.icmp.bytes = ok bs)
    (messageRoom : host.icmp.count.val ≤ ms.length)
    (byteRoom : host.icmp.count.val * host.icmp.size.val ≤ bs.length)
    (arenaBound : host.icmp.count.val * host.icmp.size.val ≤ Usize.max)
    (active : slot.val < host.icmp.count.val) (metadata : ms.val[slot.val]? = some message)
    (fits : message.len.val ≤ host.icmp.size.val) :
    let packet := frameAt message bs host.icmp.size.val slot.val
    Host.revalidated_owed_hop mem host family slot message.hop now =
        ok (nativeObservedHop mem base family now packet) ∧
      (nativeObservedHop mem base family now packet).map
        (fun hop => { packet with nextHop := addrOf hop }) = check packet := by
  obtain ⟨chosen, run, agrees⟩ := reads host sameHost ms bs slot message hms hbs messageRoom
    byteRoom arenaBound active metadata fits
  have decided := native_revalidated_owed_slot_decision mem base host sameHost family now ms bs
    hms hbs messageRoom byteRoom arenaBound slot active message metadata fits
  have observed : nativeObservedHop mem base family now
      (frameAt message bs host.icmp.size.val slot.val) = chosen := by
    unfold nativeObservedHop
    rw [decided, run]
    rfl
  exact ⟨by rw [observed]; exact run, by rw [observed]; exact agrees⟩

/-- The recheck of one family answers, changes only the ring, and leaves in it
exactly the frames the check keeps, in their order. -/
theorem native_revalidate_owed_checked (mem : Mem) (laws : MemLaws mem) (host : HostState)
    (now : U64) (family : reasm.Version)
    (check : StackBoundary.Frame → Option StackBoundary.Frame)
    (reads : NativeOwedCheckReads mem family (core.cmp.impls.OrdU64.max now host.now) check host)
    (fs : List StackBoundary.Frame) (owed : Owes mem host.icmp fs)
    (countBound : host.icmp.count.val + host.icmp.count.val ≤ Usize.max) :
    ∃ after, Host.revalidate_owed mem host now family = ok after ∧
      after = { host with icmp := after.icmp } ∧
      after.icmp.count = host.icmp.count ∧ after.icmp.size = host.icmp.size ∧
      after.icmp.start = host.icmp.start ∧ Owes mem after.icmp (fs.filterMap check) := by
  obtain ⟨after, run, frame, count, size, start, owes⟩ := native_revalidate_owed_spec mem laws host
    now family (nativeObservedHop mem host family (core.cmp.impls.OrdU64.max now host.now))
    (fun other same ms bs slot message hms hbs room bytes arena active stored fits =>
      (observed_of_reads mem reads same ms bs slot message hms hbs room bytes arena active stored fits).1)
    fs owed countBound
  refine ⟨after, run, frame, count, size, start, ?_⟩
  have agree : fs.filterMap (fun packet =>
      (nativeObservedHop mem host family (core.cmp.impls.OrdU64.max now host.now) packet).map
        (fun hop => { packet with nextHop := addrOf hop })) = fs.filterMap check := by
    refine List.filterMap_congr fun packet inside => ?_
    obtain ⟨at_, inBounds, rfl⟩ := List.getElem_of_mem inside
    obtain ⟨ms, bs, arenas⟩ := owed.slices
    obtain ⟨message, metadata, fits, stored⟩ := arenas.slots at_ inBounds
    have positive := owed.count_pos
    have slotBound : (host.icmp.start.val + at_) % host.icmp.count.val < host.icmp.count.val :=
      Nat.mod_lt _ positive
    have countFits : host.icmp.count.val ≤ Usize.max := by omega
    obtain ⟨slot, slotValue⟩ : ∃ slot : Usize,
        slot.val = (host.icmp.start.val + at_) % host.icmp.count.val :=
      ⟨UScalar.ofNatCore _ (by
        have small := lt_of_lt_of_le slotBound countFits
        have top := UScalar.max_USize_eq
        simp only [UScalar.max] at top
        omega), UScalar.ofNatCore_val_eq _⟩
    rw [← slotValue] at slotBound metadata stored
    rw [stored]
    exact (observed_of_reads mem reads rfl ms bs slot message arenas.queue_ref arenas.bytes_ref
      arenas.message_room arenas.byte_room owed.arena_bound slotBound metadata fits).2
  rw [← agree]
  exact owes

#print axioms native_revalidate_owed_checked

end IpLayerDropTo
