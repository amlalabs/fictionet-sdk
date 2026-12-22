import StackProofs.Top.Glue.PollNativeOwedExpireSlots
import StackProofs.Top.Glue.PollNativeIpAdmissionReply4
import StackProofs.Top.Glue.PollNativeIpAdmissionReply6
import StackProofs.Top.Glue.PollNativeIpAdmissionStack

/-! The physical FIFO effect of each writer in the native expiry scan. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_ip
open StackEffect (StackIp)
open StackDifftest (StackHost)
open StackEffect.Tx (ipMem)
open IpLayerHost IpLayerQueue IpLayerWire
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The typed origin of a timeout packet, read from the very slot that
the native call ends. -/
def NativeTimeoutPacketOf (slot : reasm.Slot) (view : IpAdmissionView)
    (packet : StackBoundary.Frame) : Prop :=
  match slot.key.version with
  | .V4 => ∃ src, (src = UScalar.cast .U32 slot.key.destination ∨ view.holds4 src = true) ∧
      Datagram4Of 1 src (UScalar.cast .U32 slot.key.source) packet
  | .V6 => ∃ invoking, ErrorAbout6 view invoking packet

private theorem timeout_reads_fits {host : StackHost R MB} {view : IpAdmissionView}
    (reads : IpAdmissionReads (ipMem R MB) host view) :
    host.v4_len.val ≤ 4 ∧ host.v6_len.val ≤ 4 := by
  obtain ⟨_, a4, len4, _⟩ := reads.addresses4
  obtain ⟨_, a6, len6, _⟩ := reads.addresses6
  change ok host.v4.to_slice = _ at a4
  change ok host.v6.to_slice = _ at a6
  cases Library.ok_inj a4
  cases Library.ok_inj a6
  exact ⟨by simpa using len4, by simpa using len6⟩

/-- A literal writer either preserves the ordered frames or appends one
typed packet admitted at its actual writer clock, the later of the host's clock and the call's
time. The input read is from the real clock-adjusted writer host so the source and hop facts are from that
same stage. -/
theorem NativeOwedTimeoutWriter.admission {before after : StackIp R MB}
    {at_ : Usize} {clock moved : U64} {slot : reasm.Slot}
    (writer : NativeOwedTimeoutWriter before after at_ clock moved slot)
    (read : reasm.Reassembly.slot (ipMem R MB) before.reasm at_ = ok slot)
    (laws : MemLaws (ipMem R MB))
    (fits4 : before.host.v4_len.val ≤ 4) (fits6 : before.host.v6_len.val ≤ 4) :
    IpAdmissionMade (ipMem R MB) (ipAdmissionView { before.host with now := moved })
      (NativeTimeoutPacketOf slot (ipAdmissionView { before.host with now := moved }))
      { before.host with now := moved } after.host := by
  let input := { before.host with now := moved }
  have reads := ipAdmissionView_reads input fits4 fits6
  cases writer with
  | none _ same =>
    rw [same]
    exact IpAdmissionMade.none reads
  | v4 _ _ family run =>
    refine (made_v4_timed_out laws reads run).mono ?_
    rintro packet ⟨found, src, actual, origin, wire⟩
    cases Library.ok_inj (actual.symm.trans read)
    simp only [NativeTimeoutPacketOf, family]
    exact ⟨src, origin, wire⟩
  | v6 _ _ family run =>
    refine (made_v6_timed_out laws reads run).mono ?_
    intro packet typed
    simpa only [NativeTimeoutPacketOf, family] using typed

/-- Evidence of the new packet from the exact expired slot, after the
family writer and native free returned. -/
def NativeTimeoutAppendAt (before after : StackIp R MB) (at_ : Usize) (now : U64)
    (frames : List StackBoundary.Frame) (packet : StackBoundary.Frame) : Prop :=
  ∃ clock moved slot,
    layer.call_time now = ok clock ∧
    (if clock > before.host.now then ok clock else ok before.host.now) = ok moved ∧
    reasm.Reassembly.slot (ipMem R MB) before.reasm at_ = ok slot ∧
    NativeOwedTimeoutWriter before after at_ clock moved slot ∧
    Owes (ipMem R MB) after.host.icmp (frames ++ [packet]) ∧
    (ipAdmissionView { before.host with now := moved }).recheckBoth moved packet = some packet ∧
    NativeTimeoutPacketOf slot (ipAdmissionView { before.host with now := moved }) packet

/-- Exact physical FIFO effect of one literal end-slot call. When it
appends, the same returned slot and writer witness the new frame's origin. -/
theorem NativeOwedEndSlot.append {before after : StackIp R MB} {at_ : Usize} {now : U64}
    (slotRun : NativeOwedEndSlot before after at_ now) (laws : MemLaws (ipMem R MB))
    (fits4 : before.host.v4_len.val ≤ 4) (fits6 : before.host.v6_len.val ≤ 4)
    (countBound : before.host.icmp.count.val + before.host.icmp.count.val ≤ Usize.max)
    {frames : List StackBoundary.Frame} (owed : Owes (ipMem R MB) before.host.icmp frames) :
    after.host.icmp.count = before.host.icmp.count ∧
    after.host.v4_len.val ≤ 4 ∧ after.host.v6_len.val ≤ 4 ∧
    (Owes (ipMem R MB) after.host.icmp frames ∨
      ∃ packet, NativeTimeoutAppendAt before after at_ now frames packet) := by
  obtain ⟨clock, moved, slot, time, pick, read, writer, _, _⟩ := slotRun
  have admitted := writer.admission read laws fits4 fits6
  obtain ⟨len, outcome⟩ := admitted.ring countBound frames owed
  obtain ⟨left4, left6⟩ := timeout_reads_fits admitted.reads
  refine ⟨len, left4, left6, outcome.imp_right ?_⟩
  rintro ⟨packet, next, checked, kind⟩
  exact ⟨packet, clock, moved, slot, time, pick, read, writer, next, checked, kind⟩

/-- The appended packets are in the order of the actual native scan.
A skipped or suppressed slot contributes no packet. Each appending stage
retains its own writer, original slot, and admission evidence. -/
inductive NativeOwedExpiryAppends (clock : U64) :
    {at_ : Usize} → {before after : StackIp R MB} →
      NativeOwedExpireSlots clock at_ before after →
      List StackBoundary.Frame → List StackBoundary.Frame → Prop
  | done {at_ : Usize} {s : StackIp R MB} {finished : ¬ at_ < s.reasm.count} {frames} :
      NativeOwedExpiryAppends clock (NativeOwedExpireSlots.done finished) frames []
  | live {at_ next : Usize} {before after : StackIp R MB}
      {within check advance} {rest : NativeOwedExpireSlots clock next before after}
      {frames added}
      (tail : NativeOwedExpiryAppends clock rest frames added) :
      NativeOwedExpiryAppends clock (.live (at_ := at_) within check advance rest) frames added
  | suppressed {at_ next : Usize} {before middle after : StackIp R MB}
      {within check endSlot writer advance} {rest : NativeOwedExpireSlots clock next middle after}
      {frames added}
      (same : Owes (ipMem R MB) middle.host.icmp frames)
      (tail : NativeOwedExpiryAppends clock rest frames added) :
      NativeOwedExpiryAppends clock (.expired (at_ := at_) (before := before)
        within check endSlot writer advance rest) frames added
  | appended {at_ next : Usize} {before middle after : StackIp R MB}
      {within check endSlot writer advance} {rest : NativeOwedExpireSlots clock next middle after}
      {frames added packet}
      (newPacket : NativeTimeoutAppendAt before middle at_ clock frames packet)
      (tail : NativeOwedExpiryAppends clock rest (frames ++ [packet]) added) :
      NativeOwedExpiryAppends clock (.expired within check endSlot writer advance rest)
        frames (packet :: added)

/-- Fold the physical queue through the very same native expiry scan.
Neither expiry nor suppressed timeout writers reorder the prefix. -/
theorem NativeOwedExpireSlots.appends {clock : U64} {at_ : Usize} {before after : StackIp R MB}
    (scan : NativeOwedExpireSlots clock at_ before after) (laws : MemLaws (ipMem R MB))
    (fits4 : before.host.v4_len.val ≤ 4) (fits6 : before.host.v6_len.val ≤ 4)
    (countBound : before.host.icmp.count.val + before.host.icmp.count.val ≤ Usize.max)
    {frames : List StackBoundary.Frame} (owed : Owes (ipMem R MB) before.host.icmp frames) :
    ∃ added, NativeOwedExpiryAppends clock scan frames added ∧
      Owes (ipMem R MB) after.host.icmp (frames ++ added) ∧
      after.host.icmp.count = before.host.icmp.count ∧
      after.host.v4_len.val ≤ 4 ∧ after.host.v6_len.val ≤ 4 := by
  induction scan generalizing frames with
  | done finished =>
    exact ⟨[], .done (finished := finished), by simpa only [List.append_nil] using owed, rfl, fits4, fits6⟩
  | live within check advance _ ih =>
    obtain ⟨added, ran, next, len, left4, left6⟩ := ih fits4 fits6 countBound owed
    exact ⟨added, .live (within := within) (check := check) (advance := advance) ran,
      next, len, left4, left6⟩
  | expired within check endSlot writer advance _ ih =>
    obtain ⟨count, mid4, mid6, outcome⟩ := writer.append laws fits4 fits6 countBound owed
    have midBound := congrArg UScalar.val count
    rcases outcome with same | ⟨packet, appended⟩
    · obtain ⟨added, ran, next, len, left4, left6⟩ :=
        ih mid4 mid6 (by simpa only [midBound] using countBound) same
      exact ⟨added, .suppressed (within := within) (check := check) (endSlot := endSlot)
        (writer := writer) (advance := advance) same ran, next, len.trans count, left4, left6⟩
    · have birth := appended
      obtain ⟨_, _, _, _, _, _, _, midOwed, _, _⟩ := birth
      obtain ⟨added, ran, next, len, left4, left6⟩ :=
        ih mid4 mid6 (by simpa only [midBound] using countBound) midOwed
      exact ⟨packet :: added, .appended (within := within) (check := check) (endSlot := endSlot)
        (writer := writer) (advance := advance) appended ran,
        by simpa only [List.append_assoc, List.singleton_append] using next,
        len.trans count, left4, left6⟩

#print axioms NativeOwedTimeoutWriter.admission
#print axioms NativeOwedEndSlot.append
#print axioms NativeOwedExpireSlots.appends

end StackGlue.Poll
