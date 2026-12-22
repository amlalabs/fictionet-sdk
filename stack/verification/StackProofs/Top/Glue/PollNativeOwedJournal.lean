import StackProofs.Top.Glue.PollNativeConfigureOwedOrigins
import StackProofs.Top.Glue.PollNativeIpAdmissionMade
import StackProofs.Top.Glue.PollNativeOwedHeadCallbacks

/-! Original birth ordinals across native owed-frame updates and callbacks. -/

open Aeneas Aeneas.Std fictionet_core fictionet_interface_datagrams fictionet_interface_packets
open fictionet_layer_ip IpLayerQueue IpLayerWire
open StackEffect.Tx (ipMem)
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The caller's writer kind and the contemporaneous native clock and frame. -/
structure NativeOwedBirth (Kind : Type) where
  kind : Kind
  atClock : U64
  packet : StackBoundary.Frame

inductive NativeOwedCallback where
  | emitted
  | unsent (why : SendRefusal)

def nativeOwedBirthWires {Kind : Type} (births : List (NativeOwedBirth Kind)) :
    List (Nat × List UInt8 × Nat) :=
  births.zipIdx |>.map fun (birth, id) => owedOccurrenceWire (id, birth.packet)

/-- Physical queue occurrences and callbacks refer to the same ordered
archive. The archive retains births whose packets were discarded by a recheck. -/
structure NativeOwedJournal (Kind : Type) where
  births : List (NativeOwedBirth Kind)
  consumed : List (NativeOwedCallback × (Nat × StackBoundary.Frame))
  pending : List (Nat × StackBoundary.Frame)
  ordered : ((consumed.map Prod.snd ++ pending).map owedOccurrenceWire).Sublist (nativeOwedBirthWires births)

namespace NativeOwedJournal

variable {Kind : Type}

def At (history : NativeOwedJournal Kind) (s : StackEffect.StackIp R MB) : Prop :=
  Owes (ipMem R MB) s.host.icmp (history.pending.map Prod.snd)

theorem initial {s : StackEffect.StackIp R MB} (owed : Owes (ipMem R MB) s.host.icmp []) :
    ∃ history : NativeOwedJournal Kind, history.At s ∧
      history.births = [] ∧ history.consumed = [] ∧ history.pending = [] :=
  ⟨⟨[], [], [], .slnil⟩, owed, rfl, rfl, rfl⟩

theorem distinct (history : NativeOwedJournal Kind) :
    ((history.consumed.map Prod.snd ++ history.pending).map Prod.fst).Nodup := by
  have indices := history.ordered.map Prod.fst
  have everyBirth : (nativeOwedBirthWires history.births).map Prod.fst =
      List.range' 0 history.births.length := by
    simpa only [nativeOwedBirthWires, List.map_map, owedOccurrenceWire, Function.comp_def] using
      List.zipIdx_map_snd (l := history.births) (i := 0)
  rw [everyBirth] at indices
  have selected : ((history.consumed.map Prod.snd ++ history.pending).map Prod.fst).Sublist
      (List.range' 0 history.births.length) := by
    simpa only [List.map_map, owedOccurrenceWire, Function.comp_def] using indices
  exact selected.nodup (List.nodup_range' 1)

theorem pending_distinct (history : NativeOwedJournal Kind) :
    (history.pending.map Prod.fst).Nodup := by
  have all := history.distinct
  rw [List.map_append] at all
  exact all.sublist (List.sublist_append_right _ _)

theorem original_birth (history : NativeOwedJournal Kind) {entry : Nat × StackBoundary.Frame}
    (selected : entry ∈ history.consumed.map Prod.snd ++ history.pending) :
    ∃ birth, history.births[entry.1]? = some birth ∧
      birth.packet.bytes = entry.2.bytes ∧ birth.packet.tos = entry.2.tos := by
  have archived := history.ordered.subset (List.mem_map.mpr ⟨entry, selected, rfl⟩)
  obtain ⟨⟨birth, id⟩, indexed, same⟩ := List.mem_map.mp archived
  have idFound : id = entry.1 := congrArg Prod.fst same
  cases idFound
  exact ⟨birth, List.mem_zipIdx_iff_getElem?.mp indexed,
    congrArg (fun wire => wire.2.1) same, congrArg (fun wire => wire.2.2) same⟩

private theorem birthWires_snoc (births : List (NativeOwedBirth Kind)) (birth : NativeOwedBirth Kind) :
    nativeOwedBirthWires (births ++ [birth]) =
      nativeOwedBirthWires births ++ [owedOccurrenceWire (births.length, birth.packet)] := by
  simp only [nativeOwedBirthWires, List.zipIdx_append, Nat.zero_add, List.map_append]
  rfl

/-- A physical writer can append only one packet. A no-push run preserves the
whole journal; a birth uses the next archive index at the actual writer clock. -/
theorem of_writer (history : NativeOwedJournal Kind) (kind : Kind)
    {before after : StackEffect.StackIp R MB} {view : IpAdmissionView} {about : StackBoundary.Frame → Prop}
    (reached : history.At before)
    (countBound : before.host.icmp.count.val + before.host.icmp.count.val ≤ Usize.max)
    (writer : IpAdmissionMade (ipMem R MB) view about before.host after.host) :
    history.At after ∨
      ∃ packet, ∃ next : NativeOwedJournal Kind, next.At after ∧ about packet ∧
        view.recheckBoth before.host.now packet = some packet ∧
        next.births = history.births ++ [⟨kind, before.host.now, packet⟩] ∧
        next.consumed = history.consumed ∧
        next.pending = history.pending ++ [(history.births.length, packet)] := by
  rcases writer.named countBound history.pending reached history.births.length with same | ⟨packet, owed, keeps, aboutPacket⟩
  · exact Or.inl same
  · let birth : NativeOwedBirth Kind := ⟨kind, before.host.now, packet⟩
    have ordered : (List.map owedOccurrenceWire
        (history.consumed.map Prod.snd ++ (history.pending ++ [(history.births.length, packet)]))).Sublist (nativeOwedBirthWires (history.births ++ [birth])) := by
      rw [← List.append_assoc, List.map_append, birthWires_snoc]
      exact history.ordered.append (.refl _)
    exact Or.inr ⟨packet, ⟨history.births ++ [birth], history.consumed,
      history.pending ++ [(history.births.length, packet)], ordered⟩, owed, aboutPacket, keeps, rfl, rfl, rfl⟩

/-- Carry the journal over the exact returned survivor list supplied by the
native configure receipt. The caller retains its per-ID stage readback. -/
def withSurvivors (history : NativeOwedJournal Kind) (survivors : List (Nat × StackBoundary.Frame))
    (ordered : (survivors.map owedOccurrenceWire).Sublist (history.pending.map owedOccurrenceWire)) :
    NativeOwedJournal Kind :=
  ⟨history.births, history.consumed, survivors, by
    have previous := history.ordered
    simp only [List.map_append] at previous ⊢
    exact ((List.Sublist.refl _).append ordered).trans previous⟩

private def withCallback (history : NativeOwedJournal Kind) (callback : NativeOwedCallback)
    (entry : Nat × StackBoundary.Frame) (rest : List (Nat × StackBoundary.Frame))
    (selected : history.pending = entry :: rest) : NativeOwedJournal Kind :=
  ⟨history.births, history.consumed ++ [(callback, entry)], rest, by
    simpa only [List.map_append, List.map_singleton, List.append_assoc, List.singleton_append, selected] using
      history.ordered⟩

theorem of_emit (history : NativeOwedJournal Kind)
    {before after : StackEffect.StackIp R MB} {hd : layer.Header (Frame U32)}
    {buffer written : Slice U8} {now : U64}
    (reached : history.At before) (front : icmp.Icmp.front (ipMem R MB) before.host.icmp = .ok (some hd))
    (size : buffer.length = hd.len.val)
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit
      (ipMem R MB) before now buffer = .ok (after, written)) :
    ∃ id packet rest, ∃ next : NativeOwedJournal Kind,
      NativeOwedHead history.pending hd id packet rest ∧ next.At after ∧
      written.length = packet.bytes.length ∧ wire written.val = packet.bytes ∧
      after.host.now.val = max before.host.now.val (min now.val (U64.max - 1)) ∧
      next.births = history.births ∧ next.pending = rest ∧
      next.consumed = history.consumed ++ [(.emitted, (id, packet))] := by
  obtain ⟨id, packet, rest, head, owed, len, wireRead, clock, _⟩ :=
    native_owed_emit_id history.pending reached history.pending_distinct front size ran
  exact ⟨id, packet, rest, history.withCallback .emitted (id, packet) rest head.selected,
    head, owed, len, wireRead, clock, rfl, rfl, rfl⟩

theorem of_unsent (history : NativeOwedJournal Kind)
    {before after : StackEffect.StackIp R MB} {hd : layer.Header (Frame U32)}
    {now : U64} {why : SendRefusal}
    (reached : history.At before) (front : icmp.Icmp.front (ipMem R MB) before.host.icmp = .ok (some hd))
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent
      (ipMem R MB) before now why = .ok after) :
    ∃ id packet rest, ∃ next : NativeOwedJournal Kind,
      NativeOwedHead history.pending hd id packet rest ∧ next.At after ∧
      after = { before with host := { before.host with icmp := after.host.icmp } } ∧
      next.births = history.births ∧ next.pending = rest ∧
      next.consumed = history.consumed ++ [(.unsent why, (id, packet))] := by
  obtain ⟨id, packet, rest, head, owed, frame⟩ :=
    native_owed_unsent_id history.pending reached history.pending_distinct front ran
  exact ⟨id, packet, rest, history.withCallback (.unsent why) (id, packet) rest head.selected,
    head, owed, frame, rfl, rfl, rfl⟩

end NativeOwedJournal
end StackGlue.Poll
