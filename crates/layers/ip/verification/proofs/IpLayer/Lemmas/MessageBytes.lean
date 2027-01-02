import IpLayer.Lemmas.Wire
import RfcFormIpCalls.Memory

/-! # The memory of the messages' octets: how many there are, and the requests it refused

`size` and `refused` are of the memory alone, so what a loop over the queue leaves of them is one fact, `Written`,
and so is what a call of the host leaves (`Later`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
open Ip.Calls (refused)

set_option autoImplicit false

namespace IpLayerWire

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

open scoped Classical in
/-- How many octets there are for the messages. -/
noncomputable def size (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (bytes : Mb) : Nat :=
  if read : ∃ s, mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref bytes = ok s then read.choose.length else 0

/-- From `before` to `after` octets were written in place: there are as many, and no request was made. -/
structure Written (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (before after : Mb) : Prop where
  size : size mem after = size mem before
  refused : Ip.Calls.Recorded mem → refused mem after = refused mem before

variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {bytes bytes' : Mb} {s s' : Slice U8}

theorem size_eq (read : mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref bytes = ok s) : size mem bytes = s.length := by
  have some_ : ∃ s, mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref bytes = ok s := ⟨s, read⟩
  rw [size, dite_eq_left some_, Library.ok_inj (some_.choose_spec.symm.trans read)]

theorem Written.rfl : Written mem bytes bytes := ⟨Eq.refl _, fun _ => Eq.refl _⟩

theorem Written.trans {bytes₂ : Mb} (first : Written mem bytes bytes') (then_ : Written mem bytes' bytes₂) : Written mem bytes bytes₂ :=
  ⟨then_.size.trans first.size, fun recorded => (then_.refused recorded).trans (first.refused recorded)⟩

/-- From `before` to `after` the memory refused the requests `no`, in this order. There are no fewer octets. -/
structure Later (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (no : List Machines.Storage.Refusal) (before after : Mb) :
    Prop where
  size : size mem before ≤ size mem after
  refused : Ip.Calls.Recorded mem → refused mem after = refused mem before ++ no

theorem Later.trans {bytes₂ : Mb} {no no₂ : List Machines.Storage.Refusal} (first : Later mem no bytes bytes')
    (then_ : Later mem no₂ bytes' bytes₂) : Later mem (no ++ no₂) bytes bytes₂ :=
  ⟨first.size.trans then_.size, fun recorded => by rw [then_.refused recorded, first.refused recorded, List.append_assoc]⟩

theorem Written.later (written : Written mem bytes bytes') : Later mem [] bytes bytes' :=
  ⟨written.size.ge, fun recorded => by rw [written.refused recorded, List.append_nil]⟩

theorem Written.length (written : Written mem bytes bytes')
    (read : mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref bytes = ok s)
    (read' : mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref bytes' = ok s') : s'.length = s.length := by
  rw [← size_eq read, ← size_eq read', written.size]

/-- The octets are lent to be written. -/
theorem MemLaws.write (laws : MemLaws mem) (read : mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref bytes = ok s) :
    ∃ back, mem.coreconvertAsMutSelf_MessageBytesSliceU8Inst.as_mut bytes = ok (s, back) ∧ ∀ s' : Slice U8,
      s'.length = s.length → mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref (back s') = ok s' ∧ Written mem bytes (back s') := by
  obtain ⟨back, lent, reads⟩ := laws.mutB bytes s read
  refine ⟨back, lent, fun s' length => ⟨reads s' length, by rw [size_eq (reads s' length), size_eq read, length], fun recorded => ?_⟩⟩
  obtain ⟨whether, grows, -⟩ := laws.growsB
  cases whether with
  | false => rw [refused, refused, Machines.Storage.NeverGrows.refusals grows, Machines.Storage.NeverGrows.refusals grows]
  | true =>
    rw [refused, refused, grows]
    exact (Machines.Storage.refusals_records (recorded grows)).written lent s' length

/-- A request where there are fewer is answered whole, or refused, and a record has that. -/
theorem MemLaws.more (laws : MemLaws mem) (grows : mem.MESSAGE_BYTES_GROW = ok true)
    (read : mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref bytes = ok s) {len : Usize} (few : s.length < len.val) :
    ∃ bytes' s', mem.more_message_bytes bytes len = ok bytes' ∧
      mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref bytes' = ok s' ∧ s.val <+: s'.val ∧
      (len.val ≤ size mem bytes' ∧ Later mem [] bytes bytes' ∨
        size mem bytes' = size mem bytes ∧ Later mem [⟨s.length, len.val⟩] bytes bytes') := by
  obtain ⟨whether, grows', answers⟩ := laws.growsB
  cases Library.ok_inj (grows.symm.trans grows')
  obtain ⟨bytes', s', run, read', answer⟩ := answers rfl bytes len s read few
  have record (recorded : Ip.Calls.Recorded mem) : refused mem bytes' =
      refused mem bytes ++ if len.val ≤ s'.length then [] else [⟨s.length, len.val⟩] := by
    rw [refused, refused, grows]
    exact (Machines.Storage.refusals_records (recorded grows)).asked read few run read'
  have first : s.val <+: s'.val := by rcases answer with ⟨-, first⟩ | rfl; exacts [first, List.prefix_rfl]
  have longer : size mem bytes ≤ size mem bytes' := by rw [size_eq read, size_eq read']; exact first.length_le
  refine ⟨bytes', s', run, read', first, ?_⟩
  by_cases enough : len.val ≤ s'.length
  · exact .inl ⟨(size_eq read').symm ▸ enough, longer, fun recorded => (record recorded).trans (by rw [ite_eq_left enough])⟩
  · obtain rfl := answer.resolve_left fun whole => enough whole.1
    exact .inr ⟨(size_eq read').trans (size_eq read).symm, longer,
      fun recorded => (record recorded).trans (by rw [ite_eq_right enough])⟩

end IpLayerWire
