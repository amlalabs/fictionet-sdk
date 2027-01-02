import RfcFormIpCalls.Memory

/-! # A message is lost only on a refusal: what `ip_meets_rfc_with_acquisition` says of a memory that grows

The theorem holds for every lawful memory of the ICMP messages' octets (`Machines.Storage.GrowsLawful`). On one that never grows its
rules are those of a host that loses no message (`RfcFormIpReading.ipHostsOf_never_grows`, `Ip.Calls.LossesRefused.none`). On one
that may grow and keeps a record of what it refuses a host may lose a message for each request refused, and
`Ip.Calls.LossesRefused` refuses these wrong hosts:

* `drops_without_asking`: one that drops a message though its memory refused nothing since;
* `drops_two_on_one_refusal`: one that drops two messages on one refusal. -/

open Aeneas Aeneas.Std
open fictionet_layer_ip Ip.Calls
open FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerAcceptance

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 H : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (recorded : Recorded mem)
  {s₀ s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {Rel : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → List Ev → H → Prop}
  {l es : List Ev} {h h' : H}
include recorded

/-- What was lost since `s` is what the memory refused since `s`. -/
theorem lost_since (losses : LossesRefused mem s₀ Rel) (before : Rel s l h) (after : Rel s' (l ++ es) h') :
    refused mem s'.host.icmp.bytes = refused mem s.host.icmp.bytes ++ es.filterMap Ev.refusal := by
  rw [losses recorded _ _ _ after, losses recorded _ _ _ before, List.filterMap_append, List.append_assoc]

theorem drops_without_asking (losses : LossesRefused mem s₀ Rel) (before : Rel s l h) (after : Rel s' (l ++ es) h') {lost : Lost}
    {no : Machines.Storage.Refusal} (drops : .refused lost no ∈ es) :
    refused mem s'.host.icmp.bytes ≠ refused mem s.host.icmp.bytes := by
  intro same
  have there : no ∈ es.filterMap Ev.refusal := List.mem_filterMap.mpr ⟨_, drops, rfl⟩
  rw [List.append_right_eq_self.mp ((lost_since recorded losses before after).symm.trans same)] at there
  exact List.not_mem_nil there

theorem drops_two_on_one_refusal (losses : LossesRefused mem s₀ Rel) (before : Rel s l h) (after : Rel s' (l ++ es) h')
    {no : Machines.Storage.Refusal} (two : (es.filterMap Ev.refusal).length = 2) :
    refused mem s'.host.icmp.bytes ≠ refused mem s.host.icmp.bytes ++ [no] := by
  intro one
  rw [← List.append_cancel_left (one.symm.trans (lost_since recorded losses before after))] at two
  cases two

end IpLayerAcceptance
