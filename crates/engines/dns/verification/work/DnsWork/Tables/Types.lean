import DnsEngine.Lemmas.Responder.Lookup.Exact.Node
import DnsEngine.Lemmas.Responder.Lookup.Full.Asks

/-! # The TYPEs of the records that a server holds -/

open Aeneas Aeneas.Std fictionet_engine_dns
open DnsResponderRun DnsResponderStore

set_option autoImplicit false

namespace DnsWork

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X}

noncomputable def heldTypes (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) : Finset Nat :=
  ((recordRows MI s).map (·.kind.val)).toFinset

theorem type_held {z : HeldZone} (isZone : z ∈ (dataOf MI s).zones) {x : Dns.RR} (mem : x ∈ z.2.2) : x.type.val ∈ heldTypes MI s := by
  obtain ⟨_, _, rfl⟩ := DnsResponderLookupExact.mem_zones MI s isZone
  obtain ⟨row, isRow, isRR⟩ := List.mem_filterMap.mp (mem_held MI mem)
  rw [(rrOf_fields isRR).1, fin16_val]
  exact List.mem_toFinset.mpr (List.mem_map_of_mem isRow)

/-- Only a CNAME record or a DNAME record leads a lookup to another name. -/
theorem alias_held {z : HeldZone} (isZone : z ∈ (dataOf MI s).zones) {qn : Dns.Question} {n : Dns.Name} {x : Dns.RR}
    (is : DnsResponderFull.Followed qn z n x) : Dns.RRType.cname ∈ heldTypes MI s ∨ 39 ∈ heldTypes MI s := by
  cases is.said with
  | own mem => exact .inl (is.isCname ▸ type_held isZone mem)
  | wildcard mem _ _ _ copy =>
    have same := (congrArg (·.type.val) copy).symm.trans is.isCname
    have held := type_held isZone mem
    exact .inl (same ▸ held)
  | dname mem type => exact .inr (type ▸ type_held isZone mem)
  | synthesized mem made => exact .inr (made.1 ▸ type_held isZone mem)

end DnsWork
