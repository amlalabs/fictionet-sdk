import DnsEngine.Lemmas.Responder.Lookup.Full.Due
import DnsEngine.Lemmas.Responder.Lookup.Sets.Passes

/-! # A reply that is owed has each record that is demanded

A reply `full` has a copy of each record that the server puts in its own (`demandOf full`), so it has at least as many records (`Due.count`). -/

open fictionet_engine_dns
open DnsResponderLookupBuilt DnsResponderLookupNoDup

set_option autoImplicit false

namespace DnsResponderFull

/-- `owed` has a copy of the record `x`. -/
def CopyIn (owed : List Dns.RR) (x : Dns.RR) : Prop := ∃ y ∈ owed, Dns.SameRR y x

/-- The records that `full` has are demanded. -/
def demandOf (full : Dns.Message) : Demand where
  before := []
  answer := CopyIn full.answer
  authority := CopyIn full.authority
  additional _ := CopyIn (full.answer ++ full.additionalRRs)
  tried := True

/-- Records that are all different, and all in `owed`, are no more than `owed` has. -/
theorem copies_le {said owed : List Dns.RR} (once : ND said) (copies : ∀ x ∈ said, CopyIn owed x) : said.length ≤ owed.length := by
  cases said with
  | nil => exact Nat.zero_le _
  | cons first rest =>
    have : Nonempty Dns.RR := ⟨first⟩
    choose! copy mem same using copies
    rw [← List.length_map (f := copy)]
    refine (List.Nodup.subperm ?_ fun y is => ?_).length_le
    · refine List.pairwise_map.mpr (once.imp_of_mem fun a b differ is => differ ?_)
      exact DnsResponderLookupSets.sameRR_trans (DnsResponderLookupSets.sameRR_symm (same _ a)) (is ▸ same _ b)
    · obtain ⟨x, isSaid, rfl⟩ := List.mem_map.mp is
      exact mem x isSaid

/-- `full` has no fewer records than the reply so far, the OPT record left out. -/
theorem Due.count {full : Dns.Message} {L : Secs} (due : Due (demandOf full) L) :
    L.all.length ≤ (full.answer ++ full.authority ++ full.additionalRRs).length := by
  have beside := copies_le due.once (owed := full.answer ++ full.additionalRRs) fun x mem => by
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨y, isThere, same⟩ := due.answer x mem
      exact ⟨y, List.mem_append_left _ isThere, same⟩
    · exact due.additional x mem
  have authority := copies_le due.onceAuthority due.authority
  simp only [Secs.all, List.length_append] at beside authority ⊢
  omega

/-- Two copies of a record ask for the addresses of the same name. -/
theorem target_copy {a b : Dns.RR} (same : Dns.SameRR a b) {n : Dns.Name} {six : Bool} (asks : Dns.additionalTarget b = some (n, six)) :
    ∃ n', Dns.additionalTarget a = some (n', six) ∧ Dns.Name.Equiv n' n := by
  obtain ⟨⟨-, -, type, -⟩, data⟩ := same
  unfold Dns.additionalTarget at asks ⊢
  rw [type]
  cases left : a.rdata <;> cases right : b.rdata <;> rw [left, right] at data <;> rw [right] at asks <;>
    simp_all [Dns.RData.canon, Dns.Name.Equiv]

theorem demandOf_addresses {full : Dns.Message} {use : Dns.RR → Prop} (addresses : Dns.AdditionalAddresses use full) :
    (demandOf full).Addresses use := by
  intro records asked x mem host six asks y usable owner cls type
  obtain ⟨x', isFull, same⟩ : CopyIn (full.answer ++ full.authority) x :=
    (asked x mem).elim (fun ⟨y, isThere, same⟩ => ⟨y, List.mem_append_left _ isThere, same⟩)
      fun ⟨y, isThere, same⟩ => ⟨y, List.mem_append_right _ isThere, same⟩
  obtain ⟨host', asks', named⟩ := target_copy same asks
  exact addresses x' isFull host' six asks' y usable (DnsResponderStore.eqv_trans owner (DnsResponderStore.eqv_symm named))
    (cls.trans same.1.2.1.symm) type

end DnsResponderFull
