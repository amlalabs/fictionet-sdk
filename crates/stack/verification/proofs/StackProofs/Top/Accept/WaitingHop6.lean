import StackProofs.Acceptance.HopOctets
import StackProofs.Top.Accept.IpRecord
import StackProofs.Top.Accept.LookupUnasked6
import StackProofs.Top.Accept.ReadsStored

/-! # Why Link waits for an IPv6 hop

In a stack at rest (`waiting_hop6`), an IPv6 next hop that Link waits for was asked for; or it may not be asked for yet;
or the host does not hold the source. The last is when Link has no IPv6 address assigned to ask from: then IP has none
(`source_unassigned6`), since an address that IP has as assigned is assigned at Link (`AssignedStand`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program} {r : Records}
  {d : Dial}

/-- IP has no IPv6 address when Link has no unicast one assigned. -/
private theorem source_unassigned6 (stood : Stood codeOffsets s n state m g r) (ethernet : s.medium = .Ethernet)
    (none_ : LinkNow s r fun q => ¬ ∃ b, q.state.nd.assignedUnicast b = true) (a : Std.Array U8 16#usize) :
    NotHeld s r (RfcFormIpReading.ipAddrOf (.V6 a)) := by
  have reached := stood.with_.reached
  have ⟨records, holds⟩ := And.intro stood.with_.records stood.with_.holds
  have medium := holds.medium.symm.trans ethernet
  obtain ⟨st, run, -⟩ := ip_controlled reached records holds
  refine ⟨st, run, Bool.eq_false_iff.mpr fun own => ?_⟩
  rw [records.ipLog] at run
  rw [ite_eq_left (by simp [RfcFormIpReading.ipAddrOf, RfcFormIpReading.ipWire]), holds.ip,
    show RfcFormIpReading.ipAddrOf (.V6 a) = _ from (IpLayerWire.u128_from_be_bytes_wire a).symm] at own
  have assigned := (stood.assigned medium).of_own6 reached (holds.ip ▸ IpLayerTop.runs_any_start run.runs) own
  obtain ⟨cs, runs, _, reads⟩ := reached.link_reads (reached.lower.medium.trans medium)
  have hno_any := (no_anycast_of_reached reached stood.link.noAnycast).own runs
  have has_u : ∃ b, cs.state.nd.assignedUnicast b = true := by
    have ha := (reads.assigned6 _).mpr assigned
    simp only [_root_.Link.Calls.NdState.assigned, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at ha
    obtain ⟨o, ho, -, hst⟩ := ha
    exact ⟨o.address, List.any_eq_true.mpr ⟨o, ho, by simp [hst, hno_any o ho]⟩⟩
  obtain ⟨_, runs, has⟩ := reached.linkNow holds stood.starts records (P := fun q => ∃ b, q.nd.assignedUnicast b = true)
    ⟨cs, runs, has_u⟩ fun _ _ => id
  obtain ⟨_, runs', none_⟩ := none_
  simp only [_root_.Link.Calls.NdState.assignedUnicast, ← (link_once stood runs runs').own_eq] at none_
  exact none_ has

/-- **An IPv6 hop that Link waits for** was asked for, or may not be asked for yet, or the source is not held. -/
theorem waiting_hop6 {t : Nat} {hop : List UInt8} (stood : Stood codeOffsets s n state m g r) (rest : AtRest state t)
    (family : isV6 d.source = isV6 d.remote.address) (goes : GoesTo s r t (d.path r) hop)
    (waits : LinkWaits s r hop) (six : hop.length ≠ 4) :
    (∃ sent ∈ g.sent, AsksFor s.medium sent.2 hop) ∨ NoRequestYet s r t hop ∨ NotHeld s r (d.path r).source := by
  obtain ⟨q, runs, asked | ⟨a, e, rfl, looks⟩⟩ := waits
  · obtain ⟨_, open_⟩ := unanswered_of_tries asked
    exact absurd (stood.installs.unanswered stood.with_.made.refused runs open_) six
  refine (looked_up6 stood (stood.lower rest) ⟨q, runs, e, looks⟩).imp_right (.imp_right fun ⟨ethernet, none_⟩ => ?_)
  cases source : d.source with
  | V6 b => rw [Dial.path, source]; exact source_unassigned6 stood ethernet none_ b
  | V4 =>
    cases remote : d.remote.address with
    | V6 => rw [source, remote] at family; cases family
    | V4 b =>
      have four : (RfcFormIpReading.ipAddrOf (.V4 b)).length = 4 := by simp [RfcFormIpReading.ipAddrOf]
      have path : (d.path r).ipv6 = false ∧ (d.path r).destination.length = 4 := by
        simp [Dial.path, pathOf, remote, four]
      exact absurd (goes_to_four goes path.1 path.2) six

end StackAccept
