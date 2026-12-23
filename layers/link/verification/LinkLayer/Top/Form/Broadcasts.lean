import RfcFormLinkCalls.Step

/-! # The directed broadcasts as the form filters by them

Which addresses are broadcasts, as a test, and the attempts the form drops for them. -/

open Aeneas Aeneas.Std

set_option autoImplicit false

namespace LinkLayerForm

/-- Decidable boolean equivalent of `_root_.Link.Station.Config.isIpv4Broadcast`. -/
def isIpv4BroadcastBool (sc : _root_.Link.Station.Config) (address : _root_.Link.Bytes) : Bool :=
  match address with
  | [_, _, _, last] =>
    address == [255, 255, 255, 255] || address == [169, 254, 255, 255] ||
      (last.toNat % 4 == 3 && sc.ipv4Broadcasts.contains address)
  | _ => false

theorem isIpv4BroadcastBool_eq_true_iff (sc : _root_.Link.Station.Config)
    (address : _root_.Link.Bytes) :
    isIpv4BroadcastBool sc address = true ↔ sc.isIpv4Broadcast address := by
  unfold isIpv4BroadcastBool _root_.Link.Station.Config.isIpv4Broadcast
  cases address with
  | nil => simp
  | cons a rest =>
    cases rest with
    | nil => simp
    | cons b rest =>
      cases rest with
      | nil => simp
      | cons d rest =>
        cases rest with
        | nil => simp
        | cons last tail =>
          cases tail with
          | nil =>
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_eq_mem,
              decide_eq_true_eq]
            constructor
            · rintro ((h | h) | ⟨hmod, hmem⟩)
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr ⟨a, b, d, last, rfl, hmod, hmem⟩)
            · rintro (h | h | ⟨a', b', d', last', heq, hmod, hmem⟩)
              · exact Or.inl (Or.inl h)
              · exact Or.inl (Or.inr h)
              · cases heq; exact Or.inr ⟨hmod, hmem⟩
          | cons _ _ => simp

/-- Drop the failed lookups and the attempts of a lookup in progress for the
addresses that are IPv4 broadcasts under `c'`: a broadcast is not resolved.
`asked` stays, for two reasons. The address may stop being a broadcast within the
second after a request for it went, and RFC 1122 section 2.3.2.1 allows one request
a second for one address. And the station did ask: an ARP packet from such an address
that the station takes is still an answer to it, which the station must add to its
table and may not decline (RFC 826, Packet Reception; `Arp.OptionalChecks.adds`). -/
def filterBroadcastArp (c' : _root_.Link.Calls.Config) (q : _root_.Link.Calls.State) :
    _root_.Link.Calls.State :=
  { q with
    arp :=
      { q.arp with
        unanswered := q.arp.unanswered.filter (fun p => !isIpv4BroadcastBool c'.station p.1) }
    failed4 := q.failed4.filter (fun p => !isIpv4BroadcastBool c'.station p.1) }

theorem filterBroadcastArp_eq_self {c' : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State}
    (hUnans : ∀ p ∈ q.arp.unanswered, ¬ c'.station.isIpv4Broadcast p.1)
    (hFail : ∀ p ∈ q.failed4, ¬ c'.station.isIpv4Broadcast p.1) :
    filterBroadcastArp c' q = q := by
  have hF : ∀ (xs : List (_root_.Link.Bytes × Nat)),
      (∀ p ∈ xs, ¬ c'.station.isIpv4Broadcast p.1) →
      xs.filter (fun p => !isIpv4BroadcastBool c'.station p.1) = xs := by
    intro xs hxs; rw [List.filter_eq_self]
    intro p hp
    cases hb : isIpv4BroadcastBool c'.station p.1
    · rfl
    · exact absurd ((isIpv4BroadcastBool_eq_true_iff _ _).mp hb) (hxs p hp)
  cases q with | mk arp addrs4 dups nd failed4 =>
    cases arp with | mk table owed asked clock unanswered =>
      simp only [filterBroadcastArp]
      rw [hF unanswered hUnans, hF failed4 hFail]

end LinkLayerForm
