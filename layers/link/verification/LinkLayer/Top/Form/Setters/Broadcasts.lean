import LinkLayer.Effect.Address4
import LinkLayer.Lemmas.ResCap.Preserve
import LinkLayer.Top.Broadcasts
import LinkLayer.Top.Form.Setters.Address4

/-! # What `Link.address4` and `Link.set_ipv4_broadcasts` change

`set_ipv4_broadcasts` writes the list and clears the ARP rows of its addresses. Both keep the clock and the
reports owed to IP. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_link
open LinkLayerState LinkEffect

set_option autoImplicit false

namespace LinkLayerForm

/-- Pending Link-to-IP upward reports in FIFO order from the 32-slot `owed_up` ring. -/
def linkPendingReports (s : ArrayLink) : List OwedUp :=
  ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val 32

/-- Active IPv4 directed broadcast prefix currently configured on `s`. -/
def linkLiveBroadcasts (s : ArrayLink) : List U32 :=
  s.ipv4_broadcasts.val.take s.broadcasts_len.val

section Address4Frame

/-- Exact native field frame and unchanged-clock `Link.call` correspondence for
`Link.address4`: touches only `addresses`, `addresses_len`, `arp_due`, and the
frames owed, preserving `now`, broadcasts, neighbours, ND state, and pending
Link-to-IP reports in exact FIFO order. -/
theorem link_address4_native_frame
    {s s' : ArrayLink} {rq : fictionet_interface_packets.Address4Request}
    (run : Link.address4 Mem s rq = ok s') :
    LinkRecord.Keeps [.addresses, .addressesLen, .arpDue, .owed, .owedStart, .owedLen] s s' ∧
    s'.now = s.now ∧
    linkLiveBroadcasts s' = linkLiveBroadcasts s ∧
    linkPendingReports s' = linkPendingReports s ∧
    Link.call Mem s s.now (.Address4 rq) = ok (.Done, s') := by
  have hk := address4_keeps_parts Mem run
  have hnow : s'.now = s.now := hk .now (by decide)
  have hbc : s'.ipv4_broadcasts = s.ipv4_broadcasts := hk .ipv4Broadcasts (by decide)
  have hbl : s'.broadcasts_len = s.broadcasts_len := hk .broadcastsLen (by decide)
  have hou : s'.owed_up = s.owed_up := hk .owedUp (by decide)
  have hos : s'.owed_up_start = s.owed_up_start := hk .owedUpStart (by decide)
  have hol : s'.owed_up_len = s.owed_up_len := hk .owedUpLen (by decide)
  have hcall : Link.call Mem s s.now (.Address4 rq) = ok (.Done, s') :=
    (link_address4_matches_link_call_when_clock_le (now := s.now) (by
      rw [Machines.callNow_val]; exact Nat.min_le_left _ _)).mpr run
  exact ⟨hk, hnow, by simp [linkLiveBroadcasts, hbc, hbl],
    by simp [linkPendingReports, hou, hos, hol], hcall⟩

end Address4Frame

/-- `Link.set_ipv4_broadcasts` keeps every field but the broadcast list, the ARP table and the
time of its next step: the clock and the pending Link-to-IP reports too. -/
theorem link_set_ipv4_broadcasts_keeps_parts {s s' : ArrayLink} {bs : Slice U32}
    (run : Link.set_ipv4_broadcasts Mem s bs = ok s') :
    LinkRecord.Keeps
      [.ipv4Broadcasts, .broadcastsLen, .neighbours, .neighboursUsed, .neighbourHint, .arpDue] s s' ∧
    s'.now = s.now ∧
    linkPendingReports s' = linkPendingReports s := by
  have keeps : LinkRecord.Keeps
      [.ipv4Broadcasts, .broadcastsLen, .neighbours, .neighboursUsed, .neighbourHint, .arpDue] s s' := by
    intro part other
    rw [LinkLayerTop.set_ipv4_broadcasts_frame run]
    cases part <;> simp at other ⊢ <;> rfl
  have up : s'.owed_up = s.owed_up := keeps .owedUp (by decide)
  have start : s'.owed_up_start = s.owed_up_start := keeps .owedUpStart (by decide)
  have len : s'.owed_up_len = s.owed_up_len := keeps .owedUpLen (by decide)
  exact ⟨keeps, keeps .now (by decide), by simp [linkPendingReports, up, start, len]⟩

end LinkLayerForm
