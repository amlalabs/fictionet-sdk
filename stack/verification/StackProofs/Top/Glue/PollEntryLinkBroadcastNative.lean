import StackProofs.Top.Glue.PollEntryRoutesSpec
import LinkLayer.Effect.Address4
import LinkLayer.Effect.Advance
import LinkLayer.Inv.State.Ring
import LinkLayer.Top.Broadcasts

/-! # Pure native Link address4 and IPv4 broadcast laws (Lane 10-Native)

Characterizes `Link.address4` and `Link.set_ipv4_broadcasts` at the unchanged
native Link clock (`s'.now = s.now`):
1. Exact field frames (`LinkRecord.Keeps`) and FIFO pending-report preservation
   (`linkPendingReports`). The list, the rows and the hint after `Link.set_ipv4_broadcasts` are
   the link's: `LinkLayer.Top.Broadcasts`.
2. A concrete broadcast change (`native_broadcast_change_witness`, matching `driven_bridges.rs`
   `set_ipv4_broadcasts_changes_what_the_link_sends`): a `false -> true` flip of `broadcast4`, a
   cached row forgotten and cut, and the pending reports in their order at an unchanged clock. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_link
open LinkLayerState LinkEffect

set_option autoImplicit false

namespace StackGlue.Poll

/-- Pending Link-to-IP upward reports in FIFO order from the 32-slot `owed_up` ring. -/
def linkPendingReports (s : StackDriven.LinkState) : List OwedUp :=
  ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val 32

/-- Active IPv4 directed broadcast prefix currently configured on `s`. -/
def linkLiveBroadcasts (s : StackDriven.LinkState) : List U32 :=
  s.ipv4_broadcasts.val.take s.broadcasts_len.val

/-- Advancing a native `LinkState` at its own current clock `s.now` is an exact no-op. -/
theorem link_advance_self_eq (s : StackDriven.LinkState) :
    Link.advance StackEffect.Tx.linkMem s s.now = ok s := by
  rw [advance_eq]
  have hnow : advancedNow s.now s.now = s.now := by
    apply UScalar.eq_of_val_eq
    rw [advancedNow_val, ← Machines.callNow_val]
    have hle : (Machines.callNow s.now).val ≤ s.now.val := by
      rw [Machines.callNow_val]; exact Nat.min_le_left _ _
    omega
  unfold advancedLink
  rw [hnow]

section Address4Frame

/-- Exact native field frame and unchanged-clock `Link.call` correspondence for
`Link.address4`: touches only `addresses`, `addresses_len`, and `arp_due`,
preserving `now`, broadcasts, neighbours, ND state, pending frames, and pending
Link-to-IP reports in exact FIFO order. -/
theorem link_address4_native_frame
    {s s' : StackDriven.LinkState} {rq : fictionet_interface_packets.Address4Request}
    (run : Link.address4 StackEffect.Tx.linkMem s rq = ok s') :
    LinkRecord.Keeps [.addresses, .addressesLen, .arpDue] s s' ∧
    s'.now = s.now ∧
    linkLiveBroadcasts s' = linkLiveBroadcasts s ∧
    linkPendingReports s' = linkPendingReports s ∧
    Link.call StackEffect.Tx.linkMem s s.now (.Address4 rq) = ok (.Done, s') := by
  have hk := address4_keeps_parts StackEffect.Tx.linkMem run
  have hnow : s'.now = s.now := hk .now (by decide)
  have hbc : s'.ipv4_broadcasts = s.ipv4_broadcasts := hk .ipv4Broadcasts (by decide)
  have hbl : s'.broadcasts_len = s.broadcasts_len := hk .broadcastsLen (by decide)
  have hou : s'.owed_up = s.owed_up := hk .owedUp (by decide)
  have hos : s'.owed_up_start = s.owed_up_start := hk .owedUpStart (by decide)
  have hol : s'.owed_up_len = s.owed_up_len := hk .owedUpLen (by decide)
  have hcall : Link.call StackEffect.Tx.linkMem s s.now (.Address4 rq) = ok (.Done, s') :=
    (link_address4_matches_link_call_when_clock_le (now := s.now) (by
      rw [Machines.callNow_val]; exact Nat.min_le_left _ _)).mpr run
  exact ⟨hk, hnow, by simp [linkLiveBroadcasts, hbc, hbl],
    by simp [linkPendingReports, hou, hos, hol], hcall⟩

end Address4Frame

section SetIpv4BroadcastsNative

/-- Exact native field frame of `Link.set_ipv4_broadcasts`: touches only
`ipv4_broadcasts`, `broadcasts_len`, `neighbours`, `neighbours_used`,
`neighbour_hint`, and `arp_due`, leaving `now`, addresses, ND state, pending
frames, and pending Link-to-IP reports literally unchanged. -/
theorem link_set_ipv4_broadcasts_keeps_parts
    {s s' : StackDriven.LinkState} {bs : Slice U32}
    (run : Link.set_ipv4_broadcasts StackEffect.Tx.linkMem s bs = ok s') :
    LinkRecord.Keeps
      [.ipv4Broadcasts, .broadcastsLen, .neighbours, .neighboursUsed, .neighbourHint, .arpDue] s s' ∧
    s'.now = s.now ∧
    linkPendingReports s' = linkPendingReports s := by
  have hAll : LinkRecord.Keeps
      [.ipv4Broadcasts, .broadcastsLen, .neighbours, .neighboursUsed, .neighbourHint, .arpDue] s s' := by
    intro p hp
    rw [LinkLayerTop.set_ipv4_broadcasts_frame run]
    cases p <;> simp at hp ⊢ <;> rfl
  have hnow : s'.now = s.now := hAll .now (by decide)
  have hou : s'.owed_up = s.owed_up := hAll .owedUp (by decide)
  have hos : s'.owed_up_start = s.owed_up_start := hAll .owedUpStart (by decide)
  have hol : s'.owed_up_len = s.owed_up_len := hAll .owedUpLen (by decide)
  exact ⟨hAll, hnow, by simp [linkPendingReports, hou, hos, hol]⟩

end SetIpv4BroadcastsNative

section ConcreteBroadcastChange

/-- Concrete directed IPv4 broadcast address (`10.0.0.255`): non-`U32.MAX`, low
two bits `= 3` (`0x0a0000ff &&& 3 = 3`). -/
def concreteDirectedBroadcast : U32 := 0x0a0000ff#u32

/-- First native-changing broadcast witness (matching `driven_bridges.rs`
`set_ipv4_broadcasts_changes_what_the_link_sends`): on any `LinkState` with
`broadcasts_capacity = 4`, `broadcasts_len = 0`, and `neighbours_used ≤ 8`,
`Link.set_ipv4_broadcasts` with `[10.0.0.255]` flips `broadcast4` strictly from
`false` to `true` at unchanged `now`, preserves `linkPendingReports` verbatim,
and clears + trims a cached neighbour at `10.0.0.255` whose last ARP request is a second old. -/
theorem native_broadcast_change_witness
    (s : StackDriven.LinkState)
    (hCap : s.broadcasts_capacity = 4#usize) (hLen0 : s.broadcasts_len = 0#usize)
    (hNbLe : s.neighbours_used.val ≤ 8) :
    let dir : U32 := concreteDirectedBroadcast
    let bs : Slice U32 := (Array.make 1#usize [dir] rfl).to_slice
    Link.broadcast4 StackEffect.Tx.linkMem s dir = ok false ∧
    ∃ s', Link.set_ipv4_broadcasts StackEffect.Tx.linkMem s bs = ok s' ∧
      s'.now = s.now ∧
      s'.broadcasts_len = 1#usize ∧
      linkLiveBroadcasts s' = [dir] ∧
      Link.broadcast4 StackEffect.Tx.linkMem s' dir = ok true ∧
      linkPendingReports s' = linkPendingReports s ∧
      (s.neighbours_used = 1#usize →
        (s.neighbours.val[0]'(by rw [s.neighbours.property]; decide)).address = dir →
        (∀ t : U64, (s.neighbours.val[0]'(by rw [s.neighbours.property]; decide)).asked = .At t →
          t.val + 1000 ≤ s.now.val) →
        s'.neighbours.val[0]'(by rw [s'.neighbours.property]; decide) = NO_NEIGHBOUR ∧
        s'.neighbours_used = 0#usize) := by
  intro dir bs
  have hNotMax : dir ≠ core.num.U32.MAX := by decide
  have hLow3 : (dir &&& 3#u32) = 3#u32 := by decide
  have hBefore : Link.broadcast4 StackEffect.Tx.linkMem s dir = ok false := by
    have h0 := LinkStationSend.broadcast4_zero_capacity StackEffect.Tx.linkMem s s.ipv4_broadcasts.to_slice rfl
      (Or.inl (by rw [hLen0]; rfl)) dir
    simpa [hNotMax] using h0
  obtain ⟨s', hrun⟩ := LinkLayerTop.set_ipv4_broadcasts_returns s bs hNbLe
  obtain ⟨_, hnow, hrep⟩ := link_set_ipv4_broadcasts_keeps_parts hrun
  obtain ⟨hblen, htaken, _⟩ := LinkLayerTop.set_ipv4_broadcasts_list hrun
  have hLen1 : s'.broadcasts_len = 1#usize := by
    apply UScalar.eq_of_val_eq
    have hbsLen : bs.val.length = 1 := by simp [bs, Array.val_to_slice, Array.make]
    rw [hblen, hbsLen, hCap]; rfl
  have hLive1 : linkLiveBroadcasts s' = [dir] := by
    have h0 := htaken 0 (by rw [hLen1]; decide)
    have hbs0 : bs.val[0]? = some dir := by simp [bs, Array.val_to_slice, Array.make]
    rw [hbs0] at h0
    obtain ⟨hlt, h0⟩ := List.getElem?_eq_some_iff.mp h0
    unfold linkLiveBroadcasts
    rw [hLen1, show (1#usize : Usize).val = 0 + 1 from rfl, List.take_succ_eq_append_getElem hlt, h0]
    rfl
  have hAfter : Link.broadcast4 StackEffect.Tx.linkMem s' dir = ok true := by
    obtain ⟨r, hr, hiff⟩ := LinkStationSend.ok_of_spec
      (LinkStationSend.broadcast4_spec StackEffect.Tx.linkMem s' s'.ipv4_broadcasts.to_slice rfl dir)
    have hmem : dir ∈ s'.ipv4_broadcasts.to_slice.val.take s'.broadcasts_len.val := by
      have : s'.ipv4_broadcasts.to_slice.val.take s'.broadcasts_len.val = [dir] := by
        simpa [linkLiveBroadcasts, Array.val_to_slice] using hLive1
      rw [this]; exact List.mem_singleton_self _
    have ht : r = true := hiff.mpr (Or.inr ⟨hLow3, hmem⟩)
    rw [hr, ht]
  refine ⟨hBefore, s', hrun, hnow, hLen1, hLive1, hAfter, hrep, ?_⟩
  intro hUsed1 hAddr0 hLate
  have hOld := List.getElem?_eq_getElem (l := s.neighbours.val) (i := 0) (by rw [s.neighbours.property]; decide)
  have hNew := List.getElem?_eq_getElem (l := s'.neighbours.val) (i := 0) (by rw [s'.neighbours.property]; decide)
  obtain ⟨hStruck, _⟩ := LinkLayerTop.set_ipv4_broadcasts_row hrun 0 _ _ hOld hNew
  have hClr0 : s'.neighbours.val[0]'(by rw [s'.neighbours.property]; decide) = NO_NEIGHBOUR := by
    rcases hStruck (by rw [hUsed1]; decide) (by rw [hAddr0]; exact hAfter) with ⟨hGone, _⟩ | ⟨_, t, hAsked, hEarly⟩
    · exact hGone
    · exact absurd (hLate t hAsked) (Nat.not_le.mpr hEarly)
  refine ⟨hClr0, ?_⟩
  obtain ⟨hLe, _, hStop⟩ := LinkLayerTop.set_ipv4_broadcasts_used hrun
  rw [hUsed1] at hLe
  by_cases hOne : s'.neighbours_used.val = 0 + 1
  · rw [hClr0] at hNew
    rcases hStop 0 _ hOne hNew with h | h <;> exact absurd (by unfold NO_NEIGHBOUR; rfl) h
  · apply UScalar.eq_of_val_eq
    have h1 : (1#usize : Usize).val = 1 := rfl
    have h0 : (0#usize : Usize).val = 0 := rfl
    omega

end ConcreteBroadcastChange

#print axioms link_advance_self_eq
#print axioms link_address4_native_frame
#print axioms link_set_ipv4_broadcasts_keeps_parts
#print axioms native_broadcast_change_witness

end StackGlue.Poll
