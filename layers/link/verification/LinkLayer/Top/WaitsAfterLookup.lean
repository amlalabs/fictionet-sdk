import LinkLayer.Effect.Header
import LinkLayer.Inv.State.NewTick.Step
import LinkLayer.Lemmas.Arp.Held
import LinkLayer.Step.Arp.Resolve4
import LinkLayer.Top.OpenLookup
import LinkLayer.Top.Waits

/-! # A lookup waits until Link's ARP timer

`want_waits`: Link answers `Later` for an IPv4 hop and starts its lookup. If it then owes IP no notice,
nothing changes for the hop before Link's ARP timer, but by an ARP packet. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerTop

variable {a b : ArrayLink} {address : U32} {now : U64} {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State}

/-- A new round is refused only while Link owes IP a notice. -/
private theorem refused_owes (inv : StateInv c a q) {at_ p : Usize}
    (spot : Resolve4Spot Mem a now at_ 8#usize p) {rows : Slice Neighbour} {before : Neighbour}
    (asRef : Mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref a.neighbours = ok rows)
    (read : Slice.index_usize rows p = ok before) (settled : pendingAt at_ 8#usize before = false)
    (denied : Link.has_resolution_credit Mem a false = ok false) : 0 < a.owed_up_len.val := by
  rw [mem_nb_ref, ok.injEq] at asRef
  subst asRef
  obtain ⟨-, here⟩ := LinkLayerResCap.slice_index_ok_bounds a.neighbours p before read
  refine denied_resolution_has_upward_work (ipv6 := false) inv.owed_up_len_le
    (pending_arp_count_lt_of_available_slot (List.mem_of_getElem? here) ?_) denied
  cases spot with
  | own has _ =>
    unfold pendingAt at settled
    rw [ite_eq_right has] at settled
    unfold isPendingArp
    cases kept : before.kept <;> simp_all
  | fresh _ offered room =>
    obtain ⟨_, post⟩ := place_for_spec a now .Ours
    obtain rfl := Library.ok_inj (post.run.symm.trans offered)
    obtain ⟨m, there, free⟩ := post.found (by have := post.le; scalar_tac)
    obtain rfl := Option.some.inj (there.symm.trans here)
    unfold isPendingArp
    cases kept : m.kept <;> simp_all [givesWay]

/-- What a lookup of `address` leaves: it waits until Link's ARP timer. And unless its row is open, the timer
is past the clock or some open row is due for its next request, up to the end of the clock. -/
structure LookupWaits (link : ArrayLink) (address : U32) : Prop where
  addressed : 0 < link.addresses_len.val
  until_timer : ∀ t : U64, t.val < link.arp_due.val → Waits4 link address t
  timer : (∃ row ∈ link.neighbours.val, row.kept = .Unresolved ∧ row.address = address) ∨
    (link.now.val < U64.max - 1 → link.arp_due.val ≤ link.now.val →
      ∃ row ∈ link.neighbours.val, row.kept = .Unresolved ∧ whenReady row.asked 1000 ≤ link.now.val)

/-- No row gives its place to a lookup: at the clock each is kept, or it is open and due for its next request. -/
private theorem full_row (full : Link.place_for Mem a now .Ours = ok 8#usize) (before : now.val < U64.max)
    {n : Neighbour} (row : n ∈ a.neighbours.val) (gone : arpFreeAt a.unreachable_ms.val n ≤ now.val) :
    n.kept = .Unresolved ∧ whenReady n.asked 1000 ≤ now.val := by
  obtain ⟨_, post⟩ := place_for_spec a now .Ours
  obtain rfl := Library.ok_inj (post.run.symm.trans full)
  obtain ⟨-, used, peers, ours⟩ := post.none rfl n row
  have spaced (ready : whenReady n.asked 1000 ≤ now.val) : spacedNow n.asked now = true :=
    (spacedNow_iff _ _).mpr (by cases asked : n.asked <;> simp only [asked, whenReady] at ready ⊢; omega)
  unfold arpFreeAt at gone
  split at gone
  · exact ⟨‹_›, by omega⟩
  · exfalso
    split at gone
    · refine used ⟨‹_›, (le_max_right _ _).trans gone, ?_⟩
      have ready := (spacedNow_iff _ _).mp (spaced ((le_max_left _ _).trans gone))
      cases asked : n.asked <;> simp_all [retry_ms_eq]
    · have ready := spaced gone
      cases kept : n.kept <;> cases made : n.origin <;> simp_all [givesWay, sameOrigin]

/-- A lookup of an address that Link may ask for and does not hold, with no notice owed after it. -/
theorem resolve4_waits (inv : StateInv c a q) (ran : Link.resolve4 Mem a a.now address = ok b)
    (single : Link.arp_group4 Mem a address = ok false) (warm : Link.failed4 Mem a a.now address = ok false)
    (addressed : a.addresses_len ≠ 0#usize)
    (unheld : ∀ n ∈ a.neighbours.val, n.address = address → ¬ (n.kept = .Resolved ∧ a.now.val < n.until.val))
    (none_ : b.owed_up_len.val = 0) : LookupWaits b address := by
  obtain ⟨out, post⟩ := resolve4_spec inv address
  obtain rfl : b = out := Library.ok_inj (ran.symm.trans post.run)
  have able : 0 < b.addresses_len.val := by
    rw [show b.addresses_len = a.addresses_len from congrArg (·.addresses_len) post.frame]; scalar_tac
  have young : ∀ t : U64, t.val < b.arp_due.val → ∀ n ∈ b.neighbours.val, n.kept = .Unresolved →
      t.val < whenReady n.asked 1000 := fun t soon n row open_ => by
    have due := post.inv.arp_due_bound able n row open_ (post.inv.nb_arp_unresolved_wanted n row open_)
    exact (soon.trans_le due).trans_le (Nat.min_le_left _ _)
  obtain ⟨_, found⟩ := place_of_spec a address inv.nb_nodup inv.nb_used_bound inv.nb_hint_valid
  cases (resolve4_effect Mem a a.now address b).mp ran with
  | group group => exact absurd (Library.ok_inj (single.symm.trans group)) Bool.false_ne_true
  | failed _ failed => exact absurd (Library.ok_inj (warm.symm.trans failed)) Bool.false_ne_true
  | unaddressed _ _ unaddressed => exact absurd unaddressed addressed
  | held _ _ _ len place has held =>
    obtain rfl := Library.ok_inj ((neighbours_len_eq a).symm.trans len)
    obtain rfl := Library.ok_inj (found.run.symm.trans place)
    obtain ⟨n, here, -, named⟩ := found.found (by have := found.idx_le; scalar_tac)
    rw [held_eq_spec, here] at held
    exact absurd (by simpa using Library.ok_inj held) (unheld n (List.mem_of_getElem? here) named)
  | @full count at_ freed next s' _ _ _ len place lacks full freedAt nextArp ask =>
    obtain rfl := Library.ok_inj ((neighbours_len_eq a).symm.trans len)
    obtain rfl := Library.ok_inj (found.run.symm.trans place)
    subst lacks
    have keep := ask_at_keeps_parts Mem ask
    have rows : b.neighbours = a.neighbours := keep.neighbours
    have clock : b.now = a.now := keep.now
    obtain ⟨free, freedRun, least, first⟩ := freed_at_spec a
    obtain rfl : freed = free := Library.ok_inj (freedAt.symm.trans freedRun)
    obtain ⟨_, asked⟩ := ask_at_spec { a with arp_due := next } freed
    obtain rfl := Library.ok_inj (ask.symm.trans asked.run)
    have due : b.arp_due.val = min (activeAt freed.val) next.val := asked.due_eq
    refine ⟨able, fun t soon => .inr fun n row => ⟨fun used => ?_, ?_⟩, .inr fun before reached => ?_⟩
    · obtain ⟨j, inside, here⟩ := List.getElem_of_mem (rows ▸ row)
      exact found.none_before j (by rw [nb_len_8] at inside; exact inside) n
        (List.getElem?_eq_some_iff.mpr ⟨inside, here⟩) used
    · by_cases open_ : n.kept = .Unresolved
      · exact .inl (young t soon n row open_)
      · have free := least n (rows ▸ row)
        rw [arpFreeAt, ite_eq_right open_] at free
        unfold activeAt at due
        split at free
        · exact (lt_max_iff.mp (show t.val < _ by omega)).imp id fun held => ⟨‹_›, held⟩
        · exact .inl (by omega)
    · rw [clock] at before reached ⊢
      rw [rows]
      rw [due] at reached
      unfold activeAt at reached
      rcases (show freed.val ≤ a.now.val ∨ next.val ≤ a.now.val by omega) with gone | gone
      · obtain ⟨n, row, value⟩ := first
        exact ⟨n, row, full_row full (by omega) row (value ▸ gone)⟩
      · obtain ⟨_, nextRun, -, some_⟩ := next_arp_spec a
        obtain rfl := Library.ok_inj (nextRun.symm.trans nextArp)
        rcases (some_ (by scalar_tac)).reached with never | ⟨n, row, open_, -, value⟩
        · omega
        · unfold activeAt arpRetryAt at value
          exact ⟨n, row, open_, by omega⟩
  | taken _ _ _ len place spot tail =>
    obtain rfl := Library.ok_inj ((neighbours_len_eq a).symm.trans len)
    cases tail with
    | noCredit asRef read settled denied => exact absurd none_ (refused_owes inv spot asRef read settled denied).ne'
    | write asRef read _ _ forget asMut write _ ask =>
      obtain ⟨-, _, _, row, here, wrote, open_, named, -⟩ := resolve4_written inv len place spot forget asMut write asRef read ask
      have member : row ∈ b.neighbours.val := wrote ▸ List.mem_set (List.getElem?_eq_some_iff.mp here).1 row
      exact ⟨able, fun t soon => .inl ⟨row, member, open_, named, young t soon row member open_⟩, .inl ⟨row, member, open_, named⟩⟩

/-- Link answers `Later` for an IPv4 hop and starts its lookup: the lookup waits, or Link owes IP a notice. -/
theorem want_waits (inv : StateInv c a q) {request : fictionet_interface_packets.Frame U32}
    {hop : Std.Array U8 4#usize} (to_ : request.next_hop = .V4 hop) {same : ArrayLink}
    (later : linkLayer.header a request = ok (.Later, same)) (ran : linkLayer.want a now request = ok b)
    (none_ : b.owed_up_len.val = 0) : LookupWaits b (core.num.U32.from_be_bytes hop) := by
  cases (header_effect Mem a request _).mp (header_answer_of_ok Mem a same request _ later) with
  | v6 _ _ _ hop6 => rw [to_] at hop6; cases hop6
  | v4 _ ethernet hop4 send =>
    obtain rfl := fictionet_core.addresses.Address.V4.inj (hop4.symm.trans to_)
    cases send with
    | waiting destination failed addressed =>
      rw [want_v4_eq ethernet to_] at ran
      have le : a.now.val ≤ (advancedNow a.now now).val := by rw [advancedNow_val]; exact Nat.le_max_right _ _
      obtain ⟨-, -, single, unheld⟩ := destination_v4_none_group_spec a _ inv.nb_nodup inv.nb_used_bound inv.nb_hint_valid destination
      obtain ⟨_, read, cools⟩ := resolution_failed4_read a _
      obtain rfl := Library.ok_inj (read.symm.trans failed)
      obtain ⟨cold, readAt, coolsAt⟩ := failed4_read_at { a with now := advancedNow a.now now } (advancedNow a.now now) _
      have warm : cold = false := Bool.eq_false_iff.mpr fun is => by
        obtain ⟨row, member, empty, named, held⟩ := coolsAt.mp is
        exact Bool.false_ne_true (cools.mpr ⟨row, member, empty, named, le.trans_lt held⟩)
      exact resolve4_waits (inv.tick _ le) ran single (warm ▸ readAt) addressed
        (fun n member named held => unheld n member named ⟨held.1, le.trans_lt held.2⟩) none_

end LinkLayerTop
