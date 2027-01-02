import LinkLayer.Effect.Header
import LinkLayer.Inv.State.NewTick.Step
import LinkLayer.Lemmas.Arp.Held
import LinkLayer.Lemmas.Arp.RefusedLookup
import LinkLayer.Lemmas.OwesFailure
import LinkLayer.Top.EthernetAt
import LinkLayer.Top.Waits
import LinkLayer.Top.WantRetry

/-! # A lookup waits until the time Link names

Link answers `Later` for an IPv4 hop and starts its lookup. The lookup waits until Link's ARP timer, or IP hears of
its end (`want_waits`). Where Link names a time to offer the packet again, nothing changes for the hop before it, but
by an ARP packet; where it names none, IP hears of the end (`retry_waits`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState LinkLayerArp LinkLayerReady

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

variable {a b : lm.State} {address : U32} {now : U64}

/-- What a lookup of `address` leaves: it waits until Link's ARP timer, and its row is open or the timer is
set to a time after the clock. -/
structure LookupWaits (link : lm.State) (address : U32) : Prop where
  until_timer : ∀ t : U64, t.val < link.arp_due.val → Waits4 link address t
  timer : RowOpen link address ∨ link.now.val < link.arp_due.val ∧ link.arp_due.val < U64.max

/-- No row gives its place to a lookup: at the clock each is kept, or it is open and due for its next request. -/
private theorem full_row (full : Link.place_for lm.mem a now .Ours = ok a.neighbours.to_slice.len) (before : now.val < U64.max)
    {n : Neighbour} (row : n ∈ a.neighbours.val) (gone : arpFreeAt n ≤ now.val) :
    isPending n.kept ∧ arpRetryAt n ≤ now.val := by
  obtain ⟨_, post⟩ := place_for_spec a now .Ours
  obtain rfl := Library.ok_inj (post.run.symm.trans full)
  obtain ⟨used, peers, ours⟩ := post.none (nb_slice_len _) n row
  unfold arpFreeAt at gone
  split at gone
  · exact ⟨‹_›, by unfold arpRetryAt; split <;> omega⟩
  · have ready : spacedNow n.asked now = true :=
      (spacedNow_iff _ _).mpr (by cases asked : n.asked <;> simp only [asked, whenReady] at gone ⊢; omega)
    cases kept : n.kept <;> cases made : n.origin <;> simp_all [givesWay, sameOrigin, ArpSlotReusable]

/-- Link may ask for `address`, and does not hold it. -/
structure MayAsk (link : lm.State) (address : U32) : Prop where
  single : Link.arp_group4 lm.mem link address = ok false
  warm : Link.failed4 lm.mem link link.now address = ok false
  addressed : link.addresses_len ≠ 0#usize
  unheld : ∀ n ∈ link.neighbours.val, n.address = address → ¬ (n.kept = .Resolved ∧ link.now.val < n.until.val)

/-- What a lookup of `address` that finds each place held does: it sets the timer, and no row is for `address`. -/
structure FindsFull (a b : lm.State) (address : U32) (freed next : U64) : Prop where
  freedAt : Link.freed_at lm.mem a = ok freed
  nextArp : Link.next_arp lm.mem a = ok next
  rows : b.neighbours = a.neighbours
  due : b.arp_due.val = min (activeAt freed.val) next.val
  other : ∀ n ∈ a.neighbours.val, n.kept ≠ .Empty → n.address ≠ address
  held : ∀ n ∈ a.neighbours.val, arpFreeAt n ≤ a.now.val → isPending n.kept ∧ arpRetryAt n ≤ a.now.val

/-- A lookup with no notice owed after it opens a row, or finds each place held. -/
theorem lookup_opens (ready : LinkReady a) (table : LinkCoherent a ∧ Distinct a) (low : a.now.val < U64.max)
    (ask : MayAsk a address) (ran : Link.resolve4 lm.mem a a.now address = ok b) (none_ : b.owed_up_len.val = 0) :
    RowOpen b address ∨ ∃ freed next, FindsFull a b address freed next := by
  obtain ⟨single, warm, addressed, unheld⟩ := ask
  obtain ⟨_, found⟩ := neighbour_place table address
  cases (resolve4_effect lm.mem a a.now address b).mp ran with
  | group group => exact absurd (Library.ok_inj (single.symm.trans group)) Bool.false_ne_true
  | failed _ failed due =>
    obtain rfl := (due.same ready none_).symm
    cases failed with
    | cooling failed => exact absurd (Library.ok_inj (warm.symm.trans failed)) Bool.false_ne_true
    | owed _ owes => exact absurd none_ (LinkLayerOwesFailure.owes_failure_waits owes).ne'
  | unaddressed _ _ unaddressed due => obtain rfl := (due.same ready none_).symm; exact absurd unaddressed addressed
  | held _ _ _ len place has held due =>
    obtain rfl := (due.same ready none_).symm
    obtain rfl := Library.ok_inj ((neighbours_len_eq a).symm.trans len)
    obtain rfl := Library.ok_inj (found.run.symm.trans place)
    obtain ⟨n, here, -, named⟩ := found.found (by have := found.idx_le; scalar_tac)
    rw [held_eq_spec, here] at held
    exact absurd (by simpa using Library.ok_inj held) (unheld n (List.mem_of_getElem? here) named)
  | @full _ _ count at_ freed next _ _ _ len place lacks full freedAt nextArp ask due =>
    obtain rfl := (due.same ready ((congrArg (·.val) (ask_at_keeps_parts lm.mem ask).owed_up_len).symm.trans none_)).symm
    obtain rfl := Library.ok_inj ((neighbours_len_eq a).symm.trans len)
    obtain rfl := Library.ok_inj (found.run.symm.trans place)
    subst lacks
    obtain ⟨_, asked⟩ := ask_at_spec { a with arp_due := next } freed
    obtain rfl := Library.ok_inj (ask.symm.trans asked.run)
    refine .inr ⟨freed, next, freedAt, nextArp, (ask_at_keeps_parts lm.mem ask).neighbours, asked.due_eq, fun n row => ?_,
      fun n => full_row full low⟩
    obtain ⟨j, inside, here⟩ := List.getElem_of_mem row
    exact found.none_before j (by rw [nb_slice_len]; exact inside) n (List.getElem?_eq_some_iff.mpr ⟨inside, here⟩)
  | taken _ _ _ len place spot tail due =>
    obtain rfl := (due.same ready ((congrArg (·.val) tail.keeps.owed_up_len).symm.trans none_)).symm
    obtain rfl := Library.ok_inj ((neighbours_len_eq a).symm.trans len)
    cases tail with
    | noCredit asRef read settled denied =>
      exact absurd none_ (refused_lookup_owes ready.owed_up_len ready.enough_places spot asRef read settled denied).ne'
    | write asRef read _ _ forget asMut write _ ask =>
      obtain ⟨-, _, _, row, here, wrote, open_, named, -⟩ := resolve4_written table len place spot forget asMut write asRef read ask
      exact .inl ⟨row, wrote ▸ List.mem_set (List.getElem?_eq_some_iff.mp here).1 row, open_, named⟩

/-- A lookup before the ARP timer, with no notice owed after it. -/
private theorem resolve4_waits (ready : LinkReady a) (table : LinkCoherent a ∧ Distinct a) (due : RowsDue a)
    (early : a.now.val < a.arp_due.val) (ends : a.now.val < U64.max - 1)
    (ran : Link.resolve4 lm.mem a a.now address = ok b) (after : LookedUp a b) (ask : MayAsk a address)
    (none_ : b.owed_up_len.val = 0) : LookupWaits b address := by
  have able : 0 < a.addresses_len.val := Nat.pos_of_ne_zero fun none => ask.addressed (UScalar.eq_of_val_eq none)
  have young {t : U64} (soon : t.val < b.arp_due.val) {n : Neighbour} : n ∈ b.neighbours.val → isPending n.kept →
      t.val < restsUntil n := fun row open_ => after.rows_due.rests (after.addresses ▸ able) row open_ soon
  rcases lookup_opens ready table (by omega) ask ran none_ with ⟨row, member, open_, named⟩ | ⟨freed, next, full⟩
  · exact ⟨fun _ soon => .inl ⟨row, member, open_, named, young soon member open_⟩, .inl ⟨row, member, open_, named⟩⟩
  obtain ⟨_, freedRun, least, first⟩ := freed_at_spec a
  obtain rfl := Library.ok_inj (full.freedAt.symm.trans freedRun)
  have timer := full.due
  refine ⟨fun t soon => .inr fun n row => ⟨full.other n (full.rows ▸ row), ?_⟩,
    .inr ⟨?_, by rw [timer]; clear first; unfold activeAt; omega⟩⟩
  · by_cases open_ : isPending n.kept
    · exact young soon row open_
    · have free := least n (full.rows ▸ row)
      rw [arpFreeAt, ite_eq_right open_] at free
      rw [restsUntil, ite_eq_right open_]
      unfold activeAt at timer
      omega
  · by_contra reached
    rw [after.now, timer] at reached
    unfold activeAt at reached
    suffices ∃ n ∈ a.neighbours.val, isPending n.kept ∧ arpRetryAt n ≤ a.now.val by
      obtain ⟨n, row, open_, ready⟩ := this
      have := due able n row open_
      unfold activeAt at this
      omega
    rcases (show freed.val ≤ a.now.val ∨ next.val ≤ a.now.val by clear first; omega) with gone | gone
    · obtain ⟨n, row, value⟩ := first.resolve_left fun none_ =>
        ready.enough_places.neighbour.ne' (List.length_eq_zero_iff.mpr none_.1)
      exact ⟨n, row, full.held n row (value ▸ gone)⟩
    · clear first
      obtain ⟨_, nextRun, -, some_⟩ := next_arp_spec a
      obtain rfl := Library.ok_inj (nextRun.symm.trans full.nextArp)
      rcases (some_ able).reached with never | ⟨n, row, open_, -, value⟩
      · omega
      · unfold activeAt at value
        exact ⟨n, row, open_, by omega⟩

/-- After it answered `Later` for an IPv4 hop, `want` at the same clock is a lookup of the hop. -/
theorem want_looks_up (eth : EthernetAt a) (same : now.val ≤ a.now.val)
    {request : fictionet_interface_packets.Frame U32} {hop : Std.Array U8 4#usize} (to_ : request.next_hop = .V4 hop)
    {headed : lm.State} (later : lm.layer.header a request = ok (.Later, headed)) (ran : lm.layer.want a now request = ok b) :
    MayAsk a (core.num.U32.from_be_bytes hop) ∧ Link.resolve4 lm.mem a a.now (core.num.U32.from_be_bytes hop) = ok b := by
  cases (header_effect lm.mem a request _).mp (header_answer_of_ok lm.mem a headed request _ later) with
  | v6 _ _ _ hop6 => rw [to_] at hop6; cases hop6
  | v4 _ ethernet hop4 send =>
    obtain rfl := fictionet_core.addresses.Address.V4.inj (hop4.symm.trans to_)
    cases send with
    | waiting destination failed addressed =>
      have clock : advancedNow a.now now = a.now := UScalar.eq_of_val_eq (by rw [advancedNow_val]; omega)
      rw [want_v4_eq ethernet to_, clock] at ran
      obtain ⟨_, _, _, _, inv⟩ := eth.compared
      obtain ⟨-, -, single, unheld⟩ := destination_v4_none_group_spec a _ inv.nb_nodup inv.nb_used_bound inv.nb_hint_valid destination
      obtain ⟨_, read, cools⟩ := resolution_failed4_read a _
      obtain rfl := Library.ok_inj (read.symm.trans failed)
      obtain ⟨cold, readAt, coolsAt⟩ := failed4_read_at a a.now _
      have warm : cold = false := Bool.eq_false_iff.mpr fun is => Bool.false_ne_true (cools.mpr (coolsAt.mp is))
      exact ⟨⟨single, warm ▸ readAt, addressed, unheld⟩, ran⟩

/-- Link answers `Later` for no IPv4 group. -/
theorem later_no_group4 (eth : EthernetAt a) {request : fictionet_interface_packets.Frame U32} {hop : Std.Array U8 4#usize}
    (to_ : request.next_hop = .V4 hop) {headed : lm.State} (later : lm.layer.header a request = ok (.Later, headed)) :
    (hop.val[0]'(by simp)).val / 16 ≠ 14 := by
  cases (header_effect lm.mem a request _).mp (header_answer_of_ok lm.mem a headed request _ later) with
  | v6 _ _ _ hop6 => rw [to_] at hop6; cases hop6
  | v4 _ _ hop4 send =>
    obtain rfl := fictionet_core.addresses.Address.V4.inj (hop4.symm.trans to_)
    cases send with
    | waiting destination =>
      obtain ⟨_, _, _, _, inv⟩ := eth.compared
      obtain ⟨-, single, -⟩ := destination_v4_none_group_spec a _ inv.nb_nodup inv.nb_used_bound inv.nb_hint_valid destination
      simpa [_root_.Link.byteAt, _root_.Link.ofWire] using single

/-- With nothing queued, Link wakes for the timers alone. -/
theorem plainWake_val (frames : b.owed_len = 0#usize) (notices : b.owed_up_len.val = 0) :
    (plainWake b).val = min b.arp_due.val b.due.val := by
  have none_ : b.owed_up_len = 0#usize := UScalar.eq_of_val_eq notices
  unfold plainWake
  rw [frames, none_, ite_eq_right (by decide)]
  split <;> rename_i sooner <;> rw [UScalar.lt_equiv] at sooner <;> omega

/-- Link has nothing to do and answers `Later` for an IPv4 hop. After `want` IP hears of the end of the lookup, or the
lookup waits until Link's ARP timer and Link still has nothing to do. -/
theorem want_waits (eth : EthernetAt a) (ready : LinkReady a) (table : LinkCoherent a ∧ Distinct a) (idle : Idle a)
    (low : a.now.val < U64.max / 2) (same : now.val ≤ a.now.val)
    {request : fictionet_interface_packets.Frame U32} {hop : Std.Array U8 4#usize} (to_ : request.next_hop = .V4 hop)
    {headed : lm.State} (later : lm.layer.header a request = ok (.Later, headed))
    (ran : lm.layer.want a now request = ok b) :
    0 < b.addresses_len.val ∧ (LookupOwed b (core.num.U32.from_be_bytes hop) ∨
      LookupWaits b (core.num.U32.from_be_bytes hop) ∧ Idle b ∧ b.owed_up_len.val = 0) := by
  generalize known : core.num.U32.from_be_bytes hop = address
  obtain ⟨ask, looked⟩ := want_looks_up eth same to_ later ran
  rw [known] at ask looked
  have after := eth.want same to_ ran
  have addressed : 0 < b.addresses_len.val := by
    rw [after.addresses]
    exact Nat.pos_of_ne_zero fun none => ask.addressed (UScalar.eq_of_val_eq none)
  refine ⟨addressed, or_iff_not_imp_left.mpr fun lost => ?_⟩
  · have lost : ¬ (0 < b.owed_up_len.val ∨ RowOpen b address) := fun owed =>
      lost ⟨want_preserves linkReadyKeeper.sending ready ran, want_preserves neighbourReadyKeeper.sending table ran, addressed, owed⟩
    have none_ : b.owed_up_len.val = 0 := by omega
    obtain ⟨early, due⟩ := idle.timers (Nat.eq_zero_of_le_zero ((resolve4_owed_up_len_le looked).trans_eq none_))
    have waits := resolve4_waits ready table eth.rows_due early (by omega) looked after ask none_
    refine ⟨waits, ⟨after.owed.trans idle.frames, fun _ => ⟨(waits.timer.resolve_left (lost ∘ .inr)).1, ?_⟩⟩, none_⟩
    rw [after.now, after.due]
    exact due

/-- Up to the time that `want_retry` names the lookup waits. Where it names none, IP hears of its end. -/
theorem retry_waits (eth : EthernetAt a) (ready : LinkReady a) (table : LinkCoherent a ∧ Distinct a)
    (cleared : EmptyCleared a.neighbours) (idle : Idle a)
    (low : a.now.val < U64.max / 2) (same : now.val ≤ a.now.val)
    {request : fictionet_interface_packets.Frame U32} {hop : Std.Array U8 4#usize} (to_ : request.next_hop = .V4 hop)
    {headed : lm.State} (later : lm.layer.header a request = ok (.Later, headed)) {retry : fictionet_core.layer.Retry}
    (ran : lm.layer.want_retry a now request = ok (some retry, b)) (free : b.deferred ≠ .At b.now) :
    (∀ w, retry = .At w → ∀ t : U64, t.val < w.val → WaitsUntil b (core.num.U32.from_be_bytes hop) t) ∧
      (retry = .OnLowerProgress → LookupOwed b (core.num.U32.from_be_bytes hop)) := by
  have want := want_of_want_retry lm.mem ran
  obtain ⟨addressed, waits⟩ := want_waits eth ready table idle low same to_ later want
  have wakes := wake_plain lm.mem b (Bool.eq_false_iff.mpr (mt deferredAt_true.mp free))
  obtain rfl : retryAt b.now (plainWake b) = retry :=
    Option.some.inj (Library.ok_pair_inj ((want_retry_of_want lm.mem want wakes).symm.trans ran)).1
  have table_ := want_preserves neighbourReadyKeeper.sending table want
  have cleared_ := want_preserves emptyClearedKeeper.sending cleared want
  have timed (w : U64) (is : retryAt b.now (plainWake b) = .At w) : w = plainWake b := by
    unfold retryAt at is
    split at is <;> cases is
    rfl
  rcases waits with held | ⟨waits, ⟨frames, timers⟩, none_⟩
  · exact ⟨fun w is t soon => ⟨table_, cleared_, fun _ =>
      held.waits (eth.want same to_ want).rows_due free wakes (timed w is ▸ soon)⟩, fun _ => held⟩
  · refine ⟨fun w is t soon => ⟨table_, cleared_, fun _ => waits.until_timer t (link_quiet free wakes (timed w is ▸ soon)).2.2.1⟩,
      fun is => ?_⟩
    obtain ⟨early, due⟩ := timers none_
    have wake := plainWake_val frames none_
    rcases waits.timer with row | ⟨-, ends⟩
    · exact ⟨want_preserves linkReadyKeeper.sending ready want, table_, addressed, .inr row⟩
    · unfold retryAt at is
      split at is
      · cases is
      · omega

end LinkLayerTop
