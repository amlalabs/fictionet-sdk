import LinkLayer.Effect.Wake
import LinkLayer.Lemmas.Arp.Place
import LinkLayer.Lemmas.Arp.Cache
import LinkLayer.Lemmas.Arp.Table
import LinkLayer.Lemmas.Arp.Words
import LinkLayer.Inv.State.Invariant

/-! # The lookups in progress in Link's tables

`LinkAsks link hop`: Link's table holds an open lookup of `hop`, and over IPv4 its first request went out.

* `openRow_asks`: at a time before Link's ARP timer, a row that waits for its address was asked for, or names a
  request less than a second old.
* `link_quiet`: a wake past `t` puts both timers of Link past `t`, and Link owes nothing.
* `resolve4_opens`: a lookup of an address Link does not hold opens its row, or IP is still owed its failure, or Link has no credit or no place.
* `resolve4_asks`: a lookup ends no other one. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

/-- Link has an open lookup of the next hop `hop`: over IPv4 a request went out for it, over IPv6 one is owed
or went. -/
inductive LinkAsks (link : lm.State) (hop : List UInt8) : Prop
  | arp {n : Neighbour} (row : n ∈ link.neighbours.val) (open_ : LinkLearn.Waiting n)
      (sent : 0 < n.sent.val) (named : bytes4 n.address = hop)
  | nd {n : nd.Neighbour6} (row : n ∈ link.nd.cache.val) (some_ : n.address ≠ 0#u128)
      (live : n.failed = false) (open_ : n.entry.reach = .Incomplete) (named : (ip6Of n.address).toList = hop)

/-- `LinkAsks` reads the two tables, and nothing else of Link. -/
theorem LinkAsks.frame {a b : lm.State} {hop : List UInt8} (asks : LinkAsks a hop)
    (rows : b.neighbours = a.neighbours) (cache : b.nd = a.nd) : LinkAsks b hop := by
  cases asks with
  | arp row open_ sent named => exact .arp (rows ▸ row) open_ sent named
  | nd row some_ live open_ named => exact .nd (cache ▸ row) some_ live open_ named

/-- Link's wake is past `t` and Link is not deferred at its clock: it owes nothing, and its timers are past `t`. -/
theorem link_quiet {link : lm.State} {wake : U64} {past : Nat} (free : link.deferred ≠ .At link.now)
    (run : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake lm.mem link = ok wake)
    (later : past < wake.val) :
    link.owed_len.val = 0 ∧ link.owed_up_len.val = 0 ∧ past < link.arp_due.val ∧ past < link.due.val := by
  have idle : deferredAt link.deferred link.now = false := by
    cases h : deferredAt link.deferred link.now with
    | false => rfl
    | true => exact absurd (deferredAt_true.mp h) free
  obtain rfl : wake = plainWake link := Library.ok_inj (run.symm.trans (wake_plain lm.mem link idle))
  unfold plainWake at later
  split at later
  · exact absurd later (Nat.not_lt_zero _)
  · rename_i none_
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at none_
    have frames : ¬ 0 < link.owed_len.val := none_.1
    have records : ¬ 0 < link.owed_up_len.val := none_.2
    refine ⟨by omega, by omega, ?_⟩
    split at later
    · rename_i first
      have : link.arp_due.val < link.due.val := first
      exact ⟨later, by omega⟩
    · rename_i second
      have : ¬ link.arp_due.val < link.due.val := second
      exact ⟨by omega, later⟩

/-- An open ARP row at a time before Link's ARP timer: its request went out, or it names one made less than a
second before that time. -/
theorem openRow_asks {link : lm.State} {past : Nat} {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State}
    (inv : StateInv c link q) {n : Neighbour} (row : n ∈ link.neighbours.val)
    (open_ : isPending n.kept) (addressed : 0 < link.addresses_len.val) (later : past < link.arp_due.val) :
    LinkAsks link (bytes4 n.address) ∨ n.sent.val = 0 ∧ ∃ a, n.asked = .At a ∧ past < a.val + 1000 := by
  by_cases sent : 0 < n.sent.val
  · exact .inl (.arp row (LinkLearn.waiting_iff.mp open_) sent rfl)
  · refine .inr ⟨by omega, ?_⟩
    have bound := inv.arp_due_bound addressed n row open_ (inv.nb_arp_unresolved_wanted n row open_)
    rw [arpRetryAt_of_unspent (by omega)] at bound
    unfold activeAt at bound
    cases asked : n.asked with
    | Never => rw [asked] at bound; simp only [whenReady] at bound; omega
    | At a =>
      rw [asked] at bound
      simp only [whenReady] at bound
      exact ⟨a, rfl, by omega⟩

variable {a b : lm.State} {now : U64} {address : U32}

/-- The row a lookup writes is its own; the row it replaces waited for no address, or was the lookup's own. -/
theorem resolve4_written (table : LinkCoherent a ∧ Distinct a)
    {count at_ p used1 : Usize} {rows rowsMut : Slice Neighbour} {before n : Neighbour}
    {back : Slice Neighbour → lm.Neighbours} {put : Neighbour → Slice Neighbour} {ready : U64}
    {s1 : lm.State} (len : Link.neighbours_len lm.mem a = ok count) (place : Link.place_of lm.mem a address = ok at_)
    (spot : Resolve4Spot lm.mem a now at_ count p)
    (forget : Link.forget_neighbour_hint lm.mem { a with neighbours_used := grownUsed a.neighbours_used used1 } p = ok s1)
    (asMut : lm.mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut s1.neighbours = ok (rowsMut, back))
    (write : Slice.index_mut_usize rowsMut p = ok (n, put))
    (asRef : lm.mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref a.neighbours = ok rows)
    (read : Slice.index_usize rows p = ok before)
    (ask : Link.ask_at lm.mem
      { s1 with neighbours := back (put (lookupRow at_ count (pendingAt at_ count before) address n)) } ready = ok b) :
    b.nd = a.nd ∧ ∃ (i : Nat) (old row : Neighbour), a.neighbours.val[i]? = some old ∧
      b.neighbours.val = a.neighbours.val.set i row ∧ isPending row.kept ∧ row.address = address ∧
      (isPending old.kept → old.address = address ∧ row.sent = old.sent) := by
  rw [forget_neighbour_hint_eq, ok.injEq] at forget
  subst forget
  change lm.mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut a.neighbours = ok (rowsMut, back) at asMut
  rw [mem_nb_mut, ok.injEq, Prod.mk.injEq] at asMut
  obtain ⟨rfl, rfl⟩ := asMut
  rw [mem_nb_ref, ok.injEq] at asRef
  subst asRef
  obtain ⟨_, here, wrote⟩ := nb_index_mut_bounds a.neighbours p n put write
  obtain rfl := Option.some.inj ((nb_index_bounds a.neighbours p before read).2.symm.trans here)
  have keep := ask_at_keeps_parts lm.mem ask
  obtain rfl := Library.ok_inj ((neighbours_len_eq a).symm.trans len)
  obtain ⟨idx, found⟩ := neighbour_place table address
  obtain rfl : idx = at_ := Library.ok_inj (found.run.symm.trans place)
  have placed : idx ≠ a.neighbours.to_slice.len → ∀ {m : Neighbour}, a.neighbours.val[idx.val]? = some m → m.address = address := by
    intro has m there
    obtain ⟨m', there', -, named⟩ := found.found (Nat.lt_of_le_of_ne found.idx_le fun e => has (UScalar.eq_of_val_eq (by rw [nb_slice_len]; exact e)))
    exact (Option.some.inj (there.symm.trans there')) ▸ named
  refine ⟨keep.nd, p.val, before, lookupRow idx a.neighbours.to_slice.len (pendingAt idx a.neighbours.to_slice.len before) address before, here,
    (by rw [keep.neighbours]; exact wrote _), lookupRow_pending .., ?_, ?_⟩
  · refine (roundRow_address _ _).trans ?_
    unfold startRow
    split
    · rfl
    · rename_i has
      have same : before.address = address := by
        cases spot with
        | fresh lacks _ _ => exact absurd lacks has
        | own _ _ => exact placed has here
      exact same
  · intro waits
    cases spot with
    | fresh lacks offered room =>
      obtain ⟨r, post⟩ := place_for_spec a now .Ours
      obtain rfl : r = p := Library.ok_inj (post.run.symm.trans offered)
      have small : r.val < a.neighbours.val.length :=
        Nat.lt_of_le_of_ne post.le fun e => room (UScalar.eq_of_val_eq (by rw [nb_slice_len]; exact e))
      obtain ⟨m, there, free⟩ := post.found small
      obtain rfl : m = before := Option.some.inj (there.symm.trans here)
      exfalso
      rcases free with (free | free) | way | way
      · exact isPending_ne_empty waits free
      · exact isPending_ne_resolved waits free.1
      · exact isPending_ne_resolved waits (givesWay_true way).resolved
      · exact isPending_ne_resolved waits (givesWay_true way.2).resolved
    | own has _ =>
      refine ⟨placed has here, ?_⟩
      simp [lookupRow, roundRow, startRow, pendingAt, has, waits]

/-- What `resolve4` leaves of the ARP rows after ending any due lookups: the same ones, or one row written, the lookup's
own; the row it replaces waited for no address, or was the lookup's own already. -/
theorem resolve4_rows (table : LinkCoherent a ∧ Distinct a) (clock : now.val ≤ a.now.val)
    (ran : Link.resolve4 lm.mem a now address = ok b) :
    (b = a) ∨ ∃ s1, Resolve4Due lm.mem a now s1 ∧
      b.nd = s1.nd ∧ b.owed_up_len = s1.owed_up_len ∧
      (b.neighbours = s1.neighbours ∨ ∃ (i : Nat) (old row : Neighbour), s1.neighbours.val[i]? = some old ∧
        b.neighbours.val = s1.neighbours.val.set i row ∧ isPending row.kept ∧ row.address = address ∧
        (isPending old.kept → old.address = address ∧ row.sent = old.sent)) := by
  have htab : ∀ {s1}, Resolve4Due lm.mem a now s1 → LinkCoherent s1 ∧ Distinct s1 := fun due => by
    cases due with
    | skip => exact table
    | fail _ r => exact neighbourReadyKeeper.failDueArp table clock r
  cases (resolve4_effect lm.mem a now address b).mp ran with
  | group _ => exact .inl rfl
  | failed _ _ due | unaddressed _ _ _ due | held _ _ _ _ _ _ _ due => exact .inr ⟨_, due, rfl, rfl, .inl rfl⟩
  | full _ _ _ _ _ _ _ _ _ ask due =>
    have keep := ask_at_keeps_parts lm.mem ask
    exact .inr ⟨_, due, keep.nd, keep.owed_up_len, .inl keep.neighbours⟩
  | @taken s1 _ count at_ p _ _ _ len place spot tail due =>
    cases tail with
    | noCredit _ _ _ _ => exact .inr ⟨_, due, rfl, rfl, .inl rfl⟩
    | @write rows rowsMut before n back put used1 due' s1' _ asRef read _ _ forget asMut write _ ask =>
      obtain ⟨cache, row⟩ := resolve4_written (htab due) len place spot forget asMut write asRef read ask
      have hlen : b.owed_up_len = s1.owed_up_len := by
        rw [forget_neighbour_hint_eq, ok.injEq] at forget
        subst forget
        exact (ask_at_keeps_parts lm.mem ask).owed_up_len
      exact .inr ⟨s1, due, cache, hlen, .inr row⟩

/-- Every lookup in progress before an early `resolve4` is in progress after it. -/
theorem resolve4_asks (table : LinkCoherent a ∧ Distinct a) (clock : now.val ≤ a.now.val) (early : ¬ now ≥ a.arp_due)
    (ran : Link.resolve4 lm.mem a now address = ok b) {hop : List UInt8} (asks : LinkAsks a hop) : LinkAsks b hop := by
  rcases resolve4_rows table clock ran with rfl | ⟨s1, due, cache, -, same | ⟨i, old, row, here, wrote, open', named', kept⟩⟩
  · exact asks
  · cases due with
    | fail hge _ => exact absurd hge early
    | skip _ => exact asks.frame same cache
  · cases due with
    | fail hge _ => exact absurd hge early
    | skip _ =>
      cases asks with
      | nd row some_ live open_ named => exact .nd (cache ▸ row) some_ live open_ named
      | @arp n member open_ sent named =>
        obtain ⟨j, inside, at_⟩ := List.getElem_of_mem member
        by_cases this : i = j
        · subst this
          obtain rfl : old = n := by
            rw [List.getElem?_eq_getElem inside, at_] at here
            exact (Option.some.inj here).symm
          obtain ⟨sameAddress, sameSent⟩ := kept (LinkLearn.waiting_iff.mpr open_)
          refine .arp (n := row) ?_ (LinkLearn.waiting_iff.mp open') (sameSent ▸ sent) ((named'.trans sameAddress.symm) ▸ named)
          rw [wrote]
          exact List.mem_set inside row
        · refine .arp (n := n) ?_ open_ sent named
          rw [wrote]
          refine List.mem_of_getElem? (i := j) ?_
          rw [List.getElem?_set_ne this, List.getElem?_eq_getElem inside, at_]

/-- A lookup before the ARP timer of an address that is no group, not cooling down and not held, on a link with an IPv4
address, opens a row for it. Else IP is still owed that address's failure, Link has no credit for a new round, or none
of its places gives way. -/
theorem resolve4_opens (table : LinkCoherent a ∧ Distinct a) (early : ¬ now ≥ a.arp_due)
    (ran : Link.resolve4 lm.mem a now address = ok b) (single : Link.arp_group4 lm.mem a address = ok false)
    (warm : Link.failed4 lm.mem a now address = ok false) (addressed : a.addresses_len ≠ 0#usize)
    (unheld : ∀ at_, Link.place_of lm.mem a address = ok at_ → at_ ≠ a.neighbours.to_slice.len → Link.held lm.mem a at_ now = ok false) :
    (∃ row ∈ b.neighbours.val, isPending row.kept ∧ row.address = address) ∨
      Link.owes_failure lm.mem a (.V4 (core.num.U32.to_be_bytes address)) = ok true ∨
      Link.has_resolution_credit lm.mem a false = ok false ∨ Link.place_for lm.mem a now .Ours = ok a.neighbours.to_slice.len := by
  have hskip : ∀ {s1}, Resolve4Due lm.mem a now s1 → s1 = a := fun due => by
    cases due with
    | skip _ => rfl
    | fail hge _ => exact absurd hge early
  cases (resolve4_effect lm.mem a now address b).mp ran with
  | group group => exact absurd (Library.ok_inj (single.symm.trans group)) Bool.false_ne_true
  | failed _ failed due =>
    obtain rfl := (hskip due).symm
    cases failed with
    | cooling failed => exact absurd (Library.ok_inj (warm.symm.trans failed)) Bool.false_ne_true
    | owed _ owes => exact .inr (.inl owes)
  | unaddressed _ _ none_ due => obtain rfl := (hskip due).symm; exact absurd none_ addressed
  | held _ _ _ len place has held due =>
    obtain rfl := (hskip due).symm
    obtain rfl := Library.ok_inj ((neighbours_len_eq a).symm.trans len)
    exact absurd (Library.ok_inj ((unheld _ place has).symm.trans held)) Bool.false_ne_true
  | full _ _ _ len _ _ none_ _ _ _ due =>
    obtain rfl := (hskip due).symm
    obtain rfl := Library.ok_inj ((neighbours_len_eq a).symm.trans len)
    exact .inr (.inr (.inr none_))
  | @taken s1 _ count at_ p _ _ _ len place spot tail due =>
    obtain rfl := (hskip due).symm
    cases tail with
    | noCredit _ _ _ credit => exact .inr (.inr (.inl credit))
    | write asRef read credit nextUsed forget asMut write readyAt ask =>
      refine .inl ?_
      obtain ⟨-, i, old, row, here, wrote, open', named, -⟩ := resolve4_written table len place spot forget asMut write asRef read ask
      refine ⟨row, ?_, open', named⟩
      rw [wrote]
      exact List.mem_set (List.getElem?_eq_some_iff.mp here).1 row

end LinkLayerTop
