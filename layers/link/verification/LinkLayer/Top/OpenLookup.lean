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
* `openRow6_asks`: at a time before Link's timer, a neighbor waits to be solicited since it or more than eight others
  just were.
* `link_quiet`: a wake past `t` puts both timers of Link past `t`, and Link owes nothing.
* `resolve4_opens`: a lookup of an address Link does not hold opens its row, or Link has no credit or no place.
* `resolve4_asks`: a lookup ends no other one. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerTop

/-- Link has an open lookup of the next hop `hop`: over IPv4 a request went out for it, over IPv6 one is owed
or went. -/
inductive LinkAsks (link : ArrayLink) (hop : List UInt8) : Prop
  | arp {n : Neighbour} (row : n ∈ link.neighbours.val) (open_ : LinkLearn.Waiting n)
      (sent : 0 < n.sent.val) (named : bytes4 n.address = hop)
  | nd {n : nd.Neighbour6} (row : n ∈ link.nd.cache.val) (some_ : n.address ≠ 0#u128)
      (live : n.failed = false) (open_ : n.entry.reach = .Incomplete) (named : (ip6Of n.address).toList = hop)

/-- `LinkAsks` reads the two tables, and nothing else of Link. -/
theorem LinkAsks.frame {a b : ArrayLink} {hop : List UInt8} (asks : LinkAsks a hop)
    (rows : b.neighbours = a.neighbours) (cache : b.nd = a.nd) : LinkAsks b hop := by
  cases asks with
  | arp row open_ sent named => exact .arp (rows ▸ row) open_ sent named
  | nd row some_ live open_ named => exact .nd (cache ▸ row) some_ live open_ named

/-- Link's wake is past `t` and Link is not deferred at its clock: it owes nothing, and its timers are past `t`. -/
theorem link_quiet {link : ArrayLink} {wake : U64} {past : Nat} (free : link.deferred ≠ .At link.now)
    (run : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake Mem link = ok wake)
    (later : past < wake.val) :
    link.owed_len.val = 0 ∧ link.owed_up_len.val = 0 ∧ past < link.arp_due.val ∧ past < link.due.val := by
  have idle : deferredAt link.deferred link.now = false := by
    cases h : deferredAt link.deferred link.now with
    | false => rfl
    | true => exact absurd (deferredAt_true.mp h) free
  obtain rfl : wake = plainWake link := Library.ok_inj (run.symm.trans (wake_plain Mem link idle))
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
theorem openRow_asks {link : ArrayLink} {past : Nat} {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State}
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

/-- At a time before Link's timer, a neighbor whose entry stands owes no solicitation, or was solicited less than
RetransTimer ago, or is new and more than eight others were. RFC 4861 section 7.3.3: "Neighbor Solicitations are
rate-limited on a per-neighbor basis." -/
theorem openRow6_asks {link : ArrayLink} {past : Nat} {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State}
    (inv : StateInv c link q) {n : nd.Neighbour6} (row : n ∈ link.nd.cache.val) (some_ : n.address ≠ 0#u128)
    (live : n.failed = false) (later : past < link.due.val) :
    (∀ act, (ip6Of n.address, act) ∉ q.nd.owedNs) ∨
    (∃ t ∈ (q.nd.nsTimes (ip6Of n.address)).getLast?, past < t + q.nd.vars.retransTimer) ∨
    past < q.nd.since (ip6Of n.address) + q.nd.vars.retransTimer ∧
      ∃ others : List _root_.Link.Nd.Ip6, others.Nodup ∧ ip6Of n.address ∉ others ∧ 8 < others.length ∧
        ∀ b ∈ others, ∃ t ∈ (q.nd.nsTimes b).getLast?, past < t + q.nd.vars.retransTimer := by
  have since := (inv.cache_fields n row some_).since_eq live
  have retrans : q.nd.vars.retransTimer = link.nd.retrans_ms.val := by rw [inv.vars_eq]
  by_cases wants : n.want_ns = .Nothing
  · refine .inl fun act owed => ?_
    obtain ⟨m, member, read⟩ := List.mem_filterMap.mp (inv.owedNs_perm.mem_iff.mp owed)
    split at read
    · cases read
    · rename_i used
      obtain ⟨_, asks, same⟩ := Option.map_eq_some_iff.mp read
      obtain ⟨i, inI, rfl⟩ := List.getElem_of_mem member
      obtain ⟨j, inJ, rfl⟩ := List.getElem_of_mem row
      have one : i = j := by
        by_contra other
        exact inv.cache_nodup i j (by rwa [LinkLayerNdCore.cache_len_8] at inI) (by rwa [LinkLayerNdCore.cache_len_8] at inJ) other _ _
          (List.getElem?_eq_getElem inI) (List.getElem?_eq_getElem inJ) (by simpa using used) some_
          (ip6Of_inj (Prod.mk.inj same).1)
      subst one
      rw [wants] at asks
      cases asks
  · have due := (inv.due_bound.2.2.1 n row some_).2 wants
    unfold activeAt at due
    cases spaced : n.ns_spaced_from with
    | Never => rw [spaced] at due; simp only [whenReady] at due; omega
    | At w =>
      rw [spaced] at due
      simp only [whenReady] at due
      have rested := inv.cache_spaced_le_since n row some_ w spaced
      have soon {b : _root_.Link.Nd.Ip6} : (∃ t ∈ (q.nd.nsTimes b).getLast?, w.val ≤ t) →
          ∃ t ∈ (q.nd.nsTimes b).getLast?, past < t + q.nd.vars.retransTimer :=
        fun ⟨t, last, le⟩ => ⟨t, last, by omega⟩
      rcases inv.ns_sourced.rows n row some_ w spaced with own | ⟨asked, distinct, more, all⟩
      · exact .inr (.inl (soon own))
      · by_cases self : ip6Of n.address ∈ asked
        · exact .inr (.inl (soon (all _ self)))
        · exact .inr (.inr ⟨by omega, asked, distinct, self, more, fun b among => soon (all b among)⟩)

variable {a b : ArrayLink} {now : U64} {address : U32}

/-- The row a lookup writes is its own; the row it replaces waited for no address, or was the lookup's own. -/
theorem resolve4_written (table : LinkCoherent a ∧ Distinct a)
    {count at_ p used1 : Usize} {rows rowsMut : Slice Neighbour} {before n : Neighbour}
    {back : Slice Neighbour → Std.Array Neighbour 8#usize} {put : Neighbour → Slice Neighbour} {ready : U64}
    {s1 : ArrayLink} (len : Link.neighbours_len Mem a = ok count) (place : Link.place_of Mem a address = ok at_)
    (spot : Resolve4Spot Mem a now at_ count p)
    (forget : Link.forget_neighbour_hint Mem { a with neighbours_used := grownUsed a.neighbours_used used1 } p = ok s1)
    (asMut : Mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut s1.neighbours = ok (rowsMut, back))
    (write : Slice.index_mut_usize rowsMut p = ok (n, put))
    (asRef : Mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref a.neighbours = ok rows)
    (read : Slice.index_usize rows p = ok before)
    (ask : Link.ask_at Mem
      { s1 with neighbours := back (put (lookupRow at_ count (pendingAt at_ count before) address n)) } ready = ok b) :
    b.nd = a.nd ∧ ∃ (i : Nat) (old row : Neighbour), a.neighbours.val[i]? = some old ∧
      b.neighbours.val = a.neighbours.val.set i row ∧ isPending row.kept ∧ row.address = address ∧
      (isPending old.kept → old.address = address ∧ row.sent = old.sent) := by
  rw [forget_neighbour_hint_eq, ok.injEq] at forget
  subst forget
  change Mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut a.neighbours = ok (rowsMut, back) at asMut
  rw [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at asMut
  obtain ⟨rfl, rfl⟩ := asMut
  rw [mem_nb_ref, ok.injEq] at asRef
  subst asRef
  obtain ⟨_, here, wrote⟩ := LinkLayerResCap.slice_index_mut_ok_bounds a.neighbours p n put write
  obtain rfl := Option.some.inj ((LinkLayerResCap.slice_index_ok_bounds a.neighbours p before read).2.symm.trans here)
  have keep := ask_at_keeps_parts Mem ask
  obtain rfl := Library.ok_inj ((neighbours_len_eq a).symm.trans len)
  obtain ⟨idx, found⟩ := neighbour_place table address
  obtain rfl : idx = at_ := Library.ok_inj (found.run.symm.trans place)
  have placed : idx ≠ 8#usize → ∀ {m : Neighbour}, a.neighbours.val[idx.val]? = some m → m.address = address := by
    intro has m there
    obtain ⟨m', there', -, named⟩ := found.found (by have := found.idx_le; scalar_tac)
    exact (Option.some.inj (there.symm.trans there')) ▸ named
  refine ⟨keep.nd, p.val, before, lookupRow idx 8#usize (pendingAt idx 8#usize before) address before, here,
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
      have small : r.val < 8 := by have := post.le; scalar_tac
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

/-- What `resolve4` leaves of the ARP rows: the same ones, or one row written, the lookup's own; the row it
replaces waited for no address, or was the lookup's own already. -/
theorem resolve4_rows (table : LinkCoherent a ∧ Distinct a)
    (ran : Link.resolve4 Mem a now address = ok b) :
    b.nd = a.nd ∧ (b.neighbours = a.neighbours ∨ ∃ (i : Nat) (old row : Neighbour), a.neighbours.val[i]? = some old ∧
      b.neighbours.val = a.neighbours.val.set i row ∧ isPending row.kept ∧ row.address = address ∧
      (isPending old.kept → old.address = address ∧ row.sent = old.sent)) := by
  cases (resolve4_effect Mem a now address b).mp ran with
  | group _ | failed _ _ | unaddressed _ _ _ | held _ _ _ _ _ _ _ => exact ⟨rfl, .inl rfl⟩
  | full _ _ _ _ _ _ _ _ _ ask =>
    have keep := ask_at_keeps_parts Mem ask
    exact ⟨keep.nd, .inl keep.neighbours⟩
  | @taken count at_ p _ _ _ _ len place spot tail =>
    cases tail with
    | noCredit _ _ _ _ => exact ⟨rfl, .inl rfl⟩
    | @write rows rowsMut before n back put used1 due s1 _ asRef read _ _ forget asMut write _ ask =>
      obtain ⟨cache, row⟩ := resolve4_written table len place spot forget asMut write asRef read ask
      exact ⟨cache, .inr row⟩

/-- Every lookup in progress before `resolve4` is in progress after it. -/
theorem resolve4_asks (table : LinkCoherent a ∧ Distinct a)
    (ran : Link.resolve4 Mem a now address = ok b) {hop : List UInt8} (asks : LinkAsks a hop) : LinkAsks b hop := by
  obtain ⟨cache, same | ⟨i, old, row, here, wrote, open', named', kept⟩⟩ := resolve4_rows table ran
  · exact asks.frame same cache
  · cases asks with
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

/-- A lookup of an address that is no group, not cooling down and not held, on a link with an IPv4 address,
opens a row for it. Else Link has no credit for a new round, or none of its places gives way. -/
theorem resolve4_opens (table : LinkCoherent a ∧ Distinct a)
    (ran : Link.resolve4 Mem a now address = ok b) (single : Link.arp_group4 Mem a address = ok false)
    (warm : Link.failed4 Mem a now address = ok false) (addressed : a.addresses_len ≠ 0#usize)
    (unheld : ∀ at_, Link.place_of Mem a address = ok at_ → at_ ≠ 8#usize → Link.held Mem a at_ now = ok false) :
    (∃ row ∈ b.neighbours.val, isPending row.kept ∧ row.address = address) ∨
      Link.has_resolution_credit Mem a false = ok false ∨ Link.place_for Mem a now .Ours = ok 8#usize := by
  cases (resolve4_effect Mem a now address b).mp ran with
  | group group => exact absurd (Library.ok_inj (single.symm.trans group)) Bool.false_ne_true
  | failed _ failed => exact absurd (Library.ok_inj (warm.symm.trans failed)) Bool.false_ne_true
  | unaddressed _ _ none_ => exact absurd none_ addressed
  | held _ _ _ len place has held =>
    obtain rfl := Library.ok_inj ((neighbours_len_eq a).symm.trans len)
    exact absurd (Library.ok_inj ((unheld _ place has).symm.trans held)) Bool.false_ne_true
  | full _ _ _ len _ _ none_ _ _ _ =>
    obtain rfl := Library.ok_inj ((neighbours_len_eq a).symm.trans len)
    exact .inr (.inr none_)
  | @taken count at_ p _ _ _ _ len place spot tail =>
    cases tail with
    | noCredit _ _ _ credit => exact .inr (.inl credit)
    | write asRef read credit nextUsed forget asMut write readyAt ask =>
      refine .inl ?_
      obtain ⟨-, i, old, row, here, wrote, open', named, -⟩ := resolve4_written table len place spot forget asMut write asRef read ask
      refine ⟨row, ?_, open', named⟩
      rw [wrote]
      exact List.mem_set (List.getElem?_eq_some_iff.mp here).1 row

#print axioms link_quiet
#print axioms openRow_asks
#print axioms openRow6_asks
#print axioms resolve4_asks
#print axioms resolve4_opens

end LinkLayerTop
