import LinkLayer.Top.Form.Setters.LearnStep

/-! # Why the link did not take a pair it was taught

`Link::learn` can leave the link as it was. `NotTaken` gives the reason in the state of the rules: the
address belongs to no one station, its pair was updated less than a second ago, or every row of the table
is occupied. `Occupied` says what each row is occupied by. A lookup whose request is not written yet gives
way, except within a second of a request for its address. Nothing of such a lookup is in the rules' state, so
the pairs and the questions on record can be fewer than the rows. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerDisabledV6Eth

set_option autoImplicit false

namespace LinkLayerForm

/-- What holds the row `n` at `t` against a pair the caller teaches, in the rules' state `q`. -/
inductive Occupied (q : _root_.Link.Calls.State) (t : U64) (n : Neighbour) : Prop
  /-- A pair in the table that this host looked up, or asked for within the last second. -/
  | pair {link : _root_.Link.Bytes} {at_ : Nat} (live : LinkLearn.Live n t)
      (held : (⟨0x0800, bytes4 n.address, link⟩, at_) ∈ q.arp.table)
      (needed : n.origin ≠ .Peer ∨ ¬ LinkLearn.Spaced n t)
  /-- A lookup that failed, for as long as its next hop counts as unreachable. -/
  | failed {expiry : Nat} (empty : n.kept = .Empty) (held : (bytes4 n.address, expiry) ∈ q.failed4)
      (waits : t.val < expiry)
  /-- A lookup that asked and has no answer. -/
  | asked {at_ : Nat} (open_ : LinkLearn.Waiting n) (sent : 0 < n.sent.val)
      (held : (bytes4 n.address, at_) ∈ q.arp.unanswered)
  /-- A lookup whose first request has not gone out. The rules have no record of it. If its request is still to
  be written, its address was asked for within the last second. -/
  | unasked (open_ : LinkLearn.Waiting n) (sent : n.sent.val = 0)
      (recent : n.kept = .Wanted → ¬ LinkLearn.Spaced n t)
  /-- A pair out of date that was asked for within the last second. -/
  | ended (kept : n.kept = .Resolved) (old : n.until.val ≤ t.val) (recent : ¬ LinkLearn.Spaced n t)

/-- Why `address` at `mac` was not taken at `t`. -/
inductive NotTaken (c : _root_.Link.Calls.Config) (q : _root_.Link.Calls.State) (s : ArrayLink) (t : U64)
    (address : U32) (mac : Std.Array U8 6#usize) : Prop
  /-- Multicast, or a broadcast address of the interface. -/
  | group (group : c.station.ipv4ArpGroup (bytes4 address) = true)
  /-- Its pair was updated less than a second ago, with another hardware address or at this very time. -/
  | recent {link : _root_.Link.Bytes} {at_ : Nat} (held : (⟨0x0800, bytes4 address, link⟩, at_) ∈ q.arp.table)
      (second : t.val < at_ + 1000) (other : link ≠ mac.val.map _root_.Link.ofWire ∨ at_ = t.val)
  /-- It has no row, and each of the eight rows is occupied. -/
  | full (new : ∀ n ∈ LinkLearn.rows s, n.kept ≠ .Empty → n.address ≠ address)
      (occupied : ∀ n ∈ LinkLearn.rows s, Occupied q t n)

variable {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State} {s x : ArrayLink} {t : U64}

private theorem occupied_of_kept (inv : StateInv c x q) (clock : x.now = t) {n : Neighbour}
    (member : n ∈ x.neighbours.val) (stays : ¬ LinkLearn.GivesWay n t ∧ ¬ LinkLearn.Unasked n t) :
    Occupied q t n := by
  have notFree : ¬ LinkLearn.Free n t := fun free => stays.1 (.inl free)
  cases kept : n.kept with
  | Wanted | Unresolved =>
    have open_ : LinkLearn.Waiting n := by simp [LinkLearn.Waiting, kept]
    by_cases sent : 0 < n.sent.val
    · obtain ⟨last, history⟩ := ((inv.nb_arp_attempts n member (LinkLearn.waiting_iff.mpr open_)).2 sent).2
      obtain ⟨entry, found, time⟩ := List.mem_map.mp (List.mem_of_getLast? history.last_attempt)
      obtain ⟨held, same⟩ := List.mem_filter.mp found
      have same := (of_decide_eq_true same).1
      exact .asked open_ sent (at_ := entry.2) (by rw [← same]; exact held)
    · exact .unasked open_ (by omega) fun wanted spaced => stays.2 ⟨wanted, spaced⟩
  | Resolved =>
    by_cases live : t.val < n.until.val
    · obtain ⟨time, held⟩ := inv.nb_resolved_in_table n member kept (by rw [clock]; exact live)
      refine .pair ⟨kept, live⟩ held.mem ?_
      by_cases made : n.origin = .Peer
      · exact .inr fun spaced => stays.1 (.inr ⟨⟨kept, live⟩, spaced, made⟩)
      · exact .inl made
    · exact .ended kept (Nat.not_lt.mp live)
        fun spaced => notFree (.inr ⟨spaced, Nat.not_lt.mp live, .inr kept⟩)
  | Empty =>
    have spaced : LinkLearn.Spaced n t := by
      unfold LinkLearn.Spaced
      cases asked : n.asked with
      | Never => trivial
      | At time => have := inv.nb_empty_spaced n member kept time asked; rw [clock] at this; exact this
    have waits : t.val < n.until.val :=
      Nat.not_le.mp fun old => notFree (.inr ⟨spaced, old, .inl kept⟩)
    exact .failed kept
      ((inv.nb_arp_cooldown n.address n.until.val (by rw [clock]; exact waits)).mpr ⟨n, member, kept, rfl, rfl⟩) waits

/-- `s` is the link that was taught, and `x` is it at the clock of the rules. -/
private theorem notTaken_of_table (inv : StateInv c x q) (clock : x.now = t) (early : t.val < U64.max)
    (same : x.neighbours = s.neighbours) (keep : x.keep_ms = s.keep_ms)
    (directed : x.ipv4_broadcasts = s.ipv4_broadcasts) (count : x.broadcasts_len = s.broadcasts_len)
    {address : U32} {mac : Std.Array U8 6#usize} {after : List Neighbour}
    (table : LinkLearn.Table s t address mac after) (unchanged : after = LinkLearn.rows s) :
    NotTaken c q s t address mac := by
  have row : ∀ {i : Nat} {n new : Neighbour}, (LinkLearn.rows s)[i]? = some n →
      (LinkLearn.rows s).set i new = LinkLearn.rows s → new = n := by
    intro i n new at_ eq
    have inside := (List.getElem?_eq_some_iff.mp at_).1
    have read := congrArg (·[i]?) eq
    simp only [List.getElem?_set_self inside, at_, Option.some.injEq] at read
    exact read
  have inside : ∀ {i : Nat} {n : Neighbour}, (LinkLearn.rows s)[i]? = some n → n ∈ x.neighbours.val :=
    fun at_ => by rw [same]; exact List.mem_of_getElem? at_
  cases table with
  | group group =>
    have native := LinkLearn.group_iff.mpr (show LinkLearn.Group x address by
      unfold LinkLearn.Group; rw [directed, count]; exact group)
    rw [arp_group4_matches_station x c.station inv.station_broadcasts] at native
    exact .group (Result.ok_injective native)
  | locked _ at_ named live other recent =>
    obtain ⟨time, held⟩ := inv.nb_resolved_in_table _ (inside at_) live.1 (by rw [clock]; exact live.2)
    have updated := held.updated_eq
    refine .recent (named ▸ held.mem) (by omega) (.inl fun eq => other ?_)
    exact Std.Array.ext _ _ (List.map_injective_iff.mpr (fun _ _ h => LinkNdHostRfc.ofWire_inj h) eq)
  | merged _ at_ named live _ =>
    obtain ⟨time, held⟩ := inv.nb_resolved_in_table _ (inside at_) live.1 (by rw [clock]; exact live.2)
    have now := congrArg Neighbour.updated (row at_ unchanged)
    have updated := held.updated_eq
    rw [← now] at updated
    exact .recent (named ▸ held.mem) (by simp only at updated; omega) (.inr updated.symm)
  | renewed _ at_ _ _ stale =>
    have eq := row at_ unchanged
    refine absurd ⟨by rw [← eq]; rfl, ?_⟩ stale
    rw [← eq]
    have positive : 0 < s.keep_ms.val := by rw [← keep, inv.keep_ms_eq, KEEP_MS]; decide
    show t.val < (core.num.U64.saturating_add t s.keep_ms).val
    rw [core.num.U64.saturating_add_val_eq]
    have most : UScalar.max .U64 = U64.max := by simp [U64.max, U64.numBits]
    omega
  | added _ new at_ _ =>
    have eq := row at_ unchanged
    exact absurd (by rw [← eq]; rfl) (new _ (List.mem_of_getElem? at_) (by rw [← eq]; simp [LinkLearn.taught]))
  | full _ new none_ =>
    exact .full new fun n member => occupied_of_kept inv clock (by rw [same]; exact member) (none_ n member)

variable {c₀ : _root_.Link.Calls.Config} {l : List LinkConfigEv} {h : LinkCrossed} {address : U32}
  {mac : Std.Array U8 6#usize} {held : Bool}

/-- Ethernet with IPv6. Every call of the stack comes before the last millisecond of the clock. -/
theorem LinkClockRel.not_taken (rel : LinkClockRel c₀ s t l h) (early : t.val < U64.max)
    (ran : Link.learn Mem s address mac t .Yes .No = ok (held, s)) :
    ∃ cs, Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs ∧
      NotTaken (effectiveConfig c₀ cs) cs.state s t address mac := by
  obtain ⟨_, out, native, _, learned, _⟩ := rel.learn_step address mac
  rw [ran, ok.injEq, Prod.mk.injEq] at native
  obtain ⟨_, rfl⟩ := native
  obtain ⟨cs, body⟩ := rel
  exact ⟨cs, body.at_target.runs, notTaken_of_table (s := s) body.at_target.inv rfl early rfl rfl rfl rfl learned.table rfl⟩

/-- Ethernet without IPv6. -/
theorem DisabledV6EthClockRel.not_taken (rel : DisabledV6EthClockRel c₀ s t l h)
    (ran : Link.learn Mem s address mac t .Yes .No = ok (held, s)) :
    ∃ cs, Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs ∧
      NotTaken (effectiveConfig c₀ cs) cs.state s t address mac := by
  obtain ⟨_, out, native, _, learned, _⟩ := rel.learn_step address mac
  rw [ran, ok.injEq, Prod.mk.injEq] at native
  obtain ⟨_, rfl⟩ := native
  obtain ⟨_, cs, body⟩ := rel
  have early : t.val < U64.max := body.inv.now_lt_max
  refine ⟨cs, body.runs, ?_⟩
  cases notTaken_of_table (s := s) body.inv.shadow rfl early rfl rfl rfl rfl learned.table rfl with
  | group group => exact .group group
  | recent held second other => exact .recent held second other
  | full new occupied =>
    refine .full new fun n member => ?_
    cases occupied n member with
    | pair live held needed => exact .pair live held needed
    | failed empty held waits => exact .failed empty held waits
    | asked open_ sent held => exact .asked open_ sent held
    | unasked open_ sent recent => exact .unasked open_ sent recent
    | ended kept old recent => exact .ended kept old recent

end LinkLayerForm
