import LinkLayer.Top.Form.StartTick
import LinkLayer.Top.Form.Setters.LearnStep
import LinkLayer.Lemmas.Arp.Table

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
  | failed (empty : n.kept = .Empty) (held : (bytes4 n.address, n.until.val) ∈ q.failed4)
      (waits : t.val < n.until.val)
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

/-- Every row that prevents teaching still claims its address. -/
theorem Occupied.claims {q : _root_.Link.Calls.State} {t : U64} {n : Neighbour}
    (occupied : Occupied q t n) : ArpPlaceClaimed t n := by
  cases occupied with
  | pair live _ _ => exact .inl (by rw [live.1]; nofun)
  | failed _ _ waits => exact .inr waits
  | asked waiting _ _ | unasked waiting _ _ =>
    rcases waiting with kept | kept <;> exact .inl (by rw [kept]; nofun)
  | ended kept _ _ => exact .inl (by rw [kept]; nofun)

/-- With all places occupied, their addresses count separately. -/
theorem distinct_occupied_addresses {q : _root_.Link.Calls.State} {s : ArrayLink} {t : U64}
    (claims : ArpClaimsDistinct (LinkLearn.rows s) t)
    (occupied : ∀ n ∈ LinkLearn.rows s, Occupied q t n) :
    ((LinkLearn.rows s).map fun n => bytes4 n.address).Nodup := by
  rw [List.nodup_iff_eq_of_getElem_eq]
  intro i j hi hj equal
  have iRow : i < (LinkLearn.rows s).length := by simpa only [List.length_map] using hi
  have jRow : j < (LinkLearn.rows s).length := by simpa only [List.length_map] using hj
  have left := (occupied _ (List.getElem_mem iRow)).claims
  have right := (occupied _ (List.getElem_mem jRow)).claims
  have addressEq : ((LinkLearn.rows s)[i]'iRow).address = ((LinkLearn.rows s)[j]'jRow).address :=
    bytes4_inj (by simpa only [List.getElem_map] using equal)
  by_contra different
  exact claims i j different _ _ (List.getElem?_eq_getElem iRow) (List.getElem?_eq_getElem jRow)
    left right addressEq

/-- A refusal with no row for the address has no pair for it in the same reached record. -/
theorem no_pair_of_no_row {q : _root_.Link.Calls.State} {s : ArrayLink} {address : U32}
    (new : ∀ n ∈ LinkLearn.rows s, n.kept ≠ .Empty → n.address ≠ address)
    (held : ∀ entry ∈ q.arp.table, ArpEntryHasRow s entry) :
    ∀ entry ∈ q.arp.table, entry.1.spa ≠ bytes4 address := by
  intro entry member same
  obtain ⟨row, inside, kept, _, named⟩ := held entry member
  exact new row inside (by rw [kept]; nofun) (bytes4_inj (named.trans same))

/-- The recorded contribution of an occupied native row. -/
theorem Occupied.on_record {c₀ : _root_.Link.Calls.Config} {cs : LinkConfigState} {log : List LinkConfigEv}
    {s : ArrayLink} {t : U64} {n : Neighbour}
    (ran : Machines.Rfc.Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) log cs)
    (row : n ∈ s.neighbours.val) (requests : ArpRequestsRecorded s cs.state)
    (sent : LinkLayerArp.UnresolvedRequestsSent s) (occupied : Occupied cs.state t n) :
    bytes4 n.address ∈ cs.state.arp.table.map (·.1.spa) ∨
      bytes4 n.address ∈ cs.state.arp.unanswered.map Prod.fst ∨
      ∃ last, (bytes4 n.address, last) ∈ cs.state.arp.asked ∧ t.val < last + 1000 := by
  have recent (tight : ¬ LinkLearn.Spaced n t) :
      ∃ last, (bytes4 n.address, last) ∈ cs.state.arp.asked ∧ t.val < last + 1000 := by
    unfold LinkLearn.Spaced at tight
    cases asked : n.asked with
    | Never =>
      rw [asked] at tight
      exact (tight trivial).elim
    | At last =>
      rw [asked] at tight
      exact ⟨last.val, requests n row last asked, Nat.lt_of_not_ge tight⟩
  cases occupied with
  | pair _ held _ => exact .inl (List.mem_map_of_mem held)
  | failed _ held _ =>
    obtain ⟨_, asked⟩ := linkConfigRuns_failure_request ran held
    exact .inr (.inl (List.mem_map_of_mem asked))
  | asked _ _ held => exact .inr (.inl (List.mem_map_of_mem held))
  | unasked waiting zero tight =>
    rcases waiting with wanted | unresolved
    · exact .inr (.inr (recent (tight wanted)))
    · exact (Nat.ne_of_gt (sent n row unresolved) zero).elim
  | ended _ _ tight => exact .inr (.inr (recent tight))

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
  | recovered _ at_ _ empty _ =>
    have eq := row at_ unchanged
    rw [← eq] at empty
    cases empty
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

theorem eight_arp_places_counted {q : _root_.Link.Station.State} {others : List _root_.Link.Bytes} (apart : others.Nodup)
    (eight : others.length = 8)
    (used : ∀ a ∈ others, a ∈ q.table.map (·.1.spa) ∨ a ∈ q.unanswered.map Prod.fst ∨
      ∃ time, (a, time) ∈ q.asked ∧ q.clock < time + 1000) :
    8 ≤ q.table.length + q.unanswered.length +
      (q.asked.filter fun x => decide (q.clock < x.2 + 1000 ∧ x.1 ∉ q.unanswered.map Prod.fst ∧
        x.1 ∉ q.table.map (·.1.spa))).length := by
  have within : others ⊆ q.table.map (·.1.spa) ++ q.unanswered.map Prod.fst ++
      (q.asked.filter fun x => decide (q.clock < x.2 + 1000 ∧ x.1 ∉ q.unanswered.map Prod.fst ∧
        x.1 ∉ q.table.map (·.1.spa))).map Prod.fst := by
    intro a member
    by_cases held : a ∈ q.table.map (·.1.spa) ++ q.unanswered.map Prod.fst
    · exact List.mem_append_left _ held
    · obtain ⟨table, unanswered⟩ := not_or.mp (List.mem_append.not.mp held)
      obtain ⟨time, asked, recent⟩ := ((used a member).resolve_left table).resolve_left unanswered
      exact List.mem_append_right _ (List.mem_map.mpr
        ⟨(a, time), List.mem_filter.mpr ⟨asked, decide_eq_true ⟨recent, unanswered, table⟩⟩, rfl⟩)
  simpa [eight, Nat.add_assoc] using (List.Nodup.subperm apart within).length_le

/-- A full teaching refusal counts the eight distinct native rows in the record
from before the caller's clock advance and expiry. -/
theorem eight_occupied_before_teaching {c₀ : _root_.Link.Calls.Config}
    {s : ArrayLink} {t : U64} {before after : LinkConfigState}
    {log : List LinkConfigEv} {ticks : List _root_.Link.Calls.Ev}
    (ran : Machines.Rfc.Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) (log ++ ticks.map .normal) after)
    (prior : Machines.Rfc.Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) log before)
    (just : OnlyTime t.val ticks) (clock : before.state.arp.clock ≤ t.val)
    (claims : ArpClaimsDistinct (LinkLearn.rows s) t)
    (requests : ArpRequestsRecorded s after.state) (sent : LinkLayerArp.UnresolvedRequestsSent s)
    (occupied : ∀ row ∈ LinkLearn.rows s, Occupied after.state t row) :
    8 ≤ before.state.arp.table.length + before.state.arp.unanswered.length +
      (before.state.arp.asked.filter fun x => decide (before.state.arp.clock < x.2 + 1000 ∧
        x.1 ∉ before.state.arp.unanswered.map Prod.fst ∧
        x.1 ∉ before.state.arp.table.map (·.1.spa))).length := by
  obtain ⟨earlier, followed, table, asked, pending, _⟩ := linkConfigRuns_onlyTime_arp just ran
  have same := (linkConfigRuns_agree followed prior).2.arp_eq
  have oldTable : after.state.arp.table.Sublist before.state.arp.table := by
    rw [← same]
    exact table
  have oldAsked : after.state.arp.asked = before.state.arp.asked := by rw [← same]; exact asked
  have oldPending : after.state.arp.unanswered = before.state.arp.unanswered := by rw [← same]; exact pending
  refine eight_arp_places_counted (distinct_occupied_addresses claims occupied) ?_ ?_
  · rw [List.length_map]
    exact LinkLayerArp.nb_len_8 s
  · intro address member
    obtain ⟨row, inside, rfl⟩ := List.mem_map.mp member
    rcases (occupied row inside).on_record ran inside requests sent with pair | waiting | ⟨time, recent, bound⟩
    · exact .inl ((oldTable.map (·.1.spa)).subset pair)
    · exact .inr (.inl (oldPending ▸ waiting))
    · exact .inr (.inr ⟨time, oldAsked ▸ recent, clock.trans_lt bound⟩)

/-- The earlier record itself explains why the native teaching could not install a pair. -/
def PriorArpRefusal (c₀ : _root_.Link.Calls.Config) (before : LinkConfigState) (address : U32) : Prop :=
    (effectiveConfig c₀ before).station.ipv4ArpGroup (bytes4 address) = true ∨
      (∃ entry ∈ before.state.arp.table, entry.1.spa = bytes4 address ∧ before.state.arp.clock < entry.2 + 1000) ∨
      ((∀ entry ∈ before.state.arp.table, entry.1.spa ≠ bytes4 address) ∧
        8 ≤ before.state.arp.table.length + before.state.arp.unanswered.length +
          (before.state.arp.asked.filter fun x => decide (before.state.arp.clock < x.2 + 1000 ∧
            x.1 ∉ before.state.arp.unanswered.map Prod.fst ∧
            x.1 ∉ before.state.arp.table.map (·.1.spa))).length)

/-- A native refusal caused by a recent pair or a full table reads its evidence
from the prior record, before the call's tick and expiry prefix. -/
theorem NotTaken.prior_arp_record {c₀ : _root_.Link.Calls.Config} {s : ArrayLink}
    {beforeClock time : U64} {before after : LinkConfigState}
    {log : List LinkConfigEv} {ticks : List _root_.Link.Calls.Ev}
    {address : U32} {mac : Std.Array U8 6#usize}
    (reason : NotTaken (effectiveConfig c₀ after) after.state s time address mac)
    (arrived : Machines.Rfc.Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) (log ++ ticks.map .normal) after)
    (prior : Machines.Rfc.Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) log before)
    (just : OnlyTime time.val ticks) (clock : before.state.arp.clock ≤ time.val)
    (pairs : LinkArpTableHeld c₀ { s with now := beforeClock } log)
    (requests : LinkArpRequestsRecorded c₀ s log)
    (claims : ArpClaimsDistinct (LinkLearn.rows s) time)
    (sent : LinkLayerArp.UnresolvedRequestsSent s) :
    PriorArpRefusal c₀ before address := by
  cases reason with
  | group group => exact .inl (by rw [linkConfigRuns_normal_settings prior arrived]; exact group)
  | recent found bound _ =>
    obtain ⟨old, followed, table⟩ := linkConfigRuns_onlyTime_table just arrived
    have same := (linkConfigRuns_agree followed prior).2.arp_eq
    have member := table.subset found
    rw [same] at member
    exact .inr (.inl ⟨_, member, rfl, clock.trans_lt bound⟩)
  | full new occupied =>
    have none_ : ∀ entry ∈ before.state.arp.table, entry.1.spa ≠ bytes4 address :=
      no_pair_of_no_row (s := { s with now := beforeClock }) new (pairs.read prior)
    have recorded := (requests.after_time (s' := s) rfl just arrived).read arrived
    exact .inr (.inr ⟨none_, eight_occupied_before_teaching arrived prior just clock claims recorded sent occupied⟩)

/-- Use the real teaching clock and its exact prefix to read a refusal on Ethernet. -/
theorem LinkClockRel.prior_arp_refusal {target : U64}
    (rel : LinkClockRel c₀ s target l h) (time : target.val ≤ t.val) (limit : t.val < U64.max)
    (pairs : LinkArpTableHeld c₀ { s with now := target } l)
    (requests : LinkArpRequestsRecorded c₀ s l) (sent : LinkLayerArp.UnresolvedRequestsSent s)
    (ran : Link.learn Mem s address mac t .Yes .No = ok (held, s)) :
    ∃ cs, Machines.Rfc.Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) l cs ∧ PriorArpRefusal c₀ cs address := by
  obtain ⟨ticks, just, after⟩ := rel.later time
  obtain ⟨_, arrived, why⟩ := after.not_taken limit ran
  have earlier := rel.choose_spec.at_target
  have clock := earlier.inv.clock_eq
  exact ⟨_, earlier.runs, why.prior_arp_record arrived earlier.runs just.1 (clock.trans_le time)
    pairs requests after.choose_spec.at_target.inv.nb_claims_distinct sent⟩

/-- The disabled-IPv6 stage reads the same refusal from the earlier native record. -/
theorem DisabledV6EthClockRel.prior_arp_refusal {target : U64}
    (rel : DisabledV6EthClockRel c₀ s target l h) (time : target.val ≤ t.val) (limit : t.val < U64.max)
    (pairs : LinkArpTableHeld c₀ { s with now := target } l)
    (requests : LinkArpRequestsRecorded c₀ s l) (sent : LinkLayerArp.UnresolvedRequestsSent s)
    (ran : Link.learn Mem s address mac t .Yes .No = ok (held, s)) :
    ∃ cs, Machines.Rfc.Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) l cs ∧ PriorArpRefusal c₀ cs address := by
  obtain ⟨ticks, just, after⟩ := rel.later time limit
  obtain ⟨_, arrived, why⟩ := after.not_taken ran
  have earlier := rel.at_target.choose_spec
  have clock := earlier.inv.shadow.clock_eq
  exact ⟨_, earlier.runs, why.prior_arp_record arrived earlier.runs just.1 (clock.trans_le time)
    pairs requests after.at_target.choose_spec.inv.shadow.nb_claims_distinct sent⟩

#print axioms eight_occupied_before_teaching
#print axioms NotTaken.prior_arp_record
#print axioms LinkClockRel.prior_arp_refusal
#print axioms DisabledV6EthClockRel.prior_arp_refusal

end LinkLayerForm
