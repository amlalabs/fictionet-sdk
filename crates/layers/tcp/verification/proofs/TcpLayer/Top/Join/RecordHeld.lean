import TcpLayer.Lemmas.Cookie.OwnRebuilt
import TcpLayer.Lemmas.Recoverable.Extend
import TcpLayer.Top.Join.RecordPair

/-! # The record of an active OPEN holds its pair from the OPEN on

`held_since_open`: while the connection of an active OPEN goes on, its record held the TCB between the two sockets of
the OPEN at every place of the log after the OPEN. RFC 9293 3.10.1: an active OPEN creates the TCB. The record leaves
one connection log for the next only by a SYN that reopens it from TIME-WAIT, and the next holds the same pair. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {Message Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat}
  {log : List (HostEv Message)} {cs : Nat → List (Inc Message)} {cookies : Option Cookie.Tag} {nm : Nat}

/-- Where a record is after `n` events: in its `k`-th connection log, after `j` of that log's own events. -/
theorem current_at : ∀ {zs : List (Inc Message)} (n : Nat), zs ≠ [] → ∃ k d j, zs[k]? = some d ∧
    current zs n = some (d, d.carried ++ d.own.take j) ∧ (k = 0 → j = n) ∧
      (j < d.own.length ∨ zs.getLast? = some d)
  | [], _, some_ => (some_ rfl).elim
  | [c], n, _ => ⟨0, c, n, rfl, rfl, fun _ => rfl, .inr rfl⟩
  | c :: e :: rest, n, _ => by
    unfold current
    split
    · exact ⟨0, c, n, rfl, rfl, fun _ => rfl, .inl ‹_›⟩
    · obtain ⟨k, d, j, place, now_, -, left⟩ := current_at (zs := e :: rest) (n - c.own.length) (List.cons_ne_nil _ _)
      exact ⟨k + 1, d, j, place, now_, nofun, by rwa [List.getLast?_cons_cons]⟩

/-- The first segment that a connection processes is the peer's SYN (RFC 9293 3.10.7.2). -/
theorem peerSyn_of_first {net : Network} {cfg : LocalConfig} {a : Agreed} {y : Rx} (recv : RecvOk net cfg a [] y)
    (taken : y.d.action = .process) : (peerSyn [.received y]).isSome = true := by
  have action := recv.action
  have start : phase a [] = .start := phase_of_noSegments fun _ no => nomatch no
  have syn : y.seg.header.flags.syn = true := by
    simp only [ActionOk, start, taken] at action
    grind
  simp [peerSyn, rxs, Event.rx?, Segment.isSyn, syn, taken]

/-- A connection log that reopened carries the peer's SYN. -/
theorem carries_syn {cfgOf : Secret → LocalConfig} {cfg : EndpointConfig} {tl : List (Tagged Message)} {zs : List (Inc Message)}
    {stale : Inc Message → Nat → List (Option Bool)} {handed : Inc Message → Bool}
    (record : RecReads cfgOf secret tolPpm cfg tl zs stale handed) {d : Inc Message} (member : d ∈ zs)
    {old : List (Ev Message)} {y : Rx} {m : RecvMore} (carried : d.carried = reopenCarried old y m)
    (taken : y.d.action = .process) : (peerSyn (proj (entries d.carried))).isSome = true := by
  obtain ⟨net, -, -, trace⟩ := record.2.2.2.2.2.2.2.2 d member
  have is : proj (entries d.log) = [] ++ Event.received y :: pevs d :=
    (proto_eq_carried_append_pevs d).trans (by rw [carried, reopenCarried_proj]; rfl)
  have first := trace.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2 ([], .received y) (is ▸ mem_withPrefix_split _ _ _)
  rw [carried, reopenCarried_proj]
  exact peerSyn_of_first first.2.2.2.2.2.2 taken

/-- A log with an active OPEN and no passive one does not listen: its last OPEN is active. -/
theorem active_of_opened {evs : List (Ev Message)} {t : Nat} {here : Option Address} {b : Bool}
    {route : Option (List Nat)} (inside : .user t (.openActive here b route) ∈ entries evs)
    (none_ : ∀ t' w, .user t' (.openPassive w) ∉ entries evs) : listens evs = false ∧ activeOpen evs = true := by
  constructor
  · by_contra yes
    obtain ⟨t', call, member, passive⟩ := lastCall_some (by simpa [listens] using yes)
    cases call <;> first | exact none_ _ _ member | cases passive
  · unfold activeOpen
    cases last : lastCall (entries evs) _ with
    | none =>
      cases List.filterMap_eq_nil_iff.mp (List.head?_eq_none_iff.mp last) _ (List.mem_reverse.mpr inside)
    | some v =>
      obtain ⟨t', call, member, is⟩ := lastCall_some last
      cases call <;> first | (cases is; rfl) | exact (none_ _ _ member).elim | cases is

section Dial

variable (reads : HostReads cfgOf secret tolPpm tcpEndpointConfig log cs cookies)
  (openFirst : OpenFirst (subLog nm log))
  {pair : Option (Lookup.Pair Address)} {t : Nat} {here : Address} {port : UInt16} {remote : Lookup.Socket Address}
  {b : Bool} {route : Option (List Nat)}

include reads openFirst

/-- The record of an active OPEN has no passive one. -/
theorem no_passive
    (opened : ⟨pair, some (.active port remote), .entry (.user t (.openActive (some here) b route))⟩ ∈ subLog nm log)
    {d : Inc Message} (member : d ∈ cs nm) (t' : Nat) (w : Option Address) :
    .user t' (.openPassive w) ∉ entries d.log := fun inLog => by
  have record := reads.1 nm (mem_names_of_conn_mem (mem_subLog opened))
  have passiveFirst := passiveFirst_of_hostRules reads.2 nm
  obtain ⟨k, place⟩ := List.mem_iff_getElem?.mp member
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp opened
  obtain rfl := open_index_zero record openFirst passiveFirst at_ rfl
  obtain ⟨_, zero, is⟩ := open_events_first record openFirst passiveFirst k d place _
    (user_entry_mem (rebuilt_call_not_mem record place) inLog) rfl
  cases at_.symm.trans zero
  cases is

/-- The first connection log of the record of an active OPEN starts with the OPEN. -/
theorem open_of_first
    (opened : ⟨pair, some (.active port remote), .entry (.user t (.openActive (some here) b route))⟩ ∈ subLog nm log)
    {d : Inc Message} (place : (cs nm)[0]? = some d) :
    d.own[0]? = some (.entry (.user t (.openActive (some here) b route))) := by
  have record := reads.1 nm (mem_names_of_conn_mem (mem_subLog opened))
  have passiveFirst := passiveFirst_of_hostRules reads.2 nm
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp opened
  obtain rfl := open_index_zero record openFirst passiveFirst at_ rfl
  obtain ⟨rest, split⟩ : ∃ rest, cs nm = d :: rest := by
    cases is : cs nm with
    | nil => rw [is] at place; cases place
    | cons e rest => rw [is] at place; cases place; exact ⟨rest, rfl⟩
  have zero := congrArg (·[0]?) record.ownEvents
  simp only [List.getElem?_map, at_, Option.map_some, split, List.map_cons, List.flatten_cons] at zero
  cases own : d.own with
  | cons e more => rw [own] at zero; exact zero.symm
  | nil =>
    rw [own, List.nil_append] at zero
    obtain ⟨l, inRest, member⟩ := List.mem_flatten.mp (List.mem_of_getElem? zero.symm)
    obtain ⟨z, inZ, rfl⟩ := List.mem_map.mp inRest
    obtain ⟨k, atZ⟩ := List.mem_iff_getElem?.mp inZ
    cases no_open_in_later_own record openFirst passiveFirst (k := k + 1) (by rw [split]; exact atZ)
      (Nat.le_add_left 1 k) _ member

/-- A record with an active OPEN goes from each log to the next by a segment that reopens it, up to a log that has a
segment or an OPEN. -/
theorem reopened_before (clean : AllListenStartClean (cs nm))
    (opened : ⟨pair, some (.active port remote), .entry (.user t (.openActive (some here) b route))⟩ ∈ subLog nm log)
    {c : Inc Message} {j : Nat} {k : Nat} (at_ : (cs nm)[k + 1 + j]? = some c)
    (loud : ¬ (NoSegments c.proto ∧ (entries c.log).any Entry.openCall = false)) {d e : Inc Message}
    (before : (cs nm)[k]? = some d) (place : (cs nm)[k + 1]? = some e) :
    ∃ x m y m', d.log.getLast? = some (.entry (.received x m)) ∧ y.d.action = .process ∧
      e.carried = reopenCarried d.log y m' ∧ x.d.action = .reopen := by
  have record := reads.1 nm (mem_names_of_conn_mem (mem_subLog opened))
  have next {k : Nat} {d e : Inc Message} (before : (cs nm)[k]? = some d) (place : (cs nm)[k + 1]? = some e) :
      (NoSegments e.proto ∧ (entries e.log).any Entry.openCall = false) ∨
        ∃ x m y m', d.log.getLast? = some (.entry (.received x m)) ∧ y.d.action = .process ∧
          e.carried = reopenCarried d.log y m' ∧ x.d.action = .reopen := by
    obtain ⟨_, ⟨-, begins, carried⟩, -⟩ := follows_at none _ k d e record.2.1 before place
    cases start : e.start with
    | fresh => exact .inl (quiet_of_restart reads openFirst clean opened place (.inl start))
    | listen => exact .inl (quiet_of_restart reads openFirst clean opened place (.inr start))
    | resumed => simp only [start] at carried
    | reopened =>
      simp only [start] at carried
      obtain ⟨x, y, m, is⟩ := carried
      refine .inr ⟨x, m, y, m, is.1, is.2.1, is.2.2, ?_⟩
      obtain ⟨_, whole⟩ := List.getLast?_eq_some_iff.mp is.1
      have proto : d.toConn.proto.getLast? = some (.received x) := by
        rw [Conn.proto, whole, TcpLayerTopJoin.entries_append, proj_append]
        simp [entries, proj, Entry.event?]
      have := begins.resolve_right fun listens_ => nomatch start.symm.trans listens_.2
      rw [start, nextStart, proto] at this
      by_contra other
      simp only [other, ↓reduceIte] at this
      split at this <;> cases this
  refine (next before place).resolve_left fun quiet => loud ?_
  have on : ∀ j z, (cs nm)[k + 1 + j]? = some z → NoSegments z.proto ∧ (entries z.log).any Entry.openCall = false := by
    intro j
    induction j with
    | zero => intro z at_; cases place.symm.trans at_; exact quiet
    | succ j ih =>
      intro z at_
      have old := List.getElem?_eq_getElem (Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.mp at_).1)
      refine (next old at_).resolve_right fun ⟨x, m, _, _, ends, _⟩ => (ih _ old).1 (.received x) ?_ (.inr ⟨x, rfl⟩)
      exact List.mem_filterMap.mpr ⟨.received x m, mem_entries (.inl rfl) (List.mem_of_getLast? ends), rfl⟩
  exact on j c at_

/-- So does a record whose last log has a segment or an OPEN, all the way. -/
theorem reopened_of_going (clean : AllListenStartClean (cs nm))
    (opened : ⟨pair, some (.active port remote), .entry (.user t (.openActive (some here) b route))⟩ ∈ subLog nm log)
    {c : Inc Message} (last : (cs nm).getLast? = some c)
    (loud : ¬ (NoSegments c.proto ∧ (entries c.log).any Entry.openCall = false)) {k : Nat} {d e : Inc Message}
    (before : (cs nm)[k]? = some d) (place : (cs nm)[k + 1]? = some e) :
    ∃ x m y m', d.log.getLast? = some (.entry (.received x m)) ∧ y.d.action = .process ∧
      e.carried = reopenCarried d.log y m' ∧ x.d.action = .reopen := by
  have small := (List.getElem?_eq_some_iff.mp place).1
  refine reopened_before reads openFirst clean opened (j := (cs nm).length - 1 - (k + 1)) ?_ loud before place
  rw [← last, List.getLast?_eq_getElem?]
  congr 1
  omega

/-- **The record of an active OPEN holds its pair from the OPEN on.** -/
theorem held_since_open (clean : AllListenStartClean (cs nm)) {i : Nat}
    (opened : log[i]? = some
      (.conn nm ⟨pair, some (.active port remote), .entry (.user t (.openActive (some here) b route))⟩))
    {c : Inc Message} (last : (cs nm).getLast? = some c) (going : ended c.proto = false)
    (loud : ¬ (NoSegments c.proto ∧ (entries c.log).any Entry.openCall = false)) {j : Nat} (after : i < j) :
    nm ∈ names (log.take j) ∧ (recordAt cs (log.take j) nm).tcbs = [⟨⟨here, port⟩, remote⟩] := by
  have early := List.mem_of_getElem? ((List.getElem?_take_of_lt after).trans opened)
  have dialled := TcpLayerCookie.mem_subLog_of_conn_mem' (List.mem_of_getElem? opened)
  have record := reads.1 nm (mem_names_of_conn_mem (List.mem_of_getElem? opened))
  refine ⟨mem_names_of_conn_mem early, ?_⟩
  obtain ⟨k, d, n, place, now_, first, stays⟩ := current_at (zs := cs nm) (subLog nm (log.take j)).length
    fun none_ => by rw [none_] at last; cases last
  have member := List.mem_of_getElem? place
  have whole : d.log = (d.carried ++ d.own.take n) ++ d.own.drop n := by
    rw [List.append_assoc, List.take_append_drop]; rfl
  have proto : proj (entries d.log) =
      proj (entries (d.carried ++ d.own.take n)) ++ proj (entries (d.own.drop n)) := by
    rw [← proj_append, ← Uniq.entries_append, ← whole]
  -- The connection of the place goes on there.
  have live : ended (proj (entries (d.carried ++ d.own.take n))) = false := by
    by_cases final : (cs nm).getLast? = some d
    · cases last.symm.trans final
      exact TcpLayerTopRecoverable.ended_prefix_false _ _ ((congrArg ended proto).symm.trans going)
    · have small := stays.resolve_right final
      have more : k + 1 < (cs nm).length := by
        refine Nat.lt_of_le_of_ne (List.getElem?_eq_some_iff.mp place).1 fun end_ => final ?_
        rw [List.getLast?_eq_getElem?, ← end_, Nat.add_sub_cancel, place]
      obtain ⟨x, m, _, _, ends, -⟩ := reopened_of_going reads openFirst clean dialled last loud place
        (List.getElem?_eq_getElem more)
      obtain ⟨_, -, -, trace⟩ := record.2.2.2.2.2.2.2.2 d member
      refine Uniq.ended_prefix_false (proto ▸ trace.2.2.2.2.1) (List.ne_nil_of_mem (a := .received x) ?_)
      rw [whole, List.getLast?_append_of_ne_nil _ (by simpa using small)] at ends
      exact List.mem_filterMap.mpr ⟨.received x m, mem_entries (.inl rfl) (List.mem_of_getLast? ends), rfl⟩
  -- It is past the start, or the OPEN is in it.
  have opens : phase d.agreed (proj (entries (d.carried ++ d.own.take n))) ≠ .start ∨
      .user t (.openActive (some here) b route) ∈ entries (d.carried ++ d.own.take n) := by
    cases k with
    | zero =>
      obtain rfl := first rfl
      have some_ := List.length_pos_of_mem (TcpLayerCookie.mem_subLog_of_conn_mem' early)
      refine .inr (mem_entries (.inl rfl) (List.mem_append_right _ (List.mem_of_getElem? (i := 0) ?_)))
      rw [List.getElem?_take_of_lt some_, open_of_first reads openFirst dialled place]
    | succ k =>
      obtain ⟨_, _, y, m, -, taken, carried, -⟩ := reopened_of_going reads openFirst clean dialled last loud
        (List.getElem?_eq_getElem (Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.mp place).1)) place
      have syn := peerSyn_isSome_mono _ (proj (entries (d.own.take n))) (carries_syn record member carried taken)
      rw [← proj_append, ← Uniq.entries_append] at syn
      refine .inl fun start => ?_
      have none_ := phase_eq_start_iff d.agreed (proj (entries (d.carried ++ d.own.take n)))
      simp [start, isStartPhase] at none_
      simp [none_.1] at syn
  have same : d.pair = ⟨⟨here, port⟩, remote⟩ := by
    refine (log_of_active reads openFirst clean dialled d member).resolve_right fun quiet => ?_
    rcases opens with begun | inside
    · exact begun (phase_of_noSegments fun w inside =>
        quiet.1 w (proto.symm ▸ List.mem_append_left _ inside : w ∈ proj (entries d.log)))
    · refine List.any_eq_false.mp quiet.2 (.user t (.openActive (some here) b route)) ?_ rfl
      rw [whole, Uniq.entries_append]
      exact List.mem_append_left _ inside
  unfold recordAt stateOf
  rw [now_]
  simp only [live, same]
  rcases opens with begun | inside
  · simp [begun]
  · obtain ⟨no, yes⟩ := active_of_opened inside fun t' w passive =>
      no_passive reads openFirst dialled member t' w (by
        rw [whole, Uniq.entries_append]; exact List.mem_append_left _ passive)
    simp [no, yes]

end Dial

#print axioms held_since_open

end TcpLayerTopJoin
