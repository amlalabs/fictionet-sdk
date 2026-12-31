import RfcFormTcpCalls.ArrivalEvents
import RfcFormTcpUniqTags
import TcpLayer.Top.Join.RecordOpened

/-! # The pair of a record that an active OPEN started

A segment sent on the record of an active OPEN goes between the two sockets that the OPEN named
(`pair_of_active`), as every connection log there that has a segment or an OPEN (`log_of_active`). Only a reopened connection log sends again after the first one ended, and it keeps the
pair; a later log of another kind has no OPEN, so it sends nothing (`noSegments_of_unopened`). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {Message Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat}
  {log : List (HostEv Message)} {cs : Nat → List (Inc Message)} {cookies : Option Cookie.Tag} {nm : Nat}

/-- The event at a place of a record is the connection log's that the place is in. -/
theorem own_of_incAt {e : Ev Message} {c : Inc Message} : ∀ {zs : List (Inc Message)} {k : Nat},
    (zs.map fun c => c.own).flatten[k]? = some e → incAt zs k = some c → e ∈ c.own
  | [], _, no, _ => nomatch no
  | d :: rest, k, at_, in_ => by
    rw [List.map_cons, List.flatten_cons, List.getElem?_append] at at_
    unfold incAt at in_
    split at in_
    · cases in_
      rw [ite_eq_left ‹_›] at at_
      exact List.mem_of_getElem? at_
    · rw [ite_eq_right ‹_›] at at_
      exact own_of_incAt at_ in_

/-- The event at a place of a record is of one of its connection logs, and has that log's pair. -/
theorem log_at {own : Secret → LocalConfig} {cfg : EndpointConfig} {tl : List (Tagged Message)} {zs : List (Inc Message)}
    {stale : Inc Message → Nat → List (Option Bool)} {handed : Inc Message → Bool}
    (record : RecReads own secret tolPpm cfg tl zs stale handed) {y : Tagged Message} {i : Nat}
    (at_ : tl[i]? = some y) : ∃ (k : Nat) (c : Inc Message), zs[k]? = some c ∧ y.ev ∈ c.own ∧ TagOk c.pair y := by
  obtain ⟨c, inc, tag⟩ := record.tagAt at_
  obtain ⟨k, place⟩ := List.mem_iff_getElem?.mp (incAt_mem _ _ _ inc)
  exact ⟨k, c, place, own_of_incAt (by rw [← record.ownEvents, List.getElem?_map, at_]; rfl) inc, tag⟩

/-- A later connection log on the record of an active OPEN that takes over no segment has none, and no OPEN. -/
theorem quiet_of_carried (reads : HostReads cfgOf secret tolPpm tcpEndpointConfig log cs cookies)
    (openFirst : OpenFirst (subLog nm log))
    {pair : Option (Lookup.Pair Address)} {t : Nat} {here : Address} {port : UInt16} {remote : Lookup.Socket Address}
    {b : Bool} {route : Option (List Nat)}
    (opened : ⟨pair, some (.active port remote), .entry (.user t (.openActive (some here) b route))⟩ ∈ subLog nm log)
    {k : Nat} {c : Inc Message} (place : (cs nm)[k + 1]? = some c) (carried : NoSegments (proj (entries c.carried))) :
    NoSegments c.proto ∧ (entries c.log).any Entry.openCall = false := by
  have inside := mem_names_of_conn_mem (mem_subLog opened)
  have record := reads.1 nm inside
  have passiveFirst := passiveFirst_of_hostRules reads.2 nm
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp opened
  obtain rfl := open_index_zero record openFirst passiveFirst at_ rfl
  have unopened : (entries c.log).any Entry.openCall = false := List.any_eq_false.mpr fun e inLog opens => by
    cases e with
    | user t' call =>
      have isOpen : (Ev.entry (Entry.user (Message := Message) t' call)).isOpen = true := by
        cases call <;> first | rfl | cases opens
      obtain ⟨_, first, is⟩ := open_events_first record openFirst passiveFirst _ c place _
        (user_entry_mem (rebuilt_call_not_mem record place) inLog) isOpen
      cases at_.symm.trans first
      cases is
      exact no_openActive_in_later record openFirst passiveFirst at_ rfl
        (activeNoPassiveIcmp_of_hostReads reads inside openFirst _ _ _ _ _ at_ rfl) _ c place (Nat.le_add_left 1 k) _ _ _ _ inLog
    | _ => cases opens
  have none_ := noSegments_of_unopened reads inside (List.mem_of_getElem? place) carried unopened c.own.length
  rw [List.take_length] at none_
  exact ⟨none_, unopened⟩

/-- A connection log on the record of an active OPEN that starts afresh after another has no segment and no OPEN. -/
theorem quiet_of_restart (reads : HostReads cfgOf secret tolPpm tcpEndpointConfig log cs cookies)
    (openFirst : OpenFirst (subLog nm log)) (clean : AllListenStartClean (cs nm))
    {pair : Option (Lookup.Pair Address)} {t : Nat} {here : Address} {port : UInt16} {remote : Lookup.Socket Address}
    {b : Bool} {route : Option (List Nat)}
    (opened : ⟨pair, some (.active port remote), .entry (.user t (.openActive (some here) b route))⟩ ∈ subLog nm log)
    {k : Nat} {c : Inc Message} (place : (cs nm)[k + 1]? = some c) (start : c.start = .fresh ∨ c.start = .listen) :
    NoSegments c.proto ∧ (entries c.log).any Entry.openCall = false :=
  quiet_of_carried reads openFirst opened place (by
    rw [carried_proj_nil (reads.1 nm (mem_names_of_conn_mem (mem_subLog opened))) clean place start]; exact fun _ no => nomatch no)

/-- A connection log on the record of an active OPEN is between the two sockets of the OPEN, or it has no segment and
no OPEN. -/
theorem log_of_active (reads : HostReads cfgOf secret tolPpm tcpEndpointConfig log cs cookies)
    (openFirst : OpenFirst (subLog nm log)) (clean : AllListenStartClean (cs nm))
    {pair : Option (Lookup.Pair Address)} {t : Nat} {here : Address} {port : UInt16} {remote : Lookup.Socket Address}
    {b : Bool} {route : Option (List Nat)}
    (opened : ⟨pair, some (.active port remote), .entry (.user t (.openActive (some here) b route))⟩ ∈ subLog nm log) :
    ∀ c ∈ cs nm, c.pair = ⟨⟨here, port⟩, remote⟩ ∨
      (NoSegments c.proto ∧ (entries c.log).any Entry.openCall = false) := by
  have inside := mem_names_of_conn_mem (mem_subLog opened)
  have record := reads.1 nm inside
  have passiveFirst := passiveFirst_of_hostRules reads.2 nm
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp opened
  obtain rfl := open_index_zero record openFirst passiveFirst at_ rfl
  suffices paired : ∀ (k : Nat) (c : Inc Message), (cs nm)[k]? = some c → c.pair = ⟨⟨here, port⟩, remote⟩ ∨
      (NoSegments c.proto ∧ (entries c.log).any Entry.openCall = false) by
    intro c member
    obtain ⟨k, place⟩ := List.mem_iff_getElem?.mp member
    exact paired k c place
  intro k
  induction k with
  | zero =>
    intro c place
    obtain ⟨j, d, at_j, own, tag⟩ := log_at record at_
    cases j with
    | zero =>
      cases place.symm.trans at_j
      exact .inl (activeOpen_pair (record.2.2.2.2.2.2.2.2 c (List.mem_of_getElem? place)) own tag rfl rfl)
    | succ j =>
      have := no_open_in_later_own record openFirst passiveFirst at_j (Nat.le_add_left 1 j) _ own
      cases this
  | succ k ih =>
    intro d place
    have before := List.getElem?_eq_getElem (Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.mp place).1)
    obtain ⟨b, ⟨-, next, carried⟩, -⟩ := follows_at none _ k _ d record.2.1 before place
    cases start : d.start with
    | fresh => exact .inr (quiet_of_restart reads openFirst clean opened place (.inl start))
    | listen => exact .inr (quiet_of_restart reads openFirst clean opened place (.inr start))
    | resumed => simp only [start] at carried
    | reopened =>
      rw [start] at next
      obtain ⟨r, last, -⟩ := nextStart_reopened _ b (next.resolve_right nofun).symm
      have same := (pairsLinked_at _ k _ d record.2.2.1 before place).resolve_right (by simp [start])
      exact .inl (same.trans ((ih _ before).resolve_right fun none_ =>
        none_.1 _ (List.mem_of_getLast? last) (.inr ⟨r, rfl⟩)))

/-- **The pair of an active OPEN.** Every segment sent on its record names the two sockets of the OPEN. -/
theorem pair_of_active (reads : HostReads cfgOf secret tolPpm tcpEndpointConfig log cs cookies)
    (openFirst : OpenFirst (subLog nm log)) (clean : AllListenStartClean (cs nm))
    {pair : Option (Lookup.Pair Address)} {t : Nat} {here : Address} {port : UInt16} {remote : Lookup.Socket Address}
    {b : Bool} {route : Option (List Nat)}
    (opened : ⟨pair, some (.active port remote), .entry (.user t (.openActive (some here) b route))⟩ ∈ subLog nm log)
    {x : Tagged Message} (member : x ∈ subLog nm log) {tx : Tx} {more : SendMore}
    (sent : x.ev = .entry (.sent tx more)) : x.pair = some ⟨⟨here, port⟩, remote⟩ := by
  obtain ⟨j, place⟩ := List.mem_iff_getElem?.mp member
  obtain ⟨_, c, atC, own, tag⟩ := log_at (reads.1 nm (mem_names_of_conn_mem (mem_subLog member))) place
  rw [tag.2.1 (by rw [sent]; rfl)]
  refine congrArg some ((log_of_active reads openFirst clean opened c (List.mem_of_getElem? atC)).resolve_right
    fun none_ => none_.1 (.sent tx) ?_ (.inl ⟨tx, rfl⟩))
  exact List.mem_filterMap.mpr ⟨.sent tx more, mem_entries (.inl sent) (List.mem_append_right _ own), rfl⟩

#print axioms pair_of_active

end TcpLayerTopJoin
