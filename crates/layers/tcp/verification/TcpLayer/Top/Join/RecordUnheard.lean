import TcpLayer.Top.Join.RecordHeld

/-! # Until its first segment comes, the record of an active OPEN is in its first connection log

A record leaves a connection log for one that goes on only by a segment that reopens it (`reopened_of_going`), so
before any segment came it is in the log that the OPEN began (`first_log`), and so is the first segment
(`first_received`). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {Message Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {log : List (HostEv Message)} {cs : Nat → List (Inc Message)} {cookies : Option Cookie.Tag} {nm : Nat}

variable (reads : HostReads cfgOf secret tolPpm tcpEndpointConfig log cs cookies)
  (openFirst : OpenFirst (subLog nm log)) (clean : AllListenStartClean (cs nm))
  {pair : Option (Lookup.Pair Address)} {t : Nat} {here : Address} {port : UInt16} {remote : Lookup.Socket Address}
  {b : Bool} {route : Option (List Nat)}
  (opened : ⟨pair, some (.active port remote), .entry (.user t (.openActive (some here) b route))⟩ ∈ subLog nm log)

include reads openFirst clean opened

/-- What comes before the first segment is in the first log, when a later log has a segment or an OPEN. -/
private theorem in_first {c e z : Inc Message} {more : List (Inc Message)} (logs : cs nm = c :: e :: more)
    (later : z ∈ e :: more) (loud : ¬ (NoSegments z.proto ∧ (entries z.log).any Entry.openCall = false)) {n : Nat}
    (unheard : ∀ x ∈ (subLog nm log).take n, ∀ r m, x.ev ≠ .entry (.received r m)) : n < c.own.length := by
  have record := reads.1 nm (mem_names_of_conn_mem (mem_subLog opened))
  have at0 : (cs nm)[0]? = some c := by rw [logs]; rfl
  have events := record.ownEvents
  rw [logs, List.map_cons, List.flatten_cons] at events
  by_contra over
  obtain ⟨j, at_⟩ := List.mem_iff_getElem?.mp later
  obtain ⟨x, m, _, _, ends, -⟩ := reopened_before reads openFirst clean opened (k := 0) (j := j) (c := z)
    (by rw [logs, Nat.zero_add, Nat.add_comm, List.getElem?_cons_succ]; exact at_) loud at0 (e := e) (by rw [logs]; rfl)
  rw [Conn.log, (first_of_recReads record at0).2, List.nil_append] at ends
  obtain ⟨k, at_⟩ := List.mem_iff_getElem?.mp (List.mem_of_getLast? ends)
  have small := (List.getElem?_eq_some_iff.mp at_).1
  rw [← List.getElem?_append_left small, ← events, List.getElem?_map, Option.map_eq_some_iff] at at_
  obtain ⟨y, place, is⟩ := at_
  exact unheard y (List.mem_of_getElem? ((List.getElem?_take_of_lt (by omega)).trans place)) x m is

theorem first_log {z : Inc Message} (last : (cs nm).getLast? = some z)
    (loud : ¬ (NoSegments z.proto ∧ (entries z.log).any Entry.openCall = false)) {n : Nat}
    (inside : n < (subLog nm log).length)
    (unheard : ∀ x ∈ (subLog nm log).take n, ∀ r m, x.ev ≠ .entry (.received r m)) :
    ∃ c, (cs nm)[0]? = some c ∧ c.carried = [] ∧ n < c.own.length ∧ c.own <+: (subLog nm log).map Tagged.ev := by
  have record := reads.1 nm (mem_names_of_conn_mem (mem_subLog opened))
  have events := record.ownEvents
  cases logs : cs nm with
  | nil => rw [logs] at last; cases last
  | cons c rest =>
    refine ⟨c, rfl, (first_of_recReads record (by rw [logs]; rfl)).2, ?_, by rw [events, logs]; exact List.prefix_append _ _⟩
    cases rest with
    | nil =>
      have count := congrArg List.length events
      simp only [logs, List.length_map, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil] at count
      omega
    | cons e more =>
      rw [logs, List.getLast?_cons_cons] at last
      exact in_first reads openFirst clean opened logs (List.mem_of_getLast? last) loud unheard

/-- **The first segment that came is in the log that the OPEN began.** -/
theorem first_received {n : Nat} {x : Tagged Message} {r : Rx} {m : RecvMore} (place : (subLog nm log)[n]? = some x)
    (came : x.ev = .entry (.received r m))
    (unheard : ∀ x ∈ (subLog nm log).take n, ∀ r m, x.ev ≠ .entry (.received r m)) :
    ∃ c, (cs nm)[0]? = some c ∧ c.carried = [] ∧ n < c.own.length ∧ c.own <+: (subLog nm log).map Tagged.ev := by
  have record := reads.1 nm (mem_names_of_conn_mem (mem_subLog opened))
  have events := record.ownEvents
  obtain ⟨z, inc, -⟩ := record.tagAt place
  cases logs : cs nm with
  | nil => rw [logs] at inc; cases inc
  | cons c rest =>
    refine ⟨c, rfl, (first_of_recReads record (by rw [logs]; rfl)).2, ?_, by rw [events, logs]; exact List.prefix_append _ _⟩
    by_contra over
    rw [logs, incAt, ite_eq_right over] at inc
    have own : .entry (.received r m) ∈ z.own := own_of_incAt (k := n - c.own.length) (zs := rest) (by
      rw [logs, List.map_cons, List.flatten_cons] at events
      rw [← List.getElem?_append_right (Nat.not_lt.mp over), ← events, List.getElem?_map, place, ← came]; rfl) inc
    have later := incAt_mem _ _ _ inc
    obtain ⟨e, more, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem later)
    refine over (in_first reads openFirst clean opened logs later (fun quiet => quiet.1 (.received r) ?_ (.inr ⟨r, rfl⟩)) unheard)
    exact List.mem_filterMap.mpr ⟨.received r m, mem_entries (.inl rfl) (List.mem_append_right _ own), rfl⟩

#print axioms first_log
#print axioms first_received

end TcpLayerTopJoin
