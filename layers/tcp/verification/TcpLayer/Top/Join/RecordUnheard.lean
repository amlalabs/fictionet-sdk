import TcpLayer.Top.Join.RecordHeld

/-! # Until its first segment comes, the record of an active OPEN is in its first connection log

A record leaves a connection log for one that goes on only by a segment that reopens it (`reopened_of_going`), so
before any segment came it is in the log that the OPEN began (`first_log`). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {Message Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {log : List (HostEv Message)} {cs : Nat → List (Inc Message)} {cookies : Option Cookie.Tag} {nm : Nat}

theorem first_log (reads : HostReads cfgOf secret tolPpm tcpEndpointConfig log cs cookies)
    (openFirst : OpenFirst (subLog nm log)) (clean : AllListenStartClean (cs nm))
    {pair : Option (Lookup.Pair Address)} {t : Nat} {here : Address} {port : UInt16} {remote : Lookup.Socket Address}
    {b : Bool} {route : Option (List Nat)}
    (opened : ⟨pair, some (.active port remote), .entry (.user t (.openActive (some here) b route))⟩ ∈ subLog nm log)
    {z : Inc Message} (last : (cs nm).getLast? = some z)
    (loud : ¬ (NoSegments z.proto ∧ (entries z.log).any Entry.openCall = false)) {n : Nat}
    (inside : n < (subLog nm log).length)
    (unheard : ∀ x ∈ (subLog nm log).take n, ∀ r m, x.ev ≠ .entry (.received r m)) :
    ∃ c, (cs nm)[0]? = some c ∧ c.carried = [] ∧ n < c.own.length ∧ c.own <+: (subLog nm log).map Tagged.ev := by
  have record := reads.1 nm (mem_names_of_conn_mem (mem_subLog opened))
  have events := record.ownEvents
  have count := congrArg List.length events
  rw [List.length_map] at count
  cases logs : cs nm with
  | nil => rw [logs] at last; cases last
  | cons c rest =>
    have at0 : (cs nm)[0]? = some c := by rw [logs]; rfl
    have carried := (first_of_recReads record at0).2
    rw [logs, List.map_cons, List.flatten_cons] at events count
    refine ⟨c, rfl, carried, ?_, events ▸ List.prefix_append _ _⟩
    cases rest with
    | nil => simpa [count] using inside
    | cons e more =>
      by_contra over
      obtain ⟨x, m, _, _, ends, -⟩ :=
        reopened_of_going reads openFirst clean opened last loud at0 (e := e) (by rw [logs]; rfl)
      rw [Conn.log, carried, List.nil_append] at ends
      obtain ⟨k, at_⟩ := List.mem_iff_getElem?.mp (List.mem_of_getLast? ends)
      have small := (List.getElem?_eq_some_iff.mp at_).1
      rw [← List.getElem?_append_left small, ← events, List.getElem?_map, Option.map_eq_some_iff] at at_
      obtain ⟨y, place, is⟩ := at_
      exact unheard y (List.mem_of_getElem? ((List.getElem?_take_of_lt (by omega)).trans place)) x m is

#print axioms first_log

end TcpLayerTopJoin
