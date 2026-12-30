import TcpLayer.Top.Calls.RecordPlaces
import TcpLayer.Top.Calls.RecordRules
import TcpLayer.Top.Calls.RecordStarts

/-! # The first connection on the record of a dial holds its segments

No later connection of the record sends or takes one (`segment_in_first`), so none is there after the dial ended (`none_after_end`). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpProtoSpec.HostCalls.Uniq (mem_subLog proj_append)
open TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

/-- An active OPEN between the two sockets. -/
def Dials {Message : Type} (pair : Lookup.Pair Address) (x : Tagged Message) : Prop :=
  ∃ ends t b route, x = ⟨ends, some (.active pair.localSocket.port pair.remoteSocket),
    .entry (.user t (.openActive (some pair.localSocket.address) b route))⟩

variable {Message Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {log : List (HostEv Message)} {cs : Nat → List (Inc Message)} {cookies : Option Cookie.Tag} {nm : Nat}
  {pair : Lookup.Pair Address} {x y : Tagged Message}

/-- A segment of the record is one of the protocol's trace. -/
private theorem segment_event (segment : (∃ tx m, y.ev = .entry (.sent tx m)) ∨ ∃ rx m, y.ev = .entry (.received rx m)) :
    ∃ e p, y.ev = .entry e ∧ e.event? = some p ∧ ((∃ tx, p = .sent tx) ∨ ∃ rx, p = .received rx) := by
  rcases segment with ⟨tx, _, is⟩ | ⟨rx, _, is⟩
  · exact ⟨_, _, is, rfl, .inl ⟨tx, rfl⟩⟩
  · exact ⟨_, _, is, rfl, .inr ⟨rx, rfl⟩⟩

/-- The first log of a record has the first events. -/
theorem logs_split (reads : HostReads cfgOf secret tolPpm tcpEndpointConfig log cs cookies) (named : nm ∈ names log) :
    ∃ d rest, cs nm = d :: rest ∧ d.log = d.own ∧ (subLog nm log).map Tagged.ev = d.own ++ (rest.map fun c => c.own).flatten := by
  have record := reads.1 nm named
  obtain ⟨⟨d, rest, split, -, carried⟩, -⟩ := id record
  exact ⟨d, rest, split, by rw [Conn.log, carried, List.nil_append], by rw [record.ownEvents, split]; rfl⟩

/-- The segments on the record of a dial are in its first log. -/
theorem segment_in_first (reads : HostReads cfgOf secret tolPpm tcpEndpointConfig log cs cookies)
    (rules : RecordRules log) (dials : Dials pair x) (opened : x ∈ subLog nm log) {d : Inc Message}
    {rest : List (Inc Message)} (split : cs nm = d :: rest)
    (events : (subLog nm log).map Tagged.ev = d.own ++ (rest.map fun c => c.own).flatten) {n : Nat} (there : (subLog nm log)[n]? = some y)
    (segment : (∃ tx m, y.ev = .entry (.sent tx m)) ∨ ∃ rx m, y.ev = .entry (.received rx m)) : n < d.own.length := by
  obtain ⟨e, p, is, event, segment⟩ := segment_event segment
  obtain ⟨_, _, _, _, rfl⟩ := dials
  have named := mem_names_of_conn_mem (mem_subLog opened)
  have clean := clean_of_dial reads named (rules.stays nm) (rules.first nm) opened
  by_contra late
  have own := congrArg (·[n]?) events
  simp only [List.getElem?_map, there, List.getElem?_append_right (Nat.le_of_not_lt late), Option.map_some] at own
  -- A later log has no segment.
  obtain ⟨_, among, inside⟩ := List.mem_flatten.mp (List.mem_of_getElem? own.symm)
  obtain ⟨c, later, rfl⟩ := List.mem_map.mp among
  obtain ⟨k, at_⟩ := List.mem_iff_getElem?.mp later
  have place : (cs nm)[k + 1]? = some c := by rw [split]; exact at_
  have start := TcpLayerLate.starts_anew (reads.1 nm named) (rules.stays nm) clean place
  refine (quiet_of_restart reads (rules.first nm) clean opened place start).1 p ?_ segment
  exact List.mem_filterMap.mpr ⟨e, mem_entries (.inl is) (List.mem_append_right _ inside), event⟩

/-- **After a dial ended no segment is put on its record.** In `reads` all logs of the name have ended. -/
theorem none_after_end {more : List (HostEv Message)} {cs' : Nat → List (Inc Message)}
    (reads : HostReads cfgOf secret tolPpm tcpEndpointConfig log cs cookies)
    (reads' : HostReads cfgOf secret tolPpm tcpEndpointConfig (log ++ more) cs' cookies) (rules : RecordRules (log ++ more))
    (opened : x ∈ subLog nm log) (dials : Dials pair x) (over : ∀ c ∈ cs nm, ended c.proto = true)
    (there : y ∈ subLog nm more) :
    ¬ ((∃ tx m, y.ev = .entry (.sent tx m)) ∨ ∃ rx m, y.ev = .entry (.received rx m)) := fun segment => by
  have joined : subLog nm (log ++ more) = subLog nm log ++ subLog nm more := TcpLayerTopRecoverable.subLog_append ..
  have opened' : x ∈ subLog nm (log ++ more) := joined ▸ List.mem_append_left _ opened
  have named' := mem_names_of_conn_mem (mem_subLog opened')
  obtain ⟨c, _, split, whole, events⟩ := logs_split reads (mem_names_of_conn_mem (mem_subLog opened))
  obtain ⟨d, _, split', whole', events'⟩ := logs_split reads' named'
  obtain ⟨j, at_⟩ := List.mem_iff_getElem?.mp there
  have place : (subLog nm (log ++ more))[(subLog nm log).length + j]? = some y := by
    rw [joined, List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left, at_]
  have inside := segment_in_first reads' rules dials opened' split' events' place segment
  have short : c.own.length ≤ (subLog nm log).length := by
    have := congrArg List.length events
    simp only [List.length_map, List.length_append] at this
    omega
  obtain ⟨rest, isRest⟩ : c.own <+: d.own := by
    refine List.prefix_of_prefix_length_le (l₃ := (subLog nm (log ++ more)).map Tagged.ev) ?_ ⟨_, events'.symm⟩ (by omega)
    rw [joined, List.map_append, events, List.append_assoc]
    exact List.prefix_append ..
  have own : d.own[(subLog nm log).length + j]? = some y.ev := by
    rw [← List.getElem?_append_left inside, ← events', List.getElem?_map, place]; rfl
  rw [← isRest, List.getElem?_append_right (short.trans (Nat.le_add_right _ j))] at own
  obtain ⟨_, -, -, trace⟩ := (reads'.1 nm named').2.2.2.2.2.2.2.2 d (by rw [split']; exact List.mem_cons_self)
  have proto : proj (entries d.log) = c.proto ++ proj (entries rest) := by
    rw [Conn.proto, ← proj_append, ← entries_append, whole, whole', isRest]
  obtain ⟨e, p, is, event, -⟩ := segment_event segment
  refine Bool.eq_false_iff.mp (Uniq.ended_prefix_false (proto ▸ trace.2.2.2.2.1) (List.ne_nil_of_mem (a := p) ?_))
    (over c (by rw [split]; exact List.mem_cons_self))
  exact List.mem_filterMap.mpr ⟨e, mem_entries (.inl is) (List.mem_of_getElem? own), event⟩

end TcpTop
