import TcpLayer.Top.Calls.DialHolds
import TcpLayer.Top.Calls.RecordRules
import TcpLayer.Top.Join.RecordPair

/-! # The active OPEN of a connection log is between the connection's sockets

`dials_of_active`: it is the first event of the first connection of its record, and names both sockets (RFC 9293 3.10.1). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopJoin (incAt_split)

set_option autoImplicit false

namespace TcpTop

variable {Message Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat}
  {log : List (HostEv Message)} {cs : Nat → List (Inc Message)} {cookies : Option Cookie.Tag} {nm : Nat}

/-- The active OPEN in a connection log is the first event of the record, between the sockets of the connection. -/
theorem dials_of_active (rules : RecordRules log) (reads : HostReads cfgOf secret tolPpm tcpEndpointConfig log cs cookies)
    (inside : nm ∈ names log) {k : Nat} {c : Inc Message} (place : (cs nm)[k]? = some c) {t : Nat} {here : Option Address} {b : Bool}
    {route : Option (List Nat)} (active : Entry.user t (.openActive here b route) ∈ entries c.log) :
    ∃ q x, (subLog nm (log.take q)).length = 0 ∧ InLog log cs nm k q x ∧ Dials c.pair x := by
  have record := reads.1 nm inside
  have openFirst := rules.first nm
  have passiveFirst := Uniq.passiveFirst_of_hostRules reads.2 nm
  have logged := Uniq.user_entry_mem (Uniq.rebuilt_call_not_mem record place) active
  obtain ⟨x, first, is⟩ := Uniq.open_events_first record openFirst passiveFirst k c place _ logged rfl
  cases k with
  | succ k =>
    exact (Uniq.no_openActive_in_later record openFirst passiveFirst first is.symm
      (Uniq.activeNoPassiveIcmp_of_hostReads reads inside openFirst _ _ _ _ _ first is.symm) _ c place (Nat.le_add_left 1 k)
      _ _ _ _ active).elim
  | zero =>
    unfold Conn.log at logged
    rw [(Uniq.first_of_recReads record place).2, List.nil_append] at logged
    obtain ⟨j, own⟩ := List.mem_iff_getElem?.mp logged
    obtain ⟨rest, split⟩ : ∃ rest, cs nm = [] ++ c :: rest := by
      cases all : cs nm <;> rw [all] at place <;> cases place
      exact ⟨_, rfl⟩
    obtain ⟨q, y, isOpen, inLog, -⟩ := place_in_log record.ownEvents split own
    have onRecord := in_record inLog.1
    obtain ⟨d, inc, tag⟩ := record.tagAt onRecord
    have zero := Uniq.open_index_zero record openFirst passiveFirst onRecord (by rw [isOpen]; rfl)
    refine ⟨q, y, zero, inLog, ?_⟩
    obtain rfl : d = c := by
      rw [zero, split] at inc
      have := incAt_split [] rest c (List.length_pos_of_mem logged)
      exact Option.some.inj (inc.symm.trans this)
    obtain ⟨ends, opens, ev⟩ := y
    cases isOpen
    obtain ⟨la, rfl⟩ := Option.isSome_iff_exists.mp (rules.named nm _ t here b route (List.mem_of_getElem? inLog.1) rfl)
    have named := tag.2.2.2
    cases opens with
    | none => exact named.elim
    | some o =>
      cases o with
      | passive _ => exact named.elim
      | active port remote =>
        have pair := Uniq.activeOpen_pair (record.2.2.2.2.2.2.2.2 d (List.mem_of_getElem? place)) (List.mem_of_getElem? own) tag rfl
          rfl
        exact ⟨ends, t, b, route, by rw [pair]⟩

end TcpTop
