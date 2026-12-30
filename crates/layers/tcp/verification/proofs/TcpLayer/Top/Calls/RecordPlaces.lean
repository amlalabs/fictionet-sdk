import RfcFormTcpHeldEveryReading
import RfcFormTcpUniqOwnExt

/-! # Where the events of one record stand on the log of the host -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq

set_option autoImplicit false

namespace TcpTop

variable {Message : Type} {log : List (HostEv Message)} {nm i j k q : Nat}

/-- An event of a name stands in the name's record behind those that the host logged before. -/
theorem in_record {x : Tagged Message} (at_ : log[q]? = some (.conn nm x)) :
    (subLog nm log)[(subLog nm (log.take q)).length]? = some x := by
  rw [congrArg (subLog nm) (List.take_append_drop (q + 1) log).symm, subLog_append]
  simp [List.take_add_one, at_, subLog_append, subLog]

/-- A record has no fewer events later. -/
theorem count_mono (nm : Nat) (log : List (HostEv Message)) (le : j ≤ k) :
    (subLog nm (log.take j)).length ≤ (subLog nm (log.take k)).length := by
  obtain ⟨more, is⟩ := List.take_prefix_take_left (l := log) le
  rw [← is, subLog_append, List.length_append]
  exact Nat.le_add_right ..

theorem count_succ {x : Tagged Message} (at_ : log[q]? = some (.conn nm x)) :
    (subLog nm (log.take (q + 1))).length = (subLog nm (log.take q)).length + 1 := by
  simp [List.take_add_one, at_, subLog_append, subLog]

/-- The host's event at the place `q` is `x`, and it is of the `k`-th connection of the record `nm`. -/
def InLog (log : List (HostEv Message)) (cs : Nat → List (Inc Message)) (nm k q : Nat) (x : Tagged Message) : Prop :=
  log[q]? = some (.conn nm x) ∧ ∃ before c after j, cs nm = before ++ c :: after ∧ before.length = k ∧
    (subLog nm (log.take q)).length = (before.map fun z => z.own).flatten.length + j ∧ c.own[j]? = some x.ev

/-- Each event of a connection has its place. -/
theorem place_in_log {cs : Nat → List (Inc Message)}
    (owned : (subLog nm log).map Tagged.ev = ((cs nm).map fun z => z.own).flatten) {before after : List (Inc Message)} {c : Inc Message}
    (split : cs nm = before ++ c :: after) {e : Ev Message} (own : c.own[j]? = some e) :
    ∃ q x, x.ev = e ∧ InLog log cs nm before.length q x ∧
      (subLog nm (log.take q)).length = (before.map fun z => z.own).flatten.length + j := by
  have at_ : ((subLog nm log).map Tagged.ev)[(before.map fun z => z.own).flatten.length + j]? = some e := by
    rw [owned, split, List.map_append, List.flatten_append, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, List.map_cons, List.flatten_cons,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp own).1, own]
  rw [List.getElem?_map, Option.map_eq_some_iff] at at_
  obtain ⟨x, place, rfl⟩ := at_
  obtain ⟨q, atLog, count⟩ := subLog_index place
  exact ⟨q, x, rfl, ⟨atLog, before, c, after, j, split, rfl, count, own⟩, count⟩

end TcpTop
