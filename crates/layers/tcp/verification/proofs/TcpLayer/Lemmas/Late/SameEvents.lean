import RfcFormTcpTimerRecords
import TcpLayer.Lemmas.ReceiveGives.NoReopen

/-! # The last logs of a record have the same events in every reading

No arrival reopens a connection of its own record (`Stays`), so no log carries an event from the one before
(`carried_quiet`). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq
open TcpLayerReceiveGives

set_option autoImplicit false

namespace TcpLayerLate

variable {Secret M : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig} {tl : List (Tagged M)} {xs ys zs : List (Inc M)}
  {s s₁ s₂ : Inc M → Nat → List (Option Bool)} {h h₁ h₂ : Inc M → Bool}

/-- No log is opened again after one that took over nothing that reopens a connection. -/
theorem not_reopened_next (reads : RecReads cfgOf secret tolPpm cfg tl zs s h) (stays : Stays tl) {k : Nat} {b z : Inc M}
    (before : zs[k]? = some b) (at_ : zs[k + 1]? = some z)
    (carried : ∀ r, .received r ∈ proj (entries b.carried) → r.d.action ≠ .reopen) : z.start ≠ .reopened := fun again => by
  obtain ⟨_, ⟨-, how, -⟩, -, -⟩ := follows_at none zs k b z reads.2.1 before at_
  obtain ⟨r, last, act⟩ := nextStart_reopened b.toConn _ (how.elim (·.symm.trans again) fun h => nomatch again.symm.trans h.2)
  have member : Event.received r ∈ b.proto := List.mem_of_getLast? last
  rw [proto_eq_carried_append_pevs] at member
  refine stays r ?_ act
  rw [reads.2.2.2.2.2.1, proj_entries_flatten]
  exact List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨_, List.mem_of_getElem? before, rfl⟩,
    (List.mem_append.mp member).resolve_left fun inside => carried r inside act⟩

/-- No log is one that was opened again. -/
theorem not_reopened (reads : RecReads cfgOf secret tolPpm cfg tl zs s h) (stays : Stays tl)
    (clean : AllListenStartClean zs) {k : Nat} {z : Inc M} (at_ : zs[k]? = some z) : z.start ≠ .reopened := by
  cases k with
  | zero => rw [(first_of_recReads reads at_).1]; nofun
  | succ k =>
    have before := List.getElem?_eq_getElem (Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.mp at_).1)
    refine not_reopened_next reads stays before at_ fun r carried act => ?_
    rcases carried_events reads clean before with ⟨-, none_⟩ | ⟨-, y, taken, one⟩
    · rw [none_] at carried; cases carried
    · rw [one] at carried
      cases List.mem_singleton.mp carried
      rw [taken] at act; cases act

/-- Every log starts afresh or in LISTEN. -/
theorem starts_anew (reads : RecReads cfgOf secret tolPpm cfg tl zs s h) (stays : Stays tl)
    (clean : AllListenStartClean zs) {k : Nat} {z : Inc M} (at_ : zs[k]? = some z) : z.start = .fresh ∨ z.start = .listen := by
  cases k with
  | zero => exact .inl (first_of_recReads reads at_).1
  | succ k =>
    have again := not_reopened reads stays clean at_
    obtain ⟨_, ⟨-, -, carried⟩, -⟩ := follows_at none zs k _ z reads.2.1
      (List.getElem?_eq_getElem (Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.mp at_).1)) at_
    cases start : z.start with
    | fresh => exact .inl rfl
    | listen => exact .inr rfl
    | reopened => exact (again start).elim
    | resumed => simp only [start] at carried

theorem carried_quiet (reads : RecReads cfgOf secret tolPpm cfg tl zs s h) (stays : Stays tl)
    (clean : AllListenStartClean zs) {k : Nat} {z : Inc M} (at_ : zs[k]? = some z) : proj (entries z.carried) = [] :=
  (carried_events reads clean at_).elim And.right fun ⟨again, _⟩ => (not_reopened reads stays clean at_ again).elim

theorem same_events (left : RecReads cfgOf secret tolPpm cfg tl xs s₁ h₁)
    (right : RecReads cfgOf secret tolPpm cfg tl ys s₂ h₂) (stays : Stays tl) (cleanReopen : AllReopenClean xs)
    (cleanListen : AllListenStartClean xs) (cleanRight : AllListenStartClean ys) (openFirst : OpenFirst tl)
    (passiveFirst : PassiveFirst tl) {c d : Inc M} (lastC : xs.getLast? = some c) (lastD : ys.getLast? = some d)
    (holdsC : tcbsOf c ≠ [] ∨ inListen c = true) (holdsD : tcbsOf d ≠ [] ∨ inListen d = true) : c.proto = d.proto := by
  obtain ⟨-, same | ⟨K, x, y, place⟩⟩ := last_logs left right cleanReopen cleanListen openFirst passiveFirst
    lastC lastD holdsC holdsD
  · unfold Conn.proto; rw [same]
  · rw [proto_eq_carried_append_pevs c, proto_eq_carried_append_pevs d,
      carried_quiet left stays cleanListen place.at_c, carried_quiet right stays cleanRight place.at_d,
      List.nil_append, List.nil_append]
    unfold pevs
    obtain ⟨m, quiet, ⟨-, own⟩ | ⟨-, own⟩⟩ := place.cut <;>
      rw [own, entries_append, proj_append, quiet, List.nil_append]

end TcpLayerLate
