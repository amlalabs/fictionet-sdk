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

theorem carried_quiet (reads : RecReads cfgOf secret tolPpm cfg tl zs s h) (stays : Stays tl)
    (clean : AllListenStartClean zs) {k : Nat} {z : Inc M} (at_ : zs[k]? = some z) : proj (entries z.carried) = [] := by
  rcases carried_events reads clean at_ with ⟨-, none_⟩ | ⟨again, -⟩
  · exact none_
  exfalso
  cases k with
  | zero => rw [(first_of_recReads reads at_).1] at again; cases again
  | succ k =>
    have inside := (List.getElem?_eq_some_iff.mp at_).1
    have before : zs[k]? = some zs[k] := List.getElem?_eq_getElem (by omega)
    obtain ⟨b, ⟨-, how, -⟩, -, -⟩ := follows_at none zs k zs[k] z reads.2.1 before at_
    have next : nextStart zs[k].toConn b = .reopened := by
      rcases how with next | ⟨-, fresh⟩
      · exact next.symm.trans again
      · rw [show z.toConn.start = .reopened from again] at fresh; cases fresh
    obtain ⟨r, last, act⟩ := nextStart_reopened zs[k].toConn b next
    have member : Event.received r ∈ pevs zs[k] := by
      have := List.mem_of_getLast? last
      change _ ∈ zs[k].proto at this
      rw [proto_eq_carried_append_pevs] at this
      refine (List.mem_append.mp this).resolve_left fun carried => ?_
      rcases carried_events reads clean before with ⟨-, none_⟩ | ⟨-, y, taken, one⟩
      · rw [none_] at carried; cases carried
      · rw [one] at carried
        cases List.mem_singleton.mp carried
        rw [taken] at act; cases act
    refine stays r ?_ act
    rw [reads.2.2.2.2.2.1, proj_entries_flatten]
    exact List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩, member⟩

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
