import TcpLayer.Lemmas.ReceiveGives.BeforeOpen
import TcpLayer.Lemmas.ReceiveGives.Told

/-! # Where a record goes on with another connection log

* `locate`: an event of the record is in the own events of one of its logs.
* `octets_of_again`: a log followed by one that does not start afresh went back to LISTEN, so it has no octet
  for RECEIVE (`unsynchronized_of_listens`); no arrival reopens a connection of its own record (`Stays`). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq
open TcpLayerRowAsLog

set_option autoImplicit false

namespace TcpLayerReceiveGives

theorem locate {M : Type} {e : Ev M} {after : List (Ev M)} :
    ∀ {zs : List (Inc M)} {before : List (Ev M)}, (zs.map fun z => z.own).flatten = before ++ e :: after →
      ∃ k z u v, zs[k]? = some z ∧ z.own = u ++ e :: v ∧
        before = ((zs.take k).map fun z => z.own).flatten ++ u ∧
        after = v ++ ((zs.drop (k + 1)).map fun z => z.own).flatten
  | [], before, is => by simp at is
  | z :: zs, before, is => by
    rw [List.map_cons, List.flatten_cons] at is
    rcases List.append_eq_append_iff.mp is with ⟨m, long, rest⟩ | ⟨m, long, rest⟩
    · obtain ⟨k, w, u, v, at_, own, front, back⟩ := locate rest
      exact ⟨k + 1, w, u, v, at_, own, by rw [long, front]; simp, by simpa using back⟩
    · cases m with
      | nil =>
        obtain ⟨k, w, u, v, at_, own, front, back⟩ := locate (before := []) rest.symm
        exact ⟨k + 1, w, u, v, at_, own, by
          rw [List.append_nil] at long
          rw [List.take_succ_cons, List.map_cons, List.flatten_cons, List.append_assoc, ← front, List.append_nil, long],
          by simpa using back⟩
      | cons x m =>
        obtain ⟨rfl, is⟩ := List.cons.inj rest
        exact ⟨0, z, before, m, rfl, long, by simp, by simpa using is⟩

variable {Secret M : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig} {tl : List (Tagged M)} {zs : List (Inc M)}
  {s : Inc M → Nat → List (Option Bool)} {h₀ : Inc M → Bool}

theorem octets_of_again (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀) (stays : Stays tl) {k : Nat}
    {z w : Inc M} (atZ : zs[k]? = some z) (atW : zs[k + 1]? = some w) (again : w.start ≠ .fresh) :
    peerOctets z.agreed z.proto = [] := by
  obtain ⟨_, _, _, trace⟩ := reads.2.2.2.2.2.2.2.2 z (List.mem_of_getElem? atZ)
  exact peerOctets_of_unsynchronized
    (unsynchronized_of_listens trace.valid_trace ((next_start reads stays atZ atW).resolve_left again))

end TcpLayerReceiveGives
