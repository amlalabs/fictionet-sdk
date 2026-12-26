import RfcFormTcpAborted
import TcpLayer.Lemmas.ReceiveGives.Told

/-! # The last log of a record that has an OPEN

* `begun_not_fresh`: the last log of a record, where it has an OPEN, does not start afresh after another.
* `later_not_fresh`: then no later log does.
* `is_last`: a log that does not go back to LISTEN is the last one. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq

set_option autoImplicit false

namespace TcpLayerReceiveGives

variable {Secret M : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig} {tl : List (Tagged M)} {zs : List (Inc M)}
  {s : Inc M → Nat → List (Option Bool)} {h₀ : Inc M → Bool} {c : Inc M}

theorem begun_not_fresh (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀) (openFirst : OpenFirst tl)
    (passiveFirst : PassiveFirst tl) (begun : c.start.isReopened = false → (entries c.log).any Entry.openCall = true)
    (k : Nat) (at_ : zs[k + 1]? = some c) : c.start ≠ .fresh := fun fresh => by
  obtain ⟨e, member, opens⟩ := List.any_eq_true.mp (begun (by rw [fresh]; rfl))
  cases e with
  | user t call =>
    have := fresh_no_open reads openFirst passiveFirst at_ fresh member
    cases call <;> simp_all [Entry.openCall, Ev.isOpen]
  | _ => cases opens

theorem later_not_fresh (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀) (openFirst : OpenFirst tl)
    (passiveFirst : PassiveFirst tl) (last : zs.getLast? = some c)
    (notFresh : ∀ k, zs[k + 1]? = some c → c.start ≠ .fresh) {k : Nat} {w : Inc M} (atW : zs[k + 1]? = some w) :
    w.start ≠ .fresh := fun fresh => by
  have inside := (List.getElem?_eq_some_iff.mp atW).1
  have atC : zs[k + 1 + (zs.length - 2 - k)]? = some c := by
    rw [show k + 1 + (zs.length - 2 - k) = zs.length - 1 by omega, ← List.getLast?_eq_getElem?]; exact last
  refine notFresh (k + (zs.length - 2 - k)) ?_ (fresh_later reads openFirst passiveFirst atW fresh _ c atC)
  rwa [Nat.add_right_comm]

theorem is_last (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀) (openFirst : OpenFirst tl)
    (passiveFirst : PassiveFirst tl) (stays : Stays tl) (last : zs.getLast? = some c)
    (begun : c.start.isReopened = false → (entries c.log).any Entry.openCall = true) {z : Inc M} (inside : z ∈ zs)
    (stuck : ended z.proto = true → nextStart z.toConn ≠ .listen) : z = c := by
  obtain ⟨k, atZ⟩ := List.mem_iff_getElem?.mp inside
  have size := (List.getElem?_eq_some_iff.mp atZ).1
  by_cases final : k + 1 = zs.length
  · rw [List.getLast?_eq_getElem?, show zs.length - 1 = k by omega, atZ] at last
    exact Option.some.inj last
  have atW : zs[k + 1]? = some zs[k + 1] := List.getElem?_eq_getElem (by omega)
  exact ((next_start reads stays atZ atW).elim
    (later_not_fresh reads openFirst passiveFirst last (begun_not_fresh reads openFirst passiveFirst begun) atW)
    (stuck (ended_of_lt_pred reads.2.1 atZ (by omega)))).elim

end TcpLayerReceiveGives
