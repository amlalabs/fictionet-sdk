import StackProofs.Top.Accept.AtRest
import StackProofs.Top.Accept.DialOver
import StackProofs.Top.Accept.FinalStands

/-! # A dial that heard nothing and is over waited out its time

TCP ended it a millisecond over three minutes after a segment on its record, or when its user timeout had passed since
one (`TcpTop.timed_out`). The segment is no older than the dial (`DialsTimed`), and the timeout is the one the program
set (`LimitsKept`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program}
  {r : Records} {clock : Int} {d : Dial}

theorem limit_passed (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf clock)) (dialled : d ∈ g.dials)
    (over : Over codeOffsets s r d.nm) (unheard : ∀ x ∈ recordOf r (tcpNameId d.nm), ¬ TcpTop.Heard x.ev) :
    d.now + 180000000 ≤ clock ∨ ∃ wait, g.timeout d.handle = some wait ∧ d.now + wait.micros.val ≤ clock := by
  obtain ⟨cs, c, log, named, reads, now, -, over⟩ := over
  obtain ⟨last, rfl⟩ := TcpTop.last_now reads named now
  obtain ⟨before, x, after, t, split, is, opens, y, there, e, read, starts, late⟩ :=
    TcpTop.timed_out (tcpHost_code s ▸ reads) named (.of_unheard unheard) (stood.with_.notLeft d dialled)
      (fun _ first ⟨x, there, heard⟩ => (unheard x (first.subset there) heard).elim) last over
  change recordOf r (tcpNameId d.nm) = _ at split
  have first := (stood.timed d dialled).2 y (split ▸ List.mem_append_left _ there) e read starts
  have passed : t ≤ msOf clock :=
    (stood.with_.reached.tcp.1.record_time_le (id := tcpNameId d.nm) (stood.with_.records.tcpLog ▸
      (split ▸ List.mem_append_right _ List.mem_cons_self : x ∈ recordOf r (tcpNameId d.nm))) is).trans
      (stood.tcp_clock.trans rest.clock)
  rcases late with late | ⟨ms, limit, late⟩
  · left
    unfold msOf at first passed
    omega
  have asked := (stood.limits d dialled unheard).onRecord
  have closes : TcpTop.Closes x.ev := by rw [is]; trivial
  rw [split, untilClosed_append_open opens, show untilClosed (x :: after) = [] by simp [untilClosed, closes],
    List.append_nil, limit] at asked
  cases set : g.timeout d.handle with
  | none => rw [set] at asked; simp [limitAsked, limitOf] at asked
  | some wait =>
    rw [set, limitAsked] at asked
    split at asked
    · cases asked
    have asked := Option.some.inj asked
    unfold tcpClampIdleMs limitOf at asked
    have big : U64.max = 18446744073709551615 := by decide
    unfold msOf at first passed
    split at asked
    · omega
    split at asked
    · left; omega
    · right; exact ⟨wait, rfl, by omega⟩

#print axioms limit_passed

end StackAccept
