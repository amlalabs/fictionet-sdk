import StackProofs.Top.Accept.DialOver
import StackProofs.Top.Accept.TcpAtRest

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

theorem limit_passed (stood : Stood codeOffsets s n state m g r) {ms : Nat} (early : state.ifaceState.stack.last_now.val ≤ ms)
    (dialled : d ∈ g.dials) (over : Over codeOffsets s r d.nm)
    (unheard : ∀ x ∈ recordOf r (tcpNameId d.nm), ¬ TcpTop.Heard x.ev) : WaitedOut g d ms := by
  intro clock later
  obtain ⟨cs, c, log, named, reads, now, -, over⟩ := over
  obtain ⟨last, rfl⟩ := TcpTop.last_now reads named now
  have reads := tcpHost_code s _ ▸ reads
  have answers := TcpTop.AnswersHeard.of_unheard unheard
  obtain ⟨before, x, after, t, split, is, opens, y, there, e, read, starts, late⟩ :=
    TcpTop.timed_out reads named answers ((answers.shaped reads named).finless unheard)
      (stood.with_.notLeft d dialled)
      (fun _ first ⟨x, there, heard⟩ => (unheard x (first.subset there) heard).elim) last over
  change recordOf r (tcpNameId d.nm) = _ at split
  have first := stood.timed d dialled y (split ▸ List.mem_append_left _ there) e read starts
  have passed : t ≤ msOf clock :=
    (TcpTop.TcpRel.record_time_le stood.with_.reached.tcp.1 (id := tcpNameId d.nm) (stood.with_.records.tcpLog ▸
      (split ▸ List.mem_append_right _ List.mem_cons_self : x ∈ recordOf r (tcpNameId d.nm))) is).trans
      (stood.tcp_clock.trans (early.trans later))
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
    have value : limitOf (some wait) = (min (ClockEnd.micros wait) U64.max + 999) / 1000 + 1 := rfl
    have big : U64.max = 18446744073709551615 := U64.max_eq
    unfold tcpClampIdleMs at asked
    unfold msOf at first passed
    split at asked
    · omega
    split at asked
    · left; omega
    · by_cases waited : d.now + 180000000 ≤ clock
      · exact .inl waited
      · exact .inr ⟨wait, rfl, by omega⟩

end StackAccept
