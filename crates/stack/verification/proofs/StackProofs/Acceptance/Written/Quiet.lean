import StackProofs.Acceptance.Written.Kept
import StackProofs.Acceptance.Written.Prefixes

/-! # Rules that a log of steps keeps by its form, or nearly so

The steps have no close, no reset, no urgent data, no ICMP error and no SACK, and most of these rules are about nothing else. -/

open Aeneas Aeneas.Std Result fictionet_core
open TcpProtoSpec TcpProtoSpec.Decide TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.R3Witnesses

set_option autoImplicit false

namespace StackAccept.Written

open HeldBack (Msg host key agreed)

variable {steps : List Move} {l : Log} {i : Nat}

theorem from_move {e : Entry Msg} (found : (logOf steps)[i]? = some e) : ∃ s, steps[i]? = some s ∧ s.entry = e := by
  simpa [logOf, List.getElem?_map] using found

/-- Splits `found : (logOf steps)[i]? = some e` into the steps that `e` can be. -/
macro "by_move" found:ident : tactic => `(tactic| (
  obtain ⟨s, -, is⟩ := from_move $found
  cases s <;> cases is))

theorem inside {e : Entry Msg} (found : l[i]? = some e) : i < l.length := (List.getElem?_eq_some_iff.mp found).1

theorem sent_at {x : Tx} {m : SendMore} (found : l[i]? = some (.sent x m)) : sentAt l i = some x := by simp [sentAt, found]

theorem came_at {x : Rx} {m : RecvMore} (found : l[i]? = some (.received x m)) : cameAt l i = some x := by simp [cameAt, found]

theorem expired_at {t : Nat} (found : l[i]? = some (.timerExpired t)) : expiredAt l i = some t := by simp [expiredAt, found]

theorem window_at {t : Nat} {c : CongestionVars} (found : l[i]? = some (.congestion t c)) : windowAt l i = some c := by
  simp [windowAt, found]

theorem at_window {c : CongestionVars} (found : windowAt l i = some c) : ∃ t, l[i]? = some (.congestion t c) := by
  simp only [windowAt, Option.bind_eq_some_iff] at found
  obtain ⟨e, at_, is⟩ := found
  cases e <;> cases is
  exact ⟨_, at_⟩

theorem shape : ShapeOk (logOf steps) := by
  intro e mem
  obtain ⟨s, -, rfl⟩ := List.mem_map.mp mem
  cases s <;> trivial

theorem Kept.in_order (k : Kept l) : EntryTimesOk l := by
  intro i j before x y first second
  obtain ⟨short, rfl⟩ := List.getElem?_eq_some_iff.mp first
  obtain ⟨short', rfl⟩ := List.getElem?_eq_some_iff.mp second
  have sorted := List.pairwise_iff_getElem.mp k.times i j (by simpa using short) (by simpa using short') before
  rwa [List.getElem_map, List.getElem_map] at sorted

theorem rttClear {p : RtoProfile} : RttClearOk p agreed (logOf steps) := by
  intro pe mem
  obtain ⟨i, found, -⟩ := prefix_at mem
  obtain ⟨_, e⟩ := pe
  by_move found <;> trivial

theorem came_before {x : Rx} (mem : x ∈ rxs (proj ((logOf steps).take i))) : ∃ j, cameAt (logOf steps) j = some x := by
  simp only [rxs, proj, List.mem_filterMap] at mem
  obtain ⟨e, ⟨e', inside_, is⟩, same⟩ := mem
  obtain ⟨j, found⟩ := List.mem_iff_getElem?.mp (List.mem_of_mem_take inside_)
  refine ⟨j, ?_⟩
  have at_ := found
  by_move found <;> cases is <;> cases same
  exact came_at at_

theorem Kept.timeoutResend (k : Kept (logOf steps)) : TimeoutResendOk agreed (logOf steps) := by
  intro i j t _ _ _ _ x m _ sack
  obtain ⟨r, mem, some_⟩ := List.any_eq_true.mp sack
  obtain ⟨n, came⟩ := came_before mem
  have short : n < (logOf steps).length := by
    by_contra long
    rw [cameAt, List.getElem?_eq_none (Nat.not_lt.mp long)] at came; cases came
  rw [((k.flags n short).2 r came).2] at some_; cases some_

theorem timeoutClose : TimeoutCloseOk tcpEndpointConfig agreed (logOf steps) := by
  rintro i t c (rfl | rfl) found <;> by_move found

theorem closeReport : CloseReportOk agreed (logOf steps) := by
  refine fun i _ => ⟨fun x m found reset => ?_, fun t c found => by by_move found⟩
  by_move found
  cases reset

theorem Kept.urgentReport (k : Kept l) : UrgentReportOk agreed l := by
  intro i x m found _ _ _ _ _ _ off urgent
  simp [rxUrgentOffset, rxUrgent, ((k.flags i (inside found)).2 x (came_at found)).1] at urgent

theorem Kept.sendUrgent (k : Kept (logOf steps)) : SendUrgentOk agreed (logOf steps) := by
  intro pe mem
  obtain ⟨i, found, before⟩ := prefix_at mem
  obtain ⟨_, e⟩ := pe
  cases before
  have none_ := (k.settings i (inside found)).2.2.2.1
  by_move found <;> first | trivial | (intro _ _ _ _ _; rw [none_]; rfl)

theorem Kept.isnClock (k : Kept l) : IsnClockDrivenOk exNet (host key) agreed l false := .of_time 1000 fun ⟨_, e⟩ mem => by
  obtain ⟨i, found, rfl⟩ := prefix_at mem
  cases e <;> first | exact k.isn i (inside found) _ (sent_at found) | trivial

theorem opened_ok : OpenOk exNet (logOf steps) := by
  have here {m : SendMore} {x : Tx} (mem : Entry.sent x m ∈ logOf steps) : m = sendMore1 := by
    obtain ⟨_, found⟩ := List.mem_iff_getElem?.mp mem
    by_move found; rfl
  have here' {m : RecvMore} {x : Rx} (mem : Entry.received x m ∈ logOf steps) : m = recvMore1 := by
    obtain ⟨_, found⟩ := List.mem_iff_getElem?.mp mem
    by_move found; rfl
  refine ⟨fun i t c found => ?_, fun i t c e found => by by_move found⟩
  by_move found
  · refine ⟨?_, nofun, by rintro l b r ⟨⟩; exact ⟨rfl, rfl⟩⟩
    rintro l (⟨b, r, ⟨⟩⟩ | ⟨⟨⟩⟩)
    exact ⟨rfl, fun x m mem => by rw [here mem]; rfl, fun x m mem => by rw [here' mem]; rfl⟩
  all_goals exact ⟨by rintro l (⟨b, r, ⟨⟩⟩ | ⟨⟨⟩⟩), nofun, nofun⟩

theorem icmp : IcmpOk tcpEndpointConfig agreed (logOf steps) ∧ IcmpPathMtuOk (host key) agreed (logOf steps) :=
  ⟨⟨fun i t c found => by by_move found, fun i t e found => by by_move found⟩,
    (fun i t e found => by by_move found), fun i t limit found => by by_move found⟩

theorem Kept.ipFields (k : Kept (logOf steps)) : IpFieldsOk tcpEndpointConfig (logOf steps) := by
  intro pe mem
  obtain ⟨i, found, before⟩ := prefix_at mem
  obtain ⟨_, e⟩ := pe
  cases before
  obtain ⟨ttl, route, routes, -⟩ := k.settings i (inside found)
  by_move found <;> first | trivial | (dsimp only; rw [ttl, route, routes]; exact ⟨rfl, fun _ no => absurd rfl no⟩)

theorem localAddress : LocalAddressOk (logOf steps) := by
  intro i j x m _ found
  by_move found
  exact ⟨fun y n other => by by_move other; rfl, fun y n other => by by_move other; rfl⟩

theorem returnRoute : ReturnRouteFromOptionOk (logOf steps) := by
  intro x m mem some_
  obtain ⟨_, found⟩ := List.mem_iff_getElem?.mp mem
  by_move found
  cases some_

theorem Kept.afterClose (k : Kept l) : SendAfterCloseOk l ∧ FinAfterCloseOk agreed l ∧ AbortCallOk l := by
  refine ⟨?_, ?_, ?_⟩ <;> intro pe mem <;> obtain ⟨i, found, before⟩ := prefix_at mem <;> obtain ⟨_, e⟩ := pe <;> cases before <;>
    obtain ⟨-, -, -, -, -, close, abort⟩ := k.settings i (inside found)
  · dsimp only; split
    · exact close
    · trivial
  · dsimp only; split
    · intro fin; rw [((k.flags i (inside found)).1 _ (sent_at found)).2.1] at fin; cases fin
    · trivial
  · intro no; exact absurd (abort.symm.trans no) Bool.false_ne_true

theorem receiveData : ReceiveDataOk agreed (logOf steps) := by
  intro pe mem
  obtain ⟨i, found, -⟩ := prefix_at mem
  obtain ⟨_, e⟩ := pe
  by_move found <;> trivial

theorem refused : RefusedOk exNet agreed (logOf steps) := by
  intro pe mem
  obtain ⟨i, found, -⟩ := prefix_at mem
  obtain ⟨_, e⟩ := pe
  by_move found <;> trivial

theorem lossDetected : LossDetectedOk agreed (logOf steps) := by
  intro pe mem
  obtain ⟨i, found, -⟩ := prefix_at mem
  obtain ⟨_, e⟩ := pe
  by_move found <;> trivial

theorem abortClose {lcfg : LocalConfig} {cfg : Option EndpointConfig} : AbortCloseOk exNet lcfg agreed (logOf steps) cfg :=
  fun i t found => by by_move found

theorem closeCall : CloseCallOk agreed (logOf steps) := ⟨fun i t found => by by_move found, fun i t found => by by_move found⟩

theorem Kept.userTimeout (k : Kept (logOf steps)) : UserTimeoutOk agreed (logOf steps) := by
  refine ⟨fun i t found out => ?_, fun i t found => by by_move found⟩
  have short : i < (logOf steps).length := found.elim inside inside
  simp [userTimeoutExpiredAt, (k.settings i short).2.2.2.2.1] at out

theorem Kept.reportSound (k : Kept (logOf steps)) : ReportSoundOk tcpEndpointConfig agreed (logOf steps) := by
  intro i t r found
  have told := k.reports i (inside found) t
  have at_ := found
  by_move found
  rcases told (by simp [reportAt, at_]) with ⟨y, first, hit, none_⟩ | waits
  · exact .inl ⟨y, .inr first, hit, none_⟩
  · exact .inr waits

theorem Kept.timestampOffer (k : Kept (logOf steps)) : TimestampOfferOk agreed (logOf steps) false := by
  refine ⟨fun j x m found synAck => ?_, fun i x m found wait => ?_⟩
  · rw [((k.flags j (inside found)).1 _ (sent_at found)).2.2] at synAck; cases synAck
  · rcases wait with wait | ⟨-, -, no⟩
    · rw [(k.lives i (Nat.lt_succ_of_lt (inside found))).2] at wait; cases wait
    · by_move found; cases no

theorem challengeThrottle {lcfg : LocalConfig} : ChallengeThrottleOk lcfg tcpEndpointConfig agreed (logOf steps) := by
  intro i x m found
  by_move found
  exact ⟨nofun, nofun⟩

theorem orphanClose : OrphanCloseOk tcpEndpointConfig agreed (logOf steps) := fun i t found => by by_move found

end StackAccept.Written
