import RfcFormTcpHeldSettings

/-! # The ABORT of a record is in its last log

After the application's ABORT a connection log takes no segment and ends by the abort (`AbortCallOk`), so
the next log begins afresh, and so does every log after it. Such a log has no OPEN and stays in CLOSED.
So a last log that has an OPEN, or that a SYN in TIME-WAIT reopened, is the log with the ABORT. -/

open Machines
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpProtoSpec
namespace HostCalls
namespace Uniq

variable {Secret Message : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig} {tl : List (Tagged Message)} {zs : List (Inc Message)}
  {s : Inc Message → Nat → List (Option Bool)} {h₀ : Inc Message → Bool}

/-- Every log after one that starts afresh, itself not the first, starts afresh. -/
theorem fresh_later (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀) (openFirst : OpenFirst tl)
    (passiveFirst : PassiveFirst tl) {k : Nat} {z : Inc Message} (atZ : zs[k + 1]? = some z)
    (fresh : z.start = .fresh) : ∀ n w, zs[k + 1 + n]? = some w → w.start = .fresh := by
  intro n
  induction n with
  | zero => intro w atW; rw [Nat.add_zero, atZ] at atW; cases atW; exact fresh
  | succ n ih =>
    intro w atW
    have inside := (List.getElem?_eq_some_iff.mp atW).1
    have atN : zs[k + n + 1]? = some zs[k + n + 1] := List.getElem?_eq_getElem (by omega)
    exact (fresh_after_fresh reads openFirst passiveFirst atN
      (ih _ (by rw [show k + 1 + n = k + n + 1 by omega]; exact atN))).2 w
      (by rw [show k + n + 2 = k + 1 + (n + 1) by omega]; exact atW)

/-- An ended log with the application's ABORT is followed by one that starts afresh. -/
theorem nextStart_of_aborted {z : Conn Message} {reopened : Bool} (shape : ShapeOk (entries z.log))
    (calls : UserCallsStateOk z.agreed (entries z.log) reopened) (aborts : AbortCallOk (entries z.log))
    {t : Nat} (member : Entry.user t .abort ∈ entries z.log) (closed : ended z.proto = true)
    (before : Option (Conn Message)) : nextStart z before = .fresh := by
  obtain ⟨front, rest, split⟩ := List.append_of_mem member
  have live : ended (proj front) = false := by
    have rule := calls (front, .user t .abort) (by rw [split]; exact mem_prefixes_split front _ _)
    change connectionLive z.agreed front reopened = true at rule
    unfold connectionLive at rule
    simpa using ((Bool.and_eq_true _ _).mp rule).2
  have proto : z.proto = proj front ++ proj rest := by
    unfold Conn.proto
    rw [split, proj_append]
    rfl
  unfold nextStart
  rcases List.eq_nil_or_concat (proj rest) with none_ | ⟨q, e, some_⟩
  · rw [proto, none_, List.append_nil, live] at closed
    cases closed
  rw [List.concat_eq_append] at some_
  rw [proto, some_, ← List.append_assoc, List.getLast?_concat]
  have listed : e ∈ proj rest := by rw [some_]; simp
  unfold proj at listed
  obtain ⟨x, inRest, event⟩ := List.mem_filterMap.mp listed
  obtain ⟨a, b, cut⟩ := List.append_of_mem inRest
  have rule := aborts (front ++ .user t .abort :: a, x)
    (by rw [split, cut, show front ++ Entry.user t .abort :: (a ++ x :: b) =
          (front ++ .user t .abort :: a) ++ x :: b by simp]; exact mem_prefixes_split _ _ _)
    (by simp [Entry.abortCall])
  cases x with
  | received y m => exact rule.elim
  | wire ev =>
    obtain rfl : ev = e := by simpa [Entry.event?] using event
    have own := shape (.wire ev) (by rw [split, cut]; simp)
    cases ev with
    | closed t c => obtain rfl : c = .abort := rule; rfl
    | received y => exact own.elim
    | _ => rfl
  | user t c => cases c <;> cases event; rfl
  | sent _ _ => cases event; rfl
  | _ => cases event

/-- The application's ABORT is in the last log of its record, if that log has an OPEN or a SYN in
TIME-WAIT reopened it. -/
theorem abort_in_last (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀) (openFirst : OpenFirst tl)
    (passiveFirst : PassiveFirst tl) {x : Tagged Message} (inside : x ∈ tl) {t : Nat}
    (abort : x.ev = .entry (.user t .abort)) {c : Inc Message} (last : zs.getLast? = some c)
    (begun : c.start.isReopened = false → (entries c.log).any Entry.openCall = true) :
    Entry.user t .abort ∈ entries c.log := by
  have events : Ev.entry (.user t .abort) ∈ (zs.map fun z => z.own).flatten := by
    rw [← reads.2.2.2.2.2.1, ← abort]
    exact List.mem_map_of_mem inside
  obtain ⟨own, ofZ, member⟩ := List.mem_flatten.mp events
  obtain ⟨z, listed, rfl⟩ := List.mem_map.mp ofZ
  have inZ : Entry.user t .abort ∈ entries z.log := by
    unfold Conn.log
    rw [entries_append]
    refine List.mem_append_right _ ?_
    obtain ⟨a, b, split⟩ := List.append_of_mem member
    rw [split, entries_append]
    simp [entries]
  obtain ⟨k, atZ⟩ := List.mem_iff_getElem?.mp listed
  have size := (List.getElem?_eq_some_iff.mp atZ).1
  rw [List.getLast?_eq_getElem?] at last
  by_cases final : k + 1 = zs.length
  · rw [show zs.length - 1 = k by omega, atZ] at last
    cases last
    exact inZ
  exfalso
  have closed := ended_of_lt_pred reads.2.1 atZ (by omega)
  have atW : zs[k + 1]? = some zs[k + 1] := List.getElem?_eq_getElem (by omega)
  obtain ⟨net, -, -, ok⟩ := reads.2.2.2.2.2.2.2.2 z listed
  have aborts : AbortCallOk (entries z.log) := by
    have ok := ok
    unfold EndpointTraceUntimed at ok
    repeat (first | exact ok.1 | replace ok := ok.2)
  obtain ⟨b, ⟨-, how, -⟩, -, -⟩ := follows_at none zs k z _ reads.2.1 atZ atW
  rw [nextStart_of_aborted ok.1 ok.user_calls_state aborts inZ closed b] at how
  have fresh : zs[k + 1].start = .fresh := how.resolve_right fun h => by cases h.1
  have atC : zs[(zs.length - 2) + 1]? = some c := by
    rw [show zs.length - 2 + 1 = zs.length - 1 by omega]; exact last
  have freshC : c.start = .fresh := fresh_later reads openFirst passiveFirst atW fresh (zs.length - 2 - k) c
    (by rw [show k + 1 + (zs.length - 2 - k) = zs.length - 2 + 1 by omega]; exact atC)
  obtain ⟨e, member, isOpen⟩ := List.any_eq_true.mp (begun (by rw [freshC]; rfl))
  cases e with
  | user u call =>
    have none_ := fresh_no_open reads openFirst passiveFirst atC freshC member
    cases call <;> simp [Entry.openCall, Ev.isOpen] at isOpen none_
  | _ => cases isOpen

end Uniq
end HostCalls
end TcpProtoSpec
