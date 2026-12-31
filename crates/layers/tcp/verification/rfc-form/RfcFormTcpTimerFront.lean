import RfcFormTcpEndedReadings
import RfcFormTcpTimerRecords
import RfcFormTcpUniqPlaces

/-! # Two readings cut the last connection of a record alike

The last logs of two readings end with the same entries. Before those each log has only entries
from before its first segment, or the SYN that opened it again: none is the retransmission
timer's (`cut_alike`). -/

open Machines
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpProtoSpec
namespace HostCalls
namespace Uniq

section reading

variable {Secret Message : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig} {tl : List (Tagged Message)} {zs : List (Inc Message)}
  {s : Inc Message → Nat → List (Option Bool)} {h₀ : Inc Message → Bool}

/-- The connections of every reading go back to LISTEN with no protocol event before their SYN, where those of
one reading do. -/
theorem listenClean_every_reading {xs : List (Inc Message)} {s' : Inc Message → Nat → List (Option Bool)}
    {h₀' : Inc Message → Bool} (one : RecReads cfgOf secret tolPpm cfg tl xs s' h₀')
    (two : RecReads cfgOf secret tolPpm cfg tl zs s h₀) (reopens : AllReopenClean xs)
    (listens : AllListenStartClean xs) : AllListenStartClean zs := by
  have all : ∀ (k : Nat) (z : Inc Message), zs[k]? = some z → nextStart z.toConn = .listen →
      proj (entries (startPrefix z.agreed z.log)) = [] := by
    intro k
    induction k with
    | zero => intro z atZ next; exact step z atZ next fun _ => by rw [(first_of_recReads two atZ).2]; rfl
    | succ k ih =>
      intro z atZ next
      have inside := (List.getElem?_eq_some_iff.mp atZ).1
      have atX : zs[k]? = some zs[k] := List.getElem?_eq_getElem (by omega)
      exact step z atZ next (carried_clean two.2.1 atX atZ (ih _ atX))
  intro z member next
  obtain ⟨k, atZ⟩ := List.mem_iff_getElem?.mp member
  exact all k z atZ next
where
  step {k : Nat} (z : Inc Message) (atZ : zs[k]? = some z) (next : nextStart z.toConn = .listen)
      (carried : z.start = .listen → proj (entries z.carried) = []) :
      proj (entries (startPrefix z.agreed z.log)) = [] := by
    have over : ended z.proto = true := by
      rcases nextStart_listen_cases z.toConn none next with ⟨p, x, is, back⟩ | ⟨p, t, is⟩ | ⟨p, t, is⟩ <;>
        rw [show z.proto = _ from is, ended_snoc] <;> simp [*]
    have own : pevs z ≠ [] := fun none_ => by
      have live := (carried_first two atZ carried).2
      rw [proto_eq_carried_append_pevs, none_, List.append_nil] at over
      rw [over] at live; cases live
    obtain ⟨x, inX, rel⟩ := recReads_proto_back one two reopens listens (List.mem_of_getElem? atZ) own
    refine listenClean_protoRel rel (listens x inX ?_)
    rcases rel with same | ⟨y₁, y₂, tail, first, second, -, -, -, -, process, -, -, -⟩
    · unfold nextStart; rw [show x.toConn.proto = z.toConn.proto from same]; exact next
    · cases tail with
      | nil =>
        rw [second, show ([.received y₂] : List Event) = [] ++ [.received y₂] from rfl, ended_snoc] at over
        simp [process] at over
        cases over
      | cons e rest =>
        unfold nextStart at next ⊢
        rw [show x.toConn.proto = _ from first, List.getLast?_cons_cons]
        rw [show z.toConn.proto = _ from second, List.getLast?_cons_cons] at next
        exact next

/-- What a log took over is a setting, the SYN that opened it again, or an event of a log's own that had no protocol event
and no active OPEN before it: that of a listener. -/
theorem carried_of_own {Q : Ev Message → Prop} (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀)
    (clean : AllListenStartClean zs) (openFirst : OpenFirst tl) (passiveFirst : PassiveFirst tl)
    (noPassiveIcmp : ActiveNoPassiveIcmp tl) (setting : ∀ e, e.setting = true → Q e)
    (syn : ∀ y m, Q (.entry (.received y m)))
    (own : ∀ {k : Nat} {z : Inc Message} {front rest : List (Ev Message)} {e : Ev Message}, zs[k]? = some z →
      z.own = front ++ e :: rest → proj (entries (z.carried ++ front)) = [] →
      (∀ t la b r, Entry.user t (.openActive la b r) ∉ entries (z.carried ++ front)) → Q e) :
    ∀ (k : Nat) (z : Inc Message), zs[k]? = some z → ∀ e ∈ z.carried, Q e
  | 0, z, atZ, e, member => by rw [(first_of_recReads reads atZ).2] at member; cases member
  | k + 1, z, atZ, e, member => by
    have inside := (List.getElem?_eq_some_iff.mp atZ).1
    have atX : zs[k]? = some zs[k] := List.getElem?_eq_getElem (by omega)
    obtain ⟨b, ⟨-, how, carried⟩, -⟩ := follows_at none zs k zs[k] z reads.2.1 atX atZ
    cases start : z.start with
    | fresh =>
      rw [show z.toConn.start = .fresh from start] at carried
      rw [show z.carried = [] from carried] at member; cases member
    | resumed =>
      rw [show z.toConn.start = .resumed _ from start] at carried; exact carried.elim
    | reopened =>
      rw [show z.toConn.start = .reopened from start] at carried
      obtain ⟨x, y, m, -, -, eq⟩ := carried
      rw [show z.carried = reopenCarried zs[k].log y m from eq] at member
      rcases List.mem_append.mp member with set | last
      · exact setting e (List.mem_filter.mp set).2
      · rw [List.mem_singleton.mp last]; exact syn y m
    | listen =>
      rw [show z.toConn.start = .listen from start] at carried how
      have eq : z.carried = listenCarried zs[k].agreed zs[k].log := carried
      have quiet := clean _ (List.getElem_mem _) (how.elim Eq.symm And.left)
      rw [eq] at member
      rcases List.mem_append.mp member with front | set
      · obtain ⟨n, cut⟩ : ∃ n, startPrefix zs[k].agreed zs[k].log = zs[k].log.take n := ⟨_, rfl⟩
        have parts : zs[k].log.take n = zs[k].carried.take n ++ zs[k].own.take (n - zs[k].carried.length) := List.take_append
        rw [cut, parts] at front
        rcases List.mem_append.mp front with before | inOwn
        · exact carried_of_own reads clean openFirst passiveFirst noPassiveIcmp setting syn own k _ atX e
            (List.mem_of_mem_take before)
        · have past : zs[k].carried.length ≤ n := by
            by_contra short
            rw [show n - zs[k].carried.length = 0 by omega, List.take_zero] at inOwn
            cases inOwn
          obtain ⟨a, c, split⟩ := List.append_of_mem inOwn
          have begins : startPrefix zs[k].agreed zs[k].log = (zs[k].carried ++ a) ++ e :: c := by
            rw [cut, parts, List.take_of_length_le past, split, List.append_assoc]
          rw [begins, entries_append, proj_append] at quiet
          refine own atX (rest := c ++ zs[k].own.drop (n - zs[k].carried.length)) ?_ (List.append_eq_nil_iff.mp quiet).1
            fun t la b r open_ => later_no_openActive reads openFirst passiveFirst noPassiveIcmp atZ (t := t) (la := la)
              (b := b) (r := r) ?_
          · conv_lhs => rw [← List.take_append_drop (n - zs[k].carried.length) zs[k].own, split]
            simp
          · unfold Conn.log
            rw [eq, show listenCarried _ _ = startPrefix _ _ ++ _ from rfl, begins, List.append_assoc, List.append_assoc,
              entries_append]
            exact List.mem_append_left _ open_
      · refine setting e ?_
        have := (List.mem_filter.mp set).2
        cases e with
        | entry e | rebuilt e => cases e <;> exact this
        | _ => cases this

/-- A log carries no record of the timer. -/
theorem carried_no_timer (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀) (clean : AllListenStartClean zs)
    (openFirst : OpenFirst tl) (passiveFirst : PassiveFirst tl) (noPassiveIcmp : ActiveNoPassiveIcmp tl)
    (timer : TimerOpen tl) :
    ∀ (k : Nat) (z : Inc Message), zs[k]? = some z → ∀ e ∈ z.carried, ofTimer e = false :=
  carried_of_own reads clean openFirst passiveFirst noPassiveIcmp
    (fun e set => by
      cases e with
      | entry e | rebuilt e => cases e <;> first | rfl | cases set
      | _ => cases set)
    (fun _ _ => rfl)
    fun atZ split quiet => no_timer_in_own reads clean timer atZ split (.of_nil quiet)

/-- The entries before what two readings count alike: none is the timer's, and the only segment is the SYN that
opened the log again. -/
structure Front (front : List (Entry Message)) : Prop where
  no_timer : ∀ e ∈ front, ofTimer (.entry e) = false
  first : proj front = [] ∨ ∃ y, y.d.action = .process ∧ proj front = [.received y]

theorem entries_no_timer {l : List (Ev Message)} (other : ∀ e ∈ l, ofTimer e = false)
    (rebuilt : ∀ e, Ev.rebuilt e ∈ l → (∃ x m, e = .received x m) ∨ ∃ x m, e = .sent x m) :
    ∀ e ∈ entries l, ofTimer (.entry e) = false := by
  induction l with
  | nil => intro e member; cases member
  | cons f rest ih =>
    have ih := ih (fun e member => other e (List.mem_cons_of_mem _ member))
      fun e member => rebuilt e (List.mem_cons_of_mem _ member)
    intro e member
    cases f with
    | entry g =>
      rcases List.mem_cons.mp member with rfl | later
      · exact other _ List.mem_cons_self
      · exact ih e later
    | rebuilt g =>
      rcases List.mem_cons.mp member with rfl | later
      · rcases rebuilt _ List.mem_cons_self with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
      · exact ih e later
    | reset =>
      rcases List.mem_cons.mp member with rfl | later
      · rfl
      · exact ih e later
    | dropped => exact ih e member

/-- A connection with no protocol event yet that the timer has a record of was dialled. -/
theorem dialled_of_timer (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀) (clean : AllListenStartClean zs)
    (openFirst : OpenFirst tl) (passiveFirst : PassiveFirst tl) (noPassiveIcmp : ActiveNoPassiveIcmp tl)
    (timer : TimerOpen tl) {k : Nat} {z : Inc Message} (atZ : zs[k]? = some z) (quiet : z.proto = [])
    {e : Entry Message} (member : e ∈ entries z.log) (off : ofTimer (.entry e) = true) : activeOpen z.log = true := by
  obtain ⟨ev, inLog, offs⟩ : ∃ ev ∈ z.log, ofTimer ev = true := by
    by_contra none_
    have := entries_no_timer (fun ev inLog => Bool.eq_false_iff.mpr fun off => none_ ⟨ev, inLog, off⟩)
      (fun e member => rebuilt_segment_of_reads reads atZ member) e member
    rw [off] at this; cases this
  have inOwn : ev ∈ z.own := (List.mem_append.mp inLog).resolve_left fun carried => by
    rw [carried_no_timer reads clean openFirst passiveFirst noPassiveIcmp timer k z atZ ev carried] at offs
    cases offs
  obtain ⟨a, b, split⟩ := List.append_of_mem inOwn
  have whole : entries z.log = entries (z.carried ++ a) ++ entries (ev :: b) := by
    unfold Conn.log; rw [split, ← List.append_assoc, entries_append]
  have dialled : ∃ t la b r, Entry.user t (.openActive la b r) ∈ entries z.log := by
    by_contra none_
    rw [no_timer_in_own reads clean timer atZ split (.of_nil ?_) fun t la b r open_ =>
      none_ ⟨t, la, b, r, whole ▸ List.mem_append_left _ open_⟩] at offs
    · cases offs
    · rw [show z.proto = proj (entries z.log) from rfl, whole, proj_append] at quiet
      exact (List.append_eq_nil_iff.mp quiet).1
  obtain ⟨t, la, b, r, opened⟩ := dialled
  obtain ⟨x, first, is⟩ := open_events_first reads openFirst passiveFirst k z atZ _
    (user_entry_mem (rebuilt_call_not_mem reads atZ) opened) rfl
  unfold activeOpen
  cases last : lastCall (entries z.log) (fun c => match c with
      | .openActive .. => some true
      | .openPassive _ => some false
      | _ => none) with
  | none =>
    unfold lastCall at last
    rw [List.head?_eq_none_iff, List.filterMap_eq_nil_iff] at last
    cases last _ (List.mem_reverse.mpr opened)
  | some v =>
    obtain ⟨t', call, there, read⟩ := lastCall_some last
    cases call <;> try cases read
    · rfl
    · obtain ⟨x', first', is'⟩ := open_events_first reads openFirst passiveFirst k z atZ _
        (user_entry_mem (rebuilt_call_not_mem reads atZ) there) rfl
      obtain rfl := Option.some.inj (first.symm.trans first')
      cases is.trans is'.symm

/-- The entries a log owns before what another reading counts to its last log too. -/
theorem SamePlace.front_reopened {xs ys : List (Inc Message)} {s₂ : Inc Message → Nat → List (Option Bool)}
    {h₂ : Inc Message → Bool} {c d x y : Inc Message} {K : Nat}
    (left : RecReads cfgOf secret tolPpm cfg tl xs s h₀) (right : RecReads cfgOf secret tolPpm cfg tl ys s₂ h₂)
    (place : SamePlace xs ys c d K x y) (again : c.start = .reopened) {m : List (Ev Message)}
    (quiet : proj (entries m) = [])
    (more : ((ys.take (K + 1)).map fun z => z.own).flatten = ((xs.take (K + 1)).map fun z => z.own).flatten ++ m) :
    m = [] := by
  obtain ⟨b, ⟨-, how, -⟩, -⟩ := follows_at none xs K x c left.2.1 place.at_x place.at_c
  obtain ⟨b', ⟨-, how', carried⟩, -⟩ := follows_at none ys K y d right.2.1 place.at_y place.at_d
  have nextX : nextStart x.toConn = .reopened := by
    rcases how with h | ⟨-, h⟩
    · exact h.symm.trans again
    · rw [show c.toConn.start = .reopened from again] at h; cases h
  have start : d.toConn.start = .reopened := by
    rcases how' with h | ⟨h, -⟩
    · exact h.trans (place.next.trans nextX)
    · exact absurd ((place.next.trans nextX).symm.trans h) (by simp)
  rw [start] at carried
  obtain ⟨r, -, m', last, -⟩ := carried
  have ownY : y.own ≠ [] := fun none_ => place.own_y (by unfold pevs; rw [none_]; rfl)
  have lastY : y.own.getLast? = some (.entry (.received r m')) := by
    have : y.toConn.log.getLast? = some (y.own.getLast ownY) := by
      unfold Conn.log
      rw [List.getLast?_append, List.getLast?_eq_some_getLast ownY]
      rfl
    rw [List.getLast?_eq_some_getLast ownY, ← this, last]
  by_contra some_
  have lastM : m.getLast? = some (.entry (.received r m')) := by
    have := congrArg List.getLast? more
    rw [List.take_add_one, place.at_y, List.map_append, List.flatten_append, List.getLast?_append,
      List.getLast?_append, List.getLast?_eq_some_getLast some_] at this
    simp only [Option.toList_some, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil, lastY, Option.some_or] at this
    rw [List.getLast?_eq_some_getLast some_, this]
  obtain ⟨p, split⟩ := List.getLast?_eq_some_iff.mp lastM
  rw [split, entries_append, proj_append] at quiet
  cases (List.append_eq_nil_iff.mp quiet).2

theorem SamePlace.front {xs ys : List (Inc Message)} {s₂ : Inc Message → Nat → List (Option Bool)}
    {h₂ : Inc Message → Bool} {c d x y : Inc Message} {K : Nat}
    (left : RecReads cfgOf secret tolPpm cfg tl xs s h₀) (right : RecReads cfgOf secret tolPpm cfg tl ys s₂ h₂)
    (clean : AllListenStartClean xs) (openFirst : OpenFirst tl) (passiveFirst : PassiveFirst tl)
    (noPassiveIcmp : ActiveNoPassiveIcmp tl) (timer : TimerOpen tl)
    (place : SamePlace xs ys c d K x y) {m : List (Ev Message)} (quiet : proj (entries m) = [])
    (more : ((ys.take (K + 1)).map fun z => z.own).flatten = ((xs.take (K + 1)).map fun z => z.own).flatten ++ m)
    {rest : List (Ev Message)} (own : c.own = m ++ rest) : Front (entries (c.carried ++ m)) := by
  have carried := carried_no_timer left clean openFirst passiveFirst noPassiveIcmp timer _ c place.at_c
  have whole : c.log = (c.carried ++ m) ++ rest := by unfold Conn.log; rw [own, List.append_assoc]
  refine ⟨entries_no_timer (fun e member => ?_) fun e member =>
    rebuilt_segment_of_reads left place.at_c (whole ▸ List.mem_append_left _ member), ?_⟩
  · rcases List.mem_append.mp member with before | inside
    · exact carried e before
    · by_cases again : c.start = .reopened
      · rw [place.front_reopened left right again quiet more] at inside; cases inside
      · obtain ⟨a, b, split⟩ := List.append_of_mem inside
        refine no_timer_in_front left clean timer place.at_c again (front := a) (rest := b ++ rest)
          (by rw [own, split]; simp) ?_
        rw [split, entries_append, proj_append] at quiet
        exact .of_nil (List.append_eq_nil_iff.mp quiet).1
  · rw [entries_append, proj_append, quiet, List.append_nil]
    rcases carried_events left clean place.at_c with ⟨-, h⟩ | ⟨-, r, act, h⟩
    · exact .inl h
    · exact .inr ⟨r, act, h⟩

/-- The last logs of two readings, when both hold a TCB or are in LISTEN: one tail after two fronts. -/
theorem cut_alike {xs ys : List (Inc Message)}
    {s₁ s₂ : Inc Message → Nat → List (Option Bool)} {h₁ h₂ : Inc Message → Bool}
    (left : RecReads cfgOf secret tolPpm cfg tl xs s₁ h₁)
    (right : RecReads cfgOf secret tolPpm cfg tl ys s₂ h₂)
    (cleanReopen : AllReopenClean xs) (cleanListen : AllListenStartClean xs) (cleanRight : AllListenStartClean ys)
    (openFirst : OpenFirst tl) (passiveFirst : PassiveFirst tl) (noPassiveIcmp : ActiveNoPassiveIcmp tl)
    (timer : TimerOpen tl) {c d : Inc Message} (lastC : xs.getLast? = some c) (lastD : ys.getLast? = some d)
    (holdsC : tcbsOf c ≠ [] ∨ inListen c = true) (holdsD : tcbsOf d ≠ [] ∨ inListen d = true) :
    ProtoRel c.proto d.proto ∧ ∃ front₁ front₂ tail, entries c.log = front₁ ++ tail ∧ entries d.log = front₂ ++ tail ∧
      Front front₁ ∧ Front front₂ := by
  obtain ⟨rel, logs | ⟨K, x, y, place⟩⟩ := last_logs left right cleanReopen cleanListen openFirst passiveFirst
    lastC lastD holdsC holdsD
  · exact ⟨rel, [], [], entries c.log, rfl, by rw [logs]; rfl, ⟨by simp, .inl rfl⟩, ⟨by simp, .inl rfl⟩⟩
  · refine ⟨rel, ?_⟩
    obtain ⟨m, quiet, ⟨more, own⟩ | ⟨more, own⟩⟩ := place.cut
    · have carried := carried_no_timer right cleanRight openFirst passiveFirst noPassiveIcmp timer _ d place.at_d
      refine ⟨entries (c.carried ++ m), entries d.carried, entries d.own, ?_, ?_,
        place.front left right cleanListen openFirst passiveFirst noPassiveIcmp timer quiet more own, ?_, ?_⟩
      · unfold Conn.log; rw [own, ← List.append_assoc, entries_append]
      · unfold Conn.log; rw [entries_append]
      · exact entries_no_timer carried fun e member =>
          rebuilt_segment_of_reads right place.at_d (List.mem_append_left _ member)
      · rcases carried_events right cleanRight place.at_d with ⟨-, h⟩ | ⟨-, r, act, h⟩
        · exact .inl h
        · exact .inr ⟨r, act, h⟩
    · have carried := carried_no_timer left cleanListen openFirst passiveFirst noPassiveIcmp timer _ c place.at_c
      refine ⟨entries c.carried, entries (d.carried ++ m), entries c.own, ?_, ?_, ⟨?_, ?_⟩,
        place.symm.front right left cleanRight openFirst passiveFirst noPassiveIcmp timer quiet more own⟩
      · unfold Conn.log; rw [entries_append]
      · unfold Conn.log; rw [own, ← List.append_assoc, entries_append]
      · exact entries_no_timer carried fun e member =>
          rebuilt_segment_of_reads left place.at_c (List.mem_append_left _ member)
      · rcases carried_events left cleanListen place.at_c with ⟨-, h⟩ | ⟨-, r, act, h⟩
        · exact .inl h
        · exact .inr ⟨r, act, h⟩

end reading

end Uniq
end HostCalls
end TcpProtoSpec
