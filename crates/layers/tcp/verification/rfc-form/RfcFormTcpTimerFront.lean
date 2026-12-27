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

/-- A log carries no record of the timer. -/
theorem carried_no_timer (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀) (clean : AllListenStartClean zs)
    (openFirst : OpenFirst tl) (passiveFirst : PassiveFirst tl) (noPassiveIcmp : ActiveNoPassiveIcmp tl)
    (timer : TimerOpen tl) :
    ∀ (k : Nat) (z : Inc Message), zs[k]? = some z → ∀ e ∈ z.carried, ofTimer e = false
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
      · have := (List.mem_filter.mp set).2
        cases e with
        | entry e | rebuilt e => cases e <;> first | rfl | cases this
        | _ => cases this
      · rw [List.mem_singleton.mp last]; rfl
    | listen =>
      rw [show z.toConn.start = .listen from start] at carried how
      have eq : z.carried = listenCarried zs[k].agreed zs[k].log := carried
      have next : nextStart zs[k].toConn = .listen := by
        rcases how with h | ⟨h, -⟩
        · exact h.symm
        · exact h
      have quiet := clean _ (List.getElem_mem _) next
      rw [eq] at member
      rcases List.mem_append.mp member with front | set
      · obtain ⟨n, cut⟩ : ∃ n, startPrefix zs[k].agreed zs[k].log = zs[k].log.take n := ⟨_, rfl⟩
        rw [cut] at front quiet
        unfold Conn.log at front quiet
        rw [List.take_append] at front quiet
        rcases List.mem_append.mp front with before | own
        · exact carried_no_timer reads clean openFirst passiveFirst noPassiveIcmp timer k _ atX e
            (List.mem_of_mem_take before)
        · rw [entries_append, proj_append] at quiet
          obtain ⟨quietCarried, quietOwn⟩ := List.append_eq_nil_iff.mp quiet
          obtain ⟨a, c, split⟩ := List.append_of_mem own
          have whole : zs[k].own = a ++ e :: (c ++ zs[k].own.drop (n - zs[k].carried.length)) := by
            conv_lhs => rw [← List.take_append_drop (n - zs[k].carried.length) zs[k].own, split]
            simp
          have quietA : proj (entries a) = [] := by
            rw [split, entries_append, proj_append] at quietOwn
            exact (List.append_eq_nil_iff.mp quietOwn).1
          cases k with
          | zero =>
            refine no_timer_at_first reads timer atX whole quietA fun t la b r open_ => ?_
            refine later_no_openActive reads openFirst passiveFirst noPassiveIcmp atZ (t := t) (la := la) (b := b)
              (r := r) ?_
            have : Ev.entry (.user t (.openActive la b r)) ∈ z.log := by
              unfold Conn.log
              refine List.mem_append_left _ ?_
              rw [eq]
              refine List.mem_append_left _ ?_
              rw [cut]
              unfold Conn.log
              rw [List.take_append, split]
              exact List.mem_append_right _ (List.mem_append_left _ open_)
            obtain ⟨before, after, split⟩ := List.append_of_mem this
            rw [split, entries_append]
            exact List.mem_append_right _ List.mem_cons_self
          | succ j =>
            refine no_timer_in_front reads clean timer atX (fun again => ?_) whole quietA
            have past : zs[j + 1].carried.length ≤ n := by
              by_contra short
              rw [show n - zs[j + 1].carried.length = 0 by omega, List.take_zero] at own
              cases own
            rw [List.take_of_length_le past] at quietCarried
            rcases carried_events reads clean atX with ⟨fresh, -⟩ | ⟨-, y, -, one⟩
            · rw [again] at fresh; rcases fresh with h | h <;> cases h
            · rw [one] at quietCarried; cases quietCarried
      · have := (List.mem_filter.mp set).2
        cases e with
        | entry e | rebuilt e => cases e <;> first | rfl | cases this
        | _ => cases this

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
  have parts : proj (entries z.carried) = [] ∧ proj (entries z.own) = [] := by
    have : proj (entries (z.carried ++ z.own)) = [] := quiet
    rw [entries_append, proj_append] at this
    exact List.append_eq_nil_iff.mp this
  have inOwn : ev ∈ z.own := (List.mem_append.mp inLog).resolve_left fun carried => by
    rw [carried_no_timer reads clean openFirst passiveFirst noPassiveIcmp timer k z atZ ev carried] at offs
    cases offs
  obtain ⟨a, b, split⟩ := List.append_of_mem inOwn
  have quietA : proj (entries a) = [] := by
    have := parts.2
    rw [split, entries_append, proj_append] at this
    exact (List.append_eq_nil_iff.mp this).1
  have dialled : ∃ t la b r, Ev.entry (.user t (.openActive la b r)) ∈ z.log := by
    cases k with
    | zero =>
      by_contra none_
      rw [no_timer_at_first reads timer atZ split quietA fun t la b r open_ => none_ ⟨t, la, b, r, by
        unfold Conn.log; rw [split]; exact List.mem_append_right _ (List.mem_append_left _ open_)⟩] at offs
      cases offs
    | succ k =>
      rw [no_timer_in_front reads clean timer atZ (fun again => ?_) split quietA] at offs
      · cases offs
      · rcases carried_events reads clean atZ with ⟨fresh, -⟩ | ⟨-, y, -, one⟩
        · rw [again] at fresh; rcases fresh with h | h <;> cases h
        · rw [one] at parts; cases parts.1
  obtain ⟨t, la, b, r, opened⟩ := dialled
  obtain ⟨x, first, is⟩ := open_events_first reads openFirst passiveFirst k z atZ _ opened rfl
  unfold activeOpen
  cases last : lastCall (entries z.log) (fun c => match c with
      | .openActive .. => some true
      | .openPassive _ => some false
      | _ => none) with
  | none =>
    unfold lastCall at last
    rw [List.head?_eq_none_iff, List.filterMap_eq_nil_iff] at last
    obtain ⟨before, after, cut⟩ := List.append_of_mem opened
    have := last (.user t (.openActive la b r)) (List.mem_reverse.mpr (by
      rw [cut, entries_append]; exact List.mem_append_right _ List.mem_cons_self))
    cases this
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
        exact (List.append_eq_nil_iff.mp quiet).1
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
