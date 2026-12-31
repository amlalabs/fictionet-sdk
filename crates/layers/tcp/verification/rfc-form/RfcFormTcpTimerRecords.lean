import RfcFormTcpHeldCalls

/-! # The retransmission timer has records only on a connection

A host logs `Entry.lowerDeferred` when the layer below puts off the first segment of a
connection, and `Entry.timerExpired` when the retransmission timer runs out. `TimerOpen`
says of a record that each such entry comes while a connection is there: an active OPEN or
a segment began one, and nothing has ended it. So the entries between the end of one
connection and the first segment of the next have none (`no_timer_in_front`), whichever of
the two logs a reading counts them to.
-/

open Machines
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpProtoSpec
namespace HostCalls
namespace Uniq

/-! ## The last event of a record -/

/-- The last protocol event ended a connection that no arrival opened again. -/
def over (p : List Event) : Bool :=
  match p.getLast? with
  | some (.closed _ _) => true
  | some (.received x) => x.d.action == .reset || x.d.action == .toListen
  | some (.sent _) => awaitingRstClose p.dropLast
  | _ => false

/-- The event opened a connection in TIME-WAIT again. -/
def reopens : Event → Bool
  | .received x => x.d.action == .reopen
  | _ => false

theorem over_snoc (p : List Event) (e : Event) :
    over (p ++ [e]) = match e with
      | .closed _ _ => true
      | .received x => x.d.action == .reset || x.d.action == .toListen
      | .sent _ => awaitingRstClose p
      | _ => false := by
  unfold over
  rw [List.getLast?_concat, List.dropLast_concat]
  cases e <;> rfl

theorem awaiting_append (p q : List Event) :
    awaitingRstClose (p ++ q) = if (lastRxTx q).isSome then awaitingRstClose q else awaitingRstClose p := by
  unfold awaitingRstClose
  have last : lastRxTx (p ++ q) = (lastRxTx q).or (lastRxTx p) := by
    unfold lastRxTx
    rw [List.filter_append, List.getLast?_append]
  rw [last]
  cases lastRxTx q <;> rfl

theorem awaiting_snoc (p : List Event) (e : Event) :
    awaitingRstClose (p ++ [e]) = match e with
      | .sent _ => false
      | .received x => x.d.action == .rstClose
      | _ => awaitingRstClose p := by
  rw [awaiting_append]
  cases e <;> rfl

/-- The event is a segment or the end of the connection. The others, a new path MTU or congestion window and the call to
close, begin and end no connection. -/
def moves : Event → Bool
  | .sent _ | .received _ | .closed .. => true
  | _ => false

/-- No segment came or went, and no connection ended. -/
abbrev Unmoved (p : List Event) : Prop := p.filter moves = []

theorem Unmoved.of_nil {p : List Event} (none_ : p = []) : Unmoved p := by rw [none_]; rfl

theorem moves_of_over {p : List Event} {e : Event} (closed : (over (p ++ [e]) || reopens e) = true) : moves e = true := by
  rw [over_snoc] at closed
  cases e <;> first | rfl | cases closed

theorem filter_snoc {p : List Event} {e : Event} (moved : moves e = true) :
    (p ++ [e]).filter moves = p.filter moves ++ [e] := by simp [moved]

/-- The other events do not change whether the last connection is over. -/
theorem over_filter {p : List Event} {e : Event} (moved : moves e = true) :
    over ((p ++ [e]).filter moves) = over (p ++ [e]) := by
  rw [filter_snoc moved, over_snoc, over_snoc]
  cases e with
  | sent =>
    dsimp only
    unfold awaitingRstClose lastRxTx
    rw [List.filter_filter]
    congr 3
    funext e
    cases e <;> rfl
  | _ => rfl

/-- A log that has ended owes no reset. -/
theorem settled_of_ended {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {a : Agreed} {p : List Event} (valid : ValidTraceUntimed cfgOf secret net tolPpm a p)
    (closed : ended p = true) : awaitingRstClose p = false := by
  rcases List.eq_nil_or_concat p with rfl | ⟨front, e, split⟩
  · rfl
  rw [List.concat_eq_append] at split
  subst split
  have before := ended_prefix_false valid (List.cons_ne_nil _ _)
  have rule := valid.event_ok (pe := (front, e)) (by
    rw [withPrefix_snoc]; exact List.mem_append_right _ (List.mem_singleton_self _))
  rw [ended_snoc, before, Bool.false_or] at closed
  rw [awaiting_snoc]
  cases e with
  | closed t c =>
    refine Bool.eq_false_iff.mpr fun waits => ?_
    obtain ⟨_, is_⟩ := rule.2.2.1 waits
    cases is_
  | received x =>
    dsimp only at closed ⊢
    cases act : x.d.action <;> simp_all
  | sent => rfl
  | _ => cases closed

/-! ## The events a log adds -/

section reading

variable {Secret Message : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig} {tl : List (Tagged Message)} {zs : List (Inc Message)}
  {s : Inc Message → Nat → List (Option Bool)} {h₀ : Inc Message → Bool}

/-- What a log carries has no protocol event but the SYN that opened it again. -/
theorem carried_events (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀) (clean : AllListenStartClean zs)
    {k : Nat} {z : Inc Message} (atZ : zs[k]? = some z) :
    ((z.start = .fresh ∨ z.start = .listen) ∧ proj (entries z.carried) = []) ∨
      (z.start = .reopened ∧ ∃ y, y.d.action = .process ∧ proj (entries z.carried) = [.received y]) := by
  cases k with
  | zero =>
    obtain ⟨start, none_⟩ := first_of_recReads reads atZ
    exact .inl ⟨.inl start, by rw [none_]; rfl⟩
  | succ n =>
    have inside := (List.getElem?_eq_some_iff.mp atZ).1
    obtain ⟨b, follows, -⟩ := follows_at none zs n zs[n] z reads.2.1 (List.getElem?_eq_getElem (by omega)) atZ
    cases start : z.start with
    | fresh => exact .inl ⟨.inl rfl, carried_proj_nil reads clean atZ (.inl start)⟩
    | listen => exact .inl ⟨.inr rfl, carried_proj_nil reads clean atZ (.inr start)⟩
    | reopened =>
      obtain ⟨-, -, how⟩ := follows
      rw [show z.toConn.start = .reopened from start] at how
      obtain ⟨x, y, m, -, act, carried⟩ := how
      refine .inr ⟨rfl, y, act, ?_⟩
      have quiet : proj (entries (settingsCarried zs[n].log)) = [] := by
        unfold settingsCarried
        induction zs[n].log with
        | nil => rfl
        | cons e rest ih =>
          rw [List.filter_cons]
          split
          · rename_i setting
            rw [show e :: rest.filter Ev.setting = [e] ++ rest.filter Ev.setting from rfl, entries_append,
              proj_append, ih, List.append_nil]
            cases e with
            | entry e | rebuilt e =>
              cases e with
              | user _ c => cases c <;> first | rfl | cases setting
              | _ => cases setting
            | _ => cases setting
          · exact ih
      rw [show z.carried = reopenCarried zs[n].log y m from carried]
      unfold reopenCarried
      rw [entries_append, proj_append, quiet]
      rfl
    | resumed =>
      obtain ⟨-, -, how⟩ := follows
      rw [show z.toConn.start = .resumed _ from start] at how
      exact how.elim

theorem proto_split (z : Inc Message) : z.proto = proj (entries z.carried) ++ pevs z :=
  proto_eq_carried_append_pevs z

/-- A log that has ended had an event of its own, and the last one ended it. -/
theorem own_events_of_ended (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀) (clean : AllListenStartClean zs)
    {k : Nat} {z : Inc Message} (atZ : zs[k]? = some z) (closed : ended z.proto = true) : pevs z ≠ [] := by
  intro none_
  rw [proto_split, none_, List.append_nil] at closed
  rcases carried_events reads clean atZ with ⟨-, quiet⟩ | ⟨-, y, act, one⟩
  · rw [quiet] at closed; cases closed
  · rw [one, show [Event.received y] = [] ++ [.received y] from rfl, ended_snoc] at closed
    simp [act, ended, withPrefix, withPrefixAux] at closed

/-- The events of the logs that have ended owe no reset. -/
theorem settled_before (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀) (clean : AllListenStartClean zs) :
    ∀ k, k < zs.length → awaitingRstClose ((zs.take k).map pevs).flatten = false
  | 0, _ => by rw [List.take_zero]; rfl
  | k + 1, inside => by
    have atK : zs[k]? = some zs[k] := List.getElem?_eq_getElem (by omega)
    have before := settled_before reads clean k (by omega)
    obtain ⟨_, -, -, ok⟩ := reads.2.2.2.2.2.2.2.2 zs[k] (List.mem_of_getElem? atK)
    have settled := settled_of_ended ok.valid_trace (ended_of_lt_pred reads.2.1 atK (by omega))
    change awaitingRstClose zs[k].proto = false at settled
    rw [List.take_add_one, atK]
    simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, List.flatten_append,
      List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [awaiting_append]
    split
    · rename_i some_
      rw [proto_split, awaiting_append, ite_eq_left some_] at settled
      exact settled
    · exact before

/-- An event of a log ends its connection exactly where it ends one of the logs up to there. -/
theorem ended_in_log (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀) (clean : AllListenStartClean zs)
    {k : Nat} {z : Inc Message} (atZ : zs[k]? = some z) {own rest : List Event} {e : Event}
    (split : pevs z = own ++ e :: rest) :
    ended (proj (entries z.carried) ++ own ++ [e]) = (over (((zs.take k).map pevs).flatten ++ own ++ [e]) || reopens e) := by
  obtain ⟨_, -, -, ok⟩ := reads.2.2.2.2.2.2.2.2 z (List.mem_of_getElem? atZ)
  have proto : proj (entries z.log) = (proj (entries z.carried) ++ own) ++ e :: rest := by
    rw [List.append_assoc, ← split]; exact proto_split z
  rw [ended_snoc, ended_prefix_false (proto ▸ ok.valid_trace) (List.cons_ne_nil _ _), Bool.false_or, over_snoc]
  cases e with
  | received x => cases act : x.d.action <;> simp [reopens, act]
  | sent =>
    have settled : awaitingRstClose (proj (entries z.carried)) = false := by
      rcases carried_events reads clean atZ with ⟨-, quiet⟩ | ⟨-, y, act, one⟩
      · rw [quiet]; rfl
      · rw [one]; simp [awaitingRstClose, lastRxTx, act]
    dsimp only [reopens]
    rw [Bool.or_false, awaiting_append, awaiting_append, settled,
      settled_before reads clean k (List.getElem?_eq_some_iff.mp atZ).1]
  | _ => rfl

/-- The last event of the logs up to one that has ended is the one that ended it. -/
theorem over_of_ended (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀) (clean : AllListenStartClean zs)
    {k : Nat} {z d : Inc Message} (atZ : zs[k]? = some z) (atD : zs[k + 1]? = some d) :
    ∃ front e, ((zs.take (k + 1)).map pevs).flatten = front ++ [e] ∧ (over (front ++ [e]) || reopens e) = true ∧
      (d.start ≠ .reopened → reopens e = false) := by
  have closed := linked_ended_at none zs k z d reads.2.1 atZ atD
  obtain ⟨own, e, last⟩ := (List.eq_nil_or_concat (pevs z)).resolve_left (own_events_of_ended reads clean atZ closed)
  rw [List.concat_eq_append] at last
  rw [proto_split, last, ← List.append_assoc, ended_in_log reads clean atZ last] at closed
  refine ⟨((zs.take k).map pevs).flatten ++ own, e, by rw [List.take_add_one, atZ]; simp [last], closed, fun new =>
    Bool.eq_false_iff.mpr fun again => ?_⟩
  obtain ⟨b, follows, -⟩ := follows_at none zs k z d reads.2.1 atZ atD
  have next : nextStart z.toConn b = .reopened := by
    unfold nextStart
    rw [show z.toConn.proto = _ from proto_split z, last, ← List.append_assoc, List.getLast?_concat]
    cases e <;> simp_all [reopens]
  rcases follows.2.1 with same | ⟨listen, -⟩
  · exact new (same.trans next)
  · rw [next] at listen; cases listen

end reading

/-! ## Where the timer has a record -/

/-- The entry is of the retransmission timer: it ran out, or the layer below put off the first
segment, which starts it. -/
def ofTimer {Message : Type} : Ev Message → Bool
  | .entry (.lowerDeferred ..) | .entry (.timerExpired _) => true
  | _ => false

/-- A connection is there: an active OPEN or a segment began one, and nothing has ended it. -/
def Begun {Message : Type} (tl : List (Tagged Message)) : Prop :=
  over ((proj (entries (tl.map Tagged.ev))).filter moves) = false ∧
    (Unmoved (proj (entries (tl.map Tagged.ev))) →
      ∃ x ∈ tl, ∃ t la b r, x.ev = .entry (.user t (.openActive la b r)))

/-- Every record of the timer is of a connection that is there. -/
def TimerOpen {Message : Type} (tl : List (Tagged Message)) : Prop :=
  ∀ (k : Nat) (x : Tagged Message), tl[k]? = some x → ofTimer x.ev = true → Begun (tl.take k)

theorem TimerOpen.nil {Message : Type} : TimerOpen ([] : List (Tagged Message)) :=
  fun _ _ at_ => by simp at at_

/-- Other entries are free. -/
theorem TimerOpen.append {Message : Type} {tl more : List (Tagged Message)} (h : TimerOpen tl)
    (quiet : ∀ x ∈ more, ofTimer x.ev = false) : TimerOpen (tl ++ more) := by
  intro k x at_ off
  rcases Nat.lt_or_ge k tl.length with inside | past
  · rw [List.getElem?_append_left inside] at at_
    rw [List.take_append_of_le_length (Nat.le_of_lt inside)]
    exact h k x at_ off
  · rw [List.getElem?_append_right past] at at_
    rw [quiet x (List.mem_of_getElem? at_)] at off
    cases off

/-- Before each of the timer's records the list has no protocol event. -/
def timerFirst {Message : Type} : List (Tagged Message) → Bool
  | [] => true
  | x :: rest => if proj (entries [x.ev]) = [] then timerFirst rest else !rest.any fun y => ofTimer y.ev

theorem timerFirst_of_none {Message : Type} : ∀ {tl : List (Tagged Message)},
    (tl.any fun x => ofTimer x.ev) = false → timerFirst tl = true
  | [], _ => rfl
  | x :: rest, other => by
    rw [List.any_cons, Bool.or_eq_false_iff] at other
    unfold timerFirst
    split
    · exact timerFirst_of_none other.2
    · rw [other.2]; rfl

theorem quiet_before {Message : Type} : ∀ {tl : List (Tagged Message)}, timerFirst tl = true →
    ∀ (k : Nat) (x : Tagged Message), tl[k]? = some x → ofTimer x.ev = true →
      proj (entries ((tl.take k).map Tagged.ev)) = []
  | [], _, _, _, at_, _ => by simp at at_
  | y :: rest, first, 0, x, _, _ => rfl
  | y :: rest, first, k + 1, x, at_, of => by
    rw [List.getElem?_cons_succ] at at_
    unfold timerFirst at first
    split at first
    · rename_i none_
      rw [List.take_succ_cons, List.map_cons, show y.ev :: (rest.take k).map Tagged.ev =
        [y.ev] ++ (rest.take k).map Tagged.ev from rfl, entries_append, proj_append, none_,
        quiet_before first k x at_ of]
      rfl
    · rw [Bool.not_eq_true', List.any_eq_false] at first
      exact absurd of (first x (List.mem_of_getElem? at_))

/-- A connection that is there may have some, before its next protocol event. -/
theorem TimerOpen.records {Message : Type} {tl more : List (Tagged Message)} (h : TimerOpen tl)
    (first : timerFirst more = true) (begun : (more.any fun x => ofTimer x.ev) = true → Begun tl) :
    TimerOpen (tl ++ more) := by
  intro k x at_ of
  rcases Nat.lt_or_ge k tl.length with inside | past
  · rw [List.getElem?_append_left inside] at at_
    rw [List.take_append_of_le_length (Nat.le_of_lt inside)]
    exact h k x at_ of
  · rw [List.getElem?_append_right past] at at_
    obtain ⟨live, opened⟩ := begun (List.any_eq_true.mpr ⟨x, List.mem_of_getElem? at_, of⟩)
    have quiet := quiet_before first _ x at_ of
    rw [List.take_append, List.take_of_length_le past]
    unfold Begun
    rw [List.map_append, entries_append, proj_append, quiet, List.append_nil]
    refine ⟨live, fun none_ => ?_⟩
    obtain ⟨y, member, call⟩ := opened none_
    exact ⟨y, List.mem_append_left _ member, call⟩

section reading

variable {Secret Message : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig} {tl : List (Tagged Message)} {zs : List (Inc Message)}
  {s : Inc Message → Nat → List (Option Bool)} {h₀ : Inc Message → Bool}

theorem events_flatten (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀) :
    proj (entries (tl.map Tagged.ev)) = (zs.map pevs).flatten := by
  rw [reads.2.2.2.2.2.1, ← proj_entries_flatten]

/-- The record of a live log that is not in LISTEN has a connection that is there. -/
theorem begun_of_live (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀) (clean : AllListenStartClean zs)
    (openFirst : OpenFirst tl) (passiveFirst : PassiveFirst tl) (noPassiveIcmp : ActiveNoPassiveIcmp tl)
    {z : Inc Message} (last : zs.getLast? = some z) (live : ended z.proto = false)
    (going : Unmoved z.proto → activeOpen z.log = true) : Begun tl := by
  have atZ : zs[zs.length - 1]? = some z := by rwa [← List.getLast?_eq_getElem?]
  have inside := (List.getElem?_eq_some_iff.mp atZ).1
  have flat : (zs.map pevs).flatten = ((zs.take (zs.length - 1)).map pevs).flatten ++ pevs z := by
    conv_lhs => rw [← List.take_of_length_le (show zs.length ≤ zs.length - 1 + 1 by omega), List.take_add_one, atZ]
    simp
  unfold Begun Unmoved
  rw [events_flatten reads, flat]
  rcases List.eq_nil_or_concat ((pevs z).filter moves) with none_ | ⟨own, e, split⟩
  · rw [List.filter_append, none_, List.append_nil]
    have opened (quiet : proj (entries z.carried) = []) : ∃ t la b r, Entry.user t (.openActive la b r) ∈ entries z.log := by
      obtain ⟨t, c, member, read⟩ := lastCall_some (beq_iff_eq.mp (going (by rw [proto_split, quiet]; exact none_)))
      cases c <;> first | exact ⟨_, _, _, _, member⟩ | cases read
    cases K : zs.length - 1 with
    | zero =>
      rw [K] at atZ
      refine ⟨rfl, fun _ => ?_⟩
      obtain ⟨t, la, b, r, member⟩ := opened (by rw [(first_of_recReads reads atZ).2]; rfl)
      obtain ⟨x, first, same⟩ := open_events_first reads openFirst passiveFirst 0 z atZ _
        (user_entry_mem (rebuilt_call_not_mem reads atZ) member) rfl
      exact ⟨x, List.mem_of_getElem? first, t, la, b, r, same.symm⟩
    | succ n =>
      rw [K] at atZ
      have atY : zs[n]? = some zs[n] := List.getElem?_eq_getElem (by omega)
      obtain ⟨front, e, whole, closed, -⟩ := over_of_ended reads clean atY atZ
      have moved := moves_of_over closed
      rw [whole, over_filter moved, filter_snoc moved]
      refine ⟨?_, fun quiet => absurd quiet (by simp)⟩
      rcases carried_events reads clean atZ with ⟨-, quiet⟩ | ⟨again, -⟩
      · obtain ⟨t, la, b, r, member⟩ := opened quiet
        exact (later_no_openActive reads openFirst passiveFirst noPassiveIcmp atZ member).elim
      · obtain ⟨b, follows, -⟩ := follows_at none zs n zs[n] z reads.2.1 atY atZ
        have next : nextStart zs[n].toConn b = .reopened := by
          rcases follows.2.1 with same | ⟨-, fresh⟩
          · exact same.symm.trans again
          · rw [show z.toConn.start = .reopened from again] at fresh; cases fresh
        obtain ⟨x, lastX, act⟩ := nextStart_reopened _ _ next
        have own := own_events_of_ended reads clean atY (linked_ended_at none zs n zs[n] z reads.2.1 atY atZ)
        rw [show zs[n].toConn.proto = _ from proto_split zs[n], List.getLast?_append_of_ne_nil _ own] at lastX
        have same := congrArg List.getLast? whole
        rw [List.getLast?_concat, List.take_add_one, atY, Option.toList_some, List.map_append, List.flatten_append,
          List.map_singleton, List.flatten_singleton, List.getLast?_append_of_ne_nil _ own, lastX] at same
        obtain rfl := Option.some.inj same
        simp [over_snoc, act]
  · rw [List.concat_eq_append] at split
    obtain ⟨early, late, whole, -, last⟩ := List.filter_eq_append_iff.mp split
    obtain ⟨more, rest, rfl, -, moved, still⟩ := List.filter_eq_cons_iff.mp last
    rw [← List.append_assoc] at whole
    obtain ⟨_, -, -, ok⟩ := reads.2.2.2.2.2.2.2.2 z (List.mem_of_getElem? atZ)
    have proto : proj (entries z.log) = (proj (entries z.carried) ++ (early ++ more) ++ [e]) ++ rest := by
      rw [show proj (entries z.log) = _ from proto_split z, whole]; simp
    have open_ : ended (proj (entries z.carried) ++ (early ++ more) ++ [e]) = false := by
      cases rest with
      | nil => rwa [show z.proto = _ from proto, List.append_nil] at live
      | cons => exact ended_prefix_false (proto ▸ ok.valid_trace) (List.cons_ne_nil _ _)
    rw [ended_in_log reads clean atZ whole, Bool.or_eq_false_iff, ← over_filter moved] at open_
    have same : (((zs.take (zs.length - 1)).map pevs).flatten ++ pevs z).filter moves =
        (((zs.take (zs.length - 1)).map pevs).flatten ++ (early ++ more) ++ [e]).filter moves := by
      simp [whole, still, moved, List.filter_append]
    rw [same]
    exact ⟨open_.1, fun quiet => absurd quiet (by simp [moved])⟩

/-- Before a segment or an end of a later log that no arrival opened, the timer has no record. -/
theorem no_timer_in_front (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀) (clean : AllListenStartClean zs)
    (timer : TimerOpen tl) {k : Nat} {d : Inc Message} (atD : zs[k + 1]? = some d) (new : d.start ≠ .reopened)
    {front rest : List (Ev Message)} {e : Ev Message} (split : d.own = front ++ e :: rest)
    (quiet : Unmoved (proj (entries front))) : ofTimer e = false := by
  refine Bool.eq_false_iff.mpr fun off => ?_
  have insideD := (List.getElem?_eq_some_iff.mp atD).1
  have atZ : zs[k]? = some zs[k] := List.getElem?_eq_getElem (by omega)
  let before := ((zs.take (k + 1)).map fun c => c.own).flatten
  have log : tl.map Tagged.ev = (before ++ front) ++ e :: (rest ++ ((zs.drop (k + 2)).map fun c => c.own).flatten) := by
    rw [reads.2.2.2.2.2.1]
    conv_lhs => rw [← List.take_append_drop (k + 1) zs, List.drop_eq_getElem_cons insideD,
      show zs[k + 1] = d from Option.some.inj ((List.getElem?_eq_getElem insideD).symm.trans atD)]
    simp [split, before, List.append_assoc]
  have at_ : (tl.map Tagged.ev)[(before ++ front).length]? = some e := by rw [log]; simp
  rw [List.getElem?_map] at at_
  obtain ⟨x, atX, rfl⟩ := Option.map_eq_some_iff.mp at_
  have begun := (timer _ x atX off).1
  obtain ⟨_, last, whole, closed, again⟩ := over_of_ended reads clean atZ atD
  have moved := moves_of_over closed
  rw [again new, Bool.or_false] at closed
  rw [List.map_take, log, List.take_left, entries_append, proj_append, List.filter_append, quiet, List.append_nil,
    proj_entries_flatten, whole, over_filter moved, closed] at begun
  cases begun

/-- In the first log, before a segment or an end and with no active OPEN, the timer has no record. -/
theorem no_timer_at_first (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀) (timer : TimerOpen tl)
    {z : Inc Message} (atZ : zs[0]? = some z) {front rest : List (Ev Message)} {e : Ev Message}
    (split : z.own = front ++ e :: rest) (quiet : Unmoved (proj (entries front)))
    (passive : ∀ t la b r, Ev.entry (.user t (.openActive la b r)) ∉ front) : ofTimer e = false := by
  refine Bool.eq_false_iff.mpr fun off => ?_
  have inside := (List.getElem?_eq_some_iff.mp atZ).1
  have log : tl.map Tagged.ev = front ++ e :: (rest ++ ((zs.drop 1).map fun c => c.own).flatten) := by
    rw [reads.2.2.2.2.2.1]
    conv_lhs => rw [← List.take_append_drop 0 zs, List.drop_eq_getElem_cons inside,
      show zs[0] = z from Option.some.inj ((List.getElem?_eq_getElem inside).symm.trans atZ)]
    simp [split]
  have at_ : (tl.map Tagged.ev)[front.length]? = some e := by rw [log]; simp
  rw [List.getElem?_map] at at_
  obtain ⟨x, atX, rfl⟩ := Option.map_eq_some_iff.mp at_
  have begun := (timer _ x atX off).2
  rw [List.map_take, log, List.take_left] at begun
  obtain ⟨y, inFront, t, la, b, r, call⟩ := begun quiet
  refine passive t la b r ?_
  have := List.mem_map_of_mem (f := Tagged.ev) inFront
  rwa [List.map_take, log, List.take_left, call] at this

/-- So the timer has none in any log before a segment, an end or an active OPEN. -/
theorem no_timer_in_own (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀) (clean : AllListenStartClean zs)
    (timer : TimerOpen tl) {k : Nat} {z : Inc Message} (atZ : zs[k]? = some z) {front rest : List (Ev Message)}
    {e : Ev Message} (split : z.own = front ++ e :: rest) (quiet : Unmoved (proj (entries (z.carried ++ front))))
    (passive : ∀ t la b r, Entry.user t (.openActive la b r) ∉ entries (z.carried ++ front)) : ofTimer e = false := by
  rw [entries_append, proj_append, Unmoved, List.filter_append, List.append_eq_nil_iff] at quiet
  cases k with
  | zero =>
    exact no_timer_at_first reads timer atZ split quiet.2 fun t la b r there =>
      passive t la b r (entries_subset (before := [.entry (.user t (.openActive la b r))]) (by simp [there]) List.mem_cons_self)
  | succ =>
    refine no_timer_in_front reads clean timer atZ (fun again => ?_) split quiet.2
    rcases carried_events reads clean atZ with ⟨fresh, -⟩ | ⟨-, y, -, one⟩
    · rw [again] at fresh; rcases fresh with h | h <;> cases h
    · rw [one] at quiet; cases quiet.1

end reading

end Uniq
end HostCalls
end TcpProtoSpec
