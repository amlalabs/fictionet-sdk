import RfcFormTcpHeldCalls
import RfcFormTcpKept
import TcpProtoSpec.Endpoint.ReceiveAfterEnd

/-! # A connection that ended, in every reading

After a connection's end its log takes reports and the answers of RECEIVE. Another reading may put
the last of them in a log of its own. That log holds no OPEN, so there a RECEIVE is answered only
"connection does not exist" (`RefusedOk`); and in the first reading the same answer, after the end,
says that nothing was left (`NothingLeft`). So the last log of the other reading has the first one's
protocol events and gave the same octets, or it has no protocol event and in the first reading
nothing is left (`ended_every_reading`). -/

open Machines
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpProtoSpec
namespace HostCalls
namespace Uniq

section Record

variable {Secret Message : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig} {tl : List (Tagged Message)} {zs : List (Inc Message)}
  {s : Inc Message → Nat → List (Option Bool)} {h₀ : Inc Message → Bool}

/-- What a log carries from the one before is at most the SYN it was opened again with. -/
theorem carried_first {cfgOf : Secret → LocalConfig} (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀) {k : Nat} {z : Inc Message}
    (atZ : zs[k]? = some z) (clean : z.start = .listen → proj (entries z.carried) = []) :
    (proj (entries z.carried) = [] ∨ ∃ y, proj (entries z.carried) = [.received y]) ∧
      ended (proj (entries z.carried)) = false := by
  cases k with
  | zero => rw [(first_of_recReads reads atZ).2]; exact ⟨.inl rfl, rfl⟩
  | succ k =>
    have inside := (List.getElem?_eq_some_iff.mp atZ).1
    obtain ⟨b, ⟨-, -, carried⟩, -, -⟩ :=
      follows_at none zs k zs[k] z reads.2.1 (List.getElem?_eq_getElem (by omega)) atZ
    change (match z.start with
      | .fresh => z.carried = []
      | .listen => z.carried = listenCarried zs[k].agreed zs[k].toConn.log
      | .reopened => ∃ x y m', zs[k].toConn.log.getLast? = some (.entry (.received x m')) ∧
          y.d.action = .process ∧ z.carried = reopenCarried zs[k].toConn.log y m'
      | .resumed _ => False) at carried
    cases hs : z.start with
    | fresh => rw [hs] at carried; rw [carried]; exact ⟨.inl rfl, rfl⟩
    | listen => rw [clean hs]; exact ⟨.inl rfl, rfl⟩
    | resumed _ => rw [hs] at carried; cases carried
    | reopened =>
      rw [hs] at carried
      obtain ⟨-, y, m', -, process, eq⟩ := carried
      rw [eq, reopenCarried_proj]
      exact ⟨.inr ⟨y, rfl⟩, by simp [ended, withPrefix, withPrefixAux, process]⟩

/-- The octets a log gave, and the ends it told, are past the front of its own events that has no
protocol event. -/
theorem receives_past_front {cfgOf : Secret → LocalConfig} (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀) {k : Nat}
    {z : Inc Message} (atZ : zs[k]? = some z) (clean : z.start = .listen → proj (entries z.carried) = [])
    {front rest : List (Ev Message)} (own : z.own = front ++ rest) (quiet : proj (entries front) = []) :
    receivedStream (entries z.log) = receivedStream (entries rest) ∧
      ∀ t d e, Entry.refused t (.receive d) e ∈ entries z.log → e.isEnd = true →
        Entry.refused t (.receive d) e ∈ entries rest := by
  have split : entries z.log = (entries z.carried ++ entries front) ++ entries rest := by
    unfold Conn.log; rw [own, entries_append, entries_append, List.append_assoc]
  obtain ⟨first, live⟩ := carried_first reads atZ clean
  have firstAll : proj (entries z.carried ++ entries front) = proj (entries z.carried) := by
    rw [proj_append, quiet, List.append_nil]
  obtain ⟨net, -, -, ok⟩ := reads.2.2.2.2.2.2.2.2 z (List.mem_of_getElem? atZ)
  have noOctets : receivedStream (entries z.carried ++ entries front) = [] :=
    receivedStream_nil (first_receives_empty ok split (by rw [firstAll]; exact first))
  refine ⟨by rw [split, SendStream.receivedStream_append, noOctets, List.nil_append], fun t d e member isEnd => ?_⟩
  rw [split] at member
  refine (List.mem_append.mp member).resolve_left fun inFront => ?_
  obtain ⟨before, after, cut⟩ := List.append_of_mem inFront
  have refused : RefusedOk net z.agreed (entries z.log) z.start.isReopened := by
    unfold EndpointTraceUntimed at ok
    repeat (first | exact ok.1 | replace ok := ok.2)
  have rule := refused (before, .refused t (.receive d) e)
    (by rw [split, cut, List.append_assoc]; exact mem_prefixes_split before _ _)
  have held : heldAfterEnd before = true := by
    cases e <;> first | exact rule.1 | cases isEnd
  have closed : ended (proj before) = true := ((Bool.and_eq_true _ _).mp held).1
  rw [← firstAll, cut, proj_append] at first live
  rcases first with none_ | ⟨y, one⟩
  · rw [(List.append_eq_nil_iff.mp none_).1] at closed
    cases closed
  · rcases List.append_eq_singleton_iff.mp one with ⟨h, -⟩ | ⟨h, h'⟩
    · rw [h] at closed; cases closed
    · rw [h', List.append_nil, closed] at live; cases live

end Record

/-- The log a record is in while its events go to the last. -/
theorem current_in_last {Message : Type} : ∀ (front : List (Inc Message)) (w : Inc Message) (i : Nat),
    current (front ++ [w]) (((front.map fun z => z.own).flatten).length + i) =
      some (w, w.carried ++ w.own.take i)
  | [], w, i => by simp [current]
  | [c], w, i => by simp [current]
  | c :: d :: rest, w, i => by
    have ih := current_in_last (d :: rest) w i
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.cons_append] at ih ⊢
    unfold current
    rw [ite_eq_right (by omega), show c.own.length + (d.own.length + (List.map (fun z => z.own) rest).flatten.length) + i -
      c.own.length = d.own.length + (List.map (fun z => z.own) rest).flatten.length + i by omega]
    exact ih

section Host

variable {Secret Message : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig} {cookies : Option Cookie.Tag} {L : List (HostEv Message)}
  {cs ds : Nat → List (Inc Message)} {nm : Nat}

/-- A last log that starts afresh and has no protocol event holds only entries: a segment dropped or
reset goes to a TCB, which such a record has not. -/
theorem fresh_last_entries (reads : HostReads cfgOf secret tolPpm cfg L ds cookies) (named : nm ∈ names L)
    (openFirst : OpenFirst (subLog nm L)) {front : List (Inc Message)} {w : Inc Message}
    (some_ : front ≠ []) (logs : ds nm = front ++ [w]) (fresh : w.start = .fresh) (quiet : w.proto = []) :
    ∀ e ∈ w.own, ∃ x, e = .entry x := by
  intro e member
  have record := reads.1 nm named
  obtain ⟨k, len⟩ : ∃ k, front.length = k + 1 := Nat.exists_eq_succ_of_ne_zero (by simpa using some_)
  have atW : (ds nm)[k + 1]? = some w := by rw [logs, ← len]; simp
  have carried := carried_nil_of_fresh record atW fresh
  obtain ⟨net, -, okEv, -⟩ := record.2.2.2.2.2.2.2.2 w (List.mem_of_getElem? atW)
  have nothing : (∃ t s er, e = .dropped t s er ∨ e = .reset t s er) → False := by
    intro kind
    obtain ⟨i, atI⟩ := List.mem_iff_getElem?.mp member
    have events := record.2.2.2.2.2.1
    rw [logs, List.map_append, List.flatten_append] at events
    have atJ : ((subLog nm L).map Tagged.ev)[((front.map fun z => z.own).flatten).length + i]? = some e := by
      rw [events, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      simpa using atI
    rw [List.getElem?_map, Option.map_eq_some_iff] at atJ
    obtain ⟨x, atX, ev⟩ := atJ
    obtain ⟨n, atN, before⟩ := subLog_index atX
    obtain ⟨c, -, -, addressed, -⟩ := record.2.2.2.2.2.2.2.1 _ x atX
    have pair : x.pair = some c.pair :=
      addressed (by rw [ev]; rcases kind with ⟨_, _, _, h | h⟩ <;> rw [h] <;> rfl)
    have rule := reads.2.1 n _ atN
    have holds : Holds ds (L.take n) nm (.tcb c.pair) := by
      rcases kind with ⟨_, _, _, h | h⟩ <;>
      · rw [h] at ev
        simp only [EvOk, ev, pair] at rule
        exact rule
    have quietI : proj (entries (w.own.take i)) = [] := by
      have all : proj (entries w.own) = [] := by
        unfold Conn.proto Conn.log at quiet; rwa [carried, List.nil_append] at quiet
      rw [← List.take_append_drop i w.own, entries_append, proj_append] at all
      exact (List.append_eq_nil_iff.mp all).1
    obtain ⟨tcb, listen⟩ := holds_nothing (z := { w with own := w.own.take i })
      (by unfold Conn.proto Conn.log; dsimp only; rw [carried, List.nil_append]; exact quietI)
      (fun t call inside => by
        refine fresh_no_open record openFirst (passiveFirst_of_hostRules reads.2 nm) atW fresh (t := t) ?_
        unfold Conn.log at inside ⊢
        dsimp only at inside
        rw [entries_append] at inside ⊢
        rw [← List.take_append_drop i w.own, entries_append]
        exact List.mem_append.mpr ((List.mem_append.mp inside).imp_right (List.mem_append_left _)))
    change (recordAt ds (L.take n) nm).tcbs = [c.pair] at holds
    unfold recordAt stateOf at holds
    rw [before, logs, current_in_last] at holds
    have start : (phase w.agreed [] == .start) = true := rfl
    simp only [tcbsOf, inListen, Conn.proto, Conn.log, carried, List.nil_append, quietI, ended_nil, start,
      Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and] at tcb listen holds
    rw [listen] at tcb holds
    simp only [Bool.false_eq_true, ↓reduceIte] at tcb holds
    cases active : activeOpen (w.own.take i) with
    | true => rw [active] at tcb; cases tcb
    | false => rw [active] at holds; cases holds
  have okE := okEv e member
  cases e with
  | entry x => exact ⟨x, rfl⟩
  | dropped t s er => exact (nothing ⟨t, s, er, .inl rfl⟩).elim
  | reset t s er => exact (nothing ⟨t, s, er, .inr rfl⟩).elim
  | rebuilt x =>
    have none_ : proj (entries w.own) = [] := by
      unfold Conn.proto Conn.log at quiet; rwa [carried, List.nil_append] at quiet
    obtain ⟨a, b, cut⟩ := List.append_of_mem member
    rw [cut, entries_append, proj_append] at none_
    have none_ := (List.append_eq_nil_iff.mp none_).2
    cases x <;> first | exact okE.elim | cases none_

/-- The last log with an event in another reading, for a name whose last connection ended and was not
given up. `tail` is that after the end the first reading's log has only reports and the answers of
RECEIVE.

In the second case the fact that nothing is left comes from the first entry of the other reading's
last log: it is a RECEIVE refused with "connection does not exist", which the first reading has after
the end, where `RefusedOk` allows it only with `NothingLeft`. -/
theorem ended_every_reading (left : HostReads cfgOf secret tolPpm cfg L cs cookies)
    (right : HostReads cfgOf secret tolPpm cfg L ds cookies) (named : nm ∈ names L)
    (clean : AllReopenClean (cs nm) ∧ AllListenStartClean (cs nm)) (openFirst : OpenFirst (subLog nm L))
    (kept : ¬ RecordGivenUp (subLog nm L)) {c : Inc Message} (lastC : (cs nm).getLast? = some c)
    (closed : ended c.proto = true)
    (tail : ∀ before after, entries c.log = before ++ after → ended (proj before) = true → ∀ x ∈ after,
      (∃ t r, x = .report t r) ∨ (∃ t d, x = .user t (.receive d)) ∨ ∃ t d e, x = .refused t (.receive d) e) :
    ∃ d ∈ ds nm, ((ds nm).filter fun z => !z.log.isEmpty).getLast? = some d ∧
      ((ProtoRel c.proto d.proto ∧ receivedStream (entries c.log) = receivedStream (entries d.log) ∧
          ∀ t q e, Entry.refused t (.receive q) e ∈ entries d.log → e.isEnd = true →
            Entry.refused t (.receive q) e ∈ entries c.log) ∨
        (d.proto = [] ∧ receivedStream (entries d.log) = [] ∧ allReceived c.agreed (entries c.log) ∧
          (peerFinSeq c.agreed c.proto).isNone = true ∧
          ∀ e, e.isEnd = true → endsWith c.agreed c.proto e = false)) := by
  have recC := left.1 nm named
  have recD := right.1 nm named
  have passiveFirst := passiveFirst_of_hostRules left.2 nm
  obtain ⟨cleanReopen, cleanListen⟩ := clean
  have flatEq : ((cs nm).map pevs).flatten = ((ds nm).map pevs).flatten := by
    rw [← proj_entries_flatten, ← proj_entries_flatten, ← recC.2.2.2.2.2.1, ← recD.2.2.2.2.2.1]
  have all : ((cs nm).map fun z => z.own).flatten = ((ds nm).map fun z => z.own).flatten := by
    rw [← recC.2.2.2.2.2.1, ← recD.2.2.2.2.2.1]
  obtain ⟨front, logsC⟩ := List.getLast?_eq_some_iff.mp lastC
  have atC : (cs nm)[front.length]? = some c := by rw [logsC]; simp
  have lenC : (cs nm).length = front.length + 1 := by rw [logsC]; simp
  have freshC : nextStart c.toConn = .fresh :=
    (recC.2.2.2.2.1 c lastC closed).resolve_right fun h => by
      obtain ⟨w, atW, -⟩ := returnsToListen_of_hostReads left named _ c atC closed h
      have := (List.getElem?_eq_some_iff.mp atW).1
      omega
  -- The log at the same place in the other reading.
  obtain ⟨y, atY, startXY, rel, same⟩ :=
    align_same recC recD cleanReopen cleanListen atC (proto_ne_nil_of_ended closed)
  have closedY : ended y.proto = true := (ended_protoRel rel).symm.trans closed
  have freshY : nextStart y.toConn = .fresh :=
    (nextStart_protoRel (b₁? := none) (b₂? := none) startXY.reopened_iff rel closed rfl).symm.trans freshC
  have before := prefix_pevs_eq recC recD cleanReopen cleanListen front.length (by omega)
  have cleanC : c.start = .listen → proj (entries c.carried) = [] := by
    cases n : front.length with
    | zero => rw [n] at atC; intro _; rw [(first_of_recReads recC atC).2]; rfl
    | succ k =>
      rw [n] at atC
      exact carried_clean recC.2.1 (List.getElem?_eq_getElem (by omega)) atC
        (cleanListen _ (List.getElem_mem _))
  have cleanY : y.start = .listen → proj (entries y.carried) = [] := by
    cases n : front.length with
    | zero => rw [n] at atY; intro _; rw [(first_of_recReads recD atY).2]; rfl
    | succ k =>
      rw [n] at atC atY
      have atX : (cs nm)[k]? = some (cs nm)[k] := List.getElem?_eq_getElem (by omega)
      have closedX := ended_of_lt_pred recC.2.1 atX (by omega)
      obtain ⟨v, atV, startV, relV, -⟩ :=
        align_same recC recD cleanReopen cleanListen atX (proto_ne_nil_of_ended closedX)
      have next : nextStart v.toConn = nextStart (cs nm)[k].toConn :=
        (nextStart_protoRel (b₁? := none) (b₂? := none) startV.reopened_iff relV closedX rfl).symm
      exact carried_clean recD.2.1 atV atY fun h =>
        listenClean_protoRel relV (cleanListen _ (List.getElem_mem _) (next.symm.trans h))
  have someY : y.log ≠ [] := fun none_ => by
    unfold Conn.proto at closedY; rw [none_] at closedY; cases closedY
  have ownC : ((cs nm).map fun z => z.own).flatten = (front.map fun z => z.own).flatten ++ c.own := by
    rw [logsC]; simp
  have takeC : (cs nm).take front.length = front := by rw [logsC]; simp
  rw [takeC] at before
  have insideY := (List.getElem?_eq_some_iff.mp atY).1
  have logsD : ds nm = (ds nm).take front.length ++ y :: (ds nm).drop (front.length + 1) := by
    obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp atY
    conv_lhs => rw [← List.take_append_drop front.length (ds nm), List.drop_eq_getElem_cons inside, eq]
  have protoFront : proj (entries (front.map fun z => z.own).flatten) =
      proj (entries (((ds nm).take front.length).map fun z => z.own).flatten) := by
    rw [proj_entries_flatten, proj_entries_flatten, before]
  -- With no event past it, `y` is the last log.
  have first (rest : ((ds nm).drop (front.length + 1)).map (fun z => z.own) = [] ∨
      ∃ w, (ds nm).drop (front.length + 1) = [w] ∧ w.log = []) :
      ∃ d ∈ ds nm, ((ds nm).filter fun z => !z.log.isEmpty).getLast? = some d ∧
        ProtoRel c.proto d.proto ∧ receivedStream (entries c.log) = receivedStream (entries d.log) ∧
          ∀ t q e, Entry.refused t (.receive q) e ∈ entries d.log → e.isEnd = true →
            Entry.refused t (.receive q) e ∈ entries c.log := by
    have ownD : ((ds nm).map fun z => z.own).flatten =
        (((ds nm).take front.length).map fun z => z.own).flatten ++ y.own := by
      conv_lhs => rw [logsD]
      rcases rest with none_ | ⟨w, one, empty⟩
      · rw [List.map_eq_nil_iff.mp none_]; simp
      · have : w.own = [] := (List.append_eq_nil_iff.mp empty).2
        rw [one]; simp [this]
    refine ⟨y, List.mem_of_getElem? atY, ?_, rel, ?_⟩
    · rw [logsD, List.filter_append, List.filter_cons_of_pos (by simpa using someY)]
      rcases rest with none_ | ⟨w, one, empty⟩
      · rw [List.map_eq_nil_iff.mp none_]; simp
      · rw [one]; simp [empty]
    rw [ownC, ownD] at all
    rcases List.append_eq_append_iff.mp all with ⟨m, more, own⟩ | ⟨m, more, own⟩
    · have quiet : proj (entries m) = [] := by
        rw [more, entries_append, proj_append] at protoFront
        exact List.append_cancel_left (protoFront.symm.trans (List.append_nil _).symm)
      obtain ⟨c₁, -⟩ := receives_past_front recC atC cleanC own quiet
      obtain ⟨y₁, y₂⟩ := receives_past_front recD atY cleanY (List.nil_append _).symm rfl
      refine ⟨c₁.trans y₁.symm, fun t q e member isEnd => ?_⟩
      unfold Conn.log
      rw [own, entries_append, entries_append]
      exact List.mem_append_right _ (List.mem_append_right _ (y₂ t q e member isEnd))
    · have quiet : proj (entries m) = [] := by
        rw [more, entries_append, proj_append] at protoFront
        exact List.append_cancel_left (protoFront.trans (List.append_nil _).symm)
      obtain ⟨c₁, -⟩ := receives_past_front recC atC cleanC (List.nil_append _).symm rfl
      obtain ⟨y₁, y₂⟩ := receives_past_front recD atY cleanY own quiet
      refine ⟨c₁.trans y₁.symm, fun t q e member isEnd => ?_⟩
      unfold Conn.log
      rw [entries_append]
      exact List.mem_append_right _ (y₂ t q e member isEnd)
  cases atW : (ds nm)[front.length + 1]? with
  | none =>
    obtain ⟨d, inside, last, facts⟩ := first (.inl (by
      rw [List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.mp atW)]; rfl))
    exact ⟨d, inside, last, .inl facts⟩
  | some w =>
    obtain ⟨b, ⟨-, how, -⟩, -, -⟩ := follows_at none _ _ y w recD.2.1 atY atW
    have startW : w.start = .fresh := by
      rcases how with h | ⟨h, -⟩
      · exact h.trans freshY
      · cases (h : nextStart y.toConn = .listen).symm.trans freshY
    have carriedW := carried_nil_of_fresh recD atW startW
    obtain ⟨insideW, eqW⟩ := List.getElem?_eq_some_iff.mp atW
    have pevsW : pevs w = [] := by
      have flatC := flatten_split_at atC
      rw [takeC, List.drop_eq_nil_of_le (by omega)] at flatC
      rw [flatC, flatten_split_at atY, before, same, List.drop_eq_getElem_cons insideW, eqW] at flatEq
      have := congrArg List.length flatEq
      simp only [List.map_nil, List.flatten_nil, List.append_nil, List.map_cons, List.flatten_cons,
        List.length_append] at this
      exact List.length_eq_zero_iff.mp (by omega)
    have protoW : w.proto = [] := by rw [proto_eq_carried_append_pevs, carriedW, pevsW]; rfl
    have lastW := getLast_of_live recD.2.1 atW (by rw [protoW]; rfl)
    have dropW : (ds nm).drop (front.length + 1) = [w] := by
      have len : (ds nm).length = front.length + 2 := by
        by_contra more
        have := ended_of_lt_pred recD.2.1 atW (by omega)
        rw [protoW] at this; cases this
      rw [List.drop_eq_getElem_cons insideW, eqW, List.drop_eq_nil_of_le (by omega)]
    by_cases none_ : w.log = []
    · obtain ⟨d, inside, last, facts⟩ := first (.inr ⟨w, dropW, none_⟩)
      exact ⟨d, inside, last, .inl facts⟩
    have logW : w.log = w.own := by unfold Conn.log; rw [carriedW, List.nil_append]
    refine ⟨w, List.mem_of_getElem? atW, ?_, .inr ⟨protoW, ?_, ?_⟩⟩
    · obtain ⟨others, eq⟩ := List.getLast?_eq_some_iff.mp lastW
      rw [eq, List.filter_append, List.filter_cons_of_pos (by simpa using none_)]
      simp
    · exact (receives_past_front recD atW (fun h => by rw [startW] at h; cases h)
        (List.append_nil _).symm (by unfold pevs at pevsW; exact pevsW)).1
    -- The other reading's last log ends the first reading's.
    obtain ⟨m, own⟩ : ∃ m, c.own = m ++ w.own := by
      have ownD : ((ds nm).map fun z => z.own).flatten =
          ((((ds nm).take front.length).map fun z => z.own).flatten ++ y.own) ++ w.own := by
        conv_lhs => rw [logsD, dropW]
        simp
      rw [ownC, ownD] at all
      rcases List.append_eq_append_iff.mp all with ⟨m, -, own⟩ | ⟨m, more, -⟩
      · exact ⟨m, own⟩
      · exfalso
        rw [more, entries_append, entries_append, proj_append, proj_append, List.append_assoc] at protoFront
        have := List.append_cancel_left (protoFront.trans (List.append_nil _).symm)
        exact pevs_ne_nil recD atY closedY cleanY (List.append_eq_nil_iff.mp this).1
    have logC : entries c.log = entries (c.carried ++ m) ++ entries w.own := by
      unfold Conn.log; rw [own, ← List.append_assoc, entries_append]
    have protoM : proj (entries (c.carried ++ m)) = c.proto := by
      unfold Conn.proto
      rw [logC, proj_append]
      exact ((congrArg _ pevsW).trans (List.append_nil _)).symm
    -- Its first entry.
    obtain ⟨x, others, ownW⟩ : ∃ x others, w.own = .entry x :: others := by
      cases h : w.own with
      | nil => exact (none_ (logW.trans h)).elim
      | cons e others =>
        have logs : ds nm = (ds nm).take (front.length + 1) ++ [w] := by
          rw [← dropW, List.take_append_drop]
        obtain ⟨x, rfl⟩ := fresh_last_entries right named openFirst
          (fun h => by
            rcases List.take_eq_nil_iff.mp h with h | h
            · omega
            · rw [h] at insideW; cases insideW)
          logs startW protoW e (by rw [h]; exact List.mem_cons_self)
        exact ⟨x, others, rfl⟩
    have entriesW : entries w.own = x :: entries others := by rw [ownW]; rfl
    obtain ⟨netW, -, -, okW⟩ := recD.2.2.2.2.2.2.2.2 w (List.mem_of_getElem? atW)
    rw [logW, startW, entriesW] at okW
    obtain ⟨netC, -, -, okC⟩ := recC.2.2.2.2.2.2.2.2 c (List.mem_of_getElem? atC)
    have refusedC : RefusedOk netC c.agreed (entries c.log) c.start.isReopened := by
      have ok := okC
      unfold EndpointTraceUntimed at ok
      repeat (first | exact ok.1 | replace ok := ok.2)
    have firstW : ([], x) ∈ prefixes (x :: entries others) := mem_prefixes_split [] _ _
    obtain ⟨nothing, held⟩ : NothingLeft c.agreed (entries (c.carried ++ m)) ∧
        heldAfterEnd (entries (c.carried ++ m)) = true := by
      have held : heldAfterEnd (entries (c.carried ++ m)) = true := by
        have none_ := no_discards recC openFirst passiveFirst kept (List.mem_of_getElem? atC)
        rw [logC, List.any_append, Bool.or_eq_false_iff] at none_
        unfold heldAfterEnd
        rw [protoM, closed, none_.1]
        rfl
      refine ⟨?_, held⟩
      rcases tail _ _ logC (by rw [protoM]; exact closed) x (by rw [entriesW]; exact List.mem_cons_self) with
        ⟨t, r, rfl⟩ | ⟨t, d, rfl⟩ | ⟨t, d, e, rfl⟩
      · exfalso
        have sound : ReportSoundOk cfg w.agreed (.report t r :: entries others) := by
          have ok := okW
          unfold EndpointTraceUntimed at ok
          repeat (first | exact ok.1 | replace ok := ok.2)
        have rule := sound 0 t r rfl
        have no (tr : List (Entry Message)) (j : Nat) : inResponse tr j 0 = false := by simp [inResponse]
        cases r with
        | excessiveRetransmission =>
          rcases rule with ⟨p, out | out, -⟩ | ⟨waits, -⟩
          · cases out
          · cases out
          · cases waits
        | _ => simp [no] at rule
      · exfalso
        have rule := okW.user_calls_state _ firstW
        rcases rule with ⟨live, -⟩ | ⟨held, -⟩
        · cases live
        · cases held
      · have refused : RefusedOk netW w.agreed (.refused t (.receive d) e :: entries others) false := by
          have ok := okW
          unfold EndpointTraceUntimed at ok
          repeat (first | exact ok.1 | replace ok := ok.2)
        have rule := refused _ firstW
        have here := refusedC (entries (c.carried ++ m), .refused t (.receive d) e)
          (by rw [logC, entriesW]; exact mem_prefixes_split _ _ _)
        cases e with
        | connectionDoesNotExist => exact here.2
        | connectionClosing => rcases rule.1 with h | h <;> cases h
        | insufficientResources => cases rule.1
        | connectionReset | connectionRefused | connectionTimedOut => cases rule.1
        | _ => exact rule.elim
    obtain ⟨given, fin, ends⟩ := nothing held
    unfold allReceived at given
    rw [protoM] at given fin ends
    simp only [Bool.or_eq_false_iff] at ends
    refine ⟨?_, fin, fun e isEnd => ?_⟩
    · have none_ : receivedStream (entries w.own) = [] := receivedStream_nil fun t d member => by
        obtain ⟨before', after, cut⟩ := List.append_of_mem member
        have rule := (okC.receive_data (entries (c.carried ++ m) ++ before', .user t (.receive d))
          (by rw [logC, cut, ← List.append_assoc]; exact mem_prefixes_split _ _ _)).1
        have quiet : proj before' = [] := by
          unfold pevs at pevsW
          rw [cut, proj_append] at pevsW
          exact (List.append_eq_nil_iff.mp pevsW).1
        dsimp only at rule
        rw [proj_append, quiet, List.append_nil, protoM, SendStream.receivedStream_append, List.length_append] at rule
        exact List.eq_nil_of_length_eq_zero (by omega)
      unfold allReceived
      change _ = rcvdData c.agreed c.proto
      rw [logC, SendStream.receivedStream_append, none_, List.append_nil]
      exact given
    · cases e <;> first | exact ends.1.1 | exact ends.1.2 | exact ends.2 | cases isEnd

end Host

end Uniq
end HostCalls
end TcpProtoSpec
