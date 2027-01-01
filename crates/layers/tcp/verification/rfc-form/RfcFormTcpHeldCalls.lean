import RfcFormTcpHeldSettings
import TcpProtoSpec.SendStream

/-! # The calls of a held connection are the same in every reading

An event between the end of one connection log and the first protocol event
of the next may be in either log. For a record that holds a TCB or awaits a
connection this changes nothing a call is answered from: in the old log
there is no SEND or CLOSE after the end (RFC 9293 §3.10, "connection does not
exist"), and in the new one a RECEIVE before the first segment gives no octet
(`ReceiveDataOk`). So the last logs of two readings hold the same SENDs and
CLOSEs and give the same octets (`calls_every_reading`).
-/

open Machines
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpProtoSpec
namespace HostCalls
namespace Uniq

/-! ## Entries that no call is answered from -/

theorem sendStream_nil {Message : Type} {tr : List (Entry Message)}
    (none_ : ∀ t d u p, Entry.user t (.send d u p) ∉ tr) : sendStream tr = [] := by
  unfold sendStream
  rw [List.filterMap_eq_nil_iff.mpr, List.flatten_nil]
  intro e member
  cases e with
  | user t c => cases c with
    | send d u p => exact (none_ t d u p member).elim
    | _ => rfl
  | _ => rfl

theorem receivedStream_nil {Message : Type} {tr : List (Entry Message)}
    (empty : ∀ t d, Entry.user t (.receive d) ∈ tr → d = []) : receivedStream tr = [] := by
  unfold receivedStream
  rw [List.flatten_eq_nil_iff]
  intro d member
  obtain ⟨e, inTr, read⟩ := List.mem_filterMap.mp member
  cases e with
  | user t c => cases c with
    | receive d' => cases read; exact empty t _ inTr
    | _ => cases read
  | _ => cases read

/-- No octet is received before this side has sent anything: a lone <SYN>
moves no octet to the application (RFC 9293 §3.10.7.4). -/
theorem rcvdData_first (a : Agreed) {p : List Event} (first : p = [] ∨ ∃ y, p = [.received y]) :
    rcvdData a p = 0 := by
  rcases first with rfl | ⟨y, rfl⟩
  · rfl
  · have open_ : established a [.received y] = false := established_false_of_txs_nil a _ rfl
    have none_ : receiveState a [] = none := rfl
    have fin : ourFinSeq [] = none := rfl
    have one : receiveState a ([] ++ [.received y]) = receiveStep a none ([], .received y) := by
      rw [receiveState_snoc, none_]
    unfold rcvdData
    simp only [withPrefix, withPrefixAux, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [none_, one]
    unfold receiveStep receiveArrival
    dsimp only
    cases y.taken
    · rfl
    · simp [open_, fin]

/-! ## The front of a log -/

theorem startPrefix_start {Message : Type} (a : Agreed) (l : List (Ev Message)) :
    isStartPhase (proj (entries (startPrefix a l))) = true := by
  unfold startPrefix
  rw [← phase_eq_start_iff a]
  cases last : ((List.range (l.length + 1)).filter fun n =>
      phase a (proj (entries (l.take n))) == .start).getLast? with
  | none => rfl
  | some n => exact (List.mem_filter.mp (List.mem_of_getLast? last)).2

/-- A log after the first of a record has no active OPEN. -/
theorem later_no_openActive {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {zs : List (Inc Message)}
    {s : Inc Message → Nat → List (Option Bool)} {h₀ : Inc Message → Bool}
    (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀)
    (openFirst : OpenFirst tl) (passiveFirst : PassiveFirst tl) (noPassiveIcmp : ActiveNoPassiveIcmp tl)
    {k : Nat} {z : Inc Message} (atZ : zs[k + 1]? = some z) {t : Nat} {la : Option Address} {b : Bool}
    {r : Option (List Nat)} : Entry.user t (.openActive la b r) ∉ entries z.log := by
  intro member
  obtain ⟨x, first, eq⟩ := open_events_first reads openFirst passiveFirst (k + 1) z atZ _
    (user_entry_mem (rebuilt_call_not_mem reads atZ) member) rfl
  exact no_openActive_in_later reads openFirst passiveFirst first eq.symm
    (noPassiveIcmp x t la b r first eq.symm) (k + 1) z atZ (by omega) t la b r member

/-- In LISTEN, before any protocol event, no SEND is taken (RFC 9293
§3.10.2). -/
theorem listen_no_send {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {zs : List (Inc Message)}
    {s : Inc Message → Nat → List (Option Bool)} {h₀ : Inc Message → Bool}
    (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀)
    (openFirst : OpenFirst tl) (passiveFirst : PassiveFirst tl) (noPassiveIcmp : ActiveNoPassiveIcmp tl)
    {k : Nat} {z : Inc Message} (atZ : zs[k + 1]? = some z) (start : z.start = .listen)
    {front rest : List (Entry Message)} (split : entries z.log = front ++ rest) (quiet : proj front = []) :
    ∀ t d u p, Entry.user t (.send d u p) ∉ front := by
  intro t d u p member
  obtain ⟨net, -, -, ok⟩ := reads.2.2.2.2.2.2.2.2 z (List.mem_of_getElem? atZ)
  rw [start] at ok
  obtain ⟨before, after, cut⟩ := List.append_of_mem member
  have rule := ok.user_calls_state (before, .user t (.send d u p))
    (by rw [split, cut, List.append_assoc]; exact mem_prefixes_split before _ _)
  obtain ⟨live, -, notListening⟩ := rule
  have quietB : proj before = [] := by
    rw [cut, proj_append] at quiet; exact (List.append_eq_nil_iff.mp quiet).1
  have inLog : ∀ e ∈ before, e ∈ entries z.log := fun e he => by
    rw [split, cut]; exact List.mem_append_left _ (List.mem_append_left _ he)
  have opened : before.any Entry.openCall = true := by
    simp only [connectionLive, Start.isReopened, Bool.false_and, Bool.or_false, Bool.and_eq_true] at live
    exact live.1
  obtain ⟨e, inBefore, isOpen⟩ := List.any_eq_true.mp opened
  have noActive : ∀ t la b r, Entry.user t (.openActive la b r) ∉ before := fun t la b r he =>
    later_no_openActive reads openFirst passiveFirst noPassiveIcmp atZ (inLog _ he)
  have latest : lastCall before (fun c => match c with
      | .openPassive _ => some true
      | .openActive .. => some false
      | _ => none) = some true := by
    cases h : lastCall before (fun c => match c with
      | .openPassive _ => some true
      | .openActive .. => some false
      | _ => none) with
    | none =>
      exfalso
      unfold lastCall at h
      rw [List.head?_eq_none_iff, List.filterMap_eq_nil_iff] at h
      have := h e (List.mem_reverse.mpr inBefore)
      cases e with
      | user t c => cases c <;> first | (simp at this; done) | cases isOpen
      | _ => cases isOpen
    | some v =>
      obtain ⟨t', c, member', read⟩ := lastCall_some h
      cases c <;> try cases read
      · exact (noActive _ _ _ _ member').elim
      · rfl
  have listens_ : listening before = true := by
    unfold listening
    rw [quietB]
    exact (congrArg (fun call : Option Bool => call == some true && !ended ([] : List Event) &&
      (peerSyn []).isNone && (ourSyns []).isEmpty) latest).trans rfl
  rw [listens_] at notListening
  cases notListening

/-- A RECEIVE before anything is sent gives no octet. -/
theorem first_receives_empty {Secret Message : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net : Network} {tolPpm : Nat} {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)}
    {reopened : Bool} {offer : Nat → List (Option Bool)} {handed cookie : Bool}
    (ok : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened offer handed cookie)
    {front rest : List (Entry Message)} (split : tr = front ++ rest)
    (first : proj front = [] ∨ ∃ y, proj front = [.received y]) :
    ∀ t d, Entry.user t (.receive d) ∈ front → d = [] := by
  intro t d member
  obtain ⟨before, after, cut⟩ := List.append_of_mem member
  have rule := (ok.receive_data (before, .user t (.receive d))
    (by rw [split, cut, List.append_assoc]; exact mem_prefixes_split before _ _)).1
  have none_ : rcvdData a (proj before) = 0 := by
    refine rcvdData_first a ?_
    rw [cut, proj_append] at first
    rcases first with first | ⟨y, first⟩
    · exact .inl (List.append_eq_nil_iff.mp first).1
    · rcases List.append_eq_singleton_iff.mp first with ⟨h, -⟩ | ⟨h, -⟩
      · exact .inl h
      · exact .inr ⟨y, h⟩
  dsimp only at rule
  rw [none_] at rule
  exact List.eq_nil_of_length_eq_zero (by omega)

theorem no_close_of_proj {Message : Type} {tr : List (Entry Message)}
    (none_ : ∀ t, Event.closeRequested t ∉ proj tr) : tr.any Entry.closeCall = false := by
  rw [List.any_eq_false]
  intro e member isClose
  cases e with
  | user t c => cases c with
    | close => exact none_ t (List.mem_filterMap.mpr ⟨_, member, rfl⟩)
    | _ => cases isClose
  | _ => cases isClose

/-- A reopened connection carries no call but settings. -/
theorem setting_of_reopenCarried {Message : Type} {l : List (Ev Message)} {y : Rx} {m : RecvMore} {t : Nat}
    {c : UserCall} (member : Entry.user t c ∈ entries (reopenCarried l y m)) : c.isSetting = true := by
  rw [reopenCarried, entries_append] at member
  rcases List.mem_append.mp member with set | last
  · by_contra other
    have none_ {e : Ev Message} (is : e = .rebuilt (.user t c) ∨ e = .entry (.user t c)) : e ∉ settingsCarried l :=
      fun h => other (by rcases is with rfl | rfl <;> exact (List.mem_filter.mp h).2)
    exact none_ (.inr rfl) (user_entry_mem (none_ (.inl rfl)) set)
  · rcases List.mem_singleton.mp last with h; cases h

/-- What the calls of a log after the first are read from, past the front of
its own events that has no protocol event and no SEND. -/
theorem calls_past_front {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {zs : List (Inc Message)}
    {s : Inc Message → Nat → List (Option Bool)} {h₀ : Inc Message → Bool}
    (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀)
    (openFirst : OpenFirst tl) (passiveFirst : PassiveFirst tl) (noPassiveIcmp : ActiveNoPassiveIcmp tl)
    {k : Nat} {z : Inc Message} (atZ : zs[k + 1]? = some z) (notFresh : z.start ≠ .fresh)
    (clean : z.start = .listen → proj (entries z.carried) = [])
    {front rest : List (Ev Message)} (own : z.own = front ++ rest) (quiet : proj (entries front) = [])
    (noSend : ∀ t d u p, Entry.user t (.send d u p) ∉ entries front) :
    sendStream (entries z.log) = sendStream (entries rest) ∧
      receivedStream (entries z.log) = receivedStream (entries rest) ∧
      (entries z.log).any Entry.closeCall = (entries rest).any Entry.closeCall := by
  have split : entries z.log = (entries z.carried ++ entries front) ++ entries rest := by
    unfold Conn.log; rw [own, entries_append, entries_append, List.append_assoc]
  obtain ⟨first, sends⟩ : (proj (entries z.carried) = [] ∨ ∃ y, proj (entries z.carried) = [.received y]) ∧
      ∀ t d u p, Entry.user t (.send d u p) ∉ entries z.carried := by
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
    | fresh => exact (notFresh hs).elim
    | resumed _ => rw [hs] at carried; cases carried
    | listen =>
      exact ⟨.inl (clean hs), listen_no_send reads openFirst passiveFirst noPassiveIcmp atZ hs
        (by rw [split, List.append_assoc]) (clean hs)⟩
    | reopened =>
      rw [hs] at carried
      obtain ⟨-, y, m', -, -, eq⟩ := carried
      rw [eq]
      exact ⟨.inr ⟨y, reopenCarried_proj _ _ _⟩, fun t d u p member => nomatch setting_of_reopenCarried member⟩
  have firstAll : proj (entries z.carried ++ entries front) = proj (entries z.carried) := by
    rw [proj_append, quiet, List.append_nil]
  obtain ⟨net, -, -, ok⟩ := reads.2.2.2.2.2.2.2.2 z (List.mem_of_getElem? atZ)
  have noSends : sendStream (entries z.carried ++ entries front) = [] := sendStream_nil fun t d u p member =>
    (List.mem_append.mp member).elim (sends t d u p) (noSend t d u p)
  have noOctets : receivedStream (entries z.carried ++ entries front) = [] :=
    receivedStream_nil (first_receives_empty ok split (by rw [firstAll]; exact first))
  have noClose : (entries z.carried ++ entries front).any Entry.closeCall = false :=
    no_close_of_proj fun t => by
      rw [firstAll]
      rcases first with h | ⟨y, h⟩ <;> rw [h] <;> simp
  rw [split]
  exact ⟨by rw [SendStream.sendStream_append, noSends, List.nil_append],
    by rw [SendStream.receivedStream_append, noOctets, List.nil_append],
    by rw [List.any_append, noClose, Bool.false_or]⟩

/-- After the end of a log no SEND is taken: the events after its last
protocol event have none. -/
theorem tail_no_send {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {zs : List (Inc Message)}
    {s : Inc Message → Nat → List (Option Bool)} {h₀ : Inc Message → Bool}
    (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀)
    {k : Nat} {z : Inc Message} (atZ : zs[k]? = some z) (closed : ended z.proto = true) (some_ : pevs z ≠ [])
    {before tail : List (Ev Message)}
    (split : ((zs.take (k + 1)).map fun z => z.own).flatten = before ++ tail)
    (quiet : proj (entries tail) = []) : ∀ t d u p, Entry.user t (.send d u p) ∉ entries tail := by
  intro t d u p member
  rw [List.take_add_one, atZ, List.map_append, List.flatten_append] at split
  simp only [Option.toList_some, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil] at split
  rcases List.append_eq_append_iff.mp split with ⟨w, -, own⟩ | ⟨w, -, own⟩
  · obtain ⟨net, -, -, ok⟩ := reads.2.2.2.2.2.2.2.2 z (List.mem_of_getElem? atZ)
    obtain ⟨x, y, cut⟩ := List.append_of_mem member
    have log : entries z.log = (entries (z.carried ++ w) ++ x) ++ Entry.user t (.send d u p) :: y := by
      unfold Conn.log
      rw [own, ← List.append_assoc, entries_append, cut, List.append_assoc]
    have rule := ok.user_calls_state (entries (z.carried ++ w) ++ x, .user t (.send d u p))
      (by rw [log]; exact mem_prefixes_split _ _ _)
    have live := rule.1
    have same : proj (entries (z.carried ++ w) ++ x) = z.proto := by
      unfold Conn.proto
      rw [log, proj_append, proj_append, proj_append]
      rw [cut, proj_append] at quiet
      obtain ⟨hx, hy⟩ := List.append_eq_nil_iff.mp quiet
      rw [hx, hy, List.append_nil, List.append_nil]
    dsimp only at live
    unfold connectionLive at live
    rw [same, closed, Bool.not_true, Bool.and_false] at live
    cases live
  · apply some_
    unfold pevs
    rw [own, entries_append, proj_append] at quiet
    exact (List.append_eq_nil_iff.mp quiet).2

/-! ## The last logs of two readings -/

/-- A log that ended owns a protocol event. -/
theorem pevs_ne_nil {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {zs : List (Inc Message)}
    {s : Inc Message → Nat → List (Option Bool)} {h₀ : Inc Message → Bool}
    (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀)
    {k : Nat} {z : Inc Message} (atZ : zs[k]? = some z) (closed : ended z.proto = true)
    (clean : z.start = .listen → proj (entries z.carried) = []) : pevs z ≠ [] := by
  intro none_
  rw [proto_eq_carried_append_pevs, none_, List.append_nil] at closed
  have nothing : proj (entries z.carried) ≠ [] := fun h => by rw [h] at closed; cases closed
  cases hs : z.start with
  | fresh => exact nothing (by rw [carried_nil_of_fresh reads atZ hs]; rfl)
  | listen => exact nothing (clean hs)
  | reopened | resumed _ =>
    cases k with
    | zero => exact nothing (by rw [(first_of_recReads reads atZ).2]; rfl)
    | succ k =>
      have inside := (List.getElem?_eq_some_iff.mp atZ).1
      obtain ⟨b, ⟨-, -, carried⟩, -, -⟩ :=
        follows_at none zs k zs[k] z reads.2.1 (List.getElem?_eq_getElem (by omega)) atZ
      change (match z.start with
        | .fresh => _
        | .listen => _
        | .reopened => ∃ x y m', zs[k].toConn.log.getLast? = some (.entry (.received x m')) ∧
            y.d.action = .process ∧ z.carried = reopenCarried zs[k].toConn.log y m'
        | .resumed _ => False) at carried
      rw [hs] at carried
      first
      | exact carried.elim
      | obtain ⟨-, y, m', -, process, eq⟩ := carried
        rw [eq, reopenCarried_proj] at closed
        simp [ended, withPrefix, withPrefixAux, process] at closed

/-- What `AllListenStartClean` says of a log holds of the log at the same
place of another reading. -/
theorem listenClean_protoRel {Message : Type} {x y : Inc Message} (rel : ProtoRel x.proto y.proto)
    (clean : proj (entries (startPrefix x.agreed x.log)) = []) :
    proj (entries (startPrefix y.agreed y.log)) = [] := by
  rw [startPrefix_proj_eq_takeWhile] at clean ⊢
  change List.takeWhile _ x.proto = [] at clean
  change List.takeWhile _ y.proto = []
  rcases rel with same | ⟨y₁, y₂, tail, -, eq, -, -, arrival, -, process, -, -, syn⟩
  · rw [← same]; exact clean
  · have syn₂ : y₂.seg.isSyn = true := by
      have : y₂.seg = y₁.seg := by unfold Rx.seg; rw [arrival]
      rw [this]; exact syn
    rw [eq]
    simp [syn₂, process]

theorem carried_clean {Message : Type} {zs : List (Inc Message)} (linked : Linked none (zs.map Inc.toConn))
    {k : Nat} {x z : Inc Message} (atX : zs[k]? = some x) (atZ : zs[k + 1]? = some z)
    (clean : nextStart x.toConn = .listen → proj (entries (startPrefix x.agreed x.log)) = [])
    (start : z.start = .listen) : proj (entries z.carried) = [] := by
  obtain ⟨b, ⟨-, how, carried⟩, -, -⟩ := follows_at none zs k x z linked atX atZ
  change (match z.start with
    | .fresh => _
    | .listen => z.carried = listenCarried x.agreed x.toConn.log
    | .reopened => _
    | .resumed _ => _) at carried
  rw [start] at carried how
  rw [carried, proj_listenCarried]
  refine clean ?_
  rcases how with h | ⟨h, _⟩
  · exact nextStart_listen_none _ _ h.symm
  · exact nextStart_listen_none _ _ h

/-- A log that holds something has not ended. -/
theorem live_of_holds {Message : Type} {z : Inc Message} (holds : tcbsOf z ≠ [] ∨ inListen z = true) :
    ended z.proto = false := by
  cases h : ended z.proto
  · rfl
  · obtain ⟨tcb, listen⟩ := ended_holds_nothing h
    rcases holds with h' | h'
    · exact (h' tcb).elim
    · rw [listen] at h'; cases h'

/-- The last logs `c` and `d` of two readings have the same place after the logs `x` and `y`, which end alike. -/
structure SamePlace {Message : Type} (xs ys : List (Inc Message)) (c d : Inc Message) (K : Nat)
    (x y : Inc Message) : Prop where
  at_x : xs[K]? = some x
  at_y : ys[K]? = some y
  at_c : xs[K + 1]? = some c
  at_d : ys[K + 1]? = some d
  ended_x : ended x.proto = true
  ended_y : ended y.proto = true
  next : nextStart y.toConn = nextStart x.toConn
  carried_c : c.start = .listen → proj (entries c.carried) = []
  carried_d : d.start = .listen → proj (entries d.carried) = []
  own_x : pevs x ≠ []
  own_y : pevs y ≠ []
  not_fresh_c : c.start ≠ .fresh
  not_fresh_d : d.start ≠ .fresh
  /-- One reading counts entries that are no protocol events to the last log, the other to the one before. -/
  cut : ∃ m, proj (entries m) = [] ∧
    ((((ys.take (K + 1)).map fun z => z.own).flatten = ((xs.take (K + 1)).map fun z => z.own).flatten ++ m ∧
        c.own = m ++ d.own) ∨
      (((xs.take (K + 1)).map fun z => z.own).flatten = ((ys.take (K + 1)).map fun z => z.own).flatten ++ m ∧
        d.own = m ++ c.own))

theorem SamePlace.symm {Message : Type} {xs ys : List (Inc Message)} {c d : Inc Message} {K : Nat}
    {x y : Inc Message} (h : SamePlace xs ys c d K x y) : SamePlace ys xs d c K y x :=
  ⟨h.at_y, h.at_x, h.at_d, h.at_c, h.ended_y, h.ended_x, h.next.symm, h.carried_d, h.carried_c, h.own_y, h.own_x,
    h.not_fresh_d, h.not_fresh_c, h.cut.imp fun _ cut => ⟨cut.1, cut.2.symm⟩⟩

/-- The last connection logs of a record in two readings, when both hold a TCB or are in LISTEN: the same
protocol log up to `ProtoRel`, and one log, or two at the same place. -/
theorem last_logs {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {xs ys : List (Inc Message)}
    {s₁ s₂ : Inc Message → Nat → List (Option Bool)} {h₁ h₂ : Inc Message → Bool}
    (left : RecReads cfgOf secret tolPpm cfg tl xs s₁ h₁)
    (right : RecReads cfgOf secret tolPpm cfg tl ys s₂ h₂)
    (cleanReopen : AllReopenClean xs) (cleanListen : AllListenStartClean xs)
    (openFirst : OpenFirst tl) (passiveFirst : PassiveFirst tl)
    {c d : Inc Message} (lastC : xs.getLast? = some c) (lastD : ys.getLast? = some d)
    (holdsC : tcbsOf c ≠ [] ∨ inListen c = true) (holdsD : tcbsOf d ≠ [] ∨ inListen d = true) :
    ProtoRel c.proto d.proto ∧ (c.log = d.log ∨ ∃ K x y, SamePlace xs ys c d K x y) := by
  have liveC := live_of_holds holdsC
  have liveD := live_of_holds holdsD
  have atC : xs[xs.length - 1]? = some c := by rwa [← List.getLast?_eq_getElem?]
  have insideC := (List.getElem?_eq_some_iff.mp atC).1
  have flatEq : (xs.map pevs).flatten = (ys.map pevs).flatten := by
    rw [← proj_entries_flatten, ← proj_entries_flatten, ← left.2.2.2.2.2.1, ← right.2.2.2.2.2.1]
  have all : ((xs.map fun z => z.own).flatten) = (ys.map fun z => z.own).flatten := by
    rw [← left.2.2.2.2.2.1, ← right.2.2.2.2.2.1]
  have lastIs {K : Nat} {y : Inc Message} (atY : ys[K]? = some y) (live : ended y.proto = false) :
      y = d ∧ ys.length = K + 1 := by
    have last := getLast_of_live right.2.1 atY live
    rw [lastD] at last
    refine ⟨(Option.some.inj last).symm, ?_⟩
    have inside := (List.getElem?_eq_some_iff.mp atY).1
    by_contra more
    have := ended_of_lt_pred right.2.1 atY (by omega)
    rw [live] at this
    cases this
  have whole {zs : List (Inc Message)} {K : Nat} {z : Inc Message} (atZ : zs[K]? = some z)
      (len : zs.length = K + 1) {β : Type} (f : Inc Message → List β) :
      (zs.map f).flatten = ((zs.take K).map f).flatten ++ f z := by
    conv_lhs => rw [← List.take_of_length_le (show zs.length ≤ K + 1 by omega), List.take_add_one, atZ]
    simp
  cases hn : xs.length - 1 with
  | zero =>
    rw [hn] at atC
    have lenX : xs.length = 0 + 1 := by omega
    have flatC := whole atC lenX pevs
    have protoC : c.proto = pevs c := by
      rw [proto_eq_carried_append_pevs, (first_of_recReads left atC).2]; rfl
    obtain ⟨y, atY⟩ : ∃ y, ys[0]? = some y := by
      obtain ⟨⟨y, rest, eq, -⟩, -⟩ := right
      exact ⟨y, by rw [eq]; rfl⟩
    have liveY : ended y.proto = false := by
      by_cases empty : c.proto = []
      · have none_ : pevs y = [] := by
          rw [flatC, ← protoC, empty, flatten_split_at atY] at flatEq
          have := flatEq.symm
          simp only [List.take_zero, List.map_nil, List.flatten_nil, List.nil_append,
            List.append_eq_nil_iff] at this
          exact this.1
        rw [proto_eq_carried_append_pevs, (first_of_recReads right atY).2, none_]
        rfl
      · obtain ⟨y', atY', -, rel, -⟩ := align_same left right cleanReopen cleanListen atC empty
        rw [atY] at atY'
        obtain rfl := Option.some.inj atY'
        exact (ended_protoRel rel).symm.trans liveC
    obtain ⟨rfl, lenY⟩ := lastIs atY liveY
    have logs : c.log = y.log := by
      have ownC := whole atC lenX (fun z => z.own)
      have ownD := whole atY lenY (fun z => z.own)
      rw [ownC, ownD] at all
      unfold Conn.log
      rw [(first_of_recReads left atC).2, (first_of_recReads right atY).2]
      simpa using all
    refine ⟨?_, .inl logs⟩
    unfold Conn.proto
    rw [logs]
    exact .refl _
  | succ K =>
    rw [hn] at atC
    have lenX : xs.length = (K + 1) + 1 := by omega
    have atX : xs[K]? = some xs[K] := List.getElem?_eq_getElem (by omega)
    have closedX := ended_of_lt_pred left.2.1 atX (by omega)
    obtain ⟨y, atY, startXY, relXY, sameXY⟩ :=
      align_same left right cleanReopen cleanListen atX (proto_ne_nil_of_ended closedX)
    have closedY : ended y.proto = true := (ended_protoRel relXY).symm.trans closedX
    have next : nextStart y.toConn = nextStart xs[K].toConn :=
      (nextStart_protoRel (b₁? := none) (b₂? := none) startXY.reopened_iff relXY closedX rfl).symm
    have cleanY : nextStart y.toConn = .listen → proj (entries (startPrefix y.agreed y.log)) = [] := fun h =>
      listenClean_protoRel relXY (cleanListen _ (List.getElem_mem _) (next.symm.trans h))
    have carriedC := carried_clean left.2.1 atX atC (cleanListen _ (List.getElem_mem _))
    have pevsX : pevs xs[K] ≠ [] := by
      refine pevs_ne_nil left atX closedX fun start => ?_
      exact carried_proj_nil left cleanListen atX (.inr start)
    have pevsY : pevs y ≠ [] := by rw [sameXY]; exact pevsX
    have before := prefix_pevs_eq left right cleanReopen cleanListen (K + 1) (by omega)
    have flatC := whole atC lenX pevs
    -- The last log of the second reading is at the same place.
    obtain ⟨z, atZ⟩ : ∃ z, ys[K + 1]? = some z := by
      cases h : ys[K + 1]? with
      | some z => exact ⟨z, rfl⟩
      | none =>
        have short := List.getElem?_eq_none_iff.mp h
        have inside := (List.getElem?_eq_some_iff.mp atY).1
        rw [List.getLast?_eq_getElem?, show ys.length - 1 = K by omega, atY] at lastD
        obtain rfl := Option.some.inj lastD
        rw [liveD] at closedY
        cases closedY
    have carriedZ := carried_clean right.2.1 atY atZ cleanY
    obtain ⟨liveZ, rel⟩ : ended z.proto = false ∧ ProtoRel c.proto z.proto := by
      by_cases empty : c.proto = []
      · have pevsC : pevs c = [] := by
          rw [proto_eq_carried_append_pevs] at empty; exact (List.append_eq_nil_iff.mp empty).2
        have none_ : pevs z = [] := by
          rw [flatC, pevsC, List.append_nil, flatten_split_at atZ, before, List.append_assoc] at flatEq
          have := List.append_cancel_left ((List.append_nil _).trans flatEq)
          exact (List.append_eq_nil_iff.mp this.symm).1
        have liveZ : ended z.proto = false := by
          cases h : ended z.proto
          · rfl
          · exact (pevs_ne_nil right atZ h carriedZ none_).elim
        refine ⟨liveZ, ?_⟩
        have nothing : proj (entries z.carried) = [] := by
          have startC : c.start ≠ .reopened := by
            intro hs
            obtain ⟨b, ⟨-, -, carried⟩, -, -⟩ := follows_at none xs K xs[K] c left.2.1 atX atC
            change (match c.start with
              | .fresh => _ | .listen => _
              | .reopened => ∃ x y m', xs[K].toConn.log.getLast? = some (.entry (.received x m')) ∧
                  y.d.action = .process ∧ c.carried = reopenCarried xs[K].toConn.log y m'
              | .resumed _ => _) at carried
            rw [hs] at carried
            obtain ⟨-, y', m', -, -, eq⟩ := carried
            rw [proto_eq_carried_append_pevs, eq, reopenCarried_proj] at empty
            cases empty
          have hd := (lastIs atZ liveZ).1
          subst hd
          have notFresh := no_fresh_of_held right openFirst passiveFirst lastD holdsD atZ
          obtain ⟨b, ⟨-, how, carried⟩, -, -⟩ := follows_at none ys K y z right.2.1 atY atZ
          obtain ⟨b', ⟨-, how', carried'⟩, -, -⟩ := follows_at none xs K xs[K] c left.2.1 atX atC
          cases hs : z.start with
          | fresh => exact (notFresh hs).elim
          | listen => exact carriedZ hs
          | resumed _ =>
            change (match z.start with
              | .fresh => _ | .listen => _ | .reopened => _ | .resumed _ => False) at carried
            rw [hs] at carried
            cases carried
          | reopened =>
            exfalso
            have nextY : nextStart y.toConn = .reopened := by
              rcases how with h | ⟨-, h⟩
              · exact h.symm.trans hs
              · rw [hs] at h; cases h
            rcases how' with h | ⟨h, -⟩
            · exact startC (h.trans (next.symm.trans nextY))
            · cases (h : nextStart xs[K].toConn = .listen).symm.trans (next.symm.trans nextY)
        rw [empty, proto_eq_carried_append_pevs, nothing, none_]
        exact .refl _
      · obtain ⟨z', atZ', -, rel, -⟩ := align_same left right cleanReopen cleanListen atC empty
        rw [atZ] at atZ'
        obtain rfl := Option.some.inj atZ'
        exact ⟨(ended_protoRel rel).symm.trans liveC, rel⟩
    obtain ⟨rfl, lenY⟩ := lastIs atZ liveZ
    have freshC := no_fresh_of_held left openFirst passiveFirst lastC holdsC atC
    have freshZ := no_fresh_of_held right openFirst passiveFirst lastD holdsD atZ
    rw [whole atC lenX (fun z => z.own), whole atZ lenY (fun z => z.own)] at all
    have protocol : proj (entries ((xs.take (K + 1)).map fun z => z.own).flatten) =
        proj (entries ((ys.take (K + 1)).map fun z => z.own).flatten) := by
      rw [proj_entries_flatten, proj_entries_flatten, before]
    refine ⟨rel, .inr ⟨K, xs[K], y, {
      at_x := atX, at_y := atY, at_c := atC, at_d := atZ, ended_x := closedX, ended_y := closedY, next
      carried_c := carriedC, carried_d := carriedZ, own_x := pevsX, own_y := pevsY
      not_fresh_c := freshC, not_fresh_d := freshZ, cut := ?_ }⟩⟩
    rcases List.append_eq_append_iff.mp all with ⟨m, more, own⟩ | ⟨m, more, own⟩
    · refine ⟨m, ?_, .inl ⟨more, own⟩⟩
      rw [more, entries_append, proj_append] at protocol
      exact List.append_cancel_left (protocol.symm.trans (List.append_nil _).symm)
    · refine ⟨m, ?_, .inr ⟨more, own⟩⟩
      rw [more, entries_append, proj_append] at protocol
      exact List.append_cancel_left (protocol.trans (List.append_nil _).symm)

/-- A RELEASE after the first protocol event of the log. -/
def ReleasedOpen {Message : Type} (tr : List (Entry Message)) : Prop :=
  ∃ before t after, tr = before ++ .user t .release :: after ∧ proj before ≠ []

theorem releasedIn_of_open {Message : Type} {log : List (Ev Message)} (released : ReleasedOpen (entries log)) :
    releasedIn log = true := by
  obtain ⟨_, t, _, split, -⟩ := released
  exact List.any_eq_true.mpr ⟨.user t .release, by rw [split]; exact List.mem_append_right _ List.mem_cons_self, rfl⟩

/-- A RELEASE after the first protocol event of the last log in one reading is in the last log of the other. -/
theorem SamePlace.released {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {xs ys : List (Inc Message)}
    {s₁ s₂ : Inc Message → Nat → List (Option Bool)} {h₁ h₂ : Inc Message → Bool}
    (left : RecReads cfgOf secret tolPpm cfg tl xs s₁ h₁)
    (right : RecReads cfgOf secret tolPpm cfg tl ys s₂ h₂)
    {c d : Inc Message} {K : Nat} {x y : Inc Message} (place : SamePlace xs ys c d K x y)
    (released : ReleasedOpen (entries c.log)) : releasedIn d.log = true := by
  obtain ⟨before, t, after, split, begun⟩ := released
  suffices there : Entry.user t .release ∈ entries d.own by
    refine List.any_eq_true.mpr ⟨.user t .release, ?_, rfl⟩
    unfold Conn.log
    rw [entries_append]
    exact List.mem_append_right _ there
  obtain ⟨_, ⟨-, how, carried⟩, -, -⟩ := follows_at none xs K x c left.2.1 place.at_x place.at_c
  obtain ⟨_, ⟨-, howD, carriedD⟩, -, -⟩ := follows_at none ys K y d right.2.1 place.at_y place.at_d
  -- The RELEASE comes after what the log carries, and after entries `m` that are no protocol events.
  have past {m rest : List (Ev Message)} (own : c.own = m ++ rest) (quiet : proj (entries m) = [])
      (none_ : c.start = .reopened → m = []) : Entry.user t .release ∈ entries rest := by
    unfold Conn.log at split
    rw [own, ← List.append_assoc, entries_append] at split
    rcases List.append_eq_append_iff.mp split with ⟨_, -, is⟩ | ⟨rest', front, is⟩
    · rw [is]; exact List.mem_append_right _ List.mem_cons_self
    cases rest' with
    | nil => rw [← List.nil_append (entries rest), ← is]; exact List.mem_cons_self
    | cons e _ =>
      obtain ⟨rfl, -⟩ := List.cons.inj is
      cases starts : c.start with
      | fresh => exact (place.not_fresh_c starts).elim
      | resumed _ => rw [starts] at carried; exact carried.elim
      | listen =>
        have none_ := congrArg proj front
        rw [entries_append, proj_append, proj_append, place.carried_c starts, quiet] at none_
        exact (begun (List.append_eq_nil_iff.mp none_.symm).1).elim
      | reopened =>
        rw [starts] at carried
        obtain ⟨_, _, _, -, -, is⟩ := carried
        rw [none_ starts, List.append_nil, is] at front
        have carries := front ▸ List.mem_append_right before (List.mem_cons_self (a := Entry.user t .release))
        exact nomatch setting_of_reopenCarried carries
  obtain ⟨m, quiet, ⟨more, own⟩ | ⟨-, own⟩⟩ := place.cut
  · refine past own quiet fun starts => ?_
    -- The log before a reopened one ends with the SYN, which is a protocol event.
    have next : nextStart y.toConn = .reopened := place.next.trans (by
      rcases how with h | ⟨-, h⟩
      · exact h.symm.trans starts
      · exact nomatch h.symm.trans starts)
    have startsD : d.start = .reopened := howD.elim (·.trans next) fun h => nomatch h.1.symm.trans next
    rw [startsD] at carriedD
    obtain ⟨_, _, _, lastY, -, -⟩ := carriedD
    have some_ : y.own ≠ [] := fun none_ => place.own_y (by unfold pevs; rw [none_]; rfl)
    rw [Conn.log, List.getLast?_append_of_ne_nil _ some_] at lastY
    rw [List.take_add_one, place.at_y, List.map_append, List.flatten_append] at more
    by_contra left_
    have same := congrArg List.getLast? more
    simp only [Option.toList_some, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.getLast?_append_of_ne_nil _ some_, List.getLast?_append_of_ne_nil _ left_, lastY] at same
    obtain ⟨_, _, rfl⟩ := List.append_of_mem (List.mem_of_getLast? same.symm)
    rw [entries_append, proj_append] at quiet
    exact nomatch (List.append_eq_nil_iff.mp quiet).2
  · rw [own, entries_append]
    exact List.mem_append_right _ (past (m := []) rfl rfl fun _ => rfl)

/-- The last connection logs of a record in two readings, when both hold a
TCB or are in LISTEN: the same protocol log up to `ProtoRel`, the same octets
of SENDs, the same octets given to RECEIVEs, a CLOSE in both or in neither,
and a RELEASE after the first protocol event of the one in the other. -/
theorem calls_of_held {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {xs ys : List (Inc Message)}
    {s₁ s₂ : Inc Message → Nat → List (Option Bool)} {h₁ h₂ : Inc Message → Bool}
    (left : RecReads cfgOf secret tolPpm cfg tl xs s₁ h₁)
    (right : RecReads cfgOf secret tolPpm cfg tl ys s₂ h₂)
    (cleanReopen : AllReopenClean xs) (cleanListen : AllListenStartClean xs)
    (openFirst : OpenFirst tl) (passiveFirst : PassiveFirst tl) (noPassiveIcmp : ActiveNoPassiveIcmp tl)
    {c d : Inc Message} (lastC : xs.getLast? = some c) (lastD : ys.getLast? = some d)
    (holdsC : tcbsOf c ≠ [] ∨ inListen c = true) (holdsD : tcbsOf d ≠ [] ∨ inListen d = true) :
    ProtoRel c.proto d.proto ∧ sendStream (entries c.log) = sendStream (entries d.log) ∧
      receivedStream (entries c.log) = receivedStream (entries d.log) ∧
      (entries c.log).any Entry.closeCall = (entries d.log).any Entry.closeCall ∧
      (ReleasedOpen (entries c.log) → releasedIn d.log = true) := by
  obtain ⟨rel, logs | ⟨K, x, y, place⟩⟩ := last_logs left right cleanReopen cleanListen openFirst passiveFirst
    lastC lastD holdsC holdsD
  · rw [logs]
    exact ⟨rel, rfl, rfl, rfl, releasedIn_of_open⟩
  · refine ⟨rel, ?_⟩
    have nothing : ∀ t d u p, Entry.user t (.send d u p) ∉ entries ([] : List (Ev Message)) :=
      fun _ _ _ _ h => by cases h
    obtain ⟨m, quiet, ⟨more, own⟩ | ⟨more, own⟩⟩ := place.cut
    · obtain ⟨c₁, c₂, c₃⟩ := calls_past_front left openFirst passiveFirst noPassiveIcmp place.at_c place.not_fresh_c
        place.carried_c own quiet (tail_no_send right place.at_y place.ended_y place.own_y more quiet)
      obtain ⟨z₁, z₂, z₃⟩ := calls_past_front right openFirst passiveFirst noPassiveIcmp place.at_d place.not_fresh_d
        place.carried_d (List.nil_append _).symm rfl nothing
      exact ⟨c₁.trans z₁.symm, c₂.trans z₂.symm, c₃.trans z₃.symm, place.released left right⟩
    · obtain ⟨z₁, z₂, z₃⟩ := calls_past_front right openFirst passiveFirst noPassiveIcmp place.at_d place.not_fresh_d
        place.carried_d own quiet (tail_no_send left place.at_x place.ended_x place.own_x more quiet)
      obtain ⟨c₁, c₂, c₃⟩ := calls_past_front left openFirst passiveFirst noPassiveIcmp place.at_c place.not_fresh_c
        place.carried_c (List.nil_append _).symm rfl nothing
      exact ⟨c₁.trans z₁.symm, c₂.trans z₂.symm, c₃.trans z₃.symm, place.released left right⟩

/-- What the calls on a record that holds a TCB or awaits a connection are
answered from is the same in every reading: the protocol log up to `ProtoRel`,
the octets of its SENDs, the octets given to its RECEIVEs, and whether it was
closed, and released once it was open. The premises on the first reading are those of
`recordAt_every_reading`. -/
theorem calls_every_reading {Secret Message : Type}
    {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {cookies : Option Cookie.Tag}
    {L : List (HostEv Message)} {cs ds : Nat → List (Inc Message)}
    (left : HostReads cfgOf secret tolPpm cfg L cs cookies) (right : HostReads cfgOf secret tolPpm cfg L ds cookies)
    (clean : ∀ nm ∈ names L, AllReopenClean (cs nm) ∧ AllListenStartClean (cs nm))
    (openFirst : ∀ nm, OpenFirst (subLog nm L))
    (readLocal : ∀ nm x, HostEv.conn nm x ∈ L → ∀ t la b r op,
      x.ev = .entry (.user t (.openActive la b r)) → x.opens = some op → ∃ a, la = some a)
    (canon : ∀ nm ∈ names L, ∀ c, (cs nm).getLast? = some c →
      ended c.proto = true ∨ (c.proto = [] ∧ listens c.log = true) ∨ tcbsOf c = [c.pair])
    {nm : Nat} (named : nm ∈ names L) {c d : Inc Message}
    (lastC : (cs nm).getLast? = some c) (lastD : (ds nm).getLast? = some d)
    (holds : (recordAt cs L nm).tcbs ≠ [] ∨ (recordAt cs L nm).listening ≠ []) :
    ProtoRel c.proto d.proto ∧ sendStream (entries c.log) = sendStream (entries d.log) ∧
      receivedStream (entries c.log) = receivedStream (entries d.log) ∧
      (entries c.log).any Entry.closeCall = (entries d.log).any Entry.closeCall ∧
      (ReleasedOpen (entries c.log) → releasedIn d.log = true) := by
  have held : ∀ {zs : Nat → List (Inc Message)} {z : Inc Message}, HostReads cfgOf secret tolPpm cfg L zs cookies →
      (zs nm).getLast? = some z → (recordAt zs L nm).tcbs ≠ [] ∨ (recordAt zs L nm).listening ≠ [] →
      tcbsOf z ≠ [] ∨ inListen z = true := by
    intro zs z reads last holds
    refine holds.imp (fun tcb => ?_) fun listen => ?_
    · rwa [recordAt_tcbs (reads.1 nm named) last] at tcb
    · rw [recordAt_listening (reads.1 nm named) last] at listen
      by_contra no
      simp [no] at listen
  exact calls_of_held (left.1 nm named) (right.1 nm named) (clean nm named).1 (clean nm named).2 (openFirst nm)
    (passiveFirst_of_hostRules left.2 nm) (activeNoPassiveIcmp_of_hostReads left named (openFirst nm)) lastC lastD
    (held left lastC holds)
    (held right lastD (by rwa [recordAt_every_reading left right clean openFirst readLocal canon named]))

end Uniq
end HostCalls
end TcpProtoSpec
