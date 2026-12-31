import RfcFormTcpUniqProtoAlign

/-! # Active OPEN pairs, live last incarnations and protocol tags across `RecReads` -/

open Machines
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpProtoSpec
namespace HostCalls
namespace Uniq

/-- An active OPEN with an explicit local address names the whole pair even
when its event has no pair tag. -/
theorem activeOpen_pair {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {c : Inc Message} {x : Tagged Message} {t : Nat} {localAddress : HostForm.Address}
    {localPort : UInt16} {remote : Lookup.Socket HostForm.Address}
    {b : Bool} {route : Option (List Nat)} {s : Nat → List (Option Bool)} {handedOff : Bool}
    (correct : c.Ok cfgOf secret tolPpm cfg s handedOff) (member : x.ev ∈ c.own)
    (tag : TagOk c.pair x) (call : x.ev = .entry (.user t (.openActive (some localAddress) b route)))
    (opens : x.opens = some (.active localPort remote)) :
    c.pair = ⟨⟨localAddress, localPort⟩, remote⟩ := by
  obtain ⟨net, networkRead, _, trace⟩ := correct
  have openOk : OpenOk net (entries c.log) :=
    trace.open_ok
  have event : Entry.user t (.openActive (some localAddress) b route) ∈ entries c.log := by
    rw [call] at member
    obtain ⟨pre, post, eq⟩ := List.append_of_mem member
    simp [Conn.log, eq, entries_append, entries]
  obtain ⟨i, atEvent⟩ := List.mem_iff_getElem?.mp event
  have localNet := ((openOk.1 i t _ atEvent).1 localAddress (Or.inl ⟨b, route, rfl⟩)).1
  have localPair : net.localAddress = c.pair.localSocket.address := by
    unfold HostForm.network at networkRead
    cases hl : c.pair.localSocket.address <;> cases hr : c.pair.remoteSocket.address <;>
      simp [hl, hr] at networkRead
    all_goals subst networkRead; rfl
  have sockets := tag.2.2.2
  rw [opens, call] at sockets
  change c.pair.localSocket.port = localPort ∧ c.pair.remoteSocket = remote at sockets
  have localSocket : c.pair.localSocket = ⟨localAddress, localPort⟩ := by
    calc
      c.pair.localSocket = ⟨c.pair.localSocket.address, c.pair.localSocket.port⟩ := rfl
      _ = _ := by rw [← localPair, localNet, sockets.1]
  calc
    c.pair = ⟨c.pair.localSocket, c.pair.remoteSocket⟩ := rfl
    _ = _ := by rw [localSocket, sockets.2]

private theorem linked_live_suffix {Message : Type} :
    ∀ (init tail : List (Inc Message)) (c : Inc Message) (before : Option (Conn Message)),
      Linked before ((init ++ c :: tail).map Inc.toConn) →
      ended c.proto = false → tail = []
  | [], [], _, _, _, _ => rfl
  | [], d :: tail, c, _, linked, live => by
      have closed : ended c.proto = true := linked.1.1
      rw [live] at closed
      cases closed
  | a :: init, tail, c, before, linked, live => by
      cases init with
      | nil =>
        exact linked_live_suffix [] tail c (some a.toConn) linked.2 live
      | cons d init =>
        exact linked_live_suffix (d :: init) tail c (some a.toConn) linked.2 live

private theorem split_last_inc {Message : Type} {xs : List (Inc Message)} {c : Inc Message}
    (last : xs.getLast? = some c) : xs = xs.dropLast ++ [c] := by
  have nonnil : xs ≠ [] := fun nil => by rw [nil] at last; cases last
  have read := List.getLast?_eq_some_getLast nonnil
  rw [last] at read
  rw [Option.some.inj read, List.dropLast_append_getLast]

/-- A live final incarnation with a nonempty protocol log aligns with the
other reading's final incarnation, including its owned events and their
starting index in the complete projected record history. -/
theorem recReads_live_last_owned {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (Tagged Message)} {xs ys : List (Inc Message)} {c : Inc Message}
    {s₁ s₂ : Inc Message → Nat → List (Option Bool)} {h₁ h₂ : Inc Message → Bool}
    (first : RecReads cfgOf secret tolPpm cfg log xs s₁ h₁)
    (second : RecReads cfgOf secret tolPpm cfg log ys s₂ h₂)
    (cleanReopen : AllReopenClean xs) (cleanListen : AllListenStartClean xs)
    (last : xs.getLast? = some c) (nonempty : c.proto ≠ [])
    (live : ended c.proto = false) :
    ∃ d, ys.getLast? = some d ∧ ProtoRel c.proto d.proto ∧ pevs c = pevs d ∧
      (xs.dropLast.map pevs).flatten.length = (ys.dropLast.map pevs).flatten.length := by
  have second' : RecReads cfgOf secret tolPpm cfg (log ++ []) ys s₂ h₂ := by simpa using second
  rcases recReads_proto_align_owned first second' cleanReopen cleanListen c (List.mem_of_getLast? last) with
    empty | ⟨d, tail, suffix, _, align⟩
  · exact (nonempty empty).elim
  obtain ⟨p, ext, same, tree, owned, endFacts⟩ := align live
  have extIn := (endFacts last).1
  have empty : ext = [] := by
    cases ext with
    | nil => rfl
    | cons e rest => exact (by simpa [entries, proj] using extIn e List.mem_cons_self)
  have relation : ProtoRel c.proto d.proto := by rwa [tree, empty, List.append_nil]
  have dLive : ended d.proto = false := (ended_protoRel relation).symm.trans live
  obtain ⟨init, equation⟩ := suffix
  have linked := second.2.1
  rw [← equation] at linked
  have emptyTail := linked_live_suffix init tail d none linked dLive
  have ownSame : pevs c = pevs d := by rw [owned, empty, List.append_nil]
  have dSplit : ys = init ++ [d] := by rw [← equation, emptyTail]
  have cSplit := split_last_inc last
  have all : (xs.map pevs).flatten = (ys.map pevs).flatten := by
    rw [← proj_entries_flatten, ← proj_entries_flatten, ← first.2.2.2.2.2.1,
      ← second.2.2.2.2.2.1]
  rw [cSplit, dSplit, List.map_append, List.map_append, List.flatten_append, List.flatten_append,
    List.map_singleton, List.map_singleton, List.flatten_singleton, List.flatten_singleton, ownSame] at all
  refine ⟨d, by simp [dSplit], relation, ownSame, ?_⟩
  rw [dSplit, List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton, List.append_nil]
  exact congrArg List.length (List.append_cancel_right all)

/-- The final live protocol traces agree even if the carried opening SYN
has different decision metadata. -/
theorem recReads_live_last_proto {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (Tagged Message)} {xs ys : List (Inc Message)} {c : Inc Message}
    {s₁ s₂ : Inc Message → Nat → List (Option Bool)} {h₁ h₂ : Inc Message → Bool}
    (first : RecReads cfgOf secret tolPpm cfg log xs s₁ h₁)
    (second : RecReads cfgOf secret tolPpm cfg log ys s₂ h₂)
    (cleanReopen : AllReopenClean xs) (cleanListen : AllListenStartClean xs)
    (last : xs.getLast? = some c) (nonempty : c.proto ≠ [])
    (live : ended c.proto = false) :
    ∃ d, ys.getLast? = some d ∧ ProtoRel c.proto d.proto := by
  obtain ⟨d, selected, proto, _, _⟩ :=
    recReads_live_last_owned first second cleanReopen cleanListen last nonempty live
  exact ⟨d, selected, proto⟩

/-- A record with no own protocol events has a single fresh incarnation in
every reading, with exactly the own events of the tagged record. -/
theorem recReads_no_protocol {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (Tagged Message)} {xs : List (Inc Message)}
    {s : Inc Message → Nat → List (Option Bool)} {h₀ : Inc Message → Bool}
    (reads : RecReads cfgOf secret tolPpm cfg log xs s h₀)
    (noProtocol : proj (entries (log.map Tagged.ev)) = []) :
    ∃ c, xs = [c] ∧ c.start = .fresh ∧ c.carried = [] ∧ c.own = log.map Tagged.ev := by
  obtain ⟨⟨c, rest, rfl, fresh, carried⟩, linked, _, _, _, events, _, _, _⟩ := reads
  have projection : ((c :: rest).map pevs).flatten = [] := by
    rw [← proj_entries_flatten, ← events, noProtocol]
  have ownProtocol : pevs c = [] := (List.append_eq_nil_iff.mp
    (show pevs c ++ (rest.map pevs).flatten = [] from projection)).1
  have live : ended c.proto = false := by
    rw [proto_eq_carried_append_pevs, carried, ownProtocol]
    rfl
  have noRest := linked_live_suffix [] rest c none linked live
  subst rest
  exact ⟨c, rfl, fresh, carried, by simpa using events.symm⟩

/-- A fresh record whose only event is an active OPEN already holds the
specified tuple, before any SYN appears in the protocol log. -/
theorem recordAt_single_activeOpen {Secret Message : Type}
    {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {cookies : Option Cookie.Tag}
    {log : List (HostEv Message)} {cs : Nat → List (Inc Message)} {nm : Nat} {x : Tagged Message}
    {t : Nat} {localAddress : HostForm.Address} {localPort : UInt16}
    {remote : Lookup.Socket HostForm.Address} {b : Bool} {route : Option (List Nat)}
    (named : nm ∈ names log) (reads : HostReads cfgOf secret tolPpm cfg log cs cookies)
    (history : subLog nm log = [x])
    (call : x.ev = .entry (.user t (.openActive (some localAddress) b route)))
    (opens : x.opens = some (.active localPort remote)) :
    (recordAt cs log nm).tcbs = [⟨⟨localAddress, localPort⟩, remote⟩] := by
  have record := reads.1 nm named
  have noProtocol : proj (entries ((subLog nm log).map Tagged.ev)) = [] := by
    rw [history, List.map_singleton, call]
    rfl
  obtain ⟨c, singleton, fresh, carried, own⟩ := recReads_no_protocol record noProtocol
  rw [history, List.map_singleton] at own
  obtain ⟨d, selected, tag⟩ := record.2.2.2.2.2.2.2.1 0 x (by simp [history])
  rw [singleton, incAt, own] at selected
  have same : c = d := Option.some.inj selected
  subst d
  have pair := activeOpen_pair
    (record.2.2.2.2.2.2.2.2 c (by rw [singleton]; exact List.mem_cons_self))
    (by rw [own]; exact List.mem_cons_self) tag call opens
  unfold recordAt stateOf
  rw [singleton, history, List.length_singleton]
  simp only [current, carried, own, List.nil_append, List.take_succ_cons, List.take_zero, call]
  change [c.pair] = _
  rw [pair]

private theorem activeOpen_tag_of_active {Message : Type} {log : List (Tagged Message)}
    (noRebuiltCall : ∀ x ∈ log, ∀ t c, x.ev ≠ .rebuilt (.user t c))
    (active : activeOpen (log.map Tagged.ev) = true) :
    ∃ x ∈ log, ∃ t la b r, x.ev = .entry (.user t (.openActive la b r)) := by
  let op : UserCall → Option Bool := fun c => match c with
    | .openActive .. => some true
    | .openPassive _ => some false
    | _ => none
  have latest : lastCall (entries (log.map Tagged.ev)) op = some true := by
    change (lastCall (entries (log.map Tagged.ev)) op == some true) = true at active
    exact beq_iff_eq.mp active
  unfold lastCall at latest
  obtain ⟨entry, member, read⟩ := List.mem_filterMap.mp (List.mem_of_mem_head? latest)
  rw [List.mem_reverse] at member
  cases entry <;> try cases read
  case user t call =>
    cases call <;> simp [op] at read
    case openActive la b r =>
      have find : ∀ es : List (Ev Message), (∀ e ∈ es, ∀ t c, e ≠ .rebuilt (.user t c)) →
          Entry.user t (.openActive la b r) ∈ entries es →
          .entry (.user t (.openActive la b r)) ∈ es := by
        intro es
        induction es with
        | nil => intro _ empty; cases empty
        | cons e rest ih =>
          intro noCall
          have restNoCall := fun e' (m : e' ∈ rest) => noCall e' (List.mem_cons_of_mem _ m)
          cases e <;> simp only [entries, List.mem_cons]
          case entry other =>
            rintro (rfl | later)
            · exact Or.inl rfl
            · exact Or.inr (ih restNoCall later)
          case rebuilt other =>
            rintro (rfl | later)
            · exact absurd rfl (noCall _ List.mem_cons_self t _)
            · exact Or.inr (ih restNoCall later)
          all_goals intro later; exact Or.inr (ih restNoCall (by simpa using later))
      have noCall : ∀ e ∈ log.map Tagged.ev, ∀ t c, e ≠ .rebuilt (.user t c) := by
        intro e member t c
        obtain ⟨x, inLog, rfl⟩ := List.mem_map.mp member
        exact noRebuiltCall x inLog t c
      obtain ⟨x, inLog, eq⟩ := List.mem_map.mp (find _ noCall member)
      exact ⟨x, inLog, t, la, b, r, eq⟩

/-- Every reading of a native record's history before its first protocol
event gives the same held record. Explicitly addressed active OPEN calls
provide the pair when the record has a TCB. -/
theorem recordAt_no_protocol_eq {Secret Message : Type}
    {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {cookies : Option Cookie.Tag}
    {log : List (HostEv Message)} {cs ds : Nat → List (Inc Message)} {nm : Nat}
    (named : nm ∈ names log) (left : HostReads cfgOf secret tolPpm cfg log cs cookies)
    (right : HostReads cfgOf secret tolPpm cfg log ds cookies)
    (noProtocol : proj (entries ((subLog nm log).map Tagged.ev)) = [])
    (readLocal : ∀ x ∈ subLog nm log, ∀ t la b r op,
      x.ev = .entry (.user t (.openActive la b r)) → x.opens = some op → ∃ a, la = some a) :
    recordAt cs log nm = recordAt ds log nm := by
  let sub := subLog nm log
  obtain ⟨c, leftOne, _, leftCarried, leftOwn⟩ := recReads_no_protocol (left.1 nm named) noProtocol
  obtain ⟨d, rightOne, _, rightCarried, rightOwn⟩ := recReads_no_protocol (right.1 nm named) noProtocol
  have nowCurrent (x : Inc Message) (carried : x.carried = []) (own : x.own = sub.map Tagged.ev) :
      current [x] sub.length = some (x, sub.map Tagged.ev) := by
    have length : sub.length = (sub.map Tagged.ev).length := by simp
    rw [current, carried, own, length]
    simp
  unfold recordAt stateOf
  rw [leftOne, rightOne, nowCurrent c leftCarried leftOwn, nowCurrent d rightCarried rightOwn]
  have noProjection : proj (entries (sub.map Tagged.ev)) = [] := noProtocol
  have phaseStart (a : Agreed) : phase a [] = .start := rfl
  simp only [noProjection, ended_nil, Bool.false_eq_true, ↓reduceIte, phaseStart, beq_self_eq_true]
  change (if listens (sub.map Tagged.ev) then _ else if activeOpen (sub.map Tagged.ev) then _ else _) =
    (if listens (sub.map Tagged.ev) then _ else if activeOpen (sub.map Tagged.ev) then _ else _)
  by_cases active : activeOpen (sub.map Tagged.ev) = true
  · have noRebuiltCall : ∀ x ∈ sub, ∀ t c, x.ev ≠ .rebuilt (.user t c) := by
      intro x inSub t call isCall
      obtain ⟨_, _, ok, _⟩ := (left.1 nm named).2.2.2.2.2.2.2.2 c (by rw [leftOne]; exact List.mem_cons_self)
      have own : Ev.rebuilt (.user t call) ∈ c.own := by
        rw [leftOwn, ← isCall]; exact List.mem_map_of_mem inSub
      exact ok _ own
    obtain ⟨tag, tagMember, t, la, b, r, call⟩ := activeOpen_tag_of_active noRebuiltCall active
    obtain ⟨idx, atTag⟩ := List.mem_iff_getElem?.mp tagMember
    have observe {xs : List (Inc Message)} {x : Inc Message}
        {s : Inc Message → Nat → List (Option Bool)} {h₀ : Inc Message → Bool}
        (reads : RecReads (ownConfig cfgOf nm) secret tolPpm cfg sub xs s h₀) (one : xs = [x])
        (own : x.own = sub.map Tagged.ev) : TagOk x.pair tag := by
      obtain ⟨y, whereRead, tagging⟩ := reads.2.2.2.2.2.2.2.1 idx tag atTag
      have inside : idx < x.own.length := by simpa [own] using (List.getElem?_eq_some_iff.mp atTag).1
      rw [one, incAt, ite_eq_left inside] at whereRead
      obtain rfl := Option.some.inj whereRead
      exact tagging
    have leftTag := observe (left.1 nm named) leftOne leftOwn
    have rightTag := observe (right.1 nm named) rightOne rightOwn
    have fit := leftTag.2.2.2
    rw [call] at fit
    obtain ⟨lp, remote, opens⟩ : ∃ lp remote, tag.opens = some (.active lp remote) := by
      cases h : tag.opens with
      | none => simp [h, OpensOk, Ev.openCall] at fit
      | some op =>
        cases op with
        | active lp remote => exact ⟨lp, remote, rfl⟩
        | passive w => simp [h, OpensOk, Ev.openCall] at fit
    obtain ⟨addr, rfl⟩ := readLocal tag tagMember t la b r _ call opens
    have leftCorrect := (left.1 nm named).2.2.2.2.2.2.2.2 c (by rw [leftOne]; exact List.mem_cons_self)
    have rightCorrect := (right.1 nm named).2.2.2.2.2.2.2.2 d (by rw [rightOne]; exact List.mem_cons_self)
    have leftPair := activeOpen_pair leftCorrect (by rw [leftOwn]; exact List.mem_map_of_mem tagMember)
      leftTag call opens
    have rightPair := activeOpen_pair rightCorrect (by rw [rightOwn]; exact List.mem_map_of_mem tagMember)
      rightTag call opens
    rw [leftPair, rightPair]
  · simp [active]

private theorem singleton_protocol {Message : Type} (e : Ev Message) :
    proj (entries [e]) = [] ∨ ∃ pe, proj (entries [e]) = [pe] := by
  cases e with
  | entry en | rebuilt en =>
    cases h : en.event? with
    | none => exact Or.inl (by simp [entries, proj, h])
    | some pe => exact Or.inr ⟨pe, by simp [entries, proj, h]⟩
  | dropped => exact Or.inl rfl
  | reset => exact Or.inl rfl

private theorem projection_cons {Message : Type} (e : Ev Message) (es : List (Ev Message)) :
    proj (entries (e :: es)) = proj (entries [e]) ++ proj (entries es) := by
  exact (show proj (entries ([e] ++ es)) = _ by rw [entries_append, proj_append])

/-- A projected event reads the exact source position that produced it. The
number of protocol events before that source position is its projected index. -/
theorem read_projected_event {Message : Type} (es : List (Ev Message)) (k : Nat) (pe : Event)
    (read : (proj (entries es))[k]? = some pe) :
    ∃ j e, es[j]? = some e ∧ (proj (entries (es.take j))).length = k ∧
      proj (entries [e]) = [pe] := by
  induction es generalizing k with
  | nil => cases read
  | cons e es ih =>
    rw [projection_cons] at read
    rcases singleton_protocol e with empty | ⟨head, project⟩
    · rw [empty, List.nil_append] at read
      obtain ⟨j, own, atOwn, before, readOwn⟩ := ih k read
      refine ⟨j + 1, own, atOwn, ?_, readOwn⟩
      simpa only [List.take_succ_cons, projection_cons, empty, List.nil_append] using before
    · rw [project] at read
      cases k with
      | zero =>
        obtain rfl := Option.some.inj read
        exact ⟨0, e, rfl, rfl, project⟩
      | succ k =>
        obtain ⟨j, own, atOwn, before, readOwn⟩ := ih k read
        refine ⟨j + 1, own, atOwn, ?_, readOwn⟩
        simp only [List.take_succ_cons, projection_cons, project, List.length_append,
          List.length_singleton, before, Nat.add_comm]

private theorem incAt_read_own {Message : Type} (init tail : List (Inc Message)) (c : Inc Message) (j : Nat)
    (inside : j < c.own.length) :
    incAt (init ++ c :: tail) ((init.map fun x => x.own).flatten.length + j) = some c := by
  induction init with
  | nil => simp [incAt, inside]
  | cons d rest ih =>
    simp only [List.cons_append, List.map_cons, List.flatten_cons, List.length_append, incAt]
    split
    · omega
    · convert ih using 2
      omega

/-- A protocol event owned by one incarnation identifies the original tagged
event in the record log. The read returns that event's exact global projected
index and the incarnation selected at the original position. -/
theorem recReads_own_protocol_tag {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (Tagged Message)} {init tail : List (Inc Message)} {c : Inc Message}
    {s : Inc Message → Nat → List (Option Bool)} {h₀ : Inc Message → Bool}
    (reads : RecReads cfgOf secret tolPpm cfg log (init ++ c :: tail) s h₀)
    {k : Nat} {pe : Event} (read : (pevs c)[k]? = some pe) :
    ∃ j tag, log[j]? = some tag ∧
      (proj (entries ((log.take j).map Tagged.ev))).length = (init.map pevs).flatten.length + k ∧
      proj (entries [tag.ev]) = [pe] ∧
      incAt (init ++ c :: tail) j = some c ∧ TagOk c.pair tag := by
  obtain ⟨i, e, readOwn, ownBefore, event⟩ := read_projected_event c.own k pe read
  let earlier := (init.map fun x => x.own).flatten
  let idx := earlier.length + i
  have inside := (List.getElem?_eq_some_iff.mp readOwn).1
  have flat : log.map Tagged.ev = earlier ++ c.own ++ (tail.map fun x => x.own).flatten := by
    rw [reads.2.2.2.2.2.1]
    simp [earlier, List.flatten_append, List.append_assoc]
  have readFlat : (log.map Tagged.ev)[idx]? = some e := by
    rw [flat, List.append_assoc, List.getElem?_append_right (by omega : earlier.length ≤ idx)]
    simp only [idx, Nat.add_sub_cancel_left, List.getElem?_append_left inside, readOwn]
  rw [List.getElem?_map] at readFlat
  cases readTag : log[idx]? with
  | none => simp [readTag] at readFlat
  | some tag =>
    have eventEq : tag.ev = e := Option.some.inj (by simpa only [readTag, Option.map_some] using readFlat)
    have ownInc := incAt_read_own init tail c i inside
    obtain ⟨d, selected, tagOk⟩ := reads.2.2.2.2.2.2.2.1 idx tag readTag
    rw [ownInc] at selected
    obtain rfl := Option.some.inj selected
    refine ⟨idx, tag, readTag, ?_, by rwa [eventEq], ownInc, tagOk⟩
    rw [List.map_take, flat, List.append_assoc, List.take_append, List.take_of_length_le (by omega : earlier.length ≤ idx)]
    simp only [idx, Nat.add_sub_cancel_left, List.take_append_of_le_length (Nat.le_of_lt inside)]
    rw [entries_append, proj_append, List.length_append, ownBefore, proj_entries_flatten]

/-- Distinct source positions that project to protocol events have distinct
projected indices, even when the events themselves have identical values. -/
theorem projected_tag_index_unique {Message : Type} {log : List (Tagged Message)}
    {i j : Nat} {a b : Tagged Message} {pa pb : Event}
    (atA : log[i]? = some a) (atB : log[j]? = some b)
    (projectA : proj (entries [a.ev]) = [pa]) (projectB : proj (entries [b.ev]) = [pb])
    (same : (proj (entries ((log.take i).map Tagged.ev))).length =
      (proj (entries ((log.take j).map Tagged.ev))).length) : i = j := by
  let count (k : Nat) := (proj (entries ((log.take k).map Tagged.ev))).length
  have mono {p q : Nat} (le : p ≤ q) : count p ≤ count q := by
    have split : log.take p ++ (log.take q).drop p = log.take q := by
      rw [show log.take p = (log.take q).take p by rw [List.take_take, Nat.min_eq_left le]]
      exact List.take_append_drop _ _
    unfold count
    rw [← split, List.map_append, entries_append, proj_append, List.length_append]
    omega
  have increases {p : Nat} {x : Tagged Message} {pe : Event}
      (source : log[p]? = some x) (projects : proj (entries [x.ev]) = [pe]) :
      count (p + 1) = count p + 1 := by
    obtain ⟨inside, real⟩ := List.getElem?_eq_some_iff.mp source
    unfold count
    rw [List.take_succ_eq_append_getElem inside, real, List.map_append, entries_append,
      proj_append, List.map_singleton, projects, List.length_append, List.length_singleton]
  change count i = count j at same
  rcases Nat.lt_trichotomy i j with before | equal | after
  · have steps := mono (Nat.succ_le_of_lt before)
    rw [increases atA projectA] at steps
    omega
  · exact equal
  · have steps := mono (Nat.succ_le_of_lt after)
    rw [increases atB projectB] at steps
    omega

/-- If the final incarnation of each reading owns protocol events, their
last owned protocol event is one and the same original tag of the record. -/
theorem recReads_last_protocol_tag {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (Tagged Message)} {beforeC beforeD : List (Inc Message)} {c d : Inc Message}
    {s₁ s₂ : Inc Message → Nat → List (Option Bool)} {h₁ h₂ : Inc Message → Bool}
    (left : RecReads cfgOf secret tolPpm cfg log (beforeC ++ [c]) s₁ h₁)
    (right : RecReads cfgOf secret tolPpm cfg log (beforeD ++ [d]) s₂ h₂)
    {pe₁ pe₂ : Event} (lastC : (pevs c).getLast? = some pe₁)
    (lastD : (pevs d).getLast? = some pe₂) :
    ∃ tag ∈ log, proj (entries [tag.ev]) = [pe₁] ∧ pe₁ = pe₂ ∧ TagOk c.pair tag ∧ TagOk d.pair tag := by
  have read {xs : List (Inc Message)} {x : Inc Message} {pe : Event}
      {s : Inc Message → Nat → List (Option Bool)} {h : Inc Message → Bool}
      (reads : RecReads cfgOf secret tolPpm cfg log (xs ++ [x]) s h) (last : (pevs x).getLast? = some pe) :
      ∃ j tag, log[j]? = some tag ∧
        (proj (entries ((log.take j).map Tagged.ev))).length =
          (proj (entries (log.map Tagged.ev))).length - 1 ∧
        proj (entries [tag.ev]) = [pe] ∧ TagOk x.pair tag := by
    rw [List.getLast?_eq_getElem?] at last
    obtain ⟨j, tag, source, absolute, event, _, ok⟩ :=
      recReads_own_protocol_tag (tail := []) reads last
    have len := (List.getElem?_eq_some_iff.mp last).1
    have all : (proj (entries (log.map Tagged.ev))).length =
        (xs.map pevs).flatten.length + (pevs x).length := by
      rw [reads.2.2.2.2.2.1, proj_entries_flatten, List.map_append, List.flatten_append]
      simp
    refine ⟨j, tag, source, ?_, event, ok⟩
    rw [absolute, all]
    omega
  obtain ⟨i, a, readA, indexA, projectA, tagA⟩ := read left lastC
  obtain ⟨j, b, readB, indexB, projectB, tagB⟩ := read right lastD
  have index := projected_tag_index_unique readA readB projectA projectB (indexA.trans indexB.symm)
  subst j
  rw [readA] at readB
  obtain rfl := Option.some.inj readB
  have same : pe₁ = pe₂ := List.cons.inj (projectA.symm.trans projectB) |>.1
  exact ⟨a, List.mem_of_getElem? readA, projectA, same, tagA, tagB⟩

/-- A tagged send or receive in a valid record is addressed. Wire-only
placeholders for them are excluded by the endpoint log's shape. -/
theorem recReads_addressed_segment_tag {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (Tagged Message)} {xs : List (Inc Message)} {tag : Tagged Message}
    {s : Inc Message → Nat → List (Option Bool)} {h₀ : Inc Message → Bool}
    (reads : RecReads cfgOf secret tolPpm cfg log xs s h₀) (member : tag ∈ log)
    {pe : Event} (projected : proj (entries [tag.ev]) = [pe])
    (segment : (∃ tx, pe = .sent tx) ∨ ∃ rx, pe = .received rx) : tag.ev.addressed = true := by
  have eventMember := List.mem_map_of_mem (f := Tagged.ev) member
  rw [reads.2.2.2.2.2.1] at eventMember
  obtain ⟨own, inOwn, heard⟩ := List.mem_flatten.mp eventMember
  obtain ⟨c, inRecord, rfl⟩ := List.mem_map.mp inOwn
  obtain ⟨_, _, _, trace⟩ := reads.2.2.2.2.2.2.2.2 c inRecord
  cases heardAs : tag.ev with
  | dropped => rfl
  | reset => rfl
  | entry e | rebuilt e =>
    have asEntry : e ∈ entries c.log := by
      rw [heardAs] at heard
      obtain ⟨pre, post, eq⟩ := List.append_of_mem heard
      simp [Conn.log, eq, entries_append, entries]
    have shape := trace.1 e asEntry
    rw [heardAs] at projected
    have eventProjected : e.event? = some pe := by
      cases projectedEntry : e.event? with
      | none => simp [entries, proj, projectedEntry] at projected
      | some event => simpa [entries, proj, projectedEntry] using projected
    rcases segment with ⟨tx, rfl⟩ | ⟨rx, rfl⟩
    all_goals
      cases e <;> simp [Entry.event?, Ev.addressed] at eventProjected ⊢
      case wire event =>
        subst event
        exact False.elim shape
      case user t call =>
        cases call <;> simp [Entry.event?] at eventProjected

/-- A final send or receive owned by both readings fixes their current pair. -/
theorem recReads_last_segment_pair {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (Tagged Message)} {beforeC beforeD : List (Inc Message)} {c d : Inc Message}
    {s₁ s₂ : Inc Message → Nat → List (Option Bool)} {h₁ h₂ : Inc Message → Bool}
    (left : RecReads cfgOf secret tolPpm cfg log (beforeC ++ [c]) s₁ h₁)
    (right : RecReads cfgOf secret tolPpm cfg log (beforeD ++ [d]) s₂ h₂)
    {pe₁ pe₂ : Event} (lastC : (pevs c).getLast? = some pe₁)
    (lastD : (pevs d).getLast? = some pe₂)
    (segment : (∃ tx, pe₁ = .sent tx) ∨ ∃ rx, pe₁ = .received rx) : c.pair = d.pair := by
  obtain ⟨tag, member, projection, _, tagC, tagD⟩ := recReads_last_protocol_tag left right lastC lastD
  have addressed := recReads_addressed_segment_tag left member projection segment
  exact Option.some.inj ((tagC.2.1 addressed).symm.trans (tagD.2.1 addressed))

/-- A sent or received segment owned by the live final incarnation fixes
its pair in every reading of the same record. Later metadata and protocol
events need not be addressed. -/
theorem recReads_live_owned_segment_pair {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (Tagged Message)} {xs ys : List (Inc Message)} {c : Inc Message}
    {s₁ s₂ : Inc Message → Nat → List (Option Bool)} {h₁ h₂ : Inc Message → Bool}
    (left : RecReads cfgOf secret tolPpm cfg log xs s₁ h₁)
    (right : RecReads cfgOf secret tolPpm cfg log ys s₂ h₂)
    (cleanReopen : AllReopenClean xs) (cleanListen : AllListenStartClean xs)
    (last : xs.getLast? = some c) (live : ended c.proto = false)
    {k : Nat} {pe : Event} (read : (pevs c)[k]? = some pe)
    (segment : (∃ tx, pe = .sent tx) ∨ ∃ rx, pe = .received rx) :
    ∃ d, ys.getLast? = some d ∧ ProtoRel c.proto d.proto ∧ c.pair = d.pair := by
  have nonempty : c.proto ≠ [] := by
    rw [proto_eq_carried_append_pevs c]
    intro empty
    have ownEmpty := (List.append_eq_nil_iff.mp empty).2
    rw [ownEmpty] at read
    cases read
  obtain ⟨d, lastD, protocol, own, offset⟩ :=
    recReads_live_last_owned left right cleanReopen cleanListen last nonempty live
  have splitLeft : RecReads cfgOf secret tolPpm cfg log (xs.dropLast ++ c :: []) s₁ h₁ :=
    (split_last_inc last) ▸ left
  have splitRight : RecReads cfgOf secret tolPpm cfg log (ys.dropLast ++ d :: []) s₂ h₂ :=
    (split_last_inc lastD) ▸ right
  obtain ⟨i, a, readA, indexA, projectA, _, tagA⟩ := recReads_own_protocol_tag splitLeft read
  obtain ⟨j, b, readB, indexB, projectB, _, tagB⟩ :=
    recReads_own_protocol_tag splitRight (by rw [← own]; exact read)
  have index : i = j := projected_tag_index_unique readA readB projectA projectB (by rw [indexA, indexB, offset])
  subst j
  rw [readA] at readB
  obtain rfl := Option.some.inj readB
  have addressed := recReads_addressed_segment_tag left (List.mem_of_getElem? readA) projectA segment
  exact ⟨d, lastD, protocol, Option.some.inj ((tagA.2.1 addressed).symm.trans (tagB.2.1 addressed))⟩

end Uniq
end HostCalls
end TcpProtoSpec
