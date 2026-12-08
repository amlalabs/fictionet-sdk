import RfcFormTcpUniq

/-! # The TCBs two readings of the same record hold

`HostCalls.form` reads a host log with each record's events as connection
logs (`RecReads`), and the same log may have more than one reading. RFC 9293
§3.9.2.2 (MUST-54) sets an ICMP error aside only when no TCB holds the pair
it quotes, in every reading (`UnmatchedIcmpOk`). This file compares what the
last connection log of two readings of the same record holds as a TCB
(`stateOf`), with the first reading's reopen and LISTEN logs clean
(`AllReopenClean`, `AllListenStartClean`), as the native invariant gives
them.
-/

open Machines
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpProtoSpec
namespace HostCalls
namespace Uniq

/-! ## Positions in a reading -/

/-- A connection log followed by another has ended (`Follows`). -/
theorem linked_ended_at {Message : Type} :
    ∀ (before : Option (Conn Message)) (zs : List (Inc Message)) (k : Nat) (z d : Inc Message),
      Linked before (zs.map Inc.toConn) → zs[k]? = some z → zs[k + 1]? = some d →
      ended z.proto = true
  | _, [], _, _, _, _, at₁, _ => by cases at₁
  | _, [_], 0, _, _, _, _, at₂ => by cases at₂
  | _, [_], _ + 1, _, _, _, at₁, _ => by cases at₁
  | _, c :: d :: rest, 0, z, _, linked, at₁, _ => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at at₁
      subst at₁
      exact linked.1.1
  | _, c :: d :: rest, k + 1, z, e, linked, at₁, at₂ =>
      linked_ended_at (some c.toConn) (d :: rest) k z e linked.2 (by simpa using at₁)
        (by simpa using at₂)

/-- A live connection log of a reading is its last. -/
theorem getLast_of_live {Message : Type} {before : Option (Conn Message)}
    {zs : List (Inc Message)} {k : Nat} {z : Inc Message}
    (linked : Linked before (zs.map Inc.toConn)) (at₁ : zs[k]? = some z)
    (live : ended z.proto = false) : zs.getLast? = some z := by
  have inside := (List.getElem?_eq_some_iff.mp at₁).1
  have last : k + 1 = zs.length := by
    by_contra ne
    have next : k + 1 < zs.length := by omega
    have ended := linked_ended_at before zs k z (zs[k + 1]) linked at₁
      (List.getElem?_eq_getElem next)
    rw [live] at ended
    cases ended
  rw [List.getLast?_eq_getElem?, show zs.length - 1 = k by omega, at₁]

/-- A connection log that is not a reading's last has ended. -/
theorem ended_of_lt_pred {Message : Type} {before : Option (Conn Message)}
    {zs : List (Inc Message)} {k : Nat} {z : Inc Message}
    (linked : Linked before (zs.map Inc.toConn)) (at₁ : zs[k]? = some z)
    (notLast : k + 1 < zs.length) : ended z.proto = true :=
  linked_ended_at before zs k z (zs[k + 1]) linked at₁ (List.getElem?_eq_getElem notLast)

theorem proto_ne_nil_of_ended {Message : Type} {z : Inc Message}
    (closed : ended z.proto = true) : z.proto ≠ [] := by
  intro empty
  rw [empty] at closed
  cases closed

/-- The pairs of neighbouring logs (`PairsLinked`). -/
theorem pairsLinked_at {Message : Type} :
    ∀ (zs : List (Inc Message)) (k : Nat) (c d : Inc Message),
      PairsLinked zs → zs[k]? = some c → zs[k + 1]? = some d →
      d.pair = c.pair ∨ ((d.start = .listen ∨ d.start = .fresh) ∧ d.own ≠ [])
  | [], _, _, _, _, at₁, _ => by cases at₁
  | [_], 0, _, _, _, _, at₂ => by cases at₂
  | [_], _ + 1, _, _, _, at₁, _ => by cases at₁
  | c :: d :: rest, 0, z, e, linked, at₁, at₂ => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at at₁
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at at₂
      subst at₁ at₂
      exact linked.1
  | c :: d :: rest, k + 1, z, e, linked, at₁, at₂ =>
      pairsLinked_at (d :: rest) k z e linked.2 (by simpa using at₁) (by simpa using at₂)

/-- How the `k + 1`-th log of a reading follows the `k`-th, with the log
before that. -/
theorem follows_at {Message : Type} :
    ∀ (before : Option (Conn Message)) (zs : List (Inc Message)) (k : Nat) (c d : Inc Message),
      Linked before (zs.map Inc.toConn) → zs[k]? = some c → zs[k + 1]? = some d →
      ∃ b, Follows b c.toConn d.toConn ∧
        (k = 0 → b = before) ∧ (∀ m, k = m + 1 → b = zs[m]?.map Inc.toConn)
  | _, [], _, _, _, _, at₁, _ => by cases at₁
  | _, [_], 0, _, _, _, _, at₂ => by cases at₂
  | _, [_], _ + 1, _, _, _, at₁, _ => by cases at₁
  | before, c :: d :: rest, 0, z, e, linked, at₁, at₂ => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at at₁
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at at₂
      subst at₁ at₂
      exact ⟨before, linked.1, fun _ => rfl, fun _ h => by cases h⟩
  | before, c :: d :: rest, k + 1, z, e, linked, at₁, at₂ => by
      obtain ⟨b, follows, first, later⟩ :=
        follows_at (some c.toConn) (d :: rest) k z e linked.2 (by simpa using at₁) (by simpa using at₂)
      refine ⟨b, follows, (fun h => by cases h), fun m hm => ?_⟩
      cases k with
      | zero =>
        cases hm
        rw [first rfl]
        rfl
      | succ k' =>
        cases hm
        rw [later k' rfl]
        rfl

/-- The first log of a reading starts afresh with nothing carried. -/
theorem first_of_recReads {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {zs : List (Inc Message)} {z : Inc Message}
    (reads : RecReads cfgOf secret tolPpm cfg tl zs) (at₀ : zs[0]? = some z) :
    z.start = .fresh ∧ z.carried = [] := by
  obtain ⟨⟨c, rest, rfl, fresh, carried⟩, -⟩ := reads
  simp only [List.getElem?_cons_zero, Option.some.injEq] at at₀
  subst at₀
  exact ⟨fresh, carried⟩

/-! ## Where a log starts -/

theorem nextStart_listen_none {Message : Type} (c : Conn Message) (b? : Option (Conn Message)) :
    nextStart c b? = .listen → nextStart c none = .listen := by
  intro h
  unfold nextStart at h ⊢
  cases hg : c.proto.getLast? with
  | none => rw [hg] at h; cases h
  | some ev =>
    rw [hg] at h
    cases ev with
    | received x =>
      simp only at h ⊢
      split at h
      · rename_i htl; simp only [htl, ↓reduceIte]
        split at h
        · cases h
        · rename_i hnr; simp only [hnr, ↓reduceIte]
      · split at h <;> cases h
    | closed _ c0 =>
      cases c0 with
      | toListenTimeout =>
        simp only at h ⊢
        split at h
        · cases h
        · rename_i hnr; simp only [hnr, ↓reduceIte]
      | hardIcmp _ => exact h
      | _ => simp at h
    | _ => simp at h

/-- A log that starts reopened follows one that ended on an arrival it
reopened on. -/
theorem nextStart_reopened {Message : Type} (c : Conn Message) (b? : Option (Conn Message))
    (h : nextStart c b? = .reopened) :
    ∃ x, c.proto.getLast? = some (.received x) ∧ x.d.action = .reopen := by
  unfold nextStart at h
  cases hg : c.proto.getLast? with
  | none => rw [hg] at h; cases h
  | some ev =>
    rw [hg] at h
    cases ev with
    | received x =>
      simp only at h
      by_cases htl : x.d.action = .toListen
      · simp only [htl, ↓reduceIte] at h
        split at h <;> cases h
      · simp only [htl, ↓reduceIte] at h
        by_cases hre : x.d.action = .reopen
        · exact ⟨x, rfl, hre⟩
        · simp only [hre, ↓reduceIte] at h; cases h
    | closed _ c0 =>
      cases c0 with
      | toListenTimeout => simp only at h; split at h <;> cases h
      | hardIcmp passive => cases passive <;> simp at h
      | _ => simp at h
    | _ => simp at h

/-- A log that resumes TIME-WAIT follows a reopened one. -/
theorem nextStart_resumed {Message : Type} (c : Conn Message) (b? : Option (Conn Message))
    {r : Bool} (h : nextStart c b? = .resumed r) : c.start = .reopened := by
  unfold nextStart at h
  cases hg : c.proto.getLast? with
  | none => rw [hg] at h; cases h
  | some ev =>
    rw [hg] at h
    cases ev with
    | received x =>
      simp only at h
      by_cases htl : x.d.action = .toListen
      · simp only [htl, ↓reduceIte] at h
        by_cases hr : c.start = .reopened
        · exact hr
        · simp only [hr, ↓reduceIte] at h; cases h
      · simp only [htl, ↓reduceIte] at h
        split at h <;> cases h
    | closed _ c0 =>
      cases c0 with
      | toListenTimeout =>
        simp only at h
        by_cases hr : c.start = .reopened
        · exact hr
        · simp only [hr, ↓reduceIte] at h; cases h
      | hardIcmp passive => cases passive <;> simp at h
      | _ => simp at h
    | _ => simp at h

theorem proj_listenCarried {Message : Type} (a : Agreed) (l : List (Ev Message)) :
    proj (entries (listenCarried a l)) = proj (entries (startPrefix a l)) := by
  unfold listenCarried
  dsimp only
  rw [entries_append, proj_append]
  have hfilt : ∀ (p : Ev Message → Bool) (xs : List (Ev Message)),
      (∀ x ∈ xs, p x = true → ∀ en, x = .entry en → en.event? = none) →
      proj (entries (xs.filter p)) = [] := by
    intro p xs hp
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have ih' := ih (fun y hy => hp y (List.mem_cons_of_mem _ hy))
      cases hpx : p x
      · simp only [List.filter_cons, hpx, Bool.false_eq_true, ↓reduceIte]; exact ih'
      · cases x with
        | entry en =>
          have he := hp _ List.mem_cons_self hpx en rfl
          simp only [List.filter_cons, hpx, ↓reduceIte, entries, proj, List.filterMap_cons, he]
          exact ih'
        | dropped _ _ _ =>
          simp only [List.filter_cons, hpx, ↓reduceIte, entries]
          exact ih'
        | reset _ _ _ =>
          simp only [List.filter_cons, hpx, ↓reduceIte, entries, proj, List.filterMap_cons, Entry.event?]
          exact ih'
  rw [hfilt _ _ (fun x _ hx en hxe => by
    subst hxe
    cases en with
    | user _ uc => cases uc <;> simp [isListenerSetting, UserCall.isSetting] at hx <;> rfl
    | _ => simp at hx), List.append_nil]

/-- A log of a reading that starts afresh or in LISTEN carries no protocol
event, when the reading's LISTEN logs are clean. -/
theorem carried_proj_nil {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {zs : List (Inc Message)} {k : Nat} {z : Inc Message}
    (reads : RecReads cfgOf secret tolPpm cfg tl zs) (clean : AllListenStartClean zs)
    (at₁ : zs[k]? = some z) (start : z.start = .fresh ∨ z.start = .listen) :
    proj (entries z.carried) = [] := by
  cases k with
  | zero => rw [(first_of_recReads reads at₁).2]; rfl
  | succ m =>
    have inside := (List.getElem?_eq_some_iff.mp at₁).1
    have atm : zs[m]? = some zs[m] := List.getElem?_eq_getElem (by omega)
    obtain ⟨b, follows, -, -⟩ := follows_at none zs m zs[m] z reads.2.1 atm at₁
    obtain ⟨-, how, carried⟩ := follows
    change (match z.start with
      | .fresh => z.carried = []
      | .listen => z.carried = listenCarried zs[m].agreed zs[m].toConn.log
      | .reopened => _
      | .resumed r => _) at carried
    rcases start with fresh | listen
    · rw [fresh] at carried
      rw [carried]; rfl
    · rw [listen] at carried how
      rw [carried, proj_listenCarried]
      have next : nextStart zs[m].toConn b = .listen := by
        rcases how with h | ⟨h, _⟩
        · exact h.symm
        · exact h
      exact clean zs[m] (List.mem_of_getElem? atm) (nextStart_listen_none _ _ next)

/-! ## Two readings of the same record, log by log -/

/-- Every log of the first reading with protocol events lines up with the
log at the same position of the second: they start alike, their protocol
logs agree (`ProtoRel`), and they own the same protocol events. -/
theorem align_same {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {xs ys : List (Inc Message)}
    (left : RecReads cfgOf secret tolPpm cfg tl xs)
    (right : RecReads cfgOf secret tolPpm cfg tl ys)
    (cleanReopen : AllReopenClean xs) (cleanListen : AllListenStartClean xs)
    {k : Nat} {x : Inc Message} (at₁ : xs[k]? = some x) (nonempty : x.proto ≠ []) :
    ∃ y, ys[k]? = some y ∧ StartRel x.start y.start ∧ ProtoRel x.proto y.proto ∧ pevs y = pevs x := by
  have right' : RecReads cfgOf secret tolPpm cfg (tl ++ []) ys := by simpa using right
  rcases recReads_proto_align_at left right' cleanReopen cleanListen k x at₁ with
    empty | ⟨y, rest, dropped, start, closed, live⟩
  · exact (nonempty empty).elim
  have atY : ys[k]? = some y := by
    have := congrArg (·[0]?) dropped
    simpa [List.getElem?_drop] using this
  cases hend : ended x.proto
  · obtain ⟨p, ext, rel, eq, owned, final⟩ := live hend
    have last := getLast_of_live left.2.1 at₁ hend
    have empty : ext = [] := by
      cases ext with
      | nil => rfl
      | cons e rest => exact (by simpa [entries, proj] using (final last).1 e List.mem_cons_self)
    subst empty
    rw [List.append_nil] at eq owned
    exact ⟨y, atY, start, eq ▸ rel, owned⟩
  · exact ⟨y, atY, start, (closed hend).1, (closed hend).2⟩

/-- The two readings own the same protocol events before any log that is
not the first reading's last. -/
theorem prefix_pevs_eq {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {xs ys : List (Inc Message)}
    (left : RecReads cfgOf secret tolPpm cfg tl xs)
    (right : RecReads cfgOf secret tolPpm cfg tl ys)
    (cleanReopen : AllReopenClean xs) (cleanListen : AllListenStartClean xs) :
    ∀ k, k < xs.length → ((xs.take k).map pevs).flatten = ((ys.take k).map pevs).flatten
  | 0, _ => by simp
  | k + 1, inside => by
    have atX : xs[k]? = some xs[k] := List.getElem?_eq_getElem (by omega)
    have closed := ended_of_lt_pred left.2.1 atX inside
    obtain ⟨y, atY, -, -, same⟩ :=
      align_same left right cleanReopen cleanListen atX (proto_ne_nil_of_ended closed)
    rw [List.take_add_one, List.take_add_one, atX, atY, List.map_append, List.map_append,
      List.flatten_append, List.flatten_append, prefix_pevs_eq left right cleanReopen cleanListen k (by omega)]
    simp [same]

/-- A protocol event that is a sent or received segment. -/
def IsSegment (pe : Event) : Prop := (∃ tx, pe = .sent tx) ∨ ∃ rx, pe = .received rx

/-- A segment the logs at the same position of two readings both own, at the
same place of the record's protocol events, fixes the same pair for both. -/
theorem pair_eq_of_shared_segment {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {xs ys : List (Inc Message)}
    (left : RecReads cfgOf secret tolPpm cfg tl xs)
    (right : RecReads cfgOf secret tolPpm cfg tl ys)
    {k : Nat} {x y : Inc Message} (atX : xs[k]? = some x) (atY : ys[k]? = some y)
    (before : ((xs.take k).map pevs).flatten.length = ((ys.take k).map pevs).flatten.length)
    (same : pevs y = pevs x) {j : Nat} {pe : Event} (read : (pevs x)[j]? = some pe)
    (segment : IsSegment pe) : x.pair = y.pair := by
  have splitX : xs = xs.take k ++ x :: xs.drop (k + 1) := by
    obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp atX
    conv_lhs => rw [← List.take_append_drop k xs, List.drop_eq_getElem_cons inside, eq]
  have splitY : ys = ys.take k ++ y :: ys.drop (k + 1) := by
    obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp atY
    conv_lhs => rw [← List.take_append_drop k ys, List.drop_eq_getElem_cons inside, eq]
  have readsX : RecReads cfgOf secret tolPpm cfg tl (xs.take k ++ x :: xs.drop (k + 1)) :=
    splitX ▸ left
  have readsY : RecReads cfgOf secret tolPpm cfg tl (ys.take k ++ y :: ys.drop (k + 1)) :=
    splitY ▸ right
  obtain ⟨i, a, readA, indexA, projectA, _, tagA⟩ := recReads_own_protocol_tag readsX read
  obtain ⟨i', b, readB, indexB, projectB, _, tagB⟩ :=
    recReads_own_protocol_tag readsY (by rw [same]; exact read)
  have index : i = i' := projected_tag_index_unique readA readB projectA projectB
    (by rw [indexA, indexB, before])
  subst index
  rw [readA] at readB
  obtain rfl := Option.some.inj readB
  have addressed := recReads_addressed_segment_tag left (List.mem_of_getElem? readA) projectA segment
  exact Option.some.inj ((tagA.2.1 addressed).symm.trans (tagB.2.1 addressed))


/-- Where a TIME-WAIT reopen or restore carries its pair from the log before
it, that pair is fixed back to a segment both readings own: a log of the
first reading that owns a sent or received segment, or that starts reopened
or resumed, has the pair of the log at the same position of the second. -/
theorem pair_chain {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {xs ys : List (Inc Message)}
    (left : RecReads cfgOf secret tolPpm cfg tl xs)
    (right : RecReads cfgOf secret tolPpm cfg tl ys)
    (cleanReopen : AllReopenClean xs) (cleanListen : AllListenStartClean xs) :
    ∀ (k : Nat) (x y : Inc Message), xs[k]? = some x → ys[k]? = some y → x.proto ≠ [] →
      ((∃ (j : Nat) (pe : Event), (pevs x)[j]? = some pe ∧ IsSegment pe) ∨ x.start = .reopened ∨
        x.start.isResumed = true) →
      x.pair = y.pair := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro x y atX atY nonempty anchor
  obtain ⟨y', atY', start, -, same⟩ := align_same left right cleanReopen cleanListen atX nonempty
  rw [atY] at atY'
  obtain rfl := Option.some.inj atY'
  have insideX := (List.getElem?_eq_some_iff.mp atX).1
  have insideY := (List.getElem?_eq_some_iff.mp atY).1
  have carried {z : Inc Message} (fromLog : z.start = .reopened ∨ z.start.isResumed = true) :
      z.start ≠ .listen ∧ z.start ≠ .fresh := by
    rcases fromLog with h | h <;> constructor <;> intro e <;> rw [e] at h <;> cases h
  rcases anchor with ⟨j, pe, read, segment⟩ | fromLog
  · exact pair_eq_of_shared_segment left right atX atY
      (congrArg List.length (prefix_pevs_eq left right cleanReopen cleanListen k insideX)) same read segment
  cases k with
  | zero =>
    have fresh := (first_of_recReads left atX).1
    rcases fromLog with h | h <;> rw [fresh] at h <;> cases h
  | succ m =>
    have atXm : xs[m]? = some xs[m] := List.getElem?_eq_getElem (by omega)
    have atYm : ys[m]? = some ys[m] := List.getElem?_eq_getElem (by omega)
    have notOpen := carried fromLog
    have yFromLog : y.start = .reopened ∨ y.start.isResumed = true := by
      rcases start with eq | ⟨h, _⟩
      · rw [← eq]; exact fromLog
      · rcases h with h | h
        · exact (notOpen.1 h).elim
        · exact (notOpen.2 h).elim
    have pairX : x.pair = xs[m].pair := by
      rcases pairsLinked_at xs m xs[m] x left.2.2.1 atXm atX with h | ⟨h, _⟩
      · exact h
      · rcases h with h | h
        · exact (notOpen.1 h).elim
        · exact (notOpen.2 h).elim
    have pairY : y.pair = ys[m].pair := by
      have notOpenY := carried yFromLog
      rcases pairsLinked_at ys m ys[m] y right.2.2.1 atYm atY with h | ⟨h, _⟩
      · exact h
      · rcases h with h | h
        · exact (notOpenY.1 h).elim
        · exact (notOpenY.2 h).elim
    have closed := ended_of_lt_pred left.2.1 atXm (by omega)
    obtain ⟨b, ⟨-, how, -⟩, -, -⟩ := follows_at none xs m xs[m] x left.2.1 atXm atX
    have next : x.start = nextStart xs[m].toConn b := by
      rcases how with h | ⟨_, h⟩
      · exact h
      · exact (notOpen.2 h).elim
    have anchorM : (∃ (j : Nat) (pe : Event), (pevs xs[m])[j]? = some pe ∧ IsSegment pe) ∨ xs[m].start = .reopened ∨
        xs[m].start.isResumed = true := by
      rcases fromLog with reopened | resumed
      · obtain ⟨r, last, -⟩ := nextStart_reopened xs[m].toConn b (next.symm.trans reopened)
        cases hs : xs[m].start with
        | reopened => exact Or.inr (Or.inl rfl)
        | resumed _ => exact Or.inr (Or.inr rfl)
        | fresh | listen =>
          left
          have none := carried_proj_nil left cleanListen atXm (by simp [hs])
          have proto : xs[m].proto = pevs xs[m] := by
            rw [proto_eq_carried_append_pevs, none, List.nil_append]
          change xs[m].proto.getLast? = _ at last
          rw [proto, List.getLast?_eq_getElem?] at last
          exact ⟨_, _, last, Or.inr ⟨r, rfl⟩⟩
      · right; left
        cases hs : x.start with
        | resumed r => exact nextStart_resumed xs[m].toConn b (next.symm.trans hs)
        | _ => rw [hs] at resumed; cases resumed
    rw [pairX, pairY]
    exact ih m (by omega) xs[m] ys[m] atXm atYm (proto_ne_nil_of_ended closed) anchorM


/-! ## What a reading's last log holds -/

/-- The TCB a record holds at the end of its events, read off its last
connection log (`stateOf`). -/
def tcbsOf {Message : Type} (z : Inc Message) : List (Lookup.Pair Address) :=
  if ended z.proto then []
  else if phase z.agreed z.proto == .start then
    if listens z.log then [] else if activeOpen z.log then [z.pair] else []
  else [z.pair]

theorem current_last {Message : Type} :
    ∀ (zs : List (Inc Message)) (c : Inc Message), zs.getLast? = some c →
      current zs ((zs.map fun z => z.own).flatten.length) = some (c, c.log)
  | [], _, last => by cases last
  | [z], c, last => by
      simp only [List.getLast?_singleton, Option.some.injEq] at last
      subst last
      simp [current, Conn.log]
  | z :: w :: rest, c, last => by
      have tail : (w :: rest).getLast? = some c := by simpa [List.getLast?_cons_cons] using last
      have ih := current_last (w :: rest) c tail
      simp only [current, List.map_cons, List.flatten_cons, List.length_append]
      have e : z.own.length + (w.own.length + (rest.map fun z => z.own).flatten.length) -
          z.own.length = w.own.length + (rest.map fun z => z.own).flatten.length := by omega
      simp only [Nat.lt_irrefl, Nat.not_lt, Nat.le_add_right, ↓reduceIte, e]
      simpa using ih

/-- What a record holds as a TCB after the whole log is what its reading's
last connection log holds. -/
theorem recordAt_tcbs {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (HostEv Message)} {cs : Nat → List (Inc Message)} {nm : Nat} {c : Inc Message}
    (reads : RecReads cfgOf secret tolPpm cfg (subLog nm log) (cs nm))
    (last : (cs nm).getLast? = some c) :
    (recordAt cs log nm).tcbs = tcbsOf c := by
  have length : (subLog nm log).length = ((cs nm).map fun z => z.own).flatten.length := by
    have := congrArg List.length reads.2.2.2.2.2.1
    simpa using this
  unfold recordAt stateOf
  rw [length, current_last (cs nm) c last]
  unfold tcbsOf Conn.proto
  dsimp only
  split
  · rfl
  · split
    · split
      · cases awaitsAt nm log <;> rfl
      · split <;> rfl
    · rfl

theorem isStartPhase_protoRel {p₁ p₂ : List Event} (h : ProtoRel p₁ p₂) :
    isStartPhase p₁ = isStartPhase p₂ := by
  rcases h with rfl | ⟨y₁, y₂, tail, rfl, rfl, -, -, har, ha1, ha2, -, -, hsyn⟩
  · rfl
  · have seg : y₁.seg = y₂.seg := by unfold Rx.seg; rw [har]
    have syn2 : y₂.seg.isSyn = true := by rw [← seg]; exact hsyn
    simp [isStartPhase, peerSyn, rxs, Event.rx?, hsyn, syn2, ha1, ha2]

theorem phase_start_protoRel {a₁ a₂ : Agreed} {p₁ p₂ : List Event} (h : ProtoRel p₁ p₂) :
    (phase a₁ p₁ == .start) = (phase a₂ p₂ == .start) := by
  rw [phase_eq_start_iff, phase_eq_start_iff, isStartPhase_protoRel h]

/-- A protocol log past `Phase.start` has a sent or received segment. -/
theorem segment_of_not_start {a : Agreed} {p : List Event} (h : phase a p ≠ .start) :
    ∃ (j : Nat) (pe : Event), p[j]? = some pe ∧ IsSegment pe := by
  have notStart : isStartPhase p = false := by
    have := phase_eq_start_iff a p
    cases hs : isStartPhase p
    · rfl
    · rw [hs] at this; exact (h (by simpa using this)).elim
  unfold isStartPhase at notStart
  cases hp : peerSyn p with
  | some r =>
    have member : r ∈ rxs p := List.mem_of_find?_eq_some hp
    obtain ⟨e, inP, read⟩ := List.mem_filterMap.mp member
    cases e <;> simp [Event.rx?] at read
    case received r' =>
      subst read
      obtain ⟨j, atJ⟩ := List.mem_iff_getElem?.mp inP
      exact ⟨j, _, atJ, Or.inr ⟨r', rfl⟩⟩
  | none =>
    rw [hp] at notStart
    simp only [Option.isNone_none, Bool.true_and, List.isEmpty_eq_false_iff] at notStart
    obtain ⟨s, inSyns⟩ := List.exists_mem_of_ne_nil _ notStart
    obtain ⟨inSegs, -⟩ := List.mem_filter.mp inSyns
    obtain ⟨tx, inTxs, -⟩ := List.mem_map.mp inSegs
    obtain ⟨e, inP, read⟩ := List.mem_filterMap.mp inTxs
    cases e <;> simp [Event.tx?] at read
    case sent tx' =>
      subst read
      obtain ⟨j, atJ⟩ := List.mem_iff_getElem?.mp inP
      exact ⟨j, _, atJ, Or.inl ⟨tx', rfl⟩⟩

/-- RFC 9293 §3.9.2.2 readback, a synchronized live record: when the first
reading's last log is live and past `Phase.start`, the second reading's last
log is the one at the same position and holds the same TCB, even when its
pair is carried from a TIME-WAIT log it reopened or restored. -/
theorem tcbsOf_last_synced {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {xs ys : List (Inc Message)}
    (left : RecReads cfgOf secret tolPpm cfg tl xs)
    (right : RecReads cfgOf secret tolPpm cfg tl ys)
    (cleanReopen : AllReopenClean xs) (cleanListen : AllListenStartClean xs)
    {c : Inc Message} (last : xs.getLast? = some c) (live : ended c.proto = false)
    (synced : phase c.agreed c.proto ≠ .start) :
    ∃ d, ys.getLast? = some d ∧ tcbsOf d = tcbsOf c := by
  have atX : xs[xs.length - 1]? = some c := by rwa [← List.getLast?_eq_getElem?]
  have nonempty : c.proto ≠ [] := by
    intro empty
    rw [empty] at synced
    exact synced rfl
  obtain ⟨d, atY, start, rel, same⟩ := align_same left right cleanReopen cleanListen atX nonempty
  have liveD : ended d.proto = false := (ended_protoRel rel).symm.trans live
  refine ⟨d, getLast_of_live right.2.1 atY liveD, ?_⟩
  have syncedD : (phase d.agreed d.proto == .start) = false := by
    rw [← phase_start_protoRel (a₁ := c.agreed) rel]
    simpa using synced
  have pair : c.pair = d.pair := by
    apply pair_chain left right cleanReopen cleanListen _ c d atX atY nonempty
    cases hs : c.start with
    | reopened => exact Or.inr (Or.inl rfl)
    | resumed _ => exact Or.inr (Or.inr rfl)
    | fresh | listen =>
      left
      have none := carried_proj_nil left cleanListen atX (by simp [hs])
      have proto : c.proto = pevs c := by
        rw [proto_eq_carried_append_pevs, none, List.nil_append]
      rw [← proto]
      exact segment_of_not_start synced
  unfold tcbsOf
  rw [live, liveD, syncedD]
  simp only [Bool.false_eq_true, ↓reduceIte, pair]
  have : (phase c.agreed c.proto == .start) = false := by simpa using synced
  rw [this]
  rfl


/-! ## OPEN calls are a record's first event -/

/-- Every accepted active OPEN of a record that names its connection
(`Opens.active`) is the record's first event: a native active OPEN takes a
fresh connection name. -/
def OpenFirst {Message : Type} (tl : List (Tagged Message)) : Prop :=
  ∀ (k : Nat) (x : Tagged Message) (t : Nat) (la : Option Address) (b : Bool)
    (r : Option (List Nat)) (op : Opens),
    tl[k]? = some x → x.ev = .entry (.user t (.openActive la b r)) → x.opens = some op → k = 0

/-- Every accepted passive OPEN of a record is the record's first event
(RFC 9293 §3.9.1.1, MUST-41, as `IncHostOpenOk` reads it). -/
def PassiveFirst {Message : Type} (tl : List (Tagged Message)) : Prop :=
  ∀ (k : Nat) (x : Tagged Message) (t : Nat) (la : Option Address),
    tl[k]? = some x → x.ev = .entry (.user t (.openPassive la)) → k = 0

theorem mem_listenCarried {Message : Type} {a : Agreed} {l : List (Ev Message)} {e : Ev Message}
    (h : e ∈ listenCarried a l) : e ∈ l := by
  unfold listenCarried startPrefix at h
  rcases List.mem_append.mp h with h | h
  · exact List.mem_of_mem_take h
  · exact List.mem_of_mem_drop (List.mem_filter.mp h).1

theorem not_setting_of_isOpen {Message : Type} {e : Ev Message} (h : e.isOpen = true) :
    e.setting = false := by
  cases e with
  | entry en =>
    cases en with
    | user t c => cases c <;> simp_all [Ev.isOpen, Ev.setting, Entry.setting, UserCall.isSetting]
    | _ => simp [Ev.isOpen] at h
  | _ => simp [Ev.isOpen] at h

/-- With OPEN calls first, every OPEN event in any connection log of any
reading of the record is the record's first event. -/
theorem open_events_first {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {zs : List (Inc Message)}
    (reads : RecReads cfgOf secret tolPpm cfg tl zs)
    (openFirst : OpenFirst tl) (passiveFirst : PassiveFirst tl) :
    ∀ (k : Nat) (z : Inc Message), zs[k]? = some z → ∀ e ∈ z.log, e.isOpen = true →
      ∃ x, tl[0]? = some x ∧ e = x.ev := by
  have owned : ∀ (z : Inc Message), z ∈ zs → ∀ e ∈ z.own, e.isOpen = true →
      ∃ x, tl[0]? = some x ∧ e = x.ev := by
    intro z member e inOwn isOpen
    have inLog : e ∈ tl.map Tagged.ev := by
      rw [reads.2.2.2.2.2.1]
      exact List.mem_flatten.mpr ⟨z.own, List.mem_map.mpr ⟨z, member, rfl⟩, inOwn⟩
    obtain ⟨i, atI⟩ := List.mem_iff_getElem?.mp inLog
    rw [List.getElem?_map] at atI
    cases atT : tl[i]? with
    | none => rw [atT] at atI; cases atI
    | some x =>
      rw [atT] at atI
      have same : x.ev = e := Option.some.inj atI
      have first : i = 0 := by
        obtain ⟨c, -, tag⟩ := reads.2.2.2.2.2.2.2.1 i x atT
        have fits := tag.2.2.2
        cases e with
        | entry en =>
          cases en with
          | user t call =>
            cases call with
            | openActive la b r =>
              cases hop : x.opens with
              | none => rw [hop, same] at fits; simp [OpensOk, Ev.openCall] at fits
              | some op => exact openFirst i x t la b r op atT same hop
            | openPassive la => exact passiveFirst i x t la atT same
            | _ => simp [Ev.isOpen] at isOpen
          | _ => simp [Ev.isOpen] at isOpen
        | _ => simp [Ev.isOpen] at isOpen
      subst first
      exact ⟨x, atT, same.symm⟩
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro z atZ e inLog isOpen
  rcases List.mem_append.mp inLog with inCarried | inOwn
  · cases k with
    | zero =>
      rw [(first_of_recReads reads atZ).2] at inCarried
      cases inCarried
    | succ m =>
      have inside := (List.getElem?_eq_some_iff.mp atZ).1
      have atM : zs[m]? = some zs[m] := List.getElem?_eq_getElem (by omega)
      obtain ⟨b, ⟨-, -, carried⟩, first, later⟩ := follows_at none zs m zs[m] z reads.2.1 atM atZ
      change (match z.start with
        | .fresh => z.carried = []
        | .listen => z.carried = listenCarried zs[m].agreed zs[m].toConn.log
        | .reopened => ∃ x y m', zs[m].toConn.log.getLast? = some (.entry (.received x m')) ∧
            y.d.action = .process ∧ z.carried = reopenCarried zs[m].toConn.log y m'
        | .resumed r => ∃ b', b = some b' ∧ z.carried = resumeCarried b'.log zs[m].own ∧
            z.agreed = b'.agreed ∧ r = b'.start.isReopened) at carried
      cases hs : z.start with
      | fresh =>
        rw [hs] at carried
        rw [carried] at inCarried
        cases inCarried
      | listen =>
        rw [hs] at carried
        rw [carried] at inCarried
        exact ih m (by omega) zs[m] atM e (mem_listenCarried inCarried) isOpen
      | reopened =>
        rw [hs] at carried
        obtain ⟨-, y, m', -, -, eq⟩ := carried
        rw [eq] at inCarried
        unfold reopenCarried settingsCarried at inCarried
        rcases List.mem_append.mp inCarried with h | h
        · have := (List.mem_filter.mp h).2
          rw [not_setting_of_isOpen isOpen] at this
          cases this
        · rw [List.mem_singleton] at h
          subst h
          simp [Ev.isOpen] at isOpen
      | resumed r =>
        rw [hs] at carried
        obtain ⟨b', isSome, eq, -, -⟩ := carried
        rw [eq] at inCarried
        unfold resumeCarried settingsCarried at inCarried
        rcases List.mem_append.mp inCarried with h | h
        · cases m with
          | zero => rw [first rfl] at isSome; cases isSome
          | succ m' =>
            have atM' : zs[m']? = some zs[m'] := List.getElem?_eq_getElem (by omega)
            rw [later m' rfl, atM'] at isSome
            simp only [Option.map_some, Option.some.injEq] at isSome
            subst isSome
            exact ih m' (by omega) zs[m'] atM' e (List.mem_of_mem_dropLast h) isOpen
        · have := (List.mem_filter.mp h).2
          rw [not_setting_of_isOpen isOpen] at this
          cases this
  · exact owned z (List.mem_of_getElem? atZ) e inOwn isOpen

theorem user_entry_mem {Message : Type} {l : List (Ev Message)} {t : Nat} {c : UserCall}
    (h : Entry.user t c ∈ entries l) : Ev.entry (.user t c) ∈ l := by
  induction l with
  | nil => cases h
  | cons e rest ih =>
    cases e with
    | entry en =>
      rcases List.mem_cons.mp h with h | h
      · rw [h]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)
    | dropped => exact List.mem_cons_of_mem _ (ih h)
    | reset t' s e' =>
      rcases List.mem_cons.mp h with h | h
      · cases h
      · exact List.mem_cons_of_mem _ (ih h)

theorem lastCall_some {Message α : Type} {tr : List (Entry Message)} {f : UserCall → Option α}
    {v : α} (h : lastCall tr f = some v) : ∃ t c, Entry.user t c ∈ tr ∧ f c = some v := by
  unfold lastCall at h
  obtain ⟨e, member, read⟩ := List.mem_filterMap.mp (List.mem_of_mem_head? h)
  rw [List.mem_reverse] at member
  cases e with
  | user t c => exact ⟨t, c, member, read⟩
  | _ => cases read

/-- A record whose first event is no active OPEN never holds a TCB by an
active OPEN in any reading. -/
theorem activeOpen_false {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {zs : List (Inc Message)}
    (reads : RecReads cfgOf secret tolPpm cfg tl zs)
    (openFirst : OpenFirst tl) (passiveFirst : PassiveFirst tl)
    (notActive : ∀ x t la b r, tl[0]? = some x → x.ev ≠ .entry (.user t (.openActive la b r)))
    {k : Nat} {z : Inc Message} (atZ : zs[k]? = some z) : activeOpen z.log = false := by
  cases h : activeOpen z.log
  · rfl
  · exfalso
    unfold activeOpen at h
    have latest := beq_iff_eq.mp h
    obtain ⟨t, c, member, read⟩ := lastCall_some latest
    cases c <;> simp at read
    case openActive la b r =>
      obtain ⟨x, first, eq⟩ := open_events_first reads openFirst passiveFirst k z atZ _
        (user_entry_mem member) rfl
      exact notActive x t la b r first eq.symm

/-- A record whose first event is an active OPEN is never in LISTEN by a
passive OPEN in any reading. -/
theorem listens_false {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {zs : List (Inc Message)}
    (reads : RecReads cfgOf secret tolPpm cfg tl zs)
    (openFirst : OpenFirst tl) (passiveFirst : PassiveFirst tl)
    {x₀ : Tagged Message} {t₀ : Nat} {la₀ : Option Address} {b₀ : Bool} {r₀ : Option (List Nat)}
    (active : tl[0]? = some x₀) (call : x₀.ev = .entry (.user t₀ (.openActive la₀ b₀ r₀)))
    {k : Nat} {z : Inc Message} (atZ : zs[k]? = some z) {pre : List (Ev Message)}
    (prefix_ : pre <+: z.log) :
    lastCall (entries pre) (fun c => match c with
      | .openPassive _ => some true
      | .openActive .. => some false
      | _ => none) ≠ some true := by
  intro latest
  obtain ⟨t, c, member, read⟩ := lastCall_some latest
  cases c <;> simp at read
  case openPassive la =>
    obtain ⟨x, first, eq⟩ := open_events_first reads openFirst passiveFirst k z atZ _
      (prefix_.subset (user_entry_mem member)) rfl
    rw [active] at first
    obtain rfl := Option.some.inj first
    rw [call] at eq
    cases eq


/-! ## Returning to LISTEN after an active OPEN -/

/-- A connection that goes back (`relistens`) is in SYN-RECEIVED and was
opened passively. -/
theorem relistens_phase_passive {a : Agreed} {p : List Event} (h : relistens a p = true) :
    phase a p = .synReceived ∧ passiveOpen p = true := by
  unfold relistens at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2⟩

/-- An arrival a connection returns to LISTEN on is processed in
SYN-RECEIVED by a connection that sent no initial SYN (RFC 9293 §3.10.7.4,
"If this connection was initiated with a passive OPEN"). -/
theorem actionOk_toListen (cfg : LocalConfig) (a : Agreed) (p : List Event) (x : Rx)
    (h : ActionOk cfg a p x) (ht : x.d.action = .toListen) :
    phase a p = .synReceived ∧ passiveOpen p = true := by
  have hnc : ∀ (act : RxAction), ChallengeOk cfg x.d.throttled act → act ≠ .toListen := by
    intro act hc hre; subst hre; unfold ChallengeOk at hc; rcases hc with h1 | ⟨-, -, h1⟩ <;> cases h1
  have hack : ∀ m sr una nxt w ak, ackAction m sr una nxt w ak ≠ .toListen := by
    intro m sr una nxt w ak hre
    unfold ackAction at hre
    repeat (first | split at hre | cases hre)
  have hns : ∀ (act : RxAction), SyncedActionOk cfg a p x act → act = .toListen →
      phase a p = .synReceived ∧ passiveOpen p = true := by
    intro act hs hre; subst hre; dsimp only [SyncedActionOk] at hs
    split at hs
    · split at hs
      · split at hs
        · exact absurd rfl (hnc _ hs)
        · cases hs
      · split at hs
        · rename_i hp; exact relistens_phase_passive (by simpa using hp)
        · cases hs
    · split at hs
      · exact absurd rfl (hnc _ hs)
      · split at hs
        · split at hs
          · rename_i hp; exact relistens_phase_passive (by simpa using hp)
          · cases hs
        · split at hs
          · cases hs
          · split at hs
            · cases hs
            · exact absurd hs (hack _ _ _ _ _ _).symm
  dsimp only [ActionOk] at h
  split at h
  · rw [ht] at h; cases h
  · cases hph : phase a p with
    | start =>
      rw [hph] at h; dsimp only at h
      split at h
      · split at h <;> (rw [ht] at h; cases h)
      · split at h
        · rw [ht] at h; cases h
        · split at h
          · rw [ht] at h
            rcases h with h | ⟨_, h⟩ <;> cases h
          · rw [ht] at h; cases h
    | synSent =>
      rw [hph] at h; dsimp only at h
      split at h
      · split at h <;> (rw [ht] at h; cases h)
      · split at h
        · split at h <;> (rw [ht] at h; cases h)
        · split at h
          · split at h <;> (rw [ht] at h; cases h)
          · split at h <;> (rw [ht] at h; rcases h with h | ⟨-, h⟩ <;> cases h)
    | synReceived | synchronized =>
      rw [hph] at h; dsimp only at h
      rcases h with ⟨-, -, -, hrest⟩ | hrest
      · exfalso
        unfold twReopenOk at hrest
        rcases hrest with ⟨-, -, -, h1 | ⟨-, h1⟩⟩ | ⟨-, h2⟩
        · rw [ht] at h1; cases h1
        · rw [ht] at h1; cases h1
        · split at h2
          · rcases h2 with h2 | ⟨-, h2⟩ <;> (rw [ht] at h2; cases h2)
          · rw [ht] at h2; cases h2
      · split at hrest
        · rw [ht] at hrest; split at hrest <;> cases hrest
        · split at hrest
          · rw [ht] at hrest; cases hrest
          · split at hrest
            · exact hph ▸ hns _ hrest ht
            · split at hrest
              · exact hph ▸ hns _ hrest ht
              · split at hrest
                · exact hph ▸ hns _ hrest ht
                · rcases hrest with h1 | ⟨-, -, -, -, h2⟩ | ⟨-, -, -, h3⟩
                  · split at h1
                    · rw [ht] at h1; cases h1
                    · rw [ht] at h1; split at h1 <;> cases h1
                  · exact absurd ht (hnc _ h2)
                  · exact hph ▸ hns _ h3 ht


/-- Every event of any connection log of a reading is an event of the
record, or the arrival a TIME-WAIT reopen carries over. -/
theorem events_of_tl {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {zs : List (Inc Message)}
    (reads : RecReads cfgOf secret tolPpm cfg tl zs) :
    ∀ (k : Nat) (z : Inc Message), zs[k]? = some z → ∀ e ∈ z.log,
      e ∈ tl.map Tagged.ev ∨ ∃ y m, e = .entry (.received y m) := by
  have owned : ∀ (z : Inc Message), z ∈ zs → ∀ e ∈ z.own, e ∈ tl.map Tagged.ev := by
    intro z member e inOwn
    rw [reads.2.2.2.2.2.1]
    exact List.mem_flatten.mpr ⟨z.own, List.mem_map.mpr ⟨z, member, rfl⟩, inOwn⟩
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro z atZ e inLog
  rcases List.mem_append.mp inLog with inCarried | inOwn
  · cases k with
    | zero =>
      rw [(first_of_recReads reads atZ).2] at inCarried
      cases inCarried
    | succ m =>
      have inside := (List.getElem?_eq_some_iff.mp atZ).1
      have atM : zs[m]? = some zs[m] := List.getElem?_eq_getElem (by omega)
      obtain ⟨b, ⟨-, -, carried⟩, first, later⟩ := follows_at none zs m zs[m] z reads.2.1 atM atZ
      change (match z.start with
        | .fresh => z.carried = []
        | .listen => z.carried = listenCarried zs[m].agreed zs[m].toConn.log
        | .reopened => ∃ x y m', zs[m].toConn.log.getLast? = some (.entry (.received x m')) ∧
            y.d.action = .process ∧ z.carried = reopenCarried zs[m].toConn.log y m'
        | .resumed r => ∃ b', b = some b' ∧ z.carried = resumeCarried b'.log zs[m].own ∧
            z.agreed = b'.agreed ∧ r = b'.start.isReopened) at carried
      cases hs : z.start with
      | fresh =>
        rw [hs] at carried
        rw [carried] at inCarried
        cases inCarried
      | listen =>
        rw [hs] at carried
        rw [carried] at inCarried
        exact ih m (by omega) zs[m] atM e (mem_listenCarried inCarried)
      | reopened =>
        rw [hs] at carried
        obtain ⟨-, y, m', -, -, eq⟩ := carried
        rw [eq] at inCarried
        unfold reopenCarried settingsCarried at inCarried
        rcases List.mem_append.mp inCarried with h | h
        · exact ih m (by omega) zs[m] atM e (List.mem_filter.mp h).1
        · rw [List.mem_singleton] at h
          exact Or.inr ⟨y, m', h⟩
      | resumed r =>
        rw [hs] at carried
        obtain ⟨b', isSome, eq, -, -⟩ := carried
        rw [eq] at inCarried
        unfold resumeCarried settingsCarried at inCarried
        rcases List.mem_append.mp inCarried with h | h
        · cases m with
          | zero => rw [first rfl] at isSome; cases isSome
          | succ m' =>
            have atM' : zs[m']? = some zs[m'] := List.getElem?_eq_getElem (by omega)
            rw [later m' rfl, atM'] at isSome
            simp only [Option.map_some, Option.some.injEq] at isSome
            subst isSome
            exact ih m' (by omega) zs[m'] atM' e (List.mem_of_mem_dropLast h)
        · exact ih m (by omega) zs[m] atM e
            (List.mem_append_right _ (List.mem_filter.mp h).1)
  · exact Or.inl (owned z (List.mem_of_getElem? atZ) e inOwn)

theorem entry_mem {Message : Type} {l : List (Ev Message)} {e : Entry Message}
    (notReset : ∀ t s er, e ≠ .optionReset t s er) (h : e ∈ entries l) : Ev.entry e ∈ l := by
  induction l with
  | nil => cases h
  | cons x rest ih =>
    cases x with
    | entry en =>
      rcases List.mem_cons.mp h with h | h
      · rw [h]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)
    | dropped => exact List.mem_cons_of_mem _ (ih h)
    | reset t' s' er =>
      rcases List.mem_cons.mp h with h | h
      · exact (notReset _ _ _ h).elim
      · exact List.mem_cons_of_mem _ (ih h)

/-- A close in a connection's protocol log is a wire entry of its log. -/
theorem closed_mem {Message : Type} {l : List (Ev Message)} {t : Nat} {c : CloseCause}
    (h : Event.closed t c ∈ proj (entries l)) : Ev.entry (.wire (.closed t c)) ∈ l := by
  obtain ⟨e, member, read⟩ := List.mem_filterMap.mp h
  cases e <;> simp [Entry.event?] at read
  case wire ev =>
    subst read
    exact entry_mem (fun _ _ _ h => by cases h) member
  case user t' call =>
    cases call <;> simp [Entry.event?] at read

theorem mem_withPrefix_split (pre : List Event) (e : Event) (rest : List Event) :
    (pre, e) ∈ withPrefix (pre ++ e :: rest) := by
  have := mem_withPrefix_of_getElem? (pre ++ e :: rest) (k := pre.length) (e := e) (by simp)
  simpa using this

theorem ourFinSeq_isSome_mono (p q : List Event) (h : (ourFinSeq p).isSome = true) :
    (ourFinSeq (p ++ q)).isSome = true := by
  unfold ourFinSeq txs at h ⊢
  rw [List.filterMap_append, List.find?_append]
  cases hp : (List.filterMap Event.tx? p).find? (fun t => t.seg.header.flags.fin && !t.seg.header.flags.rst) with
  | none => simp [hp] at h
  | some _ => simp

/-- Once the peer's SYN is processed and this side has sent its FIN, the
connection stays synchronized. -/
theorem phase_synchronized_append (a : Agreed) {p : List Event} (hp : (peerSyn p).isSome = true)
    (hf : (ourFinSeq p).isSome = true) (q : List Event) : phase a (p ++ q) = .synchronized := by
  unfold phase
  simp [peerSyn_isSome_mono p q hp, ourFinSeq_isSome_mono p q hf]

theorem peerSyn_of_phase {a : Agreed} {p : List Event}
    (h : phase a p = .synReceived ∨ phase a p = .synchronized) : (peerSyn p).isSome = true := by
  unfold phase at h
  cases hp : (peerSyn p).isSome
  · simp only [established, hp, Bool.false_and, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
    split at h <;> simp at h
  · rfl

/-- A connection that reopened on an arrival was in TIME-WAIT before it: the
peer's SYN processed and this side's FIN sent. -/
theorem reopen_prefix {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net : Network} {tolPpm : Nat} {a : Agreed} {B : List Event} {x : Rx}
    (hv : ValidTraceUntimed cfgOf secret net tolPpm a (B ++ [.received x]))
    (hr : x.d.action = .reopen) :
    (peerSyn B).isSome = true ∧ (ourFinSeq B).isSome = true := by
  have hev := hv.2.2.2.2.2.2.2.2.2.2 (B, .received x) (mem_withPrefix_split B _ [])
  have hrecv : RecvOk net (cfgOf secret) a B x := hev.2.2.2.2.2.2
  have hif := hrecv.2.2.2.2.2.2.2.1
  have hact : ActionOk (cfgOf secret) a B x := by
    split at hif
    · rw [hr] at hif; cases hif
    · exact hif
  obtain ⟨-, -, tw, ph⟩ := actionOk_reopen_isInitialSyn _ _ _ _ hact hr
  refine ⟨peerSyn_of_phase ph, ?_⟩
  unfold timeWait ourFinAcked at tw
  cases hf : ourFinSeq B with
  | none => rw [hf] at tw; simp at tw
  | some _ => rfl


theorem peerSyn_snoc_of_not_received (p : List Event) (e : Event)
    (h : ∀ r, e ≠ .received r) : peerSyn (p ++ [e]) = peerSyn p := by
  unfold peerSyn rxs
  rw [List.filterMap_append, List.find?_append]
  cases e <;> first | (exact absurd rfl (h _)) | simp [Event.rx?]

theorem peerSyn_snoc_received (p : List Event) (r : Rx) :
    peerSyn (p ++ [.received r]) =
      (peerSyn p).or (if (r.seg.isSyn && r.d.action == .process) = true then some r else none) := by
  unfold peerSyn rxs
  rw [List.filterMap_append, List.find?_append]
  by_cases c : (r.seg.isSyn && r.d.action == .process) = true
  · simp only [Event.rx?, List.filterMap_cons, List.filterMap_nil, List.find?_cons, List.find?_nil, c,
      ↓reduceIte]
  · simp only [Event.rx?, List.filterMap_cons, List.filterMap_nil, List.find?_cons, List.find?_nil, c,
      Bool.false_eq_true, ↓reduceIte]

theorem ourSyns_snoc_of_not_sent (p : List Event) (e : Event) (h : ∀ x, e ≠ .sent x) :
    ourSyns (p ++ [e]) = ourSyns p := by
  rw [ourSyns_append]
  cases e <;> first | (exact absurd rfl (h _)) | simp [ourSyns, txs, Event.tx?]

/-- In a correct protocol log where no arrival is processed before this side
has sent or processed anything, every SYN this side sends before it
processes the peer's SYN is an initial <SYN> (a <SYN,ACK> needs the peer's
SYN, RFC 9293 §3.10.7.2), so the connection is not a passive one once it has
processed the peer's SYN. -/
theorem initial_syn_before_peer {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net : Network} {tolPpm : Nat} {a : Agreed} {P : List Event}
    (hv : ValidTraceUntimed cfgOf secret net tolPpm a P)
    (noStartRx : ∀ q r rest, P = q ++ .received r :: rest → r.d.action = .process →
      phase a q ≠ .start) :
    ∀ p rest, P = p ++ rest →
      (peerSyn p = none → ∀ s ∈ ourSyns p, s.isInitialSyn = true) ∧
      ((peerSyn p).isSome = true → (ourSyns p).any Segment.isInitialSyn = true) := by
  intro p
  induction p using List.reverseRecOn with
  | nil => intro _ _; simp [peerSyn, ourSyns, rxs, txs]
  | append_singleton p e ih =>
    intro rest hP
    have ihp := ih (e :: rest) (by rw [hP]; simp)
    have hev := hv.2.2.2.2.2.2.2.2.2.2 (p, e) (by rw [hP, List.append_assoc]; exact mem_withPrefix_split p e rest)
    rcases (show (∃ x, e = .sent x) ∨ (∃ r, e = .received r) ∨
        ((∀ r, e ≠ .received r) ∧ (∀ x, e ≠ .sent x)) by cases e <;> simp) with
      ⟨x, rfl⟩ | ⟨r, rfl⟩ | ⟨notReceived, notSent⟩
    · have peer := peerSyn_snoc_of_not_received p (.sent x) (fun _ h => by cases h)
      have syns : ourSyns (p ++ [.sent x]) = ourSyns p ++ (if x.seg.isSyn then [x.seg] else []) := by
        rw [ourSyns_append]
        cases hs : x.seg.isSyn <;> simp [ourSyns, txs, Event.tx?, hs]
      rw [peer, syns]
      refine ⟨fun none s member => ?_, fun some => ?_⟩
      · rcases List.mem_append.mp member with old | new
        · exact ihp.1 none s old
        · cases hs : x.seg.isSyn
          · rw [hs] at new; cases new
          · simp only [hs, ↓reduceIte, List.mem_singleton] at new
            subst new
            have send : SendOk net (cfgOf secret) a p x := hev.2.2.2.2.2.2
            have rules := send.2.1
            unfold SendRules at rules
            obtain ⟨-, -, -, -, -, synAck, -⟩ := rules
            unfold Segment.isInitialSyn
            unfold Segment.isSyn at hs
            cases hack : x.seg.header.flags.ack
            · simp [hs]
            · have := (synAck hs hack).1
              rw [none] at this
              cases this
      · rw [List.any_append, ihp.2 some]
        rfl
    · have syns := ourSyns_snoc_of_not_sent p (.received r) (fun _ h => by cases h)
      rw [peerSyn_snoc_received, syns]
      refine ⟨fun none => ?_, fun some => ?_⟩
      · cases hp : peerSyn p with
        | some _ => rw [hp] at none; cases none
        | none => exact ihp.1 hp
      · cases hp : peerSyn p with
        | some _ => exact ihp.2 (by rw [hp]; rfl)
        | none =>
          rw [hp] at some
          have taken : (r.seg.isSyn && r.d.action == .process) = true := by
            by_contra no
            simp [no] at some
          have process : r.d.action = .process := by simpa using (Bool.and_eq_true _ _).mp taken |>.2
          have notStart := noStartRx p r rest (by rw [hP]; simp) process
          have nonempty : ourSyns p ≠ [] := by
            intro empty
            apply notStart
            unfold phase
            simp [established, hp, empty]
          obtain ⟨s, member⟩ := List.exists_mem_of_ne_nil _ nonempty
          exact List.any_eq_true.mpr ⟨s, member, ihp.1 hp s member⟩
    · rw [peerSyn_snoc_of_not_received p e notReceived, ourSyns_snoc_of_not_sent p e notSent]
      exact ihp


theorem mem_prefixes_split {α : Type} (l₁ : List α) (a : α) (l₂ : List α) :
    (l₁, a) ∈ prefixes (l₁ ++ a :: l₂) := by
  have general : ∀ (acc : List α), (acc ++ l₁, a) ∈ prefixesAux acc (l₁ ++ a :: l₂) := by
    induction l₁ with
    | nil => intro acc; simp [prefixesAux]
    | cons b rest ih =>
      intro acc
      have := ih (acc ++ [b])
      simp only [List.append_assoc, List.singleton_append] at this
      simp only [List.cons_append, prefixesAux, List.mem_cons]
      exact Or.inr this
  simpa [prefixes] using general []

/-- Every SYN this side sends before processing the peer's SYN is an initial
`<SYN>` (`SendRules`: a `<SYN,ACK>` requires `peerSyn`). -/
theorem ourSyns_initial_of_peerSyn_none {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net : Network} {tolPpm : Nat} {a : Agreed} {P : List Event}
    (hv : ValidTraceUntimed cfgOf secret net tolPpm a P) :
    ∀ p rest, P = p ++ rest → peerSyn p = none → ∀ s ∈ ourSyns p, s.isInitialSyn = true := by
  intro p
  induction p using List.reverseRecOn with
  | nil => intro _ _ _; simp [ourSyns, txs]
  | append_singleton p e ih =>
    intro rest hP
    have ihp := ih (e :: rest) (by rw [hP]; simp)
    have hev := hv.2.2.2.2.2.2.2.2.2.2 (p, e) (by rw [hP, List.append_assoc]; exact mem_withPrefix_split p e rest)
    rcases (show (∃ x, e = .sent x) ∨ (∃ r, e = .received r) ∨
        ((∀ r, e ≠ .received r) ∧ (∀ x, e ≠ .sent x)) by cases e <;> simp) with
      ⟨x, rfl⟩ | ⟨r, rfl⟩ | ⟨notReceived, notSent⟩
    · have peer := peerSyn_snoc_of_not_received p (.sent x) (fun _ h => by cases h)
      have syns : ourSyns (p ++ [.sent x]) = ourSyns p ++ (if x.seg.isSyn then [x.seg] else []) := by
        rw [ourSyns_append]
        cases hs : x.seg.isSyn <;> simp [ourSyns, txs, Event.tx?, hs]
      rw [peer, syns]
      intro none s member
      rcases List.mem_append.mp member with old | new
      · exact ihp none s old
      · cases hs : x.seg.isSyn
        · rw [hs] at new; cases new
        · simp only [hs, ↓reduceIte, List.mem_singleton] at new
          subst new
          have send : SendOk net (cfgOf secret) a p x := hev.2.2.2.2.2.2
          have rules := send.2.1
          unfold SendRules at rules
          obtain ⟨-, -, -, -, -, synAck, -⟩ := rules
          unfold Segment.isInitialSyn
          unfold Segment.isSyn at hs
          cases hack : x.seg.header.flags.ack
          · simp [hs]
          · have := (synAck hs hack).1
            rw [none] at this
            cases this
    · rw [peerSyn_snoc_received, ourSyns_snoc_of_not_sent p (.received r) (fun _ h => by cases h)]
      intro none
      cases hp : peerSyn p with
      | some _ => rw [hp] at none; cases none
      | none => exact ihp hp
    · rw [peerSyn_snoc_of_not_received p e notReceived, ourSyns_snoc_of_not_sent p e notSent]
      exact ihp

/-- On an active-OPEN log where the first processed peer `SYN` marks
`r.d.activeOpen = true`, once `peerSyn` is set `passiveOpen` is `false`. -/
theorem active_open_not_passive {P : List Event}
    (synAct : ∀ q r rest, P = q ++ .received r :: rest → peerSyn q = none →
      r.seg.isSyn = true → r.d.action = .process → r.d.activeOpen = true) :
    ∀ p rest, P = p ++ rest → (peerSyn p).isSome = true → passiveOpen p = false := by
  intro p
  induction p using List.reverseRecOn with
  | nil => intro _ _ h; simp [peerSyn, rxs] at h
  | append_singleton p e ih =>
    intro rest hP
    have ihp := ih (e :: rest) (by rw [hP]; simp)
    rcases (show (∃ r, e = .received r) ∨ (∀ r, e ≠ .received r) by cases e <;> simp) with
      ⟨r, rfl⟩ | notReceived
    · intro some
      cases hp : peerSyn p with
      | some ps =>
        have hfp := ihp (by rw [hp]; rfl)
        unfold passiveOpen at hfp ⊢
        rw [peerSyn_snoc_received, hp]
        simpa [hp] using hfp
      | none =>
        rw [peerSyn_snoc_received, hp] at some
        have taken : (r.seg.isSyn && r.d.action == .process) = true := by
          by_contra no
          simp [no] at some
        have isSyn : r.seg.isSyn = true := (Bool.and_eq_true _ _).mp taken |>.1
        have process : r.d.action = .process := by simpa using (Bool.and_eq_true _ _).mp taken |>.2
        have hact : r.d.activeOpen = true :=
          synAct p r rest (by rw [hP]; simp) hp isSyn process
        unfold passiveOpen
        rw [peerSyn_snoc_received, hp]
        simp [taken, hact]
    · unfold passiveOpen at ihp ⊢
      rw [peerSyn_snoc_of_not_received p e notReceived]
      exact ihp

/-- After an active OPEN, the first processed peer `SYN` of any non-reopened
incarnation carries `r.d.activeOpen = true` (`SynRequiresOpenOk`). -/
theorem start_rx_active_of_active {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {zs : List (Inc Message)}
    (reads : RecReads cfgOf secret tolPpm cfg tl zs)
    (openFirst : OpenFirst tl) (passiveFirst : PassiveFirst tl)
    {x₀ : Tagged Message} {t₀ : Nat} {la₀ : Option Address} {b₀ : Bool} {r₀ : Option (List Nat)}
    (active : tl[0]? = some x₀) (call : x₀.ev = .entry (.user t₀ (.openActive la₀ b₀ r₀)))
    {k : Nat} {z : Inc Message} (atZ : zs[k]? = some z) (notReopened : z.start.isReopened = false) :
    ∀ q r rest, z.proto = q ++ .received r :: rest → peerSyn q = none →
      r.seg.isSyn = true → r.d.action = .process → r.d.activeOpen = true := by
  obtain ⟨net, -, -, trace⟩ := reads.2.2.2.2.2.2.2.2 z (List.mem_of_getElem? atZ)
  have hv : ValidTraceUntimed cfgOf secret net tolPpm z.agreed z.proto := trace.2.2.2.2.1
  have sro : SynRequiresOpenOk z.agreed (entries z.log) z.start.isReopened := trace.syn_requires_open
  have noPassive : ∀ t lp, Entry.user t (.openPassive lp) ∉ entries z.log := by
    intro t lp inLog
    obtain ⟨x, firstX, eq⟩ := open_events_first reads openFirst passiveFirst k z atZ _
      (user_entry_mem inLog) rfl
    rw [active] at firstX
    obtain rfl := Option.some.inj firstX
    rw [call] at eq
    cases eq
  intro q r rest hz peerNone isSyn process
  have hz' := hz
  unfold Conn.proto proj at hz
  obtain ⟨E₁, E₂, split, first, second⟩ := List.filterMap_eq_append_iff.mp hz
  obtain ⟨l₁, e, l₂, split₂, quiet, read, -⟩ := List.filterMap_eq_cons_iff.mp second
  have eMember : e ∈ entries z.log := by rw [split, split₂]; simp
  obtain ⟨m, rfl⟩ : ∃ m, e = .received r m := by
    cases e <;> simp [Entry.event?] at read
    case received r' m => exact ⟨m, by rw [read]⟩
    case user t c => cases c <;> simp [Entry.event?] at read
    case wire ev =>
      subst read
      exact (trace.1 _ eMember).elim
  have whole : entries z.log = (E₁ ++ l₁) ++ Entry.received r m :: l₂ := by
    rw [split, split₂, List.append_assoc]
  have before : proj (E₁ ++ l₁) = q := by
    unfold proj
    rw [List.filterMap_append, first, List.filterMap_eq_nil_iff.mpr quiet, List.append_nil]
  have rule := sro (E₁ ++ l₁, .received r m) (by rw [whole]; exact mem_prefixes_split _ _ _)
  simp only at rule
  have hact_eq := rule.2 (by rw [before, peerNone]; rfl) isSyn process
  rw [hact_eq.1]
  by_cases empty : ourSyns q = []
  · have start : phase z.agreed q = .start := by
      unfold phase
      simp [established, peerNone, empty]
    rcases rule.1 (by rw [before]; exact start) process with listen | ⟨reopened, -⟩ | actOpen
    · exfalso
      unfold listening at listen
      simp only [Bool.and_eq_true, beq_iff_eq] at listen
      obtain ⟨t, c, member, read'⟩ := lastCall_some listen.1.1.1
      cases c <;> simp at read'
      case openPassive lp =>
        exact noPassive t lp (by rw [whole]; exact List.mem_append_left _ member)
    · rw [notReopened] at reopened
      cases reopened
    · unfold activeOpening at actOpen
      simp only [Bool.and_eq_true] at actOpen
      exact actOpen.1.1.1
  · obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ empty
    have hinit : s.isInitialSyn = true :=
      ourSyns_initial_of_peerSyn_none hv q (.received r :: rest) hz' peerNone s hs
    unfold ourSyns txs at hs
    rw [List.mem_filter] at hs
    obtain ⟨s0, hs0_mem, rfl⟩ := List.mem_map.mp hs.1
    obtain ⟨ev0, hev0_mem, hev0_tx⟩ := List.mem_filterMap.mp hs0_mem
    have sent : Event.sent s0 ∈ q := by
      cases ev0 <;> simp [Event.tx?] at hev0_tx
      rw [← hev0_tx]
      exact hev0_mem
    rw [← before] at sent
    obtain ⟨en0, hen0_mem, hen0_proj⟩ := List.mem_filterMap.mp sent
    obtain ⟨ms, rfl⟩ : ∃ ms, en0 = .sent s0 ms := by
      cases en0 <;> simp [Entry.event?] at hen0_proj
      case sent s' ms => exact ⟨ms, by rw [hen0_proj]⟩
      case user t c => cases c <;> simp [Entry.event?] at hen0_proj
      case wire ev =>
        have member : Entry.wire ev ∈ entries z.log := by
          rw [whole]
          exact List.mem_append_left _ hen0_mem
        have impossible := trace.1 (.wire ev) member
        rw [hen0_proj] at impossible
        exact False.elim impossible
    obtain ⟨preS, mid, hsplitS⟩ := List.append_of_mem hen0_mem
    have wholeS : entries z.log = preS ++ Entry.sent s0 ms :: (mid ++ Entry.received r m :: l₂) := by
      rw [whole, hsplitS, List.append_assoc]; rfl
    have hactS : openedActively preS = true :=
      sro (preS, .sent s0 ms) (by rw [wholeS]; exact mem_prefixes_split _ _ _) hinit
    rw [hsplitS]
    unfold openedActively at hactS ⊢
    rw [lastCall_append]
    cases hlc : lastCall (Entry.sent s0 ms :: mid) (fun c => match c with
      | .openActive .. => some true
      | .openPassive _ => some false
      | _ => none) with
    | none => exact hactS
    | some b =>
      cases b with
      | true => rfl
      | false =>
        exfalso
        obtain ⟨t, c, hmem, hread⟩ := lastCall_some hlc
        cases c <;> simp at hread
        case openPassive lp =>
          exact noPassive t lp (by
            rw [whole, hsplitS]
            exact List.mem_append_left _ (List.mem_append_right _ hmem))


/-- A record whose first event is an active OPEN has no hard ICMP close of a
passive OPEN (`CloseCause.hardIcmp true`). -/
def ActiveNoPassiveIcmp {Message : Type} (tl : List (Tagged Message)) : Prop :=
  ∀ (x₀ : Tagged Message) (t₀ : Nat) (la₀ : Option Address) (b₀ : Bool) (r₀ : Option (List Nat)),
    tl[0]? = some x₀ → x₀.ev = .entry (.user t₀ (.openActive la₀ b₀ r₀)) →
    ∀ x ∈ tl, ∀ t, x.ev ≠ .entry (.wire (.closed t (.hardIcmp true)))

/-- How a log can end so that the next returns to LISTEN. -/
theorem nextStart_listen_cases {Message : Type} (c : Conn Message) (b? : Option (Conn Message))
    (h : nextStart c b? = .listen) :
    (∃ p x, c.proto = p ++ [.received x] ∧ x.d.action = .toListen ∧ c.start ≠ .reopened) ∨
    (∃ p t, c.proto = p ++ [.closed t .toListenTimeout] ∧ c.start ≠ .reopened) ∨
    (∃ p t, c.proto = p ++ [.closed t (.hardIcmp true)]) := by
  unfold nextStart at h
  cases hg : c.proto.getLast? with
  | none => rw [hg] at h; cases h
  | some ev =>
    rw [hg] at h
    obtain ⟨p, hp⟩ := List.getLast?_eq_some_iff.mp hg
    cases ev with
    | received x =>
      simp only at h
      by_cases htl : x.d.action = .toListen
      · simp only [htl, ↓reduceIte] at h
        by_cases hr : c.start = .reopened
        · simp only [hr, ↓reduceIte] at h; cases h
        · exact Or.inl ⟨p, x, hp, htl, hr⟩
      · simp only [htl, ↓reduceIte] at h
        split at h <;> cases h
    | closed t c0 =>
      cases c0 with
      | toListenTimeout =>
        simp only at h
        by_cases hr : c.start = .reopened
        · simp only [hr, ↓reduceIte] at h; cases h
        · exact Or.inr (Or.inl ⟨p, t, hp, hr⟩)
      | hardIcmp passive =>
        cases passive
        · simp at h
        · exact Or.inr (Or.inr ⟨p, t, hp⟩)
      | _ => simp at h
    | _ => simp at h

/-- A log that resumes TIME-WAIT carries the protocol log of the TIME-WAIT
log before the failed reopen, up to the SYN it reopened on: the peer's SYN
was processed there and this side's FIN sent. -/
theorem resumed_shape {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {zs : List (Inc Message)}
    (reads : RecReads cfgOf secret tolPpm cfg tl zs)
    {k : Nat} {z : Inc Message} {r : Bool} (atZ : zs[k]? = some z) (hs : z.start = .resumed r) :
    ∃ (j : Nat) (b : Inc Message) (B : List Event) (x : Rx), zs[j]? = some b ∧
      b.proto = B ++ [.received x] ∧ x.d.action = .reopen ∧ z.proto = B ++ pevs z ∧
      z.agreed = b.agreed ∧ (peerSyn B).isSome = true ∧ (ourFinSeq B).isSome = true := by
  have inside := (List.getElem?_eq_some_iff.mp atZ).1
  cases k with
  | zero => rw [(first_of_recReads reads atZ).1] at hs; cases hs
  | succ m₁ =>
    have atM₁ : zs[m₁]? = some zs[m₁] := List.getElem?_eq_getElem (by omega)
    obtain ⟨b₁, ⟨-, how₁, carried₁⟩, -, later₁⟩ := follows_at none zs m₁ zs[m₁] z reads.2.1 atM₁ atZ
    change (match z.start with
      | .fresh => _ | .listen => _ | .reopened => _
      | .resumed r => ∃ b', b₁ = some b' ∧ z.carried = resumeCarried b'.log zs[m₁].own ∧
          z.agreed = b'.agreed ∧ r = b'.start.isReopened) at carried₁
    rw [hs] at carried₁
    obtain ⟨b', isSome, carriedEq, agreedEq, -⟩ := carried₁
    have reopenedM₁ : zs[m₁].start = .reopened := by
      rcases how₁ with h | ⟨_, h⟩
      · exact nextStart_resumed _ _ ((show z.start = _ from h) ▸ hs)
      · rw [hs] at h; cases h
    cases m₁ with
    | zero => rw [(first_of_recReads reads atM₁).1] at reopenedM₁; cases reopenedM₁
    | succ m₂ =>
      have atM₂ : zs[m₂]? = some zs[m₂] := List.getElem?_eq_getElem (by omega)
      rw [later₁ m₂ rfl, atM₂] at isSome
      simp only [Option.map_some, Option.some.injEq] at isSome
      subst isSome
      obtain ⟨b₂, ⟨-, how₂, carried₂⟩, -, -⟩ :=
        follows_at none zs m₂ zs[m₂] zs[m₂ + 1] reads.2.1 atM₂ atM₁
      change (match zs[m₂ + 1].start with
        | .fresh => _ | .listen => _
        | .reopened => ∃ x y m', zs[m₂].toConn.log.getLast? = some (.entry (.received x m')) ∧ _
        | .resumed _ => _) at carried₂
      rw [reopenedM₁] at carried₂
      obtain ⟨x', -, m', lastLog, -⟩ := carried₂
      have nextM₂ : nextStart zs[m₂].toConn b₂ = .reopened := by
        rcases how₂ with h | ⟨_, h⟩
        · exact (show zs[m₂ + 1].start = _ from h) ▸ reopenedM₁
        · rw [reopenedM₁] at h; cases h
      obtain ⟨x, lastProto, reopenAction⟩ := nextStart_reopened _ _ nextM₂
      obtain ⟨logInit, logSplit⟩ := List.getLast?_eq_some_iff.mp lastLog
      have protoM₂ : zs[m₂].proto = proj (entries zs[m₂].log.dropLast) ++ [.received x'] := by
        show proj (entries zs[m₂].log) = proj (entries zs[m₂].log.dropLast) ++ _
        rw [logSplit, List.dropLast_concat]
        simp [entries_append, proj_append, entries, proj, Entry.event?]
      rw [protoM₂] at lastProto
      have sameX : x' = x := by simpa using lastProto
      subst sameX
      obtain ⟨net₂, -, -, trace₂⟩ := reads.2.2.2.2.2.2.2.2 zs[m₂] (List.mem_of_getElem? atM₂)
      have hv₂ : ValidTraceUntimed cfgOf secret net₂ tolPpm zs[m₂].agreed
          (proj (entries zs[m₂].log.dropLast) ++ [.received x']) :=
        protoM₂ ▸ trace₂.2.2.2.2.1
      obtain ⟨peer, fin⟩ := reopen_prefix hv₂ reopenAction
      refine ⟨m₂, zs[m₂], _, x', atM₂, protoM₂, reopenAction, ?_, agreedEq, peer, fin⟩
      rw [proto_eq_carried_append_pevs, carriedEq]
      unfold resumeCarried
      rw [entries_append, proj_append, settingsCarried_proj, List.append_nil]

/-- RFC 9293 §3.10.7.4 (SYN-RECEIVED, "If this connection was initiated with
a passive OPEN ... return this connection to LISTEN"): a record whose first
event is an active OPEN never returns to LISTEN, in any reading, when it has
no hard ICMP close of a passive OPEN. -/
theorem act_no_listen {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {zs : List (Inc Message)}
    (reads : RecReads cfgOf secret tolPpm cfg tl zs)
    (openFirst : OpenFirst tl) (passiveFirst : PassiveFirst tl)
    {x₀ : Tagged Message} {t₀ : Nat} {la₀ : Option Address} {b₀ : Bool} {r₀ : Option (List Nat)}
    (active : tl[0]? = some x₀) (call : x₀.ev = .entry (.user t₀ (.openActive la₀ b₀ r₀)))
    (noPassiveIcmp : ∀ x ∈ tl, ∀ t, x.ev ≠ .entry (.wire (.closed t (.hardIcmp true)))) :
    ∀ (k : Nat) (z : Inc Message), zs[k]? = some z → z.start ≠ .listen := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro z atZ listen
  cases k with
  | zero =>
    rw [(first_of_recReads reads atZ).1] at listen
    cases listen
  | succ m =>
    have inside := (List.getElem?_eq_some_iff.mp atZ).1
    have atM : zs[m]? = some zs[m] := List.getElem?_eq_getElem (by omega)
    obtain ⟨b, ⟨-, how, -⟩, -, laterM⟩ := follows_at none zs m zs[m] z reads.2.1 atM atZ
    have next : nextStart zs[m].toConn b = .listen := by
      rcases how with h | ⟨h, _⟩
      · exact (show z.start = _ from h) ▸ listen
      · exact h
    have prevNotListen := ih m (by omega) zs[m] atM
    obtain ⟨net, -, -, trace⟩ := reads.2.2.2.2.2.2.2.2 zs[m] (List.mem_of_getElem? atM)
    have hv : ValidTraceUntimed cfgOf secret net tolPpm zs[m].agreed zs[m].proto := trace.2.2.2.2.1
    -- The arrival or close that returned the log to LISTEN came from a passive SYN-RECEIVED.
    have passive : ∀ p e, zs[m].proto = p ++ [e] → ended (p ++ [e]) = true → zs[m].start ≠ .reopened →
        phase zs[m].agreed p = .synReceived → passiveOpen p = true → False := by
      intro p e split closes notReopened synRcvd passiveP
      cases hs : zs[m].start with
      | listen => exact prevNotListen hs
      | reopened => exact notReopened hs
      | fresh =>
        have startAct := start_rx_active_of_active reads openFirst passiveFirst active call atM
          (by simp [hs, Start.isReopened])
        have notPassive := active_open_not_passive startAct p [e] split
          (peerSyn_of_phase (Or.inl synRcvd))
        rw [notPassive] at passiveP
        cases passiveP
      | resumed r =>
        obtain ⟨j, b', B, x', atJ, protoB, -, protoM, agreedEq, peer, fin⟩ := resumed_shape reads atM hs
        obtain ⟨net₂, -, -, trace₂⟩ := reads.2.2.2.2.2.2.2.2 b' (List.mem_of_getElem? atJ)
        have hv₂ : ValidTraceUntimed cfgOf secret net₂ tolPpm b'.agreed (B ++ [.received x']) :=
          protoB ▸ trace₂.2.2.2.2.1
        cases hpevs : pevs zs[m] with
        | cons pe rest =>
          have prefixB : ∃ q, p = B ++ q := by
            rw [protoM, hpevs] at split
            refine ⟨(pe :: rest).dropLast, ?_⟩
            have := congrArg List.dropLast split
            rw [List.dropLast_concat] at this
            rw [← this, List.dropLast_append_of_ne_nil (by simp)]
          obtain ⟨q, rfl⟩ := prefixB
          rw [agreedEq, phase_synchronized_append b'.agreed peer fin q] at synRcvd
          cases synRcvd
        | nil =>
          rw [protoM, hpevs, List.append_nil] at split
          rw [split] at hv₂
          have := ended_prefix_false hv₂ (by simp : [Event.received x'] ≠ [])
          rw [closes] at this
          cases this
    rcases nextStart_listen_cases zs[m].toConn b next with
      ⟨p, x, split, toListen, notReopened⟩ | ⟨p, t, split, notReopened⟩ | ⟨p, t, split⟩
    · have hev := hv.2.2.2.2.2.2.2.2.2.2 (p, .received x) (by rw [show zs[m].proto = _ from split]; exact mem_withPrefix_split p _ [])
      have hrecv : RecvOk net (cfgOf secret) zs[m].agreed p x := hev.2.2.2.2.2.2
      have hif := hrecv.2.2.2.2.2.2.2.1
      have hact : ActionOk (cfgOf secret) zs[m].agreed p x := by
        split at hif
        · rw [toListen] at hif; cases hif
        · exact hif
      obtain ⟨syn, pas⟩ := actionOk_toListen _ _ _ _ hact toListen
      exact passive p _ split (by rw [ended_snoc]; simp [toListen]) notReopened syn pas
    · have hev := hv.2.2.2.2.2.2.2.2.2.2 (p, .closed t .toListenTimeout) (by rw [show zs[m].proto = _ from split]; exact mem_withPrefix_split p _ [])
      have close : CloseOk zs[m].agreed p t .toListenTimeout := hev.2.2.2.2.2.2
      exact passive p _ split (by rw [ended_snoc]; simp) notReopened
        (relistens_phase_passive close).1 (relistens_phase_passive close).2
    · have member : Event.closed t (.hardIcmp true) ∈ zs[m].proto := by
        rw [show zs[m].proto = _ from split]; simp
      obtain inTl | ⟨y, m', bad⟩ := events_of_tl reads m zs[m] atM _ (closed_mem member)
      · obtain ⟨x, xIn, xEv⟩ := List.mem_map.mp inTl
        exact noPassiveIcmp x xIn t xEv
      · cases bad


/-- With OPEN calls first, an OPEN event of the record is its first event. -/
theorem open_index_zero {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {zs : List (Inc Message)}
    (reads : RecReads cfgOf secret tolPpm cfg tl zs)
    (openFirst : OpenFirst tl) (passiveFirst : PassiveFirst tl)
    {i : Nat} {x : Tagged Message} (atI : tl[i]? = some x) (isOpen : x.ev.isOpen = true) : i = 0 := by
  obtain ⟨c, -, tag⟩ := reads.2.2.2.2.2.2.2.1 i x atI
  have fits := tag.2.2.2
  cases hev : x.ev with
  | entry en =>
    rw [hev] at isOpen fits
    cases en with
    | user t call =>
      cases call with
      | openActive la b r =>
        cases hop : x.opens with
        | none => rw [hop] at fits; simp [OpensOk, Ev.openCall] at fits
        | some op => exact openFirst i x t la b r op atI hev hop
      | openPassive la => exact passiveFirst i x t la atI hev
      | _ => simp [Ev.isOpen] at isOpen
    | _ => simp [Ev.isOpen] at isOpen
  | _ => rw [hev] at isOpen; simp [Ev.isOpen] at isOpen

/-- A log of a reading after the first owns no OPEN event. -/
theorem no_open_in_later_own {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {zs : List (Inc Message)}
    (reads : RecReads cfgOf secret tolPpm cfg tl zs)
    (openFirst : OpenFirst tl) (passiveFirst : PassiveFirst tl)
    {k : Nat} {z : Inc Message} (atZ : zs[k]? = some z) (later : 1 ≤ k) :
    ∀ e ∈ z.own, e.isOpen = false := by
  intro e member
  cases hopen : e.isOpen
  · rfl
  · exfalso
    obtain ⟨j, atJ⟩ := List.mem_iff_getElem?.mp member
    have inside := (List.getElem?_eq_some_iff.mp atZ).1
    have split : zs = zs.take k ++ z :: zs.drop (k + 1) := by
      obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp atZ
      conv_lhs => rw [← List.take_append_drop k zs, List.drop_eq_getElem_cons inside, eq]
    let before := ((zs.take k).map fun z => z.own).flatten
    have flat : tl.map Tagged.ev = before ++ z.own ++ ((zs.drop (k + 1)).map fun z => z.own).flatten := by
      rw [reads.2.2.2.2.2.1]
      conv_lhs => rw [split]
      simp [before, List.flatten_append, List.append_assoc]
    have atIdx : (tl.map Tagged.ev)[before.length + j]? = some e := by
      rw [flat, List.append_assoc, List.getElem?_append_right (by omega)]
      simpa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp atJ).1] using atJ
    rw [List.getElem?_map] at atIdx
    cases atT : tl[before.length + j]? with
    | none => rw [atT] at atIdx; cases atIdx
    | some x =>
      rw [atT] at atIdx
      have same : x.ev = e := Option.some.inj atIdx
      have zero := open_index_zero reads openFirst passiveFirst atT (by rw [same]; exact hopen)
      have at0 : zs[0]? = some zs[0] := List.getElem?_eq_getElem (by omega)
      have closed := ended_of_lt_pred reads.2.1 at0 (by omega)
      have nonempty : zs[0].own ≠ [] := by
        intro empty
        have proto : zs[0].proto = [] := by
          rw [proto_eq_carried_append_pevs, (first_of_recReads reads at0).2]
          simp [pevs, empty, entries, proj]
        rw [proto] at closed
        cases closed
      have takeHead : (zs.take k).head? = some zs[0] := by
        have hk : 0 < k := by omega
        rw [List.head?_eq_getElem?]
        simp [List.getElem?_take, hk, at0]
      have beforePos : 0 < before.length := by
        obtain ⟨rest, eq⟩ : ∃ rest, zs.take k = zs[0] :: rest := by
          cases ht : zs.take k with
          | nil => rw [ht] at takeHead; cases takeHead
          | cons h t =>
            rw [ht] at takeHead
            simp only [List.head?_cons, Option.some.injEq] at takeHead
            exact ⟨t, by rw [takeHead]⟩
        simp only [before, eq, List.map_cons, List.flatten_cons, List.length_append]
        exact Nat.lt_of_lt_of_le (List.length_pos_of_ne_nil nonempty) (Nat.le_add_right _ _)
      omega


/-! ## The readback -/

theorem nextStart_of_none_fresh_listen {Message : Type} (c : Conn Message) (b? : Option (Conn Message))
    (h : nextStart c none = .fresh ∨ nextStart c none = .listen) :
    nextStart c b? = nextStart c none := by
  unfold nextStart at h ⊢
  cases hg : c.proto.getLast? with
  | none => rfl
  | some ev =>
    rw [hg] at h
    cases ev with
    | received x =>
      by_cases htl : x.d.action = .toListen
      · by_cases hr : c.start = .reopened
        · simp [htl, hr] at h
        · simp [htl, hr]
      · simp [htl]
    | closed _ c0 =>
      cases c0 with
      | toListenTimeout =>
        by_cases hr : c.start = .reopened
        · simp [hr] at h
        · simp [hr]
      | _ => rfl
    | _ => rfl

theorem carried_nil_of_fresh {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {zs : List (Inc Message)}
    (reads : RecReads cfgOf secret tolPpm cfg tl zs) {k : Nat} {z : Inc Message}
    (atZ : zs[k]? = some z) (fresh : z.start = .fresh) : z.carried = [] := by
  cases k with
  | zero => exact (first_of_recReads reads atZ).2
  | succ m =>
    have inside := (List.getElem?_eq_some_iff.mp atZ).1
    have atM : zs[m]? = some zs[m] := List.getElem?_eq_getElem (by omega)
    obtain ⟨b, ⟨-, -, carried⟩, -, -⟩ := follows_at none zs m zs[m] z reads.2.1 atM atZ
    change (match z.start with
      | .fresh => z.carried = [] | .listen => _ | .reopened => _ | .resumed _ => _) at carried
    rw [fresh] at carried
    exact carried

theorem flatten_split_at {Message : Type} {zs : List (Inc Message)} {k : Nat} {z : Inc Message}
    (atZ : zs[k]? = some z) :
    (zs.map pevs).flatten = ((zs.take k).map pevs).flatten ++ pevs z ++ ((zs.drop (k + 1)).map pevs).flatten := by
  obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp atZ
  conv_lhs => rw [← List.take_append_drop k zs, List.drop_eq_getElem_cons inside, eq]
  simp [List.flatten_append, List.append_assoc]

/-- An active OPEN in a reading's log makes the record's first event an
active OPEN. -/
theorem active_first_of_activeOpen {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {zs : List (Inc Message)}
    (reads : RecReads cfgOf secret tolPpm cfg tl zs)
    (openFirst : OpenFirst tl) (passiveFirst : PassiveFirst tl)
    {k : Nat} {z : Inc Message} (atZ : zs[k]? = some z) (active : activeOpen z.log = true) :
    ∃ x₀ t₀ la₀ b₀ r₀, tl[0]? = some x₀ ∧ x₀.ev = .entry (.user t₀ (.openActive la₀ b₀ r₀)) := by
  by_contra no
  push Not at no
  have := activeOpen_false reads openFirst passiveFirst (fun x t la b r h e => no x t la b r h e) atZ
  rw [active] at this
  cases this

/-- An active OPEN in the log of a log of a reading after the first is
carried: such a log neither starts afresh nor reopened, nor in LISTEN for an
actively opened record, and one that resumes TIME-WAIT is synchronized. -/
theorem later_activeOpen {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {zs : List (Inc Message)}
    (reads : RecReads cfgOf secret tolPpm cfg tl zs)
    (openFirst : OpenFirst tl) (passiveFirst : PassiveFirst tl)
    (noPassiveIcmp : ActiveNoPassiveIcmp tl)
    {k : Nat} {z : Inc Message} (atZ : zs[k]? = some z) (later : 1 ≤ k)
    (active : activeOpen z.log = true) : phase z.agreed z.proto ≠ .start := by
  obtain ⟨x₀, t₀, la₀, b₀, r₀, first, call⟩ := active_first_of_activeOpen reads openFirst passiveFirst atZ active
  unfold activeOpen at active
  obtain ⟨t, c, member, read⟩ := lastCall_some (beq_iff_eq.mp active)
  cases c <;> simp at read
  case openActive la b r =>
  have inLog := user_entry_mem member
  rcases List.mem_append.mp inLog with inCarried | inOwn
  · cases hs : z.start with
    | fresh => rw [carried_nil_of_fresh reads atZ hs] at inCarried; cases inCarried
    | listen => exact (act_no_listen reads openFirst passiveFirst first call (noPassiveIcmp x₀ t₀ la₀ b₀ r₀ first call) k z atZ hs).elim
    | reopened =>
      cases k with
      | zero => omega
      | succ m =>
        have inside := (List.getElem?_eq_some_iff.mp atZ).1
        have atM : zs[m]? = some zs[m] := List.getElem?_eq_getElem (by omega)
        obtain ⟨b', ⟨-, -, carried⟩, -, -⟩ := follows_at none zs m zs[m] z reads.2.1 atM atZ
        change (match z.start with
          | .fresh => _ | .listen => _
          | .reopened => ∃ x y m', zs[m].toConn.log.getLast? = some (.entry (.received x m')) ∧
              y.d.action = .process ∧ z.carried = reopenCarried zs[m].toConn.log y m'
          | .resumed _ => _) at carried
        rw [hs] at carried
        obtain ⟨-, y, m', -, -, eq⟩ := carried
        rw [eq] at inCarried
        unfold reopenCarried settingsCarried at inCarried
        rcases List.mem_append.mp inCarried with h | h
        · have := (List.mem_filter.mp h).2
          simp [Ev.setting, Entry.setting, UserCall.isSetting] at this
        · simp at h
    | resumed r =>
      obtain ⟨j, b', B, x', -, -, -, protoZ, agreedEq, peer, fin⟩ := resumed_shape reads atZ hs
      rw [protoZ, agreedEq, phase_synchronized_append b'.agreed peer fin]
      intro h; cases h
  · have := no_open_in_later_own reads openFirst passiveFirst atZ later _ inOwn
    simp [Ev.isOpen] at this


/-- RFC 9293 §3.9.2.2 (MUST-54) readback for one record with protocol
events: every TCB the last log of any reading holds, the first reading's
last log holds too, when the first reading's last log has ended, is in
LISTEN with no protocol event, or holds its own pair as a TCB. -/
theorem tcbsOf_last_sub {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {xs ys : List (Inc Message)}
    (left : RecReads cfgOf secret tolPpm cfg tl xs)
    (right : RecReads cfgOf secret tolPpm cfg tl ys)
    (cleanReopen : AllReopenClean xs) (cleanListen : AllListenStartClean xs)
    (openFirst : OpenFirst tl) (passiveFirst : PassiveFirst tl)
    (noPassiveIcmp : ActiveNoPassiveIcmp tl)
    (readLocal : ∀ x ∈ tl, ∀ t la b r op,
      x.ev = .entry (.user t (.openActive la b r)) → x.opens = some op → ∃ a, la = some a)
    (protocol : proj (entries (tl.map Tagged.ev)) ≠ [])
    {c d : Inc Message} (lastC : xs.getLast? = some c) (lastD : ys.getLast? = some d)
    (canon : ended c.proto = true ∨ (c.proto = [] ∧ listens c.log = true) ∨ tcbsOf c = [c.pair]) :
    ∀ p ∈ tcbsOf d, p ∈ tcbsOf c := by
  intro p member
  have atC : xs[xs.length - 1]? = some c := by rwa [← List.getLast?_eq_getElem?]
  have atD : ys[ys.length - 1]? = some d := by rwa [← List.getLast?_eq_getElem?]
  have insideC := (List.getElem?_eq_some_iff.mp atC).1
  have insideD := (List.getElem?_eq_some_iff.mp atD).1
  have flatEq : (xs.map pevs).flatten = (ys.map pevs).flatten := by
    rw [← proj_entries_flatten, ← proj_entries_flatten, ← left.2.2.2.2.2.1, ← right.2.2.2.2.2.1]
  by_cases liveC : c.proto ≠ [] ∧ ended c.proto = false
  · obtain ⟨nonempty, live⟩ := liveC
    by_cases synced : phase c.agreed c.proto = .start
    · rcases canon with closed | ⟨empty, -⟩ | tcb
      · rw [live] at closed; cases closed
      · exact (nonempty empty).elim
      have startC : (phase c.agreed c.proto == .start) = true := by simp [synced]
      have activeC : activeOpen c.log = true := by
        unfold tcbsOf at tcb
        rw [live, startC] at tcb
        simp only [Bool.false_eq_true, ↓reduceIte] at tcb
        split at tcb
        · cases tcb
        · split at tcb
          · assumption
          · cases tcb
      cases hn : xs.length - 1 with
      | succ n' =>
        rw [hn] at atC
        exact ((later_activeOpen left openFirst passiveFirst noPassiveIcmp atC (by omega) activeC) synced).elim
      | zero =>
        rw [hn] at atC
        have singleX : xs = [c] := by
          match xs, atC, insideC with
          | [x], at₀, _ => simp only [List.getElem?_cons_zero, Option.some.injEq] at at₀; rw [at₀]
          | x :: y :: rest, _, _ => simp at hn
        obtain ⟨d', atD', -, rel, same⟩ := align_same left right cleanReopen cleanListen atC nonempty
        have liveD : ended d'.proto = false := (ended_protoRel rel).symm.trans live
        have lastD' := getLast_of_live right.2.1 atD' liveD
        rw [lastD] at lastD'
        obtain rfl := Option.some.inj lastD'
        have singleY : ys = [d] := by
          have := (List.getElem?_eq_some_iff.mp atD').1
          match ys, atD', this, lastD with
          | [y], at₀, _, _ => simp only [List.getElem?_cons_zero, Option.some.injEq] at at₀; rw [at₀]
          | y :: z :: rest, at₀, _, last =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at at₀
            subst at₀
            have := ended_of_lt_pred right.2.1 (List.getElem?_cons_zero) (by simp)
            rw [liveD] at this; cases this
        subst singleX singleY
        have ownC : c.own = tl.map Tagged.ev := by simpa using left.2.2.2.2.2.1.symm
        have ownD : d.own = tl.map Tagged.ev := by simpa using right.2.2.2.2.2.1.symm
        have carriedC := (first_of_recReads left atC).2
        have carriedD := (first_of_recReads right atD').2
        have logEq : c.log = d.log := by
          unfold Conn.log; rw [carriedC, carriedD, ownC, ownD]
        obtain ⟨x₀, t₀, la₀, b₀, r₀, first, call⟩ :=
          active_first_of_activeOpen left openFirst passiveFirst atC activeC
        have tagOf {z : Inc Message} (reads : RecReads cfgOf secret tolPpm cfg tl [z])
            (own : z.own = tl.map Tagged.ev) : TagOk z.pair x₀ := by
          obtain ⟨w, inc, tag⟩ := reads.2.2.2.2.2.2.2.1 0 x₀ first
          have nonemptyOwn : 0 < z.own.length := by
            rw [own]; simp [(List.getElem?_eq_some_iff.mp first).1]
          simp only [incAt, nonemptyOwn, ↓reduceIte, Option.some.injEq] at inc
          cases inc; exact tag
        have tagC := tagOf left ownC
        have tagD := tagOf right ownD
        obtain ⟨op, opens⟩ : ∃ op, x₀.opens = some op := by
          have fits := tagC.2.2.2
          rw [call] at fits
          cases h : x₀.opens with
          | none => rw [h] at fits; simp [OpensOk, Ev.openCall] at fits
          | some op => exact ⟨op, rfl⟩
        obtain ⟨lp, remote, rfl⟩ : ∃ lp remote, op = .active lp remote := by
          have fits := tagC.2.2.2
          rw [call, opens] at fits
          cases op with
          | active lp remote => exact ⟨lp, remote, rfl⟩
          | passive w => simp [OpensOk, Ev.openCall] at fits
        obtain ⟨addr, rfl⟩ := readLocal x₀ (List.mem_of_getElem? first) t₀ la₀ b₀ r₀ _ call opens
        have memberC : x₀.ev ∈ c.own := by rw [ownC]; exact List.mem_map_of_mem (List.mem_of_getElem? first)
        have memberD : x₀.ev ∈ d.own := by rw [ownD]; exact List.mem_map_of_mem (List.mem_of_getElem? first)
        have pairC := activeOpen_pair (left.2.2.2.2.2.2.2.2 c List.mem_cons_self) memberC tagC call opens
        have pairD := activeOpen_pair (right.2.2.2.2.2.2.2.2 d List.mem_cons_self) memberD tagD call opens
        have protoEq : c.proto = d.proto := by unfold Conn.proto; rw [logEq]
        have same : tcbsOf d = tcbsOf c := by
          unfold tcbsOf
          rw [← protoEq, ← logEq, phase_eq_start_iff d.agreed, ← phase_eq_start_iff c.agreed, pairC, pairD]
        rwa [same] at member
    · obtain ⟨d', lastD', eq⟩ :=
        tcbsOf_last_synced left right cleanReopen cleanListen lastC live synced
      rw [lastD] at lastD'
      obtain rfl := Option.some.inj lastD'
      rwa [eq] at member
  · -- The first reading's last log has ended, or has no protocol event.
    exfalso
    have closedOrEmpty : ended c.proto = true ∨ c.proto = [] := by
      by_cases empty : c.proto = []
      · exact Or.inr empty
      · left
        cases h : ended c.proto
        · exact (liveC ⟨empty, h⟩).elim
        · rfl
    -- The last log of the first reading with protocol events, which has ended.
    obtain ⟨K, x, atK, closedX, lastPart⟩ : ∃ K x, xs[K]? = some x ∧ ended x.proto = true ∧
        ((K = xs.length - 1 ∧ x = c) ∨ (K + 1 = xs.length - 1 ∧ c.proto = [])) := by
      rcases closedOrEmpty with closed | empty
      · exact ⟨_, c, atC, closed, Or.inl ⟨rfl, rfl⟩⟩
      · cases hn : xs.length - 1 with
        | zero =>
          rw [hn] at atC
          have : (xs.map pevs).flatten = pevs c := by
            match xs, atC, insideC with
            | [x], at₀, _ => simp only [List.getElem?_cons_zero, Option.some.injEq] at at₀; simp [at₀]
            | x :: y :: rest, _, _ => simp at hn
          have pevsNil : pevs c = [] := by
            rw [proto_eq_carried_append_pevs] at empty
            exact (List.append_eq_nil_iff.mp empty).2
          exact (protocol (by rw [left.2.2.2.2.2.1, proj_entries_flatten, this, pevsNil])).elim
        | succ n' =>
          have atN : xs[n']? = some xs[n'] := List.getElem?_eq_getElem (by omega)
          exact ⟨n', xs[n'], atN, ended_of_lt_pred left.2.1 atN (by omega), Or.inr ⟨rfl, empty⟩⟩
    have insideK := (List.getElem?_eq_some_iff.mp atK).1
    obtain ⟨y, atY, startXY, rel, sameP⟩ :=
      align_same left right cleanReopen cleanListen atK (proto_ne_nil_of_ended closedX)
    have insideY := (List.getElem?_eq_some_iff.mp atY).1
    have closedY : ended y.proto = true := (ended_protoRel rel).symm.trans closedX
    -- What the next log of each reading starts as.
    let bOf (zs : List (Inc Message)) : Option (Conn Message) :=
      if K = 0 then none else zs[K - 1]?.map Inc.toConn
    have beforeRel : (bOf xs).map (·.start.isReopened) = (bOf ys).map (·.start.isReopened) := by
      simp only [bOf]
      split
      · rfl
      · have atX₁ : xs[K - 1]? = some xs[K - 1] := List.getElem?_eq_getElem (by omega)
        obtain ⟨y₁, atY₁, start₁, -, -⟩ := align_same left right cleanReopen cleanListen atX₁
          (proto_ne_nil_of_ended (ended_of_lt_pred left.2.1 atX₁ (by omega)))
        rw [atX₁, atY₁]
        simp [Conn.start, start₁.isReopened_eq]
    have nextEq : nextStart y.toConn (bOf ys) = nextStart x.toConn (bOf xs) :=
      (nextStart_protoRel startXY.reopened_iff rel closedX beforeRel).symm
    have nextX : nextStart x.toConn (bOf xs) = .fresh ∨ nextStart x.toConn (bOf xs) = .listen := by
      rcases lastPart with ⟨rfl, rfl⟩ | ⟨succ, empty⟩
      · have none := left.2.2.2.2.1 x lastC closedX
        rw [nextStart_of_none_fresh_listen x.toConn (bOf xs) none]
        exact none
      · have atNext : xs[K + 1]? = some c := by rw [succ]; exact atC
        obtain ⟨b, ⟨-, how, carried⟩, first, later⟩ := follows_at none xs K x c left.2.1 atK atNext
        have bIs : b = bOf xs := by
          simp only [bOf]
          split
          · rename_i h; exact first h
          · rename_i h; exact later (K - 1) (by omega)
        rw [← bIs]
        rcases how with h | ⟨h, _⟩
        · rw [← show c.start = _ from h]
          cases hs : c.start with
          | fresh => exact Or.inl rfl
          | listen => exact Or.inr rfl
          | reopened =>
            exfalso
            change (match c.start with
              | .fresh => _ | .listen => _
              | .reopened => ∃ x' y' m', x.toConn.log.getLast? = some (.entry (.received x' m')) ∧
                  y'.d.action = .process ∧ c.carried = reopenCarried x.toConn.log y' m'
              | .resumed _ => _) at carried
            rw [hs] at carried
            obtain ⟨-, y', m', -, -, eq⟩ := carried
            rw [proto_eq_carried_append_pevs, eq, reopenCarried_proj] at empty
            cases empty
          | resumed r =>
            exfalso
            obtain ⟨-, -, B, -, -, -, -, protoC, -, peer, -⟩ := resumed_shape left atNext hs
            rw [protoC] at empty
            rw [(List.append_eq_nil_iff.mp empty).1] at peer
            simp [peerSyn, rxs] at peer
        · exact Or.inr h
    cases hw : ys[K + 1]? with
    | none =>
      have lengthY : ys.length = K + 1 := by
        have := List.getElem?_eq_none_iff.mp hw
        omega
      rw [lengthY, show K + 1 - 1 = K by omega, atY] at atD
      obtain rfl := Option.some.inj atD
      unfold tcbsOf at member
      rw [closedY] at member
      cases member
    | some w =>
      obtain ⟨b, ⟨-, how, carried⟩, first, later⟩ := follows_at none ys K y w right.2.1 atY hw
      have bIs : b = bOf ys := by
        simp only [bOf]
        split
        · rename_i h; exact first h
        · rename_i h; exact later (K - 1) (by omega)
      rw [bIs, nextEq] at how
      have startW : w.start = .fresh ∨ w.start = .listen := by
        rcases how with h | ⟨_, h⟩
        · rw [h]; exact nextX
        · exact Or.inl h
      have carriedW : proj (entries w.carried) = [] := by
        change (match w.start with
          | .fresh => w.carried = []
          | .listen => w.carried = listenCarried y.agreed y.toConn.log
          | .reopened => _ | .resumed _ => _) at carried
        rcases startW with fresh | listen
        · rw [fresh] at carried; rw [carried]; rfl
        · rw [listen] at carried
          rw [carried, proj_listenCarried,
            ← startPrefix_proj_protoRel (a₁ := x.agreed) (l₁ := x.log) rel]
          have nextL : nextStart x.toConn (bOf xs) = .listen := by
            rcases how with h | ⟨h, _⟩
            · rw [← h]; exact listen
            · exact h
          exact cleanListen x (List.mem_of_getElem? atK) (nextStart_listen_none _ _ nextL)
      have pevsW : pevs w = [] := by
        have xSplit := flatten_split_at atK
        have ySplit := flatten_split_at atY
        have wSplit := flatten_split_at hw
        have restX : ((xs.drop (K + 1)).map pevs).flatten = [] := by
          rcases lastPart with ⟨hK, -⟩ | ⟨hK, empty⟩
          · rw [List.drop_eq_nil_of_le (by omega)]; rfl
          · have dropC : xs.drop (K + 1) = [c] := by
              have atK1 : xs[K + 1]? = some c := by rw [hK]; exact atC
              obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp atK1
              rw [List.drop_eq_getElem_cons inside, eq, List.drop_eq_nil_of_le (by omega)]
            rw [dropC]
            rw [proto_eq_carried_append_pevs] at empty
            simpa using (List.append_eq_nil_iff.mp empty).2
        have prefixEq := prefix_pevs_eq left right cleanReopen cleanListen K insideK
        rw [xSplit, restX, List.append_nil, ySplit, prefixEq, sameP, List.append_assoc] at flatEq
        have tail := (List.append_cancel_left flatEq).symm
        have restNil : ((ys.drop (K + 1)).map pevs).flatten = [] := by
          have := congrArg List.length tail
          simp only [List.length_append] at this
          exact List.length_eq_zero_iff.mp (by omega)
        have dropW : ys.drop (K + 1) = w :: ys.drop (K + 2) := by
          obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp hw
          rw [List.drop_eq_getElem_cons inside, eq]
        rw [dropW, List.map_cons, List.flatten_cons, List.append_eq_nil_iff] at restNil
        exact restNil.1
      have protoW : w.proto = [] := by rw [proto_eq_carried_append_pevs, carriedW, pevsW]; rfl
      have lastW := getLast_of_live right.2.1 hw (by rw [protoW]; rfl)
      rw [lastD] at lastW
      obtain rfl := Option.some.inj lastW
      unfold tcbsOf at member
      rw [protoW] at member
      have e0 : ended ([] : List Event) = false := rfl
      have p0 : (phase d.agreed ([] : List Event) == .start) = true := by
        rw [phase_eq_start_iff]; rfl
      simp only [e0, p0, Bool.false_eq_true, ↓reduceIte] at member
      split at member
      · cases member
      · split at member
        · rename_i _ active
          have := later_activeOpen right openFirst passiveFirst noPassiveIcmp hw (by omega) active
          rw [protoW] at this
          exact this (by simpa using p0)
        · cases member


/-! ## Every reading of a host log -/

theorem mem_subLog {Message : Type} {nm : Nat} {x : Tagged Message} :
    ∀ {L : List (HostEv Message)}, x ∈ subLog nm L → HostEv.conn nm x ∈ L
  | [], h => by cases h
  | e :: rest, h => by
    cases e with
    | conn n y =>
      simp only [subLog] at h
      split at h
      · rename_i same
        subst same
        rcases List.mem_cons.mp h with h | h
        · rw [h]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mem_subLog h)
      · exact List.mem_cons_of_mem _ (mem_subLog h)
    | _ => exact List.mem_cons_of_mem _ (mem_subLog (by simpa [subLog] using h))

theorem subLog_index {Message : Type} {nm : Nat} :
    ∀ {L : List (HostEv Message)} {k : Nat} {x : Tagged Message}, (subLog nm L)[k]? = some x →
      ∃ i, L[i]? = some (.conn nm x) ∧ (subLog nm (L.take i)).length = k
  | [], _, _, h => by simp [subLog] at h
  | e :: rest, k, x, h => by
    cases e with
    | conn n y =>
      by_cases same : n = nm
      · subst same
        simp only [subLog, ↓reduceIte] at h
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h
          subst h
          exact ⟨0, rfl, by simp [subLog]⟩
        | succ k =>
          obtain ⟨i, atI, len⟩ := subLog_index (L := rest) (by simpa using h)
          exact ⟨i + 1, by simpa using atI, by simp [subLog, len]⟩
      · simp only [subLog, same, ↓reduceIte] at h
        obtain ⟨i, atI, len⟩ := subLog_index (L := rest) h
        exact ⟨i + 1, by simpa using atI, by simp [subLog, same, len]⟩
    | _ =>
      obtain ⟨i, atI, len⟩ := subLog_index (L := rest) (by simpa [subLog] using h)
      exact ⟨i + 1, by simpa using atI, by simpa [subLog] using len⟩

/-- MUST-41 as `IncHostOpenOk` reads it: a passive OPEN is its record's first
event. -/
theorem passiveFirst_of_hostRules {Message : Type} {L : List (HostEv Message)}
    {cs : Nat → List (Inc Message)} {dropSynFin : Bool} (rules : HostRules L cs dropSynFin) (nm : Nat) :
    PassiveFirst (subLog nm L) := by
  intro k x t la atK call
  obtain ⟨i, atI, len⟩ := subLog_index atK
  by_contra nonzero
  obtain ⟨y, inPrefix⟩ : ∃ y, y ∈ subLog nm (L.take i) := by
    cases h : subLog nm (L.take i) with
    | nil => rw [h] at len; simp at len; omega
    | cons y _ => exact ⟨y, List.mem_cons_self⟩
  obtain ⟨j, atJ⟩ := List.mem_iff_getElem?.mp (mem_subLog inPrefix)
  have inside := (List.getElem?_eq_some_iff.mp atJ).1
  rw [List.getElem?_take] at atJ
  simp only [List.length_take] at inside
  have below : j < i := by omega
  simp only [below, ↓reduceIte] at atJ
  exact rules.2.1.1 i nm x atI ⟨t, la, call⟩ j below y atJ

theorem current_mem {Message : Type} :
    ∀ (zs : List (Inc Message)) (k : Nat) (c : Inc Message) (l : List (Ev Message)),
      current zs k = some (c, l) → c ∈ zs ∧ l <+: c.log
  | [], _, _, _, h => by cases h
  | [z], k, c, l, h => by
      simp only [current, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨List.mem_cons_self, ⟨z.own.drop k, by simp [Conn.log]⟩⟩
  | z :: w :: rest, k, c, l, h => by
      simp only [current] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨List.mem_cons_self, ⟨z.own.drop k, by simp [Conn.log]⟩⟩
      · obtain ⟨member, prefix_⟩ := current_mem (w :: rest) _ c l h
        exact ⟨List.mem_cons_of_mem _ member, prefix_⟩

/-- A hard ICMP close back to LISTEN reads the record's latest OPEN as
passive (`HardIcmpCloseOk`), so a record opened actively has none. -/
theorem activeNoPassiveIcmp_of_hostReads {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {L : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    (reads : HostReads cfgOf secret tolPpm cfg L cs) {nm : Nat} (named : nm ∈ names L)
    (openFirst : OpenFirst (subLog nm L)) : ActiveNoPassiveIcmp (subLog nm L) := by
  intro x₀ t₀ la₀ b₀ r₀ first call x member t closeEv
  obtain ⟨i, atI⟩ := List.mem_iff_getElem?.mp (mem_subLog member)
  have rule := reads.2.1 i _ atI
  simp only [EvOk, closeEv] at rule
  obtain ⟨tag, e, c, evs, -, -, now, -, -, -, -, -, passive, -⟩ := rule
  obtain ⟨inCs, prefix_⟩ := current_mem _ _ c evs now
  obtain ⟨j, atJ⟩ := List.mem_iff_getElem?.mp inCs
  have passive := ((Bool.and_eq_true _ _).mp passive).1
  unfold openedPassively at passive
  obtain ⟨t', call', inEntries, read⟩ := lastCall_some (beq_iff_eq.mp passive)
  cases call' <;> simp at read
  case openPassive la =>
    obtain ⟨y, firstY, eq⟩ := open_events_first (reads.1 nm named) openFirst
      (passiveFirst_of_hostRules reads.2 nm) j c atJ _
      (prefix_.subset (user_entry_mem inEntries)) rfl
    rw [first] at firstY
    obtain rfl := Option.some.inj firstY
    rw [call] at eq
    cases eq


/-- RFC 9293 §3.9.2.2 (MUST-54) readback for a whole host: when every
accepted active OPEN is its record's first event and names its local
address, every TCB any reading of the host log holds, the first reading
holds too, given that each record's last log in the first reading has
ended, is in LISTEN with no protocol event, or holds its own pair as a TCB,
and its reopen and LISTEN logs are clean. -/
theorem held_tcbs_sub {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {L : List (HostEv Message)} {cs ds : Nat → List (Inc Message)}
    (left : HostReads cfgOf secret tolPpm cfg L cs) (right : HostReads cfgOf secret tolPpm cfg L ds)
    (clean : ∀ nm ∈ names L, AllReopenClean (cs nm) ∧ AllListenStartClean (cs nm))
    (openFirst : ∀ nm, OpenFirst (subLog nm L))
    (readLocal : ∀ nm x, HostEv.conn nm x ∈ L → ∀ t la b r op,
      x.ev = .entry (.user t (.openActive la b r)) → x.opens = some op → ∃ a, la = some a)
    (canon : ∀ nm ∈ names L, ∀ c, (cs nm).getLast? = some c →
      ended c.proto = true ∨ (c.proto = [] ∧ listens c.log = true) ∨ tcbsOf c = [c.pair])
    {p : Lookup.Pair Address} (held₂ : p ∈ (held ds L).tcbs) : p ∈ (held cs L).tcbs := by
  simp only [held, List.mem_flatMap] at held₂ ⊢
  obtain ⟨nm, named, holds⟩ := held₂
  refine ⟨nm, named, ?_⟩
  have readsX := left.1 nm named
  have readsY := right.1 nm named
  by_cases none : proj (entries ((subLog nm L).map Tagged.ev)) = []
  · rw [recordAt_no_protocol_eq named left right none
      (fun x member t la b r op call opens => readLocal nm x (mem_subLog member) t la b r op call opens)]
    exact holds
  · obtain ⟨c, lastC⟩ : ∃ c, (cs nm).getLast? = some c := by
      obtain ⟨⟨c0, rest, eq, -⟩, -⟩ := readsX
      exact ⟨(cs nm).getLast (by rw [eq]; simp), List.getLast?_eq_some_getLast _⟩
    obtain ⟨d, lastD⟩ : ∃ d, (ds nm).getLast? = some d := by
      obtain ⟨⟨d0, rest, eq, -⟩, -⟩ := readsY
      exact ⟨(ds nm).getLast (by rw [eq]; simp), List.getLast?_eq_some_getLast _⟩
    rw [recordAt_tcbs readsY lastD] at holds
    rw [recordAt_tcbs readsX lastC]
    exact tcbsOf_last_sub readsX readsY (clean nm named).1 (clean nm named).2 (openFirst nm)
      (passiveFirst_of_hostRules left.2 nm) (activeNoPassiveIcmp_of_hostReads left named (openFirst nm))
      (fun x member t la b r op call opens => readLocal nm x (mem_subLog member) t la b r op call opens)
      none lastC lastD (canon nm named c lastC) p holds

#print axioms held_tcbs_sub
#print axioms tcbsOf_last_sub
#print axioms tcbsOf_last_synced
#print axioms pair_chain
#print axioms act_no_listen


end Uniq
end HostCalls
end TcpProtoSpec
