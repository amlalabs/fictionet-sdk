import RfcFormTcpUniq

/-! # Positions in a reading of a record (`RecReads`)

The first part of the comparison of two readings of the same record
(`RfcFormTcpHeldReadings`): how the connection logs of one reading follow
each other, what each carries over, and where the record's events sit.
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
    {s : Inc Message → Nat → List (Option Bool)} {h₀ : Inc Message → Bool}
    (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀) (at₀ : zs[0]? = some z) :
    z.start = .fresh ∧ z.carried = [] := by
  obtain ⟨⟨c, rest, rfl, fresh, carried⟩, -⟩ := reads
  simp only [List.getElem?_cons_zero, Option.some.injEq] at at₀
  subst at₀
  exact ⟨fresh, carried⟩

/-! ## Where a log starts -/

theorem nextStart_listen_none {Message : Type} (c : Conn Message) (b? : Option (Conn Message)) :
    nextStart c b? = .listen → nextStart c none = .listen :=
  id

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
      · simp [htl] at h
      · simp only [htl, ↓reduceIte] at h
        by_cases hre : x.d.action = .reopen
        · exact ⟨x, rfl, hre⟩
        · simp [hre] at h
    | closed _ c0 =>
      cases c0 with
      | hardIcmp passive => cases passive <;> simp at h
      | _ => simp at h
    | _ => simp at h

/-- `nextStart` never returns `.resumed _`. -/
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
      · simp [htl] at h
      · simp only [htl, ↓reduceIte] at h
        split at h <;> cases h
    | closed _ c0 =>
      cases c0 with
      | hardIcmp passive => cases passive <;> simp at h
      | _ => simp at h
    | _ => simp at h

/-- A log of a reading that starts afresh or in LISTEN carries no protocol
event, when the reading's LISTEN logs are clean. -/
theorem carried_proj_nil {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {zs : List (Inc Message)} {k : Nat} {z : Inc Message}
    {s : Inc Message → Nat → List (Option Bool)} {h₀ : Inc Message → Bool}
    (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀) (clean : AllListenStartClean zs)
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
    {s₁ s₂ : Inc Message → Nat → List (Option Bool)} {h₁ h₂ : Inc Message → Bool}
    (left : RecReads cfgOf secret tolPpm cfg tl xs s₁ h₁)
    (right : RecReads cfgOf secret tolPpm cfg tl ys s₂ h₂)
    (cleanReopen : AllReopenClean xs) (cleanListen : AllListenStartClean xs)
    {k : Nat} {x : Inc Message} (at₁ : xs[k]? = some x) (nonempty : x.proto ≠ []) :
    ∃ y, ys[k]? = some y ∧ StartRel x.start y.start ∧ ProtoRel x.proto y.proto ∧ pevs y = pevs x := by
  have right' : RecReads cfgOf secret tolPpm cfg (tl ++ []) ys s₂ h₂ := by simpa using right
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
    {s₁ s₂ : Inc Message → Nat → List (Option Bool)} {h₁ h₂ : Inc Message → Bool}
    (left : RecReads cfgOf secret tolPpm cfg tl xs s₁ h₁)
    (right : RecReads cfgOf secret tolPpm cfg tl ys s₂ h₂)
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
    {s₁ s₂ : Inc Message → Nat → List (Option Bool)} {h₁ h₂ : Inc Message → Bool}
    (left : RecReads cfgOf secret tolPpm cfg tl xs s₁ h₁)
    (right : RecReads cfgOf secret tolPpm cfg tl ys s₂ h₂)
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
  have readsX : RecReads cfgOf secret tolPpm cfg tl (xs.take k ++ x :: xs.drop (k + 1)) s₁ h₁ :=
    splitX ▸ left
  have readsY : RecReads cfgOf secret tolPpm cfg tl (ys.take k ++ y :: ys.drop (k + 1)) s₂ h₂ :=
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
    {s₁ s₂ : Inc Message → Nat → List (Option Bool)} {h₁ h₂ : Inc Message → Bool}
    (left : RecReads cfgOf secret tolPpm cfg tl xs s₁ h₁)
    (right : RecReads cfgOf secret tolPpm cfg tl ys s₂ h₂)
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
    {s : Inc Message → Nat → List (Option Bool)} {h₀ : Inc Message → Bool}
    (reads : RecReads cfgOf secret tolPpm cfg (subLog nm log) (cs nm) s h₀)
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
    {s₁ s₂ : Inc Message → Nat → List (Option Bool)} {h₁ h₂ : Inc Message → Bool}
    (left : RecReads cfgOf secret tolPpm cfg tl xs s₁ h₁)
    (right : RecReads cfgOf secret tolPpm cfg tl ys s₂ h₂)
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
    {s : Inc Message → Nat → List (Option Bool)} {h₀ : Inc Message → Bool}
    (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀)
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
        | .resumed _ => False) at carried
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
      | resumed _ =>
        rw [hs] at carried
        cases carried
  · exact owned z (List.mem_of_getElem? atZ) e inOwn isOpen

/-- Every event of any connection log of a reading is an event of the
record, or the arrival a TIME-WAIT reopen carries over. -/
theorem events_of_tl {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {zs : List (Inc Message)}
    {s : Inc Message → Nat → List (Option Bool)} {h₀ : Inc Message → Bool}
    (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀) :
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
        | .resumed _ => False) at carried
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
      | resumed _ =>
        rw [hs] at carried
        cases carried
  · exact Or.inl (owned z (List.mem_of_getElem? atZ) e inOwn)

end Uniq
end HostCalls
end TcpProtoSpec
