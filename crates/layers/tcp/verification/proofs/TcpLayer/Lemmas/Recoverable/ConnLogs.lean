import RfcFormTcpHost
import RfcFormTcpHost.Facts4
import RfcFormTcpUniq
import TcpProtoSpec.ResetProgress
import TcpProtoSpec.WireRoundTrip
import TcpProtoSpec.Progress
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Handshake.Host.Log.HostReadsSnocFreshConn
import TcpLayer.Lemmas.Recoverable.Entry

/-! # TcpLayerTopRecoverable: connection logs: entries, incAt, the current key, and EvOk reading cs only through the records held -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRecoverable

variable {cookies : Option TcpProtoSpec.Cookie.Tag}
variable {Message : Type}

/-! ## Connection logs -/

theorem entries_append (a b : List (Ev Message)) : entries (a ++ b) = entries a ++ entries b := by
  induction a with
  | nil => rfl
  | cons e rest ih => cases e <;> simp [entries, ih]

/-- A record's next own event is after its earlier incarnations and last log. -/
theorem subLog_length_last {Secret : Type} {cfgOf : Secret → NamedConfig}
    {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig} {log : List (HostEv Message)}
    {cs : Nat → List (Inc Message)} {nm : Nat} {pre : List (Inc Message)} {inc : Inc Message}
    (reads : HostReads cfgOf secret tolPpm cfg log cs cookies) (named : nm ∈ names log)
    (last : cs nm = pre ++ [inc]) :
    (subLog nm log).length = total pre + inc.own.length := by
  have events := congrArg List.length (reads.1 nm named).ownEvents
  rw [last] at events
  simpa [total] using events

/-- The final indexed record read returns the whole last incarnation. -/
theorem current_of_recReads_last {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig} {log : List (Tagged Message)}
    {cs : List (Inc Message)} {inc : Inc Message}
    {staleOffer : Inc Message → Nat → List (Option Bool)} {handedOff : Inc Message → Bool}
    (reads : RecReads cfgOf secret tolPpm cfg log cs staleOffer handedOff)
    (last : cs.getLast? = some inc) :
    current cs log.length = some (inc, inc.log) := by
  have length : log.length = ((cs.map fun c => c.own).flatten).length := by
    simpa only [List.length_map] using congrArg List.length reads.ownEvents
  rw [length]
  exact TcpProtoSpec.HostCalls.Uniq.current_last cs inc last

theorem entries_mem_mono {left right : List (Ev Message)} {x : Entry Message}
    (subset : ∀ e ∈ left, e ∈ right) (hx : x ∈ entries left) : x ∈ entries right := by
  induction left with
  | nil => cases hx
  | cons e rest ih =>
    rw [show e :: rest = [e] ++ rest from rfl, entries_append, List.mem_append] at hx
    rcases hx with he | hr
    · obtain ⟨pre, after, eq⟩ := List.append_of_mem (subset e List.mem_cons_self)
      rw [eq, entries_append, show e :: after = [e] ++ after from rfl, entries_append]
      exact List.mem_append_right _ (List.mem_append_left _ he)
    · exact ih (fun e he => subset e (List.mem_cons_of_mem _ he)) hr

theorem mem_entries_settingsCarried {l : List (Ev Message)} {x : Entry Message}
    (hx : x ∈ entries (settingsCarried l)) : x ∈ entries l :=
  entries_mem_mono (fun _ he => (List.mem_filter.mp he).1) hx

theorem proj_entries_take_eq_nil {l : List (Ev Message)} (k : Nat)
    (quiet : proj (entries l) = []) : proj (entries (l.take k)) = [] := by
  rw [← List.take_append_drop k l, entries_append, Uniq.proj_append, List.append_eq_nil_iff] at quiet
  exact quiet.1

theorem no_wire_entries_of_proj_eq_nil {l : List (Ev Message)} (quiet : proj (entries l) = []) :
    (∀ x m, Entry.sent x m ∉ entries l) ∧ (∀ x m, Entry.received x m ∉ entries l) := by
  constructor
  · intro x m hx
    have member : Event.sent x ∈ proj (entries l) := List.mem_filterMap.mpr ⟨_, hx, rfl⟩
    rw [quiet] at member
    cases member
  · intro x m hx
    have member : Event.received x ∈ proj (entries l) := List.mem_filterMap.mpr ⟨_, hx, rfl⟩
    rw [quiet] at member
    cases member

theorem proto_extend (c : Inc Message) (t : Nat) (cause : CloseCause) :
    (extendLast c (closeEv t cause)).toConn.proto = c.toConn.proto ++ [.closed t cause] := by
  unfold Conn.proto Conn.log extendLast
  simp [← List.append_assoc, entries_append, entries, closeEv, proj, List.filterMap_append,
    Entry.event?]

theorem ended_extend (c : Inc Message) (t : Nat) (cause : CloseCause) :
    ended (extendLast c (closeEv t cause)).toConn.proto = true := by
  rw [proto_extend, ResetProgress.ended_append]
  simp

theorem incAt_append :
    ∀ (pre rest : List (Inc Message)) (k : Nat),
      incAt (pre ++ rest) k = if k < total pre then incAt pre k else incAt rest (k - total pre)
  | [], rest, k => by simp [total, incAt]
  | a :: pre, rest, k => by
    rw [List.cons_append, total_cons]
    simp only [incAt]
    by_cases h : k < a.own.length
    · have h2 : k < a.own.length + total pre := by omega
      simp [h, h2]
    · simp only [h, ↓reduceIte]
      rw [incAt_append pre rest (k - a.own.length)]
      by_cases h3 : k - a.own.length < total pre
      · have h4 : k < a.own.length + total pre := by omega
        simp [h3, h4]
      · have h4 : ¬ k < a.own.length + total pre := by omega
        have h5 : k - a.own.length - total pre = k - (a.own.length + total pre) := by omega
        simp [h3, h4, h5]

/-- An event in a connection log belongs to its incarnation at the last slot. -/
theorem incAt_snoc_of_lt (pre : List (Inc Message)) (c : Inc Message) (k : Nat)
    (bound : k < total pre + c.own.length) :
    incAt (pre ++ [c]) k = if k < total pre then incAt pre k else some c := by
  rw [incAt_append]
  by_cases before : k < total pre
  · simp only [before, ↓reduceIte]
  · have within : k - total pre < c.own.length := by omega
    simp only [before, ↓reduceIte, incAt, within]

theorem incAt_pair_extend_own (pre : List (Inc Message)) (c : Inc Message) (es : List (Ev Message))
    (k : Nat) (bound : k < total pre + c.own.length) :
    (incAt (pre ++ [{ c with own := c.own ++ es }]) k).map Inc.pair =
      (incAt (pre ++ [c]) k).map Inc.pair := by
  rw [incAt_snoc_of_lt _ _ _ (by simp; omega), incAt_snoc_of_lt _ _ _ bound]
  split <;> rfl

theorem incAt_pair_extend (pre : List (Inc Message)) (c : Inc Message) (e : Ev Message)
    (k : Nat) (hk : k < total pre + c.own.length) :
    (incAt (pre ++ [extendLast c e]) k).map Inc.pair = (incAt (pre ++ [c]) k).map Inc.pair :=
  incAt_pair_extend_own pre c [e] k hk

theorem incAt_new (pre : List (Inc Message)) (c : Inc Message) (e : Ev Message) :
    incAt (pre ++ [extendLast c e]) (total pre + c.own.length) = some (extendLast c e) := by
  rw [incAt_append]
  have h : ¬ total pre + c.own.length < total pre := by omega
  simp [h, incAt, extendLast]

/-- What `stateOf` reads of the current connection log. -/
def key (p : Inc Message × List (Ev Message)) : Agreed × Pair Address × List (Ev Message) :=
  (p.1.agreed, p.1.pair, p.2)

theorem tsForNewAt_eq_of_current_key {cs cs' : Nat → List (Inc Message)}
    {L : List (HostEv Message)} {n : Nat}
    (h : (current (cs' n) (subLog n L).length).map key =
      (current (cs n) (subLog n L).length).map key) :
    tsForNewAt cs' L n = tsForNewAt cs L n := by
  have read (cs₀ : Nat → List (Inc Message)) :
      tsForNewAt cs₀ L n =
        (((current (cs₀ n) (subLog n L).length).map key).map
          (fun k => timestampOfferNow k.1 (entries k.2.2))).getD false := by
    rw [tsForNewAt_eq]
    generalize current (cs₀ n) (subLog n L).length = cur
    cases cur <;> rfl
  rw [read cs', read cs, h]

/-- The handoff donor is read through the same current log key as the record state. -/
theorem handoffRead_eq_of_current_key {before after : Option (Inc Message × List (Ev Message))}
    (same : after.map key = before.map key) :
    after.map (fun p => (p.1.pair, p.1.agreed, entries p.2)) =
      before.map (fun p => (p.1.pair, p.1.agreed, entries p.2)) := by
  have read := congrArg (Option.map
    (fun v : Agreed × Pair Address × List (Ev Message) => (v.2.1, v.1, entries v.2.2))) same
  simpa only [Option.map_map, Function.comp_def, key] using read

theorem handoffCurrent_of_current_key {before after : Option (Inc Message × List (Ev Message))}
    {old : Inc Message} {history : List (Ev Message)}
    (same : after.map key = before.map key) (read : before = some (old, history)) :
    ∃ c log, after = some (c, log) ∧
      c.pair = old.pair ∧ c.agreed = old.agreed ∧ entries log = entries history := by
  have mapped := handoffRead_eq_of_current_key same
  rw [read] at mapped
  cases new : after with
  | none => rw [new] at mapped; cases mapped
  | some value =>
    obtain ⟨c, log⟩ := value
    rw [new] at mapped
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at mapped
    exact ⟨c, log, rfl, mapped⟩

theorem current_cons_ne {a : Inc Message} {l : List (Inc Message)} (hl : l ≠ []) (k : Nat) :
    current (a :: l) k =
      if k < a.own.length then some (a, a.carried ++ a.own.take k) else current l (k - a.own.length) := by
  cases l with
  | nil => exact absurd rfl hl
  | cons d rest => rfl

theorem current_key_extend (c : Inc Message) (e : Ev Message) :
    ∀ (pre : List (Inc Message)) (k : Nat), k ≤ total pre + c.own.length →
      (current (pre ++ [extendLast c e]) k).map key = (current (pre ++ [c]) k).map key
  | [], k, hk => by
    have hk' : k ≤ c.own.length := by simpa [total] using hk
    simp [current, key, extendLast, List.take_append_of_le_length hk']
  | a :: pre, k, hk => by
    rw [List.cons_append, List.cons_append, current_cons_ne (by simp), current_cons_ne (by simp)]
    split
    · rfl
    · rw [total_cons] at hk
      exact current_key_extend c e pre (k - a.own.length) (by omega)

theorem current_last (c : Inc Message) :
    ∀ (pre : List (Inc Message)),
      current (pre ++ [c]) (total pre + c.own.length) = some (c, c.carried ++ c.own)
  | [] => by simp [current, total]
  | a :: pre => by
    rw [List.cons_append, current_cons_ne (by simp), total_cons]
    have h : ¬ a.own.length + total pre + c.own.length < a.own.length := by omega
    have h2 : a.own.length + total pre + c.own.length - a.own.length = total pre + c.own.length := by
      omega
    simp only [h, ↓reduceIte, h2]
    exact current_last c pre

/-- Matching record pairs and the same start-phase observation give the same held state. -/
theorem stateOf_of_same_current {cs₁ cs₂ : List (Inc Message)} {k : Nat}
    {c₁ c₂ : Inc Message} {evs : List (Ev Message)} (aw : Option (Awaits Address))
    (left : current cs₁ k = some (c₁, evs)) (right : current cs₂ k = some (c₂, evs))
    (pair : c₁.pair = c₂.pair)
    (starts : (phase c₁.agreed (proj (entries evs)) == .start) =
      (phase c₂.agreed (proj (entries evs)) == .start)) :
    stateOf cs₁ k aw = stateOf cs₂ k aw := by
  simp only [stateOf, left, right, pair, starts]

theorem stateOf_congr {cs₁ cs₂ : List (Inc Message)} {k : Nat} (aw : Option (Awaits Address))
    (h : (current cs₁ k).map key = (current cs₂ k).map key) :
    stateOf cs₁ k aw = stateOf cs₂ k aw := by
  unfold stateOf
  rcases h1 : current cs₁ k with _ | ⟨d₁, l₁⟩ <;> rcases h2 : current cs₂ k with _ | ⟨d₂, l₂⟩
  · rfl
  · rw [h1, h2] at h; cases h
  · rw [h1, h2] at h; cases h
  · rw [h1, h2] at h
    simp only [Option.map_some, key, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨agreement, pair, events⟩ := h
    subst l₂
    have same := stateOf_of_same_current aw h1 h2 pair (by rw [agreement])
    simpa only [stateOf, h1, h2] using same

theorem linked_congr_last (d d' : Conn Message) (hs : d'.start = d.start)
    (hc : d'.carried = d.carried) :
    ∀ (b : Option (Conn Message)) (l : List (Conn Message)),
      Linked b (l ++ [d]) → Linked b (l ++ [d'])
  | _, [], _ => by simp [Linked]
  | b, [a], h => by
    simp only [List.cons_append, List.nil_append, Linked, and_true] at h ⊢
    unfold Follows at h ⊢
    rw [hs, hc]
    exact h
  | b, a :: a2 :: l, h => by
    simp only [List.cons_append, Linked] at h ⊢
    exact ⟨h.1, by simpa using linked_congr_last d d' hs hc (some a) (a2 :: l) (by simpa using h.2)⟩

theorem linked_append_last (c next : Conn Message) :
    ∀ (prior : Option (Conn Message)) (pre : List (Conn Message)),
      Linked prior (pre ++ [c]) →
      Follows (match pre.getLast? with | some last => some last | none => prior) c next →
      Linked prior (pre ++ [c, next])
  | prior, [], _, follows => by simpa [Linked] using follows
  | prior, [first], linked, follows => by
    simpa [Linked] using And.intro linked.1 follows
  | prior, first :: second :: rest, linked, follows => by
    simp only [List.cons_append, Linked] at linked ⊢
    refine ⟨linked.1, linked_append_last c next (some first) (second :: rest) linked.2 ?_⟩
    rw [List.getLast?_cons_cons] at follows
    cases last : (second :: rest).getLast? with
    | none =>
      have nonempty : (second :: rest).getLast?.isSome := by simp
      rw [last] at nonempty
      cases nonempty
    | some log => rwa [last] at follows

theorem pairsLinked_congr_last (d d' : Inc Message) (hp : d'.pair = d.pair)
    (hs : d'.start = d.start) (ho : d'.own ≠ []) :
    ∀ (l : List (Inc Message)), PairsLinked (l ++ [d]) → PairsLinked (l ++ [d'])
  | [], _ => by simp [PairsLinked]
  | [a], h => by
    simp only [List.cons_append, List.nil_append, PairsLinked, and_true] at h ⊢
    rw [hp, hs]
    rcases h with h | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, ho⟩
  | a :: a2 :: l, h => by
    simp only [List.cons_append, PairsLinked] at h ⊢
    exact ⟨h.1, by simpa using pairsLinked_congr_last d d' hp hs ho (a2 :: l) (by simpa using h.2)⟩

/-! ## `EvOk` reads `cs` only through the records held -/

theorem evOk_congr {mmsS : TcpProtoSpec.IpVersion → Nat} {cs₁ cs₂ : Nat → List (Inc Message)} {P : List (HostEv Message)}
    (h : ∀ n, recordAt cs₁ P n = recordAt cs₂ P n)
    (hts : ∀ n, tsForNewAt cs₁ P n = tsForNewAt cs₂ P n)
    (hc : ∀ n, (current (cs₁ n) (subLog n P).length).map key =
      (current (cs₂ n) (subLog n P).length).map key) (e : HostEv Message)
    {dropSynFin : Bool} {ck : Option Cookie.Keyed} :
    EvOk mmsS cs₁ P e dropSynFin ck ↔ EvOk mmsS cs₂ P e dropSynFin ck := by
  have hf := funext h
  have hheld : held cs₁ P = held cs₂ P := by unfold held; rw [hf]
  have hkept : kept cs₁ P = kept cs₂ P :=
    TcpLayerCookie.kept_eq_of_current (cs := cs₂) (cs' := cs₁) (fun n _ => hc n)
  exact ⟨TcpLayerTopHandshakeHostLog.evOk_congr hheld
      (fun n _ => h n) (fun n _ _ => h n)
      (fun n _ => hts n) (fun n _ _ => hts n) (fun n _ _ => hc n) hkept,
    TcpLayerTopHandshakeHostLog.evOk_congr hheld.symm
      (fun n _ => (h n).symm) (fun n _ _ => (h n).symm)
      (fun n _ => (hts n).symm) (fun n _ _ => (hts n).symm) (fun n _ _ => (hc n).symm) hkept.symm⟩

end TcpLayerTopRecoverable
