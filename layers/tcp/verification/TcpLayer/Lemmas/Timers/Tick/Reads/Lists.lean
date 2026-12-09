import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Cookie.NoRebuilt

/-! # Appending several events of one record: list facts

`TcpLayerTopTimersTickReads` appends a list of a record's own events to the
record's last connection log at once (a timer tick logs several entries).
This module holds the facts about lists, connection logs and the records a
host holds that the step needs:

* `extendMany c es`: the connection log `c` with the events `es` appended.
* `current_key_extendMany`, `incAt_pair_extendMany`, `incAt_extendMany_new`:
  reading the extended logs at the old positions gives the old logs.
* `subLog_map_conn`, `names_map_conn`, `awaitsAt_append_noOpen`: the host
  events of one record appended to a log.
* `stateOf_extendMany_mid`: what a record holds part way through the
  appended events.
* `listening_extendMany_sub`: appending events that open nothing never adds
  a listener.
-/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopRecoverable (total total_cons incAt_append key current_cons_ne current_last
  stateOf_congr subLog_append)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickReads

variable {Message : Type}

export TcpLayerTopRecoverable (tsForNewAt_eq_of_current_key)


/-! ## Extending the last connection log by several events -/

/-- A connection log with the events `es` of its own appended. -/
def extendMany (c : Inc Message) (es : List (Ev Message)) : Inc Message :=
  { c with own := c.own ++ es }

theorem extendMany_append (c : Inc Message) (a b : List (Ev Message)) :
    extendMany (extendMany c a) b = extendMany c (a ++ b) := by
  simp [extendMany, List.append_assoc]

theorem extendMany_own_length (c : Inc Message) (es : List (Ev Message)) :
    (extendMany c es).own.length = c.own.length + es.length := by
  simp [extendMany]

theorem extendMany_log (c : Inc Message) (es : List (Ev Message)) :
    (extendMany c es).log = c.log ++ es := by
  simp [extendMany, Conn.log, List.append_assoc]

theorem current_key_extendMany (c : Inc Message) (es : List (Ev Message)) :
    ∀ (pre : List (Inc Message)) (k : Nat), k ≤ total pre + c.own.length →
      (current (pre ++ [extendMany c es]) k).map key = (current (pre ++ [c]) k).map key
  | [], k, hk => by
    have hk' : k ≤ c.own.length := by simpa [total] using hk
    simp [current, key, extendMany, List.take_append_of_le_length hk']
  | a :: pre, k, hk => by
    rw [List.cons_append, List.cons_append, current_cons_ne (by simp), current_cons_ne (by simp)]
    split
    · rfl
    · rw [total_cons] at hk
      exact current_key_extendMany c es pre (k - a.own.length) (by omega)

theorem incAt_pair_extendMany (pre : List (Inc Message)) (c : Inc Message) (es : List (Ev Message))
    (k : Nat) (hk : k < total pre + c.own.length) :
    (incAt (pre ++ [extendMany c es]) k).map Inc.pair = (incAt (pre ++ [c]) k).map Inc.pair :=
  TcpLayerTopRecoverable.incAt_pair_extend_own pre c es k hk

theorem incAt_extendMany_new (pre : List (Inc Message)) (c : Inc Message) (es : List (Ev Message))
    (j : Nat) (hj : j < es.length) :
    incAt (pre ++ [extendMany c es]) (total pre + c.own.length + j) = some (extendMany c es) := by
  rw [incAt_append]
  have h : ¬ total pre + c.own.length + j < total pre := by omega
  have h2 : total pre + c.own.length + j - total pre < (extendMany c es).own.length := by
    rw [extendMany_own_length]; omega
  simp only [h, ↓reduceIte, incAt, h2]

/-- What a record holds part way through the appended events `ys ++ zs`,
after `ys`, is what it holds at the end of the log extended by `ys` only. -/
theorem stateOf_extendMany_mid (pre : List (Inc Message)) (c : Inc Message)
    (ys zs : List (Ev Message)) (aw : Option (Awaits Address)) :
    stateOf (pre ++ [extendMany c (ys ++ zs)]) (total pre + c.own.length + ys.length) aw =
      stateOf (pre ++ [extendMany c ys]) (total pre + c.own.length + ys.length) aw := by
  apply stateOf_congr
  rw [← extendMany_append]
  apply current_key_extendMany
  rw [extendMany_own_length]
  omega

/-! ## The host events of one record -/

theorem subLog_map_conn (n nm : Nat) :
    ∀ (xs : List (Tagged Message)),
      subLog n (xs.map (HostEv.conn nm)) = if nm = n then xs else []
  | [] => by split <;> rfl
  | x :: xs => by
    have ih := subLog_map_conn n nm xs
    by_cases h : nm = n
    · simp only [List.map_cons, subLog, h, ↓reduceIte] at ih ⊢
      rw [ih]
    · simp only [List.map_cons, subLog, h, ↓reduceIte] at ih ⊢
      exact ih

theorem names_map_conn (nm : Nat) :
    ∀ (xs : List (Tagged Message)), names (xs.map (HostEv.conn nm)) = xs.map fun _ => nm
  | [] => rfl
  | x :: xs => by simp only [List.map_cons, names, names_map_conn nm xs]

theorem mem_names_append_map_conn {L : List (HostEv Message)} {nm n : Nat} {xs : List (Tagged Message)}
    (h : n ∈ names (L ++ xs.map (HostEv.conn nm))) : n ∈ names L ∨ n = nm := by
  rw [TcpLayerTopRecoverable.names_append, names_map_conn, List.mem_append] at h
  rcases h with h | h
  · exact Or.inl h
  · obtain ⟨_, _, rfl⟩ := List.mem_map.1 h
    exact Or.inr rfl

theorem subLog_append_map_conn (n nm : Nat) (L : List (HostEv Message)) (xs : List (Tagged Message)) :
    subLog n (L ++ xs.map (HostEv.conn nm)) = subLog n L ++ if nm = n then xs else [] := by
  rw [subLog_append, subLog_map_conn]

theorem awaitsAt_append_noOpen (n nm : Nat) (L : List (HostEv Message)) (xs : List (Tagged Message))
    (hx : ∀ x ∈ xs, x.ev.isOpen = false) :
    awaitsAt n (L ++ xs.map (HostEv.conn nm)) = awaitsAt n L := by
  unfold awaitsAt
  rw [subLog_append_map_conn]
  split
  · rw [List.filterMap_append]
    rw [(List.filterMap_eq_nil_iff (l := xs)).2, List.append_nil]
    intro x hxm
    simp [hx x hxm]
  · rw [List.append_nil]

/-! ## Appending events that open nothing never adds a listener -/

theorem ended_append_of_ended (a : List Event) (h : ended a = true) :
    ∀ (b : List Event), ended (a ++ b) = true := by
  intro b
  induction b using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton l e ih =>
    rw [← List.append_assoc, ResetProgress.ended_append, ih]
    rfl

theorem ended_of_ended_append_false {a b : List Event} (h : ended (a ++ b) = false) :
    ended a = false := by
  cases ha : ended a with
  | false => rfl
  | true => rw [ended_append_of_ended a ha b] at h; cases h

theorem phase_start_of_append {a : Agreed} {p q : List Event} (h : phase a (p ++ q) = .start) :
    phase a p = .start := by
  have hno_ps_all : (peerSyn (p ++ q)).isSome = false := by
    unfold phase at h
    cases hp1 : (peerSyn (p ++ q)).isSome
    · rfl
    · rw [hp1] at h
      split at h <;> cases h
  have hno_os_all : (ourSyns (p ++ q)).isEmpty = true := by
    unfold phase at h
    cases ho1 : (ourSyns (p ++ q)).isEmpty
    · simp [ho1, hno_ps_all] at h
      split at h <;> cases h
    · rfl
  have hno_ps : (peerSyn p).isSome = false := by
    cases hp0 : (peerSyn p).isSome
    · rfl
    · unfold peerSyn rxs at hp0 hno_ps_all
      rw [List.filterMap_append, List.find?_append] at hno_ps_all
      cases hf0 : (List.filterMap Event.rx? p).find?
          (fun x => x.seg.isSyn && x.d.action == RxAction.process) with
      | none => rw [hf0] at hp0; cases hp0
      | some _ => rw [hf0] at hno_ps_all; cases hno_ps_all
  have hno_os : (ourSyns p).isEmpty = true := by
    cases ho0 : (ourSyns p).isEmpty
    · have hne0 : ourSyns p ≠ [] := by
        intro hz; rw [hz] at ho0; cases ho0
      obtain ⟨s0, _, hs0⟩ := List.exists_cons_of_ne_nil hne0
      have hs0_mem : s0 ∈ ourSyns p := by rw [hs0]; exact List.mem_cons_self
      have hs1_mem : s0 ∈ ourSyns (p ++ q) := by
        unfold ourSyns txs at hs0_mem ⊢
        simp only [List.mem_filter, List.mem_map, List.mem_filterMap] at hs0_mem ⊢
        obtain ⟨⟨tx0, ⟨e0, he0, htx⟩, rfl⟩, hsyn⟩ := hs0_mem
        exact ⟨⟨tx0, ⟨e0, List.mem_append_left _ he0, htx⟩, rfl⟩, hsyn⟩
      cases h1 : ourSyns (p ++ q) with
      | nil => rw [h1] at hs1_mem; cases hs1_mem
      | cons _ _ => rw [h1] at hno_os_all; cases hno_os_all
    · rfl
  have hno_est : established a p = false := by
    unfold established
    cases he0 : (peerSyn p)
    · simp
    · rw [he0] at hno_ps; cases hno_ps
  unfold phase
  simp [hno_est, hno_ps, hno_os]

/-- An endpoint log entry of the events `es` is one of their entries, a
rebuilt one (RFC 4987 3.6), or the `optionReset` entry of a reset. -/
theorem mem_entries {e : Entry Message} :
    ∀ {es : List (Ev Message)}, e ∈ entries es →
      Ev.entry e ∈ es ∨ Ev.rebuilt e ∈ es ∨ ∃ t b d, e = Entry.optionReset t b d
  | [], h => by simp [entries] at h
  | .entry x :: es, h => by
    simp only [entries, List.mem_cons] at h
    rcases h with rfl | h
    · exact Or.inl List.mem_cons_self
    · rcases mem_entries h with h | h | h
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · exact Or.inr (Or.inl (List.mem_cons_of_mem _ h))
      · exact Or.inr (Or.inr h)
  | .dropped .. :: es, h => by
    simp only [entries] at h
    rcases mem_entries h with h | h | h
    · exact Or.inl (List.mem_cons_of_mem _ h)
    · exact Or.inr (Or.inl (List.mem_cons_of_mem _ h))
    · exact Or.inr (Or.inr h)
  | .reset t s d :: es, h => by
    simp only [entries, List.mem_cons] at h
    rcases h with rfl | h
    · exact Or.inr (Or.inr ⟨t, s.bytes, d, rfl⟩)
    · rcases mem_entries h with h | h | h
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · exact Or.inr (Or.inl (List.mem_cons_of_mem _ h))
      · exact Or.inr (Or.inr h)
  | .rebuilt x :: es, h => by
    simp only [entries, List.mem_cons] at h
    rcases h with rfl | h
    · exact Or.inr (Or.inl List.mem_cons_self)
    · rcases mem_entries h with h | h | h
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · exact Or.inr (Or.inl (List.mem_cons_of_mem _ h))
      · exact Or.inr (Or.inr h)

/-- No rebuilt event among `es` is an OPEN call. -/
def NoRebuiltOpen (es : List (Ev Message)) : Prop :=
  ∀ e ∈ es, ∀ t c, e = .rebuilt (.user t c) → (Ev.entry (Message := Message) (.user t c)).isOpen = false

theorem NoRebuiltOpen.of_none {es : List (Ev Message)} (h : ∀ e ∈ es, ∀ en, e ≠ .rebuilt en) :
    NoRebuiltOpen es :=
  fun e he _ _ eq => absurd eq (h e he _)

/-- The latest OPEN call of a log is unchanged by events that open nothing. -/
theorem lastCall_append_noOpen {α : Type} (l es : List (Ev Message)) (f : UserCall → Option α)
    (hf : ∀ t c, (Ev.entry (Message := Message) (.user t c)).isOpen = false → f c = none)
    (hno : ∀ e ∈ es, e.isOpen = false)
    (hnoR : NoRebuiltOpen es := by intro _ he _ _ h; subst h; simp at he) :
    lastCall (entries (l ++ es)) f = lastCall (entries l) f := by
  unfold lastCall
  rw [TcpLayerTopRecoverable.entries_append, List.reverse_append, List.filterMap_append]
  rw [(List.filterMap_eq_nil_iff (l := (entries es).reverse)).2, List.nil_append]
  intro e he
  rw [List.mem_reverse] at he
  rcases mem_entries he with h | h | ⟨t, b, d, rfl⟩
  · cases e with
    | user t c => exact hf t c (hno _ h)
    | _ => rfl
  · cases e with
    | user t c => exact hf t c (hnoR _ h t c rfl)
    | _ => rfl
  · rfl

theorem listens_append_noOpen (l es : List (Ev Message)) (hno : ∀ e ∈ es, e.isOpen = false)
    (hnoR : NoRebuiltOpen es := by intro _ he _ _ h; subst h; simp at he) :
    listens (l ++ es) = listens l := by
  unfold listens
  rw [lastCall_append_noOpen l es _ _ hno hnoR]
  intro t c hc
  cases c <;> simp_all [Ev.isOpen]

theorem activeOpen_append_noOpen (l es : List (Ev Message)) (hno : ∀ e ∈ es, e.isOpen = false)
    (hnoR : NoRebuiltOpen es := by intro _ he _ _ h; subst h; simp at he) :
    activeOpen (l ++ es) = activeOpen l := by
  unfold activeOpen
  rw [lastCall_append_noOpen l es _ _ hno hnoR]
  intro t c hc
  cases c <;> simp_all [Ev.isOpen]

/-- Appending events that open nothing to the last log never puts the record
in LISTEN on a binding it did not await before. -/
theorem listening_extendMany_sub (pre : List (Inc Message)) (c : Inc Message)
    (es : List (Ev Message)) (aw : Option (Awaits Address)) (hno : ∀ e ∈ es, e.isOpen = false)
    (w : Awaits Address) (hnoR : ∀ e ∈ es, ∀ en, e ≠ .rebuilt en )
    (hw : w ∈ (stateOf (pre ++ [extendMany c es]) (total pre + c.own.length + es.length) aw).listening) :
    w ∈ (stateOf (pre ++ [c]) (total pre + c.own.length) aw).listening := by
  rw [Nat.add_assoc, ← extendMany_own_length c es] at hw
  unfold stateOf at hw ⊢
  rw [current_last] at hw
  rw [current_last]
  simp only at hw ⊢
  rw [show (extendMany c es).carried ++ (extendMany c es).own = (extendMany c es).log from rfl,
    extendMany_log] at hw
  rw [show c.carried ++ c.own = c.log from rfl]
  have hag : (extendMany c es).agreed = c.agreed := rfl
  have hpr : proj (entries (c.log ++ es)) = proj (entries c.log) ++ proj (entries es) := by
    rw [TcpLayerTopRecoverable.entries_append]; exact List.filterMap_append
  rw [hag, hpr, listens_append_noOpen c.log es hno (NoRebuiltOpen.of_none hnoR)] at hw
  cases hend' : ended (proj (entries c.log) ++ proj (entries es))
  · rw [hend'] at hw
    rw [ended_of_ended_append_false hend']
    simp only [Bool.false_eq_true, ↓reduceIte] at hw ⊢
    cases hph' : phase c.agreed (proj (entries c.log) ++ proj (entries es)) == .start
    · rw [hph'] at hw; simp at hw
    · rw [hph'] at hw
      have hph : (phase c.agreed (proj (entries c.log)) == .start) = true :=
        beq_iff_eq.2 (phase_start_of_append (beq_iff_eq.1 hph'))
      rw [hph]
      simp only [↓reduceIte] at hw ⊢
      cases hli : listens c.log
      · simp only [hli, Bool.false_eq_true, ↓reduceIte] at hw
        split at hw <;> simp at hw
      · simp only [hli, ↓reduceIte] at hw ⊢
        exact hw
  · rw [hend'] at hw; simp at hw

/-! ## Small facts about events -/

/-- An event that makes no OPEN call is no OPEN carried out. -/
theorem isOpen_eq_false_of_openCall {e : Ev Message} (h : e.openCall = none) : e.isOpen = false := by
  unfold Ev.isOpen
  split <;> simp_all [Ev.openCall]

/-- Events all at one time are in time order. -/
theorem pairwise_times_const {α : Type} (f : α → Option Nat) {t : Nat} :
    ∀ {l : List α}, (∀ a ∈ l, f a = some t) →
      List.Pairwise (fun a b => ∀ ta tb, f a = some ta → f b = some tb → ta ≤ tb) l
  | [], _ => List.Pairwise.nil
  | a :: l, h => by
    refine List.Pairwise.cons (fun b hb ta tb hta htb => ?_)
      (pairwise_times_const f fun b hb => h b (List.mem_cons_of_mem _ hb))
    rw [h a List.mem_cons_self] at hta
    rw [h b (List.mem_cons_of_mem _ hb)] at htb
    cases hta; cases htb; exact le_refl _

/-- `PairsLinked` reads the last log only through its pair, its start, and
whether it has events of its own. -/
theorem pairsLinked_congr_last_of_own (d d' : Inc Message) (hp : d'.pair = d.pair)
    (hs : d'.start = d.start) (ho : d.own ≠ [] → d'.own ≠ []) :
    ∀ (l : List (Inc Message)), PairsLinked (l ++ [d]) → PairsLinked (l ++ [d'])
  | [], _ => by simp [PairsLinked]
  | [a], h => by
    simp only [List.cons_append, List.nil_append, PairsLinked, and_true] at h ⊢
    rw [hp, hs]
    rcases h with h | ⟨h, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, ho h2⟩
  | a :: a2 :: l, h => by
    simp only [List.cons_append, PairsLinked] at h ⊢
    exact ⟨h.1, by simpa using pairsLinked_congr_last_of_own d d' hp hs ho (a2 :: l) (by simpa using h.2)⟩

end TcpLayerTopTimersTickReads
