import RfcFormTcpHost
import RfcFormTcpUniq
import TcpProtoSpec.ResetProgress
import TcpProtoSpec.WireRoundTrip
import TcpLayerTopInv
import TcpLayerTopHandshakeReclaim
import TcpLayerTopHandshakeHostLog

/-! # Recoverability of a TCP host log: the delete step through `HostReads`

The shared recoverability lemma (board 18:06, owned by the `tcp-p4-timers`
unit) finishes a host log by draining the owed resets and reports and then
deleting every live connection (`rfc/tcp` `Progress.never_stuck`). This
module proves the host half of one deletion: appending the deletion entry
`.wire (.closed t cause)` to the last connection log of a record keeps the
host reading (`HostReads`), given what the connection's own rules say of the
extended log (`Inc.Ok`, `IncReopens`), which the endpoint half supplies.

* `hostReads_close`: one record's live connection log, extended by its
  deletion at a time `t` no earlier than any event of the log, is read by
  the same `cs` with that log extended.
-/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRecoverable

variable {Message : Type}

/-! ## The deletion entry -/

/-- The deletion of a connection at `t` with `cause`, as a connection event. -/
def closeEv (t : Nat) (cause : CloseCause) : Ev Message := .entry (.wire (.closed t cause))

/-- The deletion as a record's event: it names no pair and opens nothing. -/
def closeTag (t : Nat) (cause : CloseCause) : Tagged Message :=
  { pair := none, opens := none, ev := closeEv t cause }

/-- A connection log with one more event of its own. -/
def extendLast (c : Inc Message) (e : Ev Message) : Inc Message :=
  { c with own := c.own ++ [e] }

/-- How many of the record's own events the logs `cs` hold. -/
def total (cs : List (Inc Message)) : Nat := ((cs.map fun c => c.own).flatten).length

theorem total_nil : total ([] : List (Inc Message)) = 0 := rfl

theorem total_cons (a : Inc Message) (cs : List (Inc Message)) :
    total (a :: cs) = a.own.length + total cs := by
  simp [total]

theorem total_append (xs ys : List (Inc Message)) : total (xs ++ ys) = total xs + total ys := by
  simp [total]

/-! ## Lists of host events -/

theorem names_append (l₁ l₂ : List (HostEv Message)) :
    names (l₁ ++ l₂) = names l₁ ++ names l₂ := by
  induction l₁ with
  | nil => rfl
  | cons e rest ih => cases e <;> simp [names, ih]

theorem subLog_append (n : Nat) (l₁ l₂ : List (HostEv Message)) :
    subLog n (l₁ ++ l₂) = subLog n l₁ ++ subLog n l₂ := by
  induction l₁ with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | conn m x => by_cases h : m = n <;> simp [subLog, h, ih]
    | _ => simp [subLog, ih]

theorem subLog_conn (n nm : Nat) (x : Tagged Message) :
    subLog n [HostEv.conn nm x] = if nm = n then [x] else [] := by
  by_cases h : nm = n <;> simp [subLog, h]

theorem mem_subLog {n : Nat} {y : Tagged Message} :
    ∀ {L : List (HostEv Message)}, y ∈ subLog n L → HostEv.conn n y ∈ L
  | [], h => by simp [subLog] at h
  | e :: rest, h => by
    cases e with
    | conn m x =>
      by_cases hm : m = n
      · subst hm
        simp only [subLog, ↓reduceIte, List.mem_cons] at h
        rcases h with rfl | h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mem_subLog h)
      · simp only [subLog, hm, ↓reduceIte] at h
        exact List.mem_cons_of_mem _ (mem_subLog h)
    | _ =>
      simp only [subLog] at h
      exact List.mem_cons_of_mem _ (mem_subLog h)

private theorem wire_close_mem_of_toHostLog {nm : Nat} {tag : Tagged Message} {t : Nat}
    (shape : tag.ev = .entry (.wire (.closeRequested t))) :
    ∀ (l : List (CallsEv Message)), HostEv.conn nm tag ∈ toHostLog l →
      CallsEv.host (.conn nm tag) ∈ l := by
  rcases tag with ⟨pair, opens, event⟩
  dsimp only at shape
  subst event
  intro l
  induction l with
  | nil => intro member; cases member
  | cons entry rest ih =>
    intro member
    cases entry <;> simp [toHostLog] at member
    case host record =>
      rcases member with equal | tail
      · exact List.mem_cons.mpr (Or.inl (congrArg CallsEv.host equal))
      · exact List.mem_cons_of_mem _ (ih tail)
    all_goals exact List.mem_cons_of_mem _ (ih member)

/-- The call log projection never introduces a wire-form CLOSE request. -/
theorem wire_close_origin_of_calls {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {tolerance : Nat} {cfg : EndpointConfig}
    {l : List (CallsEv Message)} {cs : Nat → List (Inc Message)}
    {nm : Nat} {inc : Inc Message} {t : Nat}
    (reads : HostReads cfgOf secret tolerance cfg (toHostLog l) cs)
    (named : nm ∈ names (toHostLog l)) (present : inc ∈ cs nm)
    (wireClose : Entry.wire (.closeRequested t) ∈ entries inc.log) :
    ∃ tag, CallsEv.host (.conn nm tag) ∈ l ∧ tag.ev = .entry (.wire (.closeRequested t)) := by
  obtain ⟨tag, member, shape⟩ :=
    TcpLayerTopHandshakeHostLog.wire_close_origin (reads.1 nm named) present wireClose
  exact ⟨tag, wire_close_mem_of_toHostLog shape l (mem_subLog member), shape⟩

#print axioms wire_close_origin_of_calls

open Aeneas Aeneas.Std fictionet_layer_tcp TcpLayerTopInv in
/-- An ESTABLISHED row's active incarnation has no CLOSE request when the
native call history uses the application entry for CLOSE. -/
theorem established_no_close_requested {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (rows : RowsInv mem laws config key s cs l)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (active : ActiveRowInc mem laws s cs l i row inc) (established : row.state = .Established)
    (rel : TcpTopRel mem laws config key s l h) :
    ∀ t, Event.closeRequested t ∉ inc.proto := by
  obtain ⟨slot, _, last, matched⟩ := active
  have tuple : HasFourTuple row.state := by rw [established]; trivial
  have fin := rows.est_fin_none i row slot established
  apply matched.no_close_requested_of_fin_none tuple fin
  intro t wire
  have record := reads.1 _ matched.in_names
  obtain ⟨tag, member, shape⟩ := TcpLayerTopHandshakeHostLog.wire_close_origin record
    (List.mem_of_getLast? last) wire
  exact rel.no_wire_close _ tag t (mem_subLog member) shape

#print axioms established_no_close_requested

theorem subLog_of_mem {n : Nat} {y : Tagged Message} :
    ∀ {L : List (HostEv Message)}, HostEv.conn n y ∈ L → y ∈ subLog n L
  | [], h => by cases h
  | e :: rest, h => by
    rcases List.mem_cons.1 h with rfl | hr
    · simp [subLog]
    · cases e with
      | conn m z =>
        by_cases hm : m = n
        · simp only [subLog, hm, ↓reduceIte]; exact List.mem_cons_of_mem _ (subLog_of_mem hr)
        · simp only [subLog, hm, ↓reduceIte]; exact subLog_of_mem hr
      | _ => simp only [subLog]; exact subLog_of_mem hr

theorem subLog_take_length_le (n : Nat) (L : List (HostEv Message)) (i : Nat) :
    (subLog n (L.take i)).length ≤ (subLog n L).length := by
  conv_rhs => rw [← List.take_append_drop i L, subLog_append]
  simp

theorem awaitsAt_snoc (n nm : Nat) (x : Tagged Message) (L : List (HostEv Message))
    (hx : x.ev.isOpen = false) :
    awaitsAt n (L ++ [HostEv.conn nm x]) = awaitsAt n L := by
  unfold awaitsAt
  rw [subLog_append, subLog_conn]
  split
  · simp [List.filterMap_append, hx]
  · simp

/-! ## Connection logs -/

theorem entries_append (a b : List (Ev Message)) : entries (a ++ b) = entries a ++ entries b := by
  induction a with
  | nil => rfl
  | cons e rest ih => cases e <;> simp [entries, ih]

private theorem entries_mem_mono {left right : List (Ev Message)} {x : Entry Message}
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

private theorem mem_entries_settingsCarried {l : List (Ev Message)} {x : Entry Message}
    (hx : x ∈ entries (settingsCarried l)) : x ∈ entries l :=
  entries_mem_mono (fun _ he => (List.mem_filter.mp he).1) hx

private theorem proj_entries_take_eq_nil {l : List (Ev Message)} (k : Nat)
    (quiet : proj (entries l) = []) : proj (entries (l.take k)) = [] := by
  rw [← List.take_append_drop k l, entries_append, Uniq.proj_append, List.append_eq_nil_iff] at quiet
  exact quiet.1

private theorem no_wire_entries_of_proj_eq_nil {l : List (Ev Message)} (quiet : proj (entries l) = []) :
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

theorem incAt_pair_extend (pre : List (Inc Message)) (c : Inc Message) (e : Ev Message)
    (k : Nat) (hk : k < total pre + c.own.length) :
    (incAt (pre ++ [extendLast c e]) k).map Inc.pair = (incAt (pre ++ [c]) k).map Inc.pair := by
  rw [incAt_append, incAt_append]
  split
  · rfl
  · have h1 : k - total pre < c.own.length := by omega
    have h2 : k - total pre < (extendLast c e).own.length := by
      simp [extendLast]; omega
    simp [incAt, h1, h2, extendLast]
    try omega

theorem incAt_new (pre : List (Inc Message)) (c : Inc Message) (e : Ev Message) :
    incAt (pre ++ [extendLast c e]) (total pre + c.own.length) = some (extendLast c e) := by
  rw [incAt_append]
  have h : ¬ total pre + c.own.length < total pre := by omega
  simp [h, incAt, extendLast]

/-- What `stateOf` reads of the current connection log. -/
def key (p : Inc Message × List (Ev Message)) : Agreed × Pair Address × List (Ev Message) :=
  (p.1.agreed, p.1.pair, p.2)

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
    obtain ⟨ha, hp, hl⟩ := h
    simp only [ha, hp, hl]

theorem linked_congr_last (d d' : Conn Message) (hs : d'.start = d.start)
    (hc : d'.carried = d.carried) (ha : d'.agreed = d.agreed) :
    ∀ (b : Option (Conn Message)) (l : List (Conn Message)),
      Linked b (l ++ [d]) → Linked b (l ++ [d'])
  | _, [], _ => by simp [Linked]
  | b, [a], h => by
    simp only [List.cons_append, List.nil_append, Linked, and_true] at h ⊢
    unfold Follows at h ⊢
    rw [hs, hc, ha]
    exact h
  | b, a :: a2 :: l, h => by
    simp only [List.cons_append, Linked] at h ⊢
    exact ⟨h.1, by simpa using linked_congr_last d d' hs hc ha (some a) (a2 :: l) (by simpa using h.2)⟩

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

theorem evOk_congr {cs₁ cs₂ : Nat → List (Inc Message)} {P : List (HostEv Message)}
    (h : ∀ n, recordAt cs₁ P n = recordAt cs₂ P n)
    (hts : ∀ n, tsForNewAt cs₁ P n = tsForNewAt cs₂ P n)
    (hc : ∀ n, (current (cs₁ n) (subLog n P).length).map key =
      (current (cs₂ n) (subLog n P).length).map key) (e : HostEv Message) :
    EvOk cs₁ P e ↔ EvOk cs₂ P e := by
  have hf := funext h
  have hheld : held cs₁ P = held cs₂ P := by unfold held; rw [hf]
  exact ⟨TcpLayerTopHandshakeHostLog.evOk_congr hheld
      (fun n _ => h n) (fun n _ _ => h n)
      (fun n _ => hts n) (fun n _ _ => hts n) (fun n _ _ => hc n),
    TcpLayerTopHandshakeHostLog.evOk_congr hheld.symm
      (fun n _ => (h n).symm) (fun n _ _ => (h n).symm)
      (fun n _ => (hts n).symm) (fun n _ _ => (hts n).symm) (fun n _ _ => (hc n).symm)⟩

/-! ## The delete step -/

section Step

variable {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig}

/-- The record's logs with the last one extended. -/
def csSnoc (cs : Nat → List (Inc Message)) (nm : Nat) (pre : List (Inc Message)) (c : Inc Message)
    (e : Ev Message) : Nat → List (Inc Message) :=
  fun n => if n = nm then pre ++ [extendLast c e] else cs n

theorem tagOk_close (p : Pair Address) (t : Nat) (cause : CloseCause) :
    TagOk p (closeTag (Message := Message) t cause) := by
  unfold TagOk Fits
  refine ⟨fun q h => by simp [closeTag] at h, fun h => by simp [closeTag, closeEv, Ev.addressed] at h,
    ?_, ?_⟩
  · intro lp rp la h; simp [closeTag, closeEv, Ev.ends] at h
  · simp [closeTag, closeEv, Ev.openCall, OpensOk]

/-- **One own event of a record.** Record `nm`'s connection logs are
`pre ++ [c]`. Appending an event `x` of the record that is no OPEN, at a
time `t` no earlier than any event of `L`, to the last log `c` keeps the
host reading, given that the extended log meets the connection's rules
(`hok`, `hre`), that `x` fits the log's pair and meets the host's
arrival rules (`hpair`, `hevok`), and that the record holds no TCB after it
that it did not hold before (`htcb`). -/
theorem hostReads_snoc {L : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs) {nm : Nat} (hnm : nm ∈ names L)
    {pre : List (Inc Message)} {c : Inc Message} (hcs : cs nm = pre ++ [c])
    {t : Nat} (x : Tagged Message)
    (ht : ∀ e ∈ L, ∀ ta, e.time = some ta → ta ≤ t)
    (hxt : x.ev.time = some t)
    (hpair : TagOk c.pair x) (hnopen : x.ev.isOpen = false) (hcall : x.ev.openCall = none)
    (hevok : ∀ (cs₀ : Nat → List (Inc Message)) P, EvOk cs₀ P (HostEv.conn nm x))
    (hnext : ended (extendLast c x.ev).toConn.proto = true →
      nextStart (extendLast c x.ev).toConn = .fresh)
    (htcb : ∀ p, p ∈ (stateOf (pre ++ [extendLast c x.ev]) (total pre + c.own.length + 1)
        (awaitsAt nm L)).tcbs →
      p ∈ (stateOf (pre ++ [c]) (total pre + c.own.length) (awaitsAt nm L)).tcbs)
    (hok : (extendLast c x.ev).Ok cfgOf secret tolPpm cfg)
    (hre : IncReopens cfgOf secret tolPpm (pre ++ [extendLast c x.ev])) :
    HostReads cfgOf secret tolPpm cfg (L ++ [HostEv.conn nm x])
      (csSnoc cs nm pre c x.ev) := by
  set c' := extendLast c x.ev with hc'
  set cs' := csSnoc cs nm pre c x.ev with hcs'
  obtain ⟨hrec, hrules⟩ := hR
  have hcs'nm : cs' nm = pre ++ [c'] := by rw [hcs']; unfold csSnoc; simp only [↓reduceIte, hc']
  have hcs'ne : ∀ n, n ≠ nm → cs' n = cs n := fun n h => by simp [cs', csSnoc, h]
  have hnames : names (L ++ [HostEv.conn nm x]) = names L ++ [nm] := by
    rw [names_append]; rfl
  have hsub : ∀ n, subLog n (L ++ [HostEv.conn nm x]) =
      subLog n L ++ (if nm = n then [x] else []) := fun n => by
    rw [subLog_append, subLog_conn]
  -- the record's events and its logs' own events
  obtain ⟨hR1, hR2, hR3, hR4, hR5, hR6, hR7, hR8, hR9⟩ := hrec nm hnm
  rw [hcs] at hR1 hR2 hR3 hR4 hR5 hR6 hR8 hR9
  have hlen : (subLog nm L).length = total pre + c.own.length := by
    have := congrArg List.length hR6
    simp only [List.length_map] at this
    rw [this]
    simp [total]
  -- records held at prefixes of `L` are the same under `cs'`
  have hrecAt : ∀ i n, recordAt cs' (L.take i) n = recordAt cs (L.take i) n := by
    intro i n
    unfold recordAt
    by_cases hn : n = nm
    · subst hn
      rw [hcs'nm, hcs]
      apply stateOf_congr
      apply current_key_extend
      have := subLog_take_length_le n L i
      omega
    · rw [hcs'ne n hn]
  have hcurr : ∀ i n, (current (cs' n) (subLog n (L.take i)).length).map key =
      (current (cs n) (subLog n (L.take i)).length).map key := by
    intro i n
    by_cases hn : n = nm
    · subst hn
      rw [hcs'nm, hcs]
      apply current_key_extend
      have := subLog_take_length_le n L i
      omega
    · rw [hcs'ne n hn]
  have htsAt : ∀ i n, tsForNewAt cs' (L.take i) n = tsForNewAt cs (L.take i) n := by
    intro i n
    have read (cs₀ : Nat → List (Inc Message)) :
        tsForNewAt cs₀ (L.take i) n =
          (((current (cs₀ n) (subLog n (L.take i)).length).map key).map
            (fun k => timestampOfferNow k.1 (entries k.2.2))).getD false := by
      unfold tsForNewAt
      generalize current (cs₀ n) (subLog n (L.take i)).length = cur
      cases cur <;> rfl
    rw [read cs', read cs, hcurr i n]
  have htakeL : ∀ i, i ≤ L.length → (L ++ [HostEv.conn nm x]).take i = L.take i :=
    fun i hi => List.take_append_of_le_length hi
  have hgetL : ∀ i, i < L.length → (L ++ [HostEv.conn nm x])[i]? = L[i]? :=
    fun i hi => List.getElem?_append_left hi
  have hgetNew : ∀ i e, (L ++ [HostEv.conn nm x])[i]? = some e → ¬ i < L.length →
      i = L.length ∧ e = HostEv.conn nm x := by
    intro i e he hi
    rw [List.getElem?_append_right (by omega)] at he
    have : i - L.length < 1 := by
      have := (List.getElem?_eq_some_iff.1 he).1
      simpa using this
    have hi' : i = L.length := by omega
    subst hi'
    simp at he
    exact ⟨rfl, he.symm⟩
  refine ⟨?_, ?_⟩
  · -- every record's events are read by its logs
    intro n hn
    rw [hnames, List.mem_append] at hn
    by_cases hnn : n = nm
    · rw [hnn]
      rw [hsub, hcs'nm]
      simp only [↓reduceIte]
      refine ⟨?_, ?_, ?_, hre, ?_, ?_, ?_, ?_, ?_⟩
      · obtain ⟨c0, rest, heq, hst, hca⟩ := hR1
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at heq
          obtain ⟨rfl, -⟩ := heq
          exact ⟨c', [], rfl, hst, hca⟩
        | cons a pre' =>
          simp only [List.cons_append, List.cons.injEq] at heq
          obtain ⟨rfl, -⟩ := heq
          exact ⟨a, pre' ++ [c'], rfl, hst, hca⟩
      · rw [List.map_append] at hR2 ⊢
        exact linked_congr_last c.toConn c'.toConn rfl rfl rfl none _ hR2
      · exact pairsLinked_congr_last c c' rfl rfl (by simp [c', extendLast]) pre hR3
      · intro d hd hdend
        rw [List.getLast?_append] at hd
        simp only [List.getLast?_singleton, Option.some_or] at hd
        cases hd
        exact Or.inl (hnext hdend)
      · rw [List.map_append, hR6, List.map_append, List.map_append, List.flatten_append,
          List.flatten_append]
        simp [c', extendLast]
      · rw [List.map_append, List.pairwise_append]
        refine ⟨hR7, by simp, ?_⟩
        intro a ha b hb ta tb hta htb
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hb
        subst hb
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
        have hyL := mem_subLog hy
        have htb' : tb = t := by
          rw [hxt] at htb; exact (Option.some.inj htb).symm
        subst htb'
        exact ht _ hyL ta hta
      · intro k y hk
        by_cases hkl : k < (subLog nm L).length
        · rw [List.getElem?_append_left hkl] at hk
          obtain ⟨d, hd, htag⟩ := hR8 k y hk
          have hmap := incAt_pair_extend pre c x.ev k (by omega)
          rw [hd] at hmap
          rcases hd' : incAt (pre ++ [c']) k with _ | d'
          · rw [hd'] at hmap; cases hmap
          · rw [hd'] at hmap
            simp only [Option.map_some, Option.some.injEq] at hmap
            exact ⟨d', rfl, by rw [hmap]; exact htag⟩
        · rw [List.getElem?_append_right (by omega)] at hk
          have hk1 : k - (subLog nm L).length < 1 := by
            have := (List.getElem?_eq_some_iff.1 hk).1
            simpa using this
          have hkk : k = (subLog nm L).length := by omega
          subst hkk
          simp at hk
          subst hk
          refine ⟨c', ?_, hpair⟩
          rw [hlen]
          exact incAt_new pre c x.ev
      · intro d hd
        rw [List.mem_append] at hd
        rcases hd with hd | hd
        · exact hR9 d (List.mem_append_left _ hd)
        · simp only [List.mem_singleton] at hd
          subst hd
          exact hok
    · have hnL : n ∈ names L := by
        rcases hn with hn | hn
        · exact hn
        · simp at hn; exact absurd hn hnn
      rw [hsub, hcs'ne n hnn]
      have hne : ¬ nm = n := fun h => hnn h.symm
      simp only [hne, ↓reduceIte, List.append_nil]
      exact hrec n hnL
  · obtain ⟨hev, hopen, huniq, hact, hlistUniq, htoListen, htime⟩ := hrules
    refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · -- `EvOk` of every event after the events before it
      intro i e he
      by_cases hi : i < L.length
      · rw [hgetL i hi] at he
        rw [htakeL i (by omega), evOk_congr (hrecAt i) (htsAt i) (hcurr i) e]
        exact hev i e he
      · obtain ⟨rfl, rfl⟩ := hgetNew i e he hi
        exact hevok cs' _
    · -- MUST-41
      intro i n y he hop j hj y'
      by_cases hi : i < L.length
      · rw [hgetL i hi] at he
        rw [hgetL j (by omega)]
        exact hopen.1 i n y he hop j hj y'
      · obtain ⟨-, he'⟩ := hgetNew i _ he hi
        simp only [HostEv.conn.injEq] at he'
        obtain ⟨-, rfl⟩ := he'
        obtain ⟨t0, la, hla⟩ := hop
        rw [hla] at hcall
        simp [Ev.openCall] at hcall
    · -- MUST-42
      intro i t0 l la he
      by_cases hi : i < L.length
      · rw [hgetL i hi] at he
        rw [htakeL i (by omega)]
        obtain ⟨n, hn, d, evs, hcur, hrest⟩ := hopen.2 i t0 l la he
        have hk := hcurr i n
        rw [hcur] at hk
        rcases hd' : current (cs' n) (subLog n (L.take i)).length with _ | ⟨d', evs'⟩
        · rw [hd'] at hk; cases hk
        · rw [hd'] at hk
          simp only [Option.map_some, key, Option.some.injEq, Prod.mk.injEq] at hk
          obtain ⟨ha, hp, hl⟩ := hk
          subst hl
          refine ⟨n, hn, d', evs', hd', ?_⟩
          rw [ha, hp]
          exact hrest
      · obtain ⟨-, he'⟩ := hgetNew i _ he hi
        cases he'
    · -- distinct records hold distinct TCBs
      intro i n₁ n₂ p hne hp₁
      by_cases hi : i ≤ L.length
      · rw [htakeL i hi] at hp₁ ⊢
        rw [hrecAt] at hp₁ ⊢
        exact huniq i n₁ n₂ p hne hp₁
      · have htk : (L ++ [HostEv.conn nm x]).take i = L ++ [HostEv.conn nm x] :=
          List.take_of_length_le (by simp; omega)
        rw [htk] at hp₁ ⊢
        have hsub_nm : (recordAt cs' (L ++ [HostEv.conn nm x]) nm).tcbs ⊆ (recordAt cs L nm).tcbs := by
          intro p hp
          unfold recordAt at hp ⊢
          rw [hcs'nm, hsub, awaitsAt_snoc nm nm x L hnopen] at hp
          rw [hcs]
          simp only [↓reduceIte, List.length_append, List.length_singleton] at hp
          rw [hlen] at hp ⊢
          exact htcb p hp
        have hsame : ∀ n, n ≠ nm →
            recordAt cs' (L ++ [HostEv.conn nm x]) n = recordAt cs L n := by
          intro n hn
          unfold recordAt
          rw [hcs'ne n hn, hsub, awaitsAt_snoc n nm x L hnopen]
          have hne : ¬ nm = n := fun h => hn h.symm
          simp [hne]
        have hold : ∀ n, ∀ q, q ∈ (recordAt cs' (L ++ [HostEv.conn nm x]) n).tcbs →
            q ∈ (recordAt cs L n).tcbs := by
          intro n q hq
          by_cases hn : n = nm
          · rw [hn] at hq ⊢; exact hsub_nm hq
          · rw [hsame n hn] at hq; exact hq
        have hu := huniq L.length n₁ n₂ p hne
        rw [List.take_length] at hu
        intro hp₂
        by_cases h₂ : n₂ = nm
        · -- the record whose log grew holds no TCB it did not hold before
          exact hu (hold n₁ p hp₁) (hold n₂ p hp₂)
        · exact hu (hold n₁ p hp₁) (hold n₂ p hp₂)
    · -- an active OPEN takes no other record's TCB
      intro i n y t0 l b r p he hcall hp n' hn'
      by_cases hi : i < L.length
      · rw [hgetL i hi] at he
        rw [htakeL i (by omega)] at hp ⊢
        rw [hrecAt]
        refine hact i n y t0 l b r p he hcall ?_ n' hn'
        rcases hp with hp | ⟨d, hd, hdp⟩
        · exact Or.inl hp
        · refine Or.inr ?_
          by_cases hn : n = nm
          · subst hn
            rw [hcs'nm] at hd
            rw [hcs]
            have hk : (subLog n (L.take i)).length < total pre + c.own.length := by
              have hle := subLog_take_length_le n L i
              have hlt : (subLog n (L.take i)).length < (subLog n L).length := by
                have hsplit : subLog n L = subLog n (L.take i) ++ subLog n (L.drop i) := by
                  rw [← subLog_append, List.take_append_drop]
                have hdrop : (L.drop i)[0]? = L[i]? := by simp
                rw [he] at hdrop
                have hmem : HostEv.conn n y ∈ L.drop i := List.mem_of_getElem? hdrop
                have hne : subLog n (L.drop i) ≠ [] := by
                  intro h0
                  have := subLog_of_mem hmem
                  rw [h0] at this; cases this
                rw [hsplit, List.length_append]
                have : 0 < (subLog n (L.drop i)).length := List.length_pos_of_ne_nil hne
                omega
              omega
            have hmap := incAt_pair_extend pre c x.ev _ hk
            rw [hd] at hmap
            rcases hd0 : incAt (pre ++ [c]) (subLog n (L.take i)).length with _ | d0
            · rw [hd0] at hmap; cases hmap
            · rw [hd0] at hmap
              simp only [Option.map_some, Option.some.injEq] at hmap
              exact ⟨d0, rfl, by rw [← hmap]; exact hdp⟩
          · rw [hcs'ne n hn] at hd
            exact ⟨d, hd, hdp⟩
      · obtain ⟨-, he'⟩ := hgetNew i _ he hi
        simp only [HostEv.conn.injEq] at he'
        obtain ⟨-, rfl⟩ := he'
        rename_i hcall'
        rw [hcall'] at hcall
        simp [Ev.openCall] at hcall
    · -- listener uniqueness
      intro i n₁ n₂ aw₁ aw₂ hne haw₁ haw₂
      by_cases hi : i ≤ L.length
      · rw [htakeL i hi] at haw₁ haw₂
        rw [hrecAt] at haw₁ haw₂
        exact hlistUniq i n₁ n₂ aw₁ aw₂ hne haw₁ haw₂
      · have htk : (L ++ [HostEv.conn nm x]).take i = L ++ [HostEv.conn nm x] :=
          List.take_of_length_le (by simp; omega)
        rw [htk] at haw₁ haw₂
        have hlist_sub_nm : (recordAt cs' (L ++ [HostEv.conn nm x]) nm).listening ⊆
            (recordAt cs L nm).listening := by
          intro aw haw
          unfold recordAt at haw ⊢
          rw [hcs'nm, hsub, awaitsAt_snoc nm nm x L hnopen] at haw
          rw [hcs]
          simp only [↓reduceIte, List.length_append, List.length_singleton] at haw
          rw [hlen] at haw ⊢
          unfold stateOf at haw ⊢
          have hk' : total pre + c.own.length + 1 = total pre + c'.own.length := by
            simp [c', extendLast]; omega
          rw [hk', current_last c' pre] at haw
          rw [current_last c pre]
          simp only at haw ⊢
          rw [show c'.carried ++ c'.own = c'.log from rfl] at haw
          rw [show c.carried ++ c.own = c.log from rfl]
          have hlog_eq : c'.log = c.log ++ [x.ev] := by
            unfold Conn.log; simp [c', extendLast, List.append_assoc]
          have hpr_eq : proj (entries c'.log) = proj (entries c.log) ++ proj (entries [x.ev]) := by
            rw [hlog_eq, entries_append]; exact List.filterMap_append
          cases hend' : ended (proj (entries c'.log))
          · rw [hend'] at haw
            have hend : ended (proj (entries c.log)) = false := by
              cases h0 : ended (proj (entries c.log))
              · rfl
              · obtain ⟨_, -, -, htr'⟩ := hok
                have hv' : ValidTraceUntimed cfgOf secret _ tolPpm c'.agreed (proj (entries c'.log)) :=
                  htr'.2.2.2.2.1
                rw [hpr_eq] at hv'
                cases hq : proj (entries [x.ev]) with
                | nil => rw [hpr_eq, hq, List.append_nil, h0] at hend'; cases hend'
                | cons e0 tail0 =>
                  have htail0 : tail0 = [] := by
                    cases hxev : x.ev with
                    | entry en =>
                      rw [hxev] at hq
                      cases heq0 : en.event? with
                      | none => simp [entries, proj, heq0] at hq
                      | some ev0 => simp [entries, proj, heq0] at hq; exact hq.2
                    | dropped _ _ _ => rw [hxev] at hq; simp [entries, proj] at hq
                    | reset _ _ _ => rw [hxev] at hq; simp [entries, proj] at hq; cases hq
                  subst htail0
                  rw [hq] at hv'
                  have hev0 := hv'.2.2.2.2.2.2.2.2.2.2 (proj (entries c.log), e0)
                    (by rw [Uniq.withPrefix_snoc]; simp)
                  have he2 := hev0.2.1
                  rw [h0] at he2; cases he2
            rw [hend]
            cases hph' : phase c'.agreed (proj (entries c'.log)) == .start
            · rw [hph'] at haw; simp at haw
            · rw [hph'] at haw
              have hph : (phase c.agreed (proj (entries c.log)) == .start) = true := by
                have hst' : phase c.agreed (proj (entries c.log) ++ proj (entries [x.ev])) = .start := by
                  have := beq_iff_eq.mp hph'
                  rwa [hpr_eq] at this
                rw [beq_iff_eq]
                have hno_ps_all : (peerSyn (proj (entries c.log) ++ proj (entries [x.ev]))).isSome = false := by
                  unfold phase at hst'
                  cases hp1 : (peerSyn (proj (entries c.log) ++ proj (entries [x.ev]))).isSome
                  · rfl
                  · rw [hp1] at hst'
                    split at hst' <;> cases hst'
                have hno_os_all : (ourSyns (proj (entries c.log) ++ proj (entries [x.ev]))).isEmpty = true := by
                  unfold phase at hst'
                  cases ho1 : (ourSyns (proj (entries c.log) ++ proj (entries [x.ev]))).isEmpty
                  · simp [ho1, hno_ps_all] at hst'
                    split at hst' <;> cases hst'
                  · rfl
                have hno_ps : (peerSyn (proj (entries c.log))).isSome = false := by
                  cases hp0 : (peerSyn (proj (entries c.log))).isSome
                  · rfl
                  · unfold peerSyn rxs at hp0 hno_ps_all
                    rw [List.filterMap_append, List.find?_append] at hno_ps_all
                    cases hf0 : (List.filterMap Event.rx? (proj (entries c.log))).find?
                        (fun x => x.seg.isSyn && x.d.action == RxAction.process) with
                    | none => rw [hf0] at hp0; cases hp0
                    | some _ => rw [hf0] at hno_ps_all; cases hno_ps_all
                have hno_os : (ourSyns (proj (entries c.log))).isEmpty = true := by
                  cases ho0 : (ourSyns (proj (entries c.log))).isEmpty
                  · have hne0 : ourSyns (proj (entries c.log)) ≠ [] := by
                      intro hz; rw [hz] at ho0; cases ho0
                    obtain ⟨s0, _, hs0⟩ := List.exists_cons_of_ne_nil hne0
                    have hs0_mem : s0 ∈ ourSyns (proj (entries c.log)) := by rw [hs0]; exact List.mem_cons_self
                    have hs1_mem : s0 ∈ ourSyns (proj (entries c.log) ++ proj (entries [x.ev])) := by
                      unfold ourSyns txs at hs0_mem ⊢
                      simp only [List.mem_filter, List.mem_map, List.mem_filterMap] at hs0_mem ⊢
                      obtain ⟨⟨tx0, ⟨e0, he0, htx⟩, rfl⟩, hsyn⟩ := hs0_mem
                      exact ⟨⟨tx0, ⟨e0, List.mem_append_left _ he0, htx⟩, rfl⟩, hsyn⟩
                    cases h1 : ourSyns (proj (entries c.log) ++ proj (entries [x.ev])) with
                    | nil => rw [h1] at hs1_mem; cases hs1_mem
                    | cons _ _ => rw [h1] at hno_os_all; cases hno_os_all
                  · rfl
                have hno_est : established c.agreed (proj (entries c.log)) = false := by
                  unfold established
                  cases he0 : (peerSyn (proj (entries c.log)))
                  · simp
                  · rw [he0] at hno_ps; cases hno_ps
                unfold phase
                simp [hno_est, hno_ps, hno_os]
              rw [hph]
              cases hli' : listens c'.log
              · rw [hli'] at haw
                simp only [Bool.false_eq_true, ↓reduceIte] at haw
                by_cases hact' : activeOpen c'.log <;> simp [hact'] at haw
              · rw [hli'] at haw
                have hli : listens c.log = true := by
                  rw [hlog_eq] at hli'
                  have hli_eq : listens (c.log ++ [x.ev]) = listens c.log := by
                    unfold listens lastCall
                    congr 1
                    rw [entries_append, List.reverse_append, List.filterMap_append]
                    cases hxev : x.ev with
                    | entry en =>
                      cases en with
                      | user t0 uc =>
                        cases uc with
                        | openPassive _ => rw [hxev] at hnopen; cases hnopen
                        | openActive _ _ _ => rw [hxev] at hnopen; cases hnopen
                        | _ => simp [entries]
                      | _ => simp [entries]
                    | dropped _ _ _ | reset _ _ _ => simp [entries]
                  rwa [hli_eq] at hli'
                rw [hli]
                exact haw
          · rw [hend'] at haw; simp at haw
        have hsame : ∀ n, n ≠ nm →
            recordAt cs' (L ++ [HostEv.conn nm x]) n = recordAt cs L n := by
          intro n hn
          unfold recordAt
          rw [hcs'ne n hn, hsub, awaitsAt_snoc n nm x L hnopen]
          have hne : ¬ nm = n := fun h => hn h.symm
          simp [hne]
        have hold : ∀ n, ∀ aw, aw ∈ (recordAt cs' (L ++ [HostEv.conn nm x]) n).listening →
            aw ∈ (recordAt cs L n).listening := by
          intro n aw haw
          by_cases hn : n = nm
          · rw [hn] at haw ⊢; exact hlist_sub_nm haw
          · rw [hsame n hn] at haw; exact haw
        have hu := hlistUniq L.length n₁ n₂ aw₁ aw₂ hne
        rw [List.take_length] at hu
        exact hu (hold n₁ aw₁ haw₁) (hold n₂ aw₂ haw₂)
    · -- `ToListenOk`
      intro n hn idx d hget hend hns
      have hnL : n ∈ names L := by
        rw [hnames, List.mem_append, List.mem_singleton] at hn
        rcases hn with h | rfl
        · exact h
        · exact hnm
      have hrec_n := hrec n hnL
      have hblocked_eq : ∀ (k : Nat), 1 ≤ k → k ≤ (subLog n L).length →
          ((∃ aw, awaitsAt n (hostPrefixAt n (L ++ [HostEv.conn nm x]) k) = some aw ∧
            otherListenerAt cs' (hostPrefixAt n (L ++ [HostEv.conn nm x]) k) n aw) ↔
          (∃ aw, awaitsAt n (hostPrefixAt n L k) = some aw ∧
            otherListenerAt cs (hostPrefixAt n L k) n aw)) := by
        intro k hk1 hkle
        rw [hostPrefixAt_append_left n L [HostEv.conn nm x] k hk1 hkle]
        obtain ⟨m, hm, htk⟩ := hostPrefixAt_eq_take n L k
        rw [htk]
        constructor
        · rintro ⟨aw, haw, nm', hnm', hne', aw', hmem', hov⟩
          exact ⟨aw, haw, nm', hnm', hne', aw', by rwa [← hrecAt m nm'], hov⟩
        · rintro ⟨aw, haw, nm', hnm', hne', aw', hmem', hov⟩
          exact ⟨aw, haw, nm', hnm', hne', aw', by rwa [hrecAt m nm'], hov⟩
      by_cases heqn : n = nm
      · subst heqn
        rw [hcs'nm] at hget ⊢
        by_cases hidx : idx < pre.length
        · have hget_old : (cs n)[idx]? = some d := by
            rw [hcs, List.getElem?_append_left hidx]
            rwa [List.getElem?_append_left hidx] at hget
          have htake_eq : (pre ++ [c']).take (idx + 1) = (cs n).take (idx + 1) := by
            rw [hcs, List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
          have hk1 : 1 ≤ ((cs n).take (idx + 1)).foldl (fun acc y => acc + y.own.length) 0 :=
            foldl_own_length_pos_of_ended hrec_n.1 hrec_n.2.1 hget_old hend
          have hkle : ((cs n).take (idx + 1)).foldl (fun acc y => acc + y.own.length) 0 ≤ (subLog n L).length := by
            rw [foldl_own_length_eq, Nat.zero_add, hlen, hcs, List.take_append_of_le_length (by omega)]
            have : ((pre.take (idx + 1)).map fun y => y.own).flatten.length ≤
                (pre.map fun y => y.own).flatten.length := by
              conv_rhs => rw [← List.take_append_drop (idx + 1) pre]
              simp only [List.map_append, List.flatten_append, List.length_append]
              omega
            have htot : (pre.map fun y => y.own).flatten.length = total pre := by simp [total]
            omega
          have h0 := htoListen n hnL idx d hget_old hend hns
          have hbe := hblocked_eq _ hk1 hkle
          rw [htake_eq]
          by_cases hnext_lt : idx + 1 < pre.length
          · have h1 : (pre ++ [c'])[idx + 1]? = (cs n)[idx + 1]? := by
              rw [hcs, List.getElem?_append_left hnext_lt, List.getElem?_append_left hnext_lt]
            rw [h1]
            cases h2 : (cs n)[idx + 1]? with
            | none => rw [h2] at h0; exact hbe.mpr h0
            | some e0 => rw [h2] at h0; exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
          · have hidx_eq : idx + 1 = pre.length := by omega
            have h1 : (pre ++ [c'])[idx + 1]? = some c' := by
              rw [hidx_eq, List.getElem?_append_right (le_refl _)]; simp
            have h2 : (cs n)[idx + 1]? = some c := by
              rw [hcs, hidx_eq, List.getElem?_append_right (le_refl _)]; simp
            rw [h1]; rw [h2] at h0
            exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
        · have hidx_eq : idx = pre.length := by
            have hlt := (List.getElem?_eq_some_iff.mp hget).1
            simp only [List.length_append, List.length_singleton] at hlt
            omega
          subst hidx_eq
          rw [List.getElem?_append_right (le_refl _), Nat.sub_self] at hget
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
          subst hget
          have hfr := hnext hend
          rw [hfr] at hns; cases hns
      · rw [hcs'ne n heqn] at hget ⊢
        have hk1 : 1 ≤ ((cs n).take (idx + 1)).foldl (fun acc y => acc + y.own.length) 0 :=
          foldl_own_length_pos_of_ended hrec_n.1 hrec_n.2.1 hget hend
        have hkle : ((cs n).take (idx + 1)).foldl (fun acc y => acc + y.own.length) 0 ≤ (subLog n L).length := by
          rw [foldl_own_length_eq, Nat.zero_add]
          have hm := congrArg List.length hrec_n.2.2.2.2.2.1
          simp only [List.length_map] at hm
          rw [hm]
          conv_rhs => rw [← List.take_append_drop (idx + 1) (cs n)]
          simp only [List.map_append, List.flatten_append, List.length_append]
          omega
        have h0 := htoListen n hnL idx d hget hend hns
        have hbe := hblocked_eq _ hk1 hkle
        cases h2 : (cs n)[idx + 1]? with
        | none => rw [h2] at h0; exact hbe.mpr h0
        | some e0 => rw [h2] at h0; exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
    · -- host-wide times
      rw [List.pairwise_append]
      refine ⟨htime, by simp, ?_⟩
      intro a ha b hb ta tb hta htb
      simp only [List.mem_singleton] at hb
      subst hb
      have htb' : tb = t := by
        simp only [HostEv.time] at htb
        rw [hxt] at htb; exact (Option.some.inj htb).symm
      subst htb'
      exact ht a ha ta hta


/-- **The delete step.** Extending record `nm`'s last connection log `c` by
its deletion at `t` keeps the host reading, given that the extended log
meets the connection's rules. -/
theorem hostReads_close {L : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs) {nm : Nat} (hnm : nm ∈ names L)
    {pre : List (Inc Message)} {c : Inc Message} (hcs : cs nm = pre ++ [c])
    {t : Nat} {cause : CloseCause} (hnt : cause ≠ .toListenTimeout)
    (hni : ∀ passive, cause ≠ .hardIcmp passive)
    (ht : ∀ e ∈ L, ∀ ta, e.time = some ta → ta ≤ t)
    (hok : (extendLast c (closeEv t cause)).Ok cfgOf secret tolPpm cfg)
    (hre : IncReopens cfgOf secret tolPpm (pre ++ [extendLast c (closeEv t cause)])) :
    HostReads cfgOf secret tolPpm cfg (L ++ [HostEv.conn nm (closeTag t cause)])
      (csSnoc cs nm pre c (closeEv t cause)) := by
  refine hostReads_snoc hR hnm hcs (closeTag t cause) ht rfl (tagOk_close _ t cause) rfl rfl
    (fun _ _ => by
      cases cause with
      | hardIcmp passive => exact False.elim (hni passive rfl)
      | _ => trivial) ?_ ?_ hok hre
  · intro _
    show nextStart (extendLast c (closeEv t cause)).toConn = .fresh
    unfold nextStart
    rw [proto_extend]
    cases cause with
    | hardIcmp passive => exact False.elim (hni passive rfl)
    | _ => simp_all
  · intro p hp
    have hk : total pre + c.own.length + 1 =
        total pre + (extendLast c (closeEv (Message := Message) t cause)).own.length := by
      simp [extendLast]; omega
    have hlast := current_last (extendLast c (closeEv (Message := Message) t cause)) pre
    rw [← hk] at hlast
    have hend := ended_extend (Message := Message) c t cause
    unfold stateOf at hp
    simp only [closeTag] at hp
    rw [hlast] at hp
    simp only [Conn.proto, Conn.log] at hend
    simp [hend] at hp

end Step

/-! ## `IncReopens`, ports, and local address for extending the last incarnation -/

section ExtendHelpers

variable {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig}

theorem network_localAddress {p : Pair Address} {net : Network} (h : network p = some net) :
    net.localAddress = p.localSocket.address := by
  unfold network at h
  cases hl : p.localSocket.address <;> cases hr : p.remoteSocket.address <;> simp [hl, hr] at h
  all_goals subst h; rfl

theorem proto_extendLast_eq (c : Inc Message) (e : Ev Message) :
    (extendLast c e).toConn.proto = c.toConn.proto ++ proj (entries [e]) := by
  unfold Conn.proto Conn.log extendLast
  simp [← List.append_assoc, entries_append, proj, List.filterMap_append]

theorem proj_entries_reclaimed (t : Nat) :
    proj (entries ([Ev.entry (Entry.reclaimed t)] : List (Ev Message))) = [] := rfl

theorem proj_entries_report (t : Nat) (r : Report) :
    proj (entries ([Ev.entry (Entry.report t r)] : List (Ev Message))) = [] := rfl

theorem proj_entries_sent (x : Tx) (m : SendMore) :
    proj (entries ([Ev.entry (Entry.sent x m)] : List (Ev Message))) = [.sent x] := rfl

theorem proj_entries_closed (t : Nat) (cause : CloseCause) :
    proj (entries ([Ev.entry (Entry.wire (.closed t cause))] : List (Ev Message))) = [.closed t cause] := rfl

/-- Generic `IncReopens` preservation when extending the last incarnation `c`
of `pre ++ [c]` with a single event `e` (using `ReopenOkUntimed` from
`RfcFormTcp.lean`). -/
theorem incReopens_extendLast {pre : List (Inc Message)} {c : Inc Message} {e : Ev Message}
    {net : Network} (hnet : network c.pair = some net)
    (hL : Linked none ((pre ++ [c]).map Inc.toConn))
    (hP : PairsLinked (pre ++ [c]))
    (hRe : IncReopens cfgOf secret tolPpm (pre ++ [c]))
    (hvalid' : ValidTraceUntimed cfgOf secret net tolPpm c.agreed (extendLast c e).proto)
    (hiss : (sndState c.agreed (extendLast c e).proto).iss = (sndState c.agreed c.proto).iss)
    (hno_tl : ∀ z, (extendLast c e).proto.getLast? = some (.received z) → z.d.action ≠ .toListen)
    (hno_tlt : ∀ t, (extendLast c e).proto.getLast? ≠ some (.closed t .toListenTimeout))
    (ht_ge : ∀ r : Inc Message, r ∈ pre → ∀ last, r.proto.getLast? = some last →
      ∀ ev ∈ proj (entries [e]), last.time ≤ ev.time) :
    IncReopens cfgOf secret tolPpm (pre ++ [extendLast c e]) := by
  set c' := extendLast c e with hc'
  have hgo : ∀ (b? : Option (Inc Message)) (xs : List (Inc Message)),
      Linked (b?.map Inc.toConn) ((xs ++ [c]).map Inc.toConn) →
      PairsLinked (xs ++ [c]) →
      IncReopens cfgOf secret tolPpm (xs ++ [c]) →
      (∀ r ∈ xs, ∀ last, r.proto.getLast? = some last →
        ∀ ev ∈ proj (entries [e]), last.time ≤ ev.time) →
      IncReopens cfgOf secret tolPpm (xs ++ [c']) := by
    intro b? xs
    induction xs generalizing b? with
    | nil =>
      intro _ _ _ _
      trivial
    | cons a rest ih =>
      intro hLx hPx hRex htx
      cases rest with
      | nil =>
        -- `a :: [c']`: check `c'.start = .reopened`
        simp only [List.cons_append, List.nil_append, IncReopens] at hRex ⊢
        refine ⟨fun hreop net_a hnet_a => ?_, trivial⟩
        have hpair : c.pair = a.pair := by
          simp only [List.cons_append, List.nil_append, PairsLinked] at hPx
          rcases hPx.1 with h | ⟨h | h, _⟩
          · exact h
          · rw [show c.start = c'.start from rfl, hreop] at h; cases h
          · rw [show c.start = c'.start from rfl, hreop] at h; cases h
        have hnet_eq : net_a = net := by
          rw [← hpair, hnet] at hnet_a; exact (Option.some.inj hnet_a).symm
        subst hnet_eq
        obtain ⟨h1, -, ⟨x, y, tail, hx, hxreop, hop, ht1, hbs, har⟩, hisn, -, hTie⟩ :=
          hRex.1 hreop net_a hnet_a
        refine ⟨h1, hvalid', ?_, ?_, ?_, hTie⟩
        · refine ⟨x, y, tail ++ proj (entries [e]), hx, hxreop, ?_, ht1, hbs, har⟩
          rw [show c'.proto = c'.toConn.proto from rfl, hc', proto_extendLast_eq,
            show c.toConn.proto = c.proto from rfl, hop, List.cons_append]
        · intro iss hss
          rw [show c'.agreed = c.agreed from rfl, hiss] at hss
          exact hisn iss hss
        · rintro (⟨z, hz, htl⟩ | ⟨t, ht⟩)
          · exact absurd htl (hno_tl z hz)
          · exact absurd ht (hno_tlt t)
      | cons d rest' =>
        simp only [List.cons_append, IncReopens] at hRex ⊢
        constructor
        · intro hreop net_a hnet_a
          cases rest' with
          | nil =>
            -- `a :: d :: [c']`: `resumedOwn` looks at `c'`!
            have hres0 := hRex.1 hreop net_a hnet_a
            simp only [List.nil_append, List.map_cons, List.map_nil, resumedOwn] at hres0 ⊢
            by_cases hres : c.start.isResumed = true
            · have hres' : c'.toConn.start.isResumed = true := hres
              have hres_c : c.toConn.start.isResumed = true := hres
              simp only [hres', ↓reduceIte]
              simp only [hres_c, ↓reduceIte] at hres0
              obtain ⟨h1, h2, h3, h4, h5, hTie⟩ := hres0
              refine ⟨h1, h2, h3, h4, fun htl => ?_, hTie⟩
              obtain ⟨-, h5t⟩ := h5 htl
              have hpair_da : d.pair = a.pair := by
                simp only [List.cons_append, List.nil_append, PairsLinked] at hPx
                rcases hPx.1 with h | ⟨h | h, _⟩
                · exact h
                · rw [hreop] at h; cases h
                · rw [hreop] at h; cases h
              have hpair_cd : c.pair = d.pair := by
                simp only [List.cons_append, List.nil_append, PairsLinked] at hPx
                rcases hPx.2.1 with h | ⟨h | h, _⟩
                · exact h
                · rw [h] at hres; cases hres
                · rw [h] at hres; cases hres
              have hnet_eq : net_a = net := by
                rw [← hpair_da, ← hpair_cd, hnet] at hnet_a
                exact (Option.some.inj hnet_a).symm
              subst hnet_eq
              have hfol_c : Follows (some a.toConn) d.toConn c.toConn := by
                simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
                  Linked] at hLx
                exact hLx.2.1
              have hfol_car := hfol_c.2.2
              rw [show c.toConn.start = c.start from rfl] at hfol_car
              cases hcst : c.start with
              | fresh | listen | reopened => rw [hcst] at hres; cases hres
              | resumed r =>
                rw [hcst] at hfol_car
                obtain ⟨b, hb, hcar, hag, -⟩ := hfol_car
                cases hb
                have hproto_eq : a.proto.dropLast ++ proj (entries c'.own) = c'.proto := by
                  have ha_last : ∃ x0 m0, a.log.getLast? = some (.entry (.received x0 m0)) := by
                    have hfol_d : Follows (b?.map Inc.toConn) a.toConn d.toConn := by
                      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
                        Linked] at hLx
                      exact hLx.1
                    have hfd := hfol_d.2.2
                    rw [show d.toConn.start = d.start from rfl, hreop] at hfd
                    obtain ⟨x0, _, m0, hx0, -⟩ := hfd
                    exact ⟨x0, m0, hx0⟩
                  obtain ⟨x0, m0, ha_gl⟩ := ha_last
                  have hcar_proj : proj (entries c.carried) = a.proto.dropLast := by
                    rw [hcar, resumeCarried_proj]
                    have hne : a.log ≠ [] := by intro h0; rw [h0] at ha_gl; cases ha_gl
                    have hsp : a.log = a.log.dropLast ++ [.entry (.received x0 m0)] := by
                      have h1 := List.dropLast_append_getLast hne
                      have h2 : a.log.getLast? = some (a.log.getLast hne) := List.getLast?_eq_getLast_of_ne_nil hne
                      have h3 : a.log.getLast hne = .entry (.received x0 m0) :=
                        Option.some.inj (h2.symm.trans ha_gl)
                      rw [← h3]; exact h1.symm
                    have hap : a.proto = proj (entries a.log.dropLast) ++ [.received x0] := by
                      unfold Conn.proto
                      conv_lhs => rw [hsp]
                      simp [entries_append, entries, proj, List.filterMap_append, Entry.event?]
                    rw [hap, List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton,
                      List.append_nil]
                  show a.proto.dropLast ++ proj (entries c'.own) = proj (entries (c'.carried ++ c'.own))
                  rw [entries_append, show proj (entries c'.carried ++ entries c'.own) =
                    proj (entries c'.carried) ++ proj (entries c'.own) from by
                      simp [proj, List.filterMap_append]]
                  rw [show c'.carried = c.carried from rfl, hcar_proj]
                constructor
                · rw [hproto_eq, ← hag]
                  exact hvalid'
                · intro last hlast ev hev
                  rw [show c'.own = c.own ++ [e] from rfl, entries_append] at hev
                  have hev' : ev ∈ proj (entries c.own) ∨ ev ∈ proj (entries [e]) := by
                    simpa [proj, List.filterMap_append] using hev
                  rcases hev' with h_old | h_new
                  · exact h5t last hlast ev h_old
                  · exact htx d (List.mem_cons_of_mem _ List.mem_cons_self) last hlast ev h_new
            · have hres' : c'.toConn.start.isResumed ≠ true := hres
              have hres_c : c.toConn.start.isResumed ≠ true := hres
              simp only [hres', ↓reduceIte]
              simp only [hres_c, ↓reduceIte] at hres0
              exact hres0
          | cons f rest'' =>
            -- `a :: d :: f :: ...`: `resumedOwn` only reads `f`, unchanged!
            exact hRex.1 hreop net_a hnet_a
        · exact ih (some a)
            (by
              simp only [List.cons_append, List.map_cons, Linked] at hLx
              exact hLx.2)
            (by
              simp only [List.cons_append, PairsLinked] at hPx
              exact hPx.2)
            hRex.2
            (fun r hr => htx r (List.mem_cons_of_mem _ hr))
  exact hgo none pre hL hP hRe ht_ge

private theorem lastCall_snoc {Message α : Type} (es : List (Entry Message)) (e : Entry Message)
    (f : UserCall → Option α) :
    lastCall (es ++ [e]) f = match e with
      | .user _ c => match f c with | some v => some v | none => lastCall es f
      | _ => lastCall es f := by
  unfold lastCall
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.filterMap_cons]
  cases e with
  | user _ c => cases hfc : f c <;> simp [hfc]
  | _ => rfl

private theorem lastCall_some_open {Message : Type} (es : List (Entry Message))
    (h : lastCall es (fun | .openActive .. => some true | .openPassive _ => some false | _ => none) = some true) :
    es.any Entry.openCall = true := by
  induction es using List.reverseRecOn with
  | nil => simp [lastCall] at h
  | append_singleton xs x ih =>
    rw [lastCall_snoc] at h
    cases x with
    | user _ c =>
      cases c with
      | openActive _ _ _ => simp [List.any_append, Entry.openCall]
      | openPassive _ => simp at h
      | _ => simp [List.any_append, ih h]
    | _ => simp [List.any_append, ih h]

private theorem activeOpen_false_of_passive {Message : Type} (l : List (Ev Message))
    (passive : openedPassively (entries l) = true) : activeOpen l = false := by
  have hp := beq_iff_eq.mp passive
  have hgo_ne : ∀ (es : List (Entry Message)),
      lastCall es (fun | .openPassive _ => some true | .openActive .. => some false | _ => none) = some true →
      lastCall es (fun | .openActive .. => some true | .openPassive _ => some false | _ => none) ≠ some true := by
    intro es
    induction es using List.reverseRecOn with
    | nil => intro h0; simp [lastCall] at h0
    | append_singleton xs x ih =>
      rw [lastCall_snoc, lastCall_snoc]
      cases x with
      | user _ c =>
        cases c <;> intro h0
        · cases h0
        · simp
        all_goals exact ih h0
      | _ => exact ih
  unfold activeOpen
  exact beq_false_of_ne (hgo_ne (entries l) hp)

private theorem activeOpen_false_of_listening {Message : Type} (l : List (Ev Message))
    (h : listening (entries l) = true) : activeOpen l = false := by
  unfold listening at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact activeOpen_false_of_passive l (beq_iff_eq.mpr h.1.1.1)

private theorem ended_prefix_false (p1 p2 : List Event) (h : ended (p1 ++ p2) = false) :
    ended p1 = false := by
  induction p2 using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton xs x ih =>
    rw [← List.append_assoc, Uniq.ended_snoc] at h
    simp only [Bool.or_eq_false_iff] at h
    exact ih h.1

private theorem mem_prefixes_split {Message : Type} (p1 p2 : List (Entry Message)) (x : Entry Message) :
    (p1, x) ∈ prefixes (p1 ++ [x] ++ p2) := by
  have haux : ∀ (acc xs : List (Entry Message)),
      (acc ++ xs, x) ∈ prefixesAux acc (xs ++ x :: p2) := by
    intro acc xs
    induction xs generalizing acc with
    | nil => simp [prefixesAux]
    | cons u v ihv =>
      simp only [List.cons_append, prefixesAux, List.mem_cons]
      right; simpa [List.append_assoc] using ihv (acc ++ [u])
  simpa [prefixes] using haux [] p1

private theorem activeOpen_prefix_false {Message : Type} {a : Agreed} {reopened : Bool}
    {l : List (Ev Message)}
    (hUserState : UserCallsStateOk a (entries l) reopened)
    {k : Nat} (hnao_k : activeOpen (l.take k) = false)
    (hne_k : ended (proj (entries (l.take k))) = false)
    {m : Nat} (hm : m ≤ k) :
    activeOpen (l.take m) = false := by
  have hended_pre : ∀ n, n ≤ k → ended (proj (entries (l.take n))) = false := by
    intro n hn
    have hsp_n : l.take k = l.take n ++ (l.take k).drop n := by
      conv_lhs => rw [← List.take_append_drop n (l.take k)]
      rw [List.take_take, Nat.min_eq_left hn]
    rw [hsp_n, entries_append, proj, List.filterMap_append] at hne_k
    exact ended_prefix_false _ _ hne_k
  by_contra hmt
  have hmt' : activeOpen (l.take m) = true := by
    cases hb0 : activeOpen (l.take m) <;> simp_all
  have hprop : ∀ d, m + d ≤ k → activeOpen (l.take (m + d)) = true := by
    intro d
    induction d with
    | zero => intro _; simpa using hmt'
    | succ d ihd =>
      intro hmd
      have hprev := ihd (by omega)
      by_cases hlt_len : m + d < l.length
      · have hev : l[m + d]? = some l[m + d] := List.getElem?_eq_getElem hlt_len
        have htk1 : l.take (m + d + 1) = l.take (m + d) ++ [l[m + d]] := by
          rw [List.take_add_one, hev, Option.toList_some]
        rw [show m + (d + 1) = m + d + 1 by omega, htk1]
        generalize l[m + d] = ev at htk1 ⊢
        cases ev with
        | entry ent =>
          cases ent with
          | user t c =>
            cases c with
            | openPassive loc =>
              have hpref : (entries (l.take (m + d)), Entry.user t (.openPassive loc)) ∈
                  prefixes (entries l) := by
                have hsp_l : entries l = entries (l.take (m + d)) ++ [Entry.user t (.openPassive loc)] ++
                    entries (l.drop (m + d + 1)) := by
                  conv_lhs => rw [← List.take_append_drop (m + d + 1) l, htk1, entries_append, entries_append]
                  rfl
                rw [hsp_l]
                exact mem_prefixes_split _ _ _
              have hus := hUserState _ hpref
              dsimp only at hus
              have hopen : (entries (l.take (m + d))).any Entry.openCall = true :=
                lastCall_some_open _ (beq_iff_eq.mp hprev)
              have hlive : connectionLive a (entries (l.take (m + d))) reopened = true := by
                unfold connectionLive
                rw [hopen, hended_pre (m + d) (by omega)]; rfl
              exact absurd hlive hus
            | openActive _ _ _ =>
              unfold activeOpen
              rw [entries_append, show entries [.entry (.user t _)] = [.user t _] from rfl, lastCall_snoc]
              rfl
            | _ =>
              unfold activeOpen at hprev ⊢
              rw [entries_append, show entries [.entry (.user t _)] = [.user t _] from rfl, lastCall_snoc]
              exact hprev
          | _ =>
            unfold activeOpen at hprev ⊢
            rw [entries_append, show entries [.entry _] = [_] from rfl, lastCall_snoc]
            exact hprev
        | dropped _ _ _ =>
          unfold activeOpen at hprev ⊢
          rw [entries_append, show entries [.dropped _ _ _] = [] from rfl, List.append_nil]
          exact hprev
        | reset t s e =>
          unfold activeOpen at hprev ⊢
          rw [entries_append, show entries [.reset t s e] = [.optionReset t s.bytes e] from rfl, lastCall_snoc]
          exact hprev
      · have heq_t : l.take (m + (d + 1)) = l.take (m + d) := by
          rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
        rw [heq_t]; exact hprev
  have hkt := hprop (k - m) (by omega)
  rw [Nat.add_sub_of_le hm] at hkt
  rw [hkt] at hnao_k; cases hnao_k

private theorem syncedActionOk_toListen {cfg : LocalConfig} {a : Agreed} {p : List Event} {x : Rx}
    (h : SyncedActionOk cfg a p x .toListen) :
    phase a p = .synReceived ∧ passiveOpen p = true := by
  unfold SyncedActionOk at h
  have hpr : (phase a p == .synReceived && passiveOpen p) = true := by
    by_contra hnf
    have hbf : (phase a p == .synReceived && passiveOpen p) = false := by
      cases hb : (phase a p == .synReceived && passiveOpen p) <;> simp_all
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, ChallengeOk, ackAction] at h
    split_ifs at h <;> simp at h
  simp only [Bool.and_eq_true, beq_iff_eq] at hpr
  exact hpr

private theorem actionOk_toListen {cfg : LocalConfig} {a : Agreed} {p : List Event} {x : Rx}
    (h : ActionOk cfg a p x) (htl : x.d.action = .toListen) :
    phase a p = .synReceived ∧ passiveOpen p = true := by
  suffices hsync : SyncedActionOk cfg a p x .toListen from syncedActionOk_toListen hsync
  unfold ActionOk at h
  by_cases hre : (phase a p != .start && x.seg.header.flags.rst && !rstEchoAccepted cfg a p x) = true
  · simp only [hre, ↓reduceIte, htl] at h; cases h
  · simp only [hre, Bool.false_eq_true, ↓reduceIte] at h
    cases hph : phase a p with
    | start => simp only [hph, htl] at h; split_ifs at h
    | synSent =>
      simp only [hph, htl] at h
      split_ifs at h; simp at h
    | synReceived | synchronized =>
      simp only [hph] at h
      rcases h with ⟨_, _, _, htw⟩ | hrest
      · rcases htw with ⟨_, _, _, hr⟩ | ⟨_, hr⟩
        · simp [twReopenOk, htl] at hr
        · split_ifs at hr <;> simp [twReopenOk, htl] at hr
      · rw [htl] at hrest
        split_ifs at hrest <;>
          first
          | exact hrest
          | (simp at hrest; done)
          | (rcases hrest with hr | ⟨_, _, _, _, hc⟩ | ⟨_, _, _, hs⟩;
             · simp at hr
             · unfold ChallengeOk at hc; simp at hc
             · exact hs)

private theorem actionOk_reopen_facts {cfg : LocalConfig} {a : Agreed} {p : List Event} {x : Rx}
    (h : ActionOk cfg a p x) (hre : x.d.action = .reopen) :
    timeWait a p = true ∧ (peerSyn p).isSome = true ∧
    x.seg.isInitialSyn = true ∧ x.seg.header.flags.rst = false := by
  have hnc : ∀ (act : RxAction), ChallengeOk cfg x.d.throttled act → act ≠ .reopen := by
    intro act hc h0; subst h0; unfold ChallengeOk at hc; rcases hc with h1 | ⟨-, -, h1⟩ <;> cases h1
  have hns : ∀ (act : RxAction), SyncedActionOk cfg a p x act → act ≠ .reopen := by
    intro act hs h0; subst h0; dsimp only [SyncedActionOk] at hs
    repeat (first | split at hs
                  | (exact absurd rfl (hnc _ hs))
                  | (rcases hs with hs | hs)
                  | cases hs
                  | (unfold ackAction at hs; split_ifs at hs))
  dsimp only [ActionOk] at h
  split at h
  · rw [hre] at h; cases h
  · cases hph : phase a p with
    | start => rw [hph] at h; dsimp only at h; split_ifs at h <;> (rw [hre] at h; cases h)
    | synSent => rw [hph] at h; dsimp only at h; split_ifs at h <;> simp [hre] at h
    | synReceived | synchronized =>
      have hps : (peerSyn p).isSome = true := by
        unfold phase at hph
        cases hp' : (peerSyn p).isSome with
        | true => rfl
        | false =>
          simp only [hp', established, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hph
          split at hph <;> cases hph
      rw [hph] at h; dsimp only at h
      rcases h with ⟨htw, hinit, hrst, -⟩ | hrest
      · exact ⟨htw, hps, hinit, hrst⟩
      · exfalso
        split at hrest
        · rw [hre] at hrest; cases hrest
        · split at hrest
          · rw [hre] at hrest; cases hrest
          · split at hrest
            · exact hns _ hrest hre
            · split at hrest
              · exact hns _ hrest hre
              · split at hrest
                · exact hns _ hrest hre
                · rcases hrest with h1 | ⟨-, -, -, -, h2⟩ | ⟨-, -, -, h3⟩
                  · split at h1 <;> (rw [hre] at h1; cases h1)
                  · exact hnc _ h2 hre
                  · exact hns _ h3 hre

private theorem startPrefix_passive_of_toListen {Message Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {a : Agreed} {l : List (Ev Message)} {reopened : Bool}
    (hShape : ShapeOk (entries l))
    (hv : ValidTraceUntimed cfgOf secret net tolPpm a (proj (entries l)))
    (hSynReq : SynRequiresOpenOk a (entries l) reopened)
    (hnreop : reopened = false)
    (hlast_tl : (∃ x_last, (proj (entries l)).getLast? = some (.received x_last) ∧ x_last.d.action = .toListen) ∨
      (∃ t0, (proj (entries l)).getLast? = some (.closed t0 .toListenTimeout))) :
    let n0 := ((List.range (l.length + 1)).filter fun n =>
      phase a (proj (entries (l.take n))) == .start).getLast?.getD 0
    phase a (proj (entries (l.take n0))) = .start ∧
    activeOpen (l.take n0) = false ∧
    ended (proj (entries (l.take n0))) = false := by
  set p := proj (entries l)
  have hne_p : p ≠ [] := by
    intro h0
    rcases hlast_tl with ⟨_, hx, _⟩ | ⟨_, ht⟩
    · rw [h0] at hx; cases hx
    · rw [h0] at ht; cases ht
  obtain ⟨init_p, last_p, hsp_p⟩ := (List.eq_nil_or_concat p).resolve_left hne_p
  rw [List.concat_eq_append] at hsp_p
  have hlast_is : p.getLast? = some last_p := by rw [hsp_p]; simp
  have ⟨hinit_ne, hph_sr, hpass_init, hlast_nsent⟩ :
      ended init_p = false ∧ phase a init_p = .synReceived ∧ passiveOpen init_p = true ∧
      (∀ s0, last_p ≠ .sent s0) := by
    rcases hlast_tl with ⟨x_last, hx_last, hact_tl⟩ | ⟨t0, ht0⟩
    · have hlast_eq : last_p = .received x_last := Option.some.inj (hlast_is.symm.trans hx_last)
      subst hlast_eq
      have hev_last := hv.2.2.2.2.2.2.2.2.2.2 (init_p, .received x_last)
        (by rw [hsp_p, Uniq.withPrefix_snoc]; simp)
      have hact_last := hev_last.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hsp_ok : phase a init_p = .synReceived ∧ passiveOpen init_p = true := by
        by_cases hdisc : (discardsSyn x_last.arrival || (x_last.seg.header.flags.syn && net.localGroup)) = true
        · simp only [hdisc, ↓reduceIte, hact_tl] at hact_last; cases hact_last
        · simp only [hdisc, Bool.false_eq_true, ↓reduceIte] at hact_last
          exact actionOk_toListen hact_last hact_tl
      exact ⟨hev_last.2.1, hsp_ok.1, hsp_ok.2, fun _ h => by cases h⟩
    · have hlast_eq : last_p = .closed t0 .toListenTimeout := Option.some.inj (hlast_is.symm.trans ht0)
      subst hlast_eq
      have hev_last := hv.2.2.2.2.2.2.2.2.2.2 (init_p, .closed t0 .toListenTimeout)
        (by rw [hsp_p, Uniq.withPrefix_snoc]; simp)
      exact ⟨hev_last.2.1, hev_last.2.2.2.2.2.2.1, hev_last.2.2.2.2.2.2.2, fun _ h => by cases h⟩
  have hps_init_some : (peerSyn init_p).isSome = true := by
    unfold phase at hph_sr
    cases hps : (peerSyn init_p).isSome with
    | true => rfl
    | false => simp [hps, established] at hph_sr; split at hph_sr <;> cases hph_sr
  have hph_p_ne : phase a p ≠ .start := by
    have hps_p : (peerSyn p).isSome = true := by
      rw [hsp_p]; exact Uniq.peerSyn_isSome_mono init_p _ hps_init_some
    unfold phase; rw [hps_p]; split <;> simp
  set filt := (List.range (l.length + 1)).filter fun n =>
    phase a (proj (entries (l.take n))) == .start
  set n0 := filt.getLast?.getD 0
  have h0m : 0 ∈ filt := by
    rw [List.mem_filter]
    exact ⟨List.mem_range.mpr (Nat.succ_pos _), by
      simp [phase, established, peerSyn, rxs, ourSyns, txs, ourFinSeq, entries, proj]⟩
  have hn0_phase : phase a (proj (entries (l.take n0))) = .start := by
    rcases hgl : filt.getLast? with _ | m
    · exact absurd (List.getLast?_eq_none_iff.mp hgl) (List.ne_nil_of_mem h0m)
    · have hm := (List.mem_filter.mp (List.mem_of_getLast? hgl)).2
      have hn0_eq : n0 = m := by simp [n0, hgl]
      rw [hn0_eq]; exact eq_of_beq hm
  have hn0_lt : n0 < l.length := by
    have hle : n0 ≤ l.length := by
      rcases hgl : filt.getLast? with _ | m
      · exact absurd (List.getLast?_eq_none_iff.mp hgl) (List.ne_nil_of_mem h0m)
      · have hm := List.mem_range.mp (List.mem_filter.mp (List.mem_of_getLast? hgl)).1
        have hn0_eq : n0 = m := by simp [n0, hgl]
        omega
    by_contra hge
    have heq : n0 = l.length := by omega
    rw [heq, List.take_length] at hn0_phase
    exact hph_p_ne hn0_phase
  have hn0_max : phase a (proj (entries (l.take (n0 + 1)))) ≠ .start := by
    intro hst1
    have hmem1 : n0 + 1 ∈ filt := by
      rw [List.mem_filter]; exact ⟨List.mem_range.mpr (by omega), by simp [hst1]⟩
    have hle_last : ∀ (xs : List Nat), xs.Pairwise (· < ·) →
        ∀ x ∈ xs, ∀ m, xs.getLast? = some m → x ≤ m := by
      intro xs hpw
      induction xs with
      | nil => intro _ hx; cases hx
      | cons u v ihv =>
        intro x hx m hm
        cases v with
        | nil =>
          simp only [List.mem_singleton] at hx
          simp only [List.getLast?_singleton, Option.some.injEq] at hm
          omega
        | cons v0 vr =>
          simp only [List.getLast?_cons_cons] at hm
          rcases List.mem_cons.mp hx with rfl | hxv
          · have hlt := (List.pairwise_cons.mp hpw).1 m (List.mem_of_getLast? hm); omega
          · exact ihv (List.pairwise_cons.mp hpw).2 x hxv m hm
    have hpw_f : filt.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
    rcases hgl : filt.getLast? with _ | m
    · exact absurd (List.getLast?_eq_none_iff.mp hgl) (List.ne_nil_of_mem h0m)
    · have hn0_eq : n0 = m := by simp [n0, hgl]
      have := hle_last filt hpw_f (n0 + 1) hmem1 m hgl; omega
  have hn0_ne : ended (proj (entries (l.take n0))) = false := by
    have hpref : p = proj (entries (l.take n0)) ++ proj (entries (l.drop n0)) := by
      dsimp only [p]
      conv_lhs => rw [← List.take_append_drop n0 l, entries_append]
      simp [proj, List.filterMap_append]
    have hdrop_ne : proj (entries (l.drop n0)) ≠ [] := by
      intro h0; rw [h0, List.append_nil] at hpref
      rw [hpref] at hph_p_ne; exact hph_p_ne hn0_phase
    have hlen_lt : (proj (entries (l.take n0))).length < p.length := by
      rw [hpref, List.length_append]; have := List.length_pos_iff.mpr hdrop_ne; omega
    have hlen_le : (proj (entries (l.take n0))).length ≤ init_p.length := by
      rw [hsp_p, List.length_append, List.length_singleton] at hlen_lt; omega
    have htake_eq : init_p = proj (entries (l.take n0)) ++
        init_p.drop (proj (entries (l.take n0))).length := by
      have h1 : p.take (proj (entries (l.take n0))).length = proj (entries (l.take n0)) := by
        rw [hpref, List.take_left]
      rw [hsp_p, List.take_append_of_le_length hlen_le] at h1
      conv_lhs => rw [← List.take_append_drop (proj (entries (l.take n0))).length init_p, h1]
    rw [htake_eq] at hinit_ne
    exact ended_prefix_false _ _ hinit_ne
  have hev0 : l[n0]? = some l[n0] := List.getElem?_eq_getElem hn0_lt
  have htk1 : l.take (n0 + 1) = l.take n0 ++ [l[n0]] := by
    rw [List.take_add_one, hev0, Option.toList_some]
  have hps0 : peerSyn (proj (entries (l.take n0))) = none := by
    unfold phase at hn0_phase
    cases hps : (peerSyn (proj (entries (l.take n0)))).isSome with
    | false => exact Option.isNone_iff_eq_none.mp (by simpa using hps)
    | true => rw [hps] at hn0_phase; split at hn0_phase <;> simp at hn0_phase
  have hos0 : ourSyns (proj (entries (l.take n0))) = [] := by
    unfold phase at hn0_phase
    have hps : (peerSyn (proj (entries (l.take n0)))).isSome = false := by rw [hps0]; rfl
    simp only [hps, established, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hn0_phase
    cases ho : (ourSyns (proj (entries (l.take n0)))).isEmpty with
    | true => exact List.isEmpty_iff.mp ho
    | false => rw [ho] at hn0_phase; simp at hn0_phase
  have hlist_n0 : listening (entries (l.take n0)) = true := by
    have hph_unch : ∀ e_ev : Event,
        (match e_ev with | .sent s => s.seg.header.flags.syn = false | .received r => !(r.seg.isSyn && r.d.action == .process) = true | _ => True) →
        phase a (proj (entries (l.take n0)) ++ [e_ev]) = .start := by
      intro e_ev hch
      have hps' : peerSyn (proj (entries (l.take n0)) ++ [e_ev]) = none := by
        cases e_ev with
        | received r =>
          have hrf : (r.seg.isSyn && r.d.action == .process) = false := by
            dsimp only at hch
            cases hb : (r.seg.isSyn && r.d.action == .process)
            · rfl
            · rw [hb] at hch; simp at hch
          unfold peerSyn rxs at hps0 ⊢
          rw [List.filterMap_append, List.find?_append, hps0]
          simp [Event.rx?, hrf]
        | _ =>
          unfold peerSyn rxs at hps0 ⊢
          rw [List.filterMap_append, List.find?_append, hps0]
          simp [Event.rx?]
      have hos' : ourSyns (proj (entries (l.take n0)) ++ [e_ev]) = [] := by
        cases e_ev with
        | sent s =>
          unfold ourSyns txs at hos0 ⊢
          rw [List.filterMap_append, List.map_append, List.filter_append, hos0]
          simp [Event.tx?, Segment.isSyn, hch]
        | _ =>
          unfold ourSyns txs at hos0 ⊢
          rw [List.filterMap_append, List.map_append, List.filter_append, hos0]
          simp [Event.tx?]
      simp [phase, established, hps', hos']
    generalize l[n0] = ev0 at htk1
    cases ev0 with
    | dropped _ _ _ =>
      rw [htk1, entries_append, show entries [.dropped _ _ _] = [] from rfl, List.append_nil] at hn0_max
      exact absurd hn0_phase hn0_max
    | reset t0 s0 e0 =>
      rw [htk1, entries_append, show entries [.reset t0 s0 e0] = [.optionReset t0 s0.bytes e0] from rfl] at hn0_max
      simp only [proj, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
        Entry.event?, List.append_nil] at hn0_max
      exact absurd hn0_phase hn0_max
    | entry ent =>
      cases ent with
      | received r0 m0 =>
        rw [htk1, entries_append, show entries [.entry (.received r0 m0)] = [.received r0 m0] from rfl,
          proj, List.filterMap_append] at hn0_max
        have hproc0 : r0.d.action = .process := by
          by_contra hnp
          have hrf : !(r0.seg.isSyn && r0.d.action == .process) = true := by
            cases ha0 : r0.d.action <;> simp_all
          exact absurd (hph_unch (.received r0) hrf) hn0_max
        have hpref : (entries (l.take n0), Entry.received r0 m0) ∈ prefixes (entries l) := by
          have hsp_l : entries l = entries (l.take n0) ++ [Entry.received r0 m0] ++ entries (l.drop (n0 + 1)) := by
            conv_lhs => rw [← List.take_append_drop (n0 + 1) l, htk1, entries_append, entries_append]
            rfl
          rw [hsp_l]
          exact mem_prefixes_split _ _ _
        have hsynreq := hSynReq _ hpref
        dsimp only at hsynreq
        rcases hsynreq hn0_phase hproc0 with hl | ⟨hre, _⟩
        · exact hl
        · rw [hnreop] at hre; cases hre
      | sent s0 m0 =>
        rw [htk1, entries_append, show entries [.entry (.sent s0 m0)] = [.sent s0 m0] from rfl,
          proj, List.filterMap_append] at hn0_max
        have hsyn0 : s0.seg.header.flags.syn = true := by
          cases hs : s0.seg.header.flags.syn with
          | true => rfl
          | false => exact absurd (hph_unch (.sent s0) hs) hn0_max
        have hpref_p : p = proj (entries (l.take n0)) ++ [.sent s0] ++ proj (entries (l.drop (n0 + 1))) := by
          dsimp only [p]
          conv_lhs => rw [← List.take_append_drop (n0 + 1) l, htk1, entries_append, entries_append]
          simp [entries, proj, List.filterMap_append, Entry.event?]
        have hwp_s0 : (proj (entries (l.take n0)), Event.sent s0) ∈ withPrefix p := by
          have hget : p[(proj (entries (l.take n0))).length]? = some (.sent s0) := by
            rw [hpref_p, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
          have h2 := Uniq.mem_withPrefix_of_getElem? p hget
          rw [show p.take (proj (entries (l.take n0))).length = proj (entries (l.take n0)) from by
            rw [hpref_p, List.append_assoc, List.take_left]] at h2
          exact h2
        have hev_s0 := hv.2.2.2.2.2.2.2.2.2.2 _ hwp_s0
        have hsr_s0 := hev_s0.2.2.2.2.2.2.2.1
        have hinit_s0 : s0.seg.isInitialSyn = true := by
          have hack0 : s0.seg.header.flags.ack = false := by
            cases ha : s0.seg.header.flags.ack with
            | false => rfl
            | true =>
              have hps_some := (hsr_s0.2.2.2.2.2.1 hsyn0 ha).1
              rw [hps0] at hps_some; cases hps_some
          unfold Segment.isInitialSyn; simp [hsyn0, hack0]
        have hs0_mem : Event.sent s0 ∈ init_p := by
          have hm : Event.sent s0 ∈ p := by rw [hpref_p]; simp
          rw [hsp_p, List.mem_append, List.mem_singleton] at hm
          rcases hm with h | h
          · exact h
          · exact absurd h.symm (hlast_nsent s0)
        have hs0_in_init : s0.seg ∈ ourSyns init_p := by
          unfold ourSyns txs; rw [List.mem_filter]
          exact ⟨List.mem_map.mpr ⟨s0, List.mem_filterMap.mpr ⟨.sent s0, hs0_mem, rfl⟩, rfl⟩, hsyn0⟩
        unfold passiveOpen at hpass_init
        simp only [Bool.not_eq_true', List.any_eq_false] at hpass_init
        have := hpass_init s0.seg hs0_in_init
        rw [hinit_s0] at this; exact False.elim (this rfl)
      | wire w =>
        have hw_mem : Entry.wire w ∈ entries l := by
          have hsp_l : entries l = entries (l.take n0) ++ [Entry.wire w] ++ entries (l.drop (n0 + 1)) := by
            conv_lhs => rw [← List.take_append_drop (n0 + 1) l, htk1, entries_append, entries_append]
            rfl
          rw [hsp_l]; simp
        cases w with
        | sent _ => exact False.elim (hShape _ hw_mem)
        | received _ => exact False.elim (hShape _ hw_mem)
        | _ =>
          rw [htk1, entries_append, show entries [.entry (.wire _)] = [.wire _] from rfl,
            proj, List.filterMap_append] at hn0_max
          exact absurd (hph_unch _ trivial) hn0_max
      | user _ u =>
        cases u with
        | close =>
          rw [htk1, entries_append, show entries [.entry (.user _ .close)] = [.user _ .close] from rfl,
            proj, List.filterMap_append] at hn0_max
          exact absurd (hph_unch (.closeRequested _) trivial) hn0_max
        | _ =>
          rw [htk1, entries_append, show entries [.entry (.user _ _)] = [.user _ _] from rfl] at hn0_max
          simp only [proj, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
            Entry.event?, List.append_nil] at hn0_max
          exact absurd hn0_phase hn0_max
      | _ =>
        rw [htk1, entries_append, show entries [.entry _] = [_] from rfl] at hn0_max
        simp only [proj, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
          Entry.event?, List.append_nil] at hn0_max
        exact absurd hn0_phase hn0_max
  exact ⟨hn0_phase, activeOpen_false_of_listening _ hlist_n0, hn0_ne⟩

private theorem hardPassive_startPrefix {Message Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {a : Agreed} {l : List (Ev Message)} {reopened : Bool}
    (valid : ValidTraceUntimed cfgOf secret net tolPpm a (proj (entries l)))
    (calls : UserCallsStateOk a (entries l) reopened)
    {k t : Nat} (hard : l[k]? = some (.entry (.wire (.closed t (.hardIcmp true)))))
    (passive : openedPassively (entries (l.take k)) = true) :
    let n := ((List.range (l.length + 1)).filter fun n =>
      phase a (proj (entries (l.take n))) == .start).getLast?.getD 0
    phase a (proj (entries (l.take n))) = .start ∧
    activeOpen (l.take n) = false ∧ ended (proj (entries (l.take n))) = false := by
  let pr := proj (entries (l.take k))
  let finish := Event.closed t (.hardIcmp true)
  have atClose : proj (entries (l.take (k + 1))) = pr ++ [finish] := by
    rw [List.take_add_one, hard, Option.toList_some, entries_append, Uniq.proj_append]
    rfl
  have decomp {j i : Nat} (hle : j ≤ i) :
      proj (entries (l.take i)) =
        proj (entries (l.take j)) ++ proj (entries ((l.take i).drop j)) := by
    conv_lhs => rw [← List.take_append_drop j (l.take i), List.take_take, Nat.min_eq_left hle,
      entries_append, Uniq.proj_append]
  have splitTrace : proj (entries l) = pr ++ [finish] ++ proj (entries (l.drop (k + 1))) := by
    conv_lhs => rw [← List.take_append_drop (k + 1) l, entries_append, Uniq.proj_append, atClose]
  have eventOk := valid.2.2.2.2.2.2.2.2.2.2 (pr, finish) (by
    have indexed : (proj (entries l))[pr.length]? = some finish := by
      rw [splitTrace, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    have witness := Uniq.mem_withPrefix_of_getElem? (proj (entries l)) indexed
    rw [splitTrace, List.append_assoc]
    simpa only [splitTrace, List.append_assoc, List.take_left] using witness)
  have prevNotEnded : ended pr = false := eventOk.2.1
  have prevPhase : phase a pr = .synSent ∨ phase a pr = .synReceived :=
    eventOk.2.2.2.2.2.2
  have noStart (tail : List Event) : phase a (pr ++ tail) ≠ .start := by
    by_cases hp : (peerSyn pr).isSome = true
    · have keep := Uniq.peerSyn_isSome_mono pr tail hp
      unfold phase
      rw [keep]
      split <;> simp
    · have hps : (peerSyn pr).isSome = false := Bool.eq_false_iff.mpr hp
      have hs : (ourSyns pr).isEmpty = false := by
        cases h : (ourSyns pr).isEmpty
        · rfl
        · have other : phase a pr ≠ .synSent ∧ phase a pr ≠ .synReceived := by
            simp only [phase, hps, Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte, h]
            split <;> simp
          exact (prevPhase.elim other.1 other.2).elim
      have keep : (ourSyns (pr ++ tail)).isEmpty = false := by
        have joined : ourSyns (pr ++ tail) = ourSyns pr ++ ourSyns tail := by
          simp [ourSyns, txs, List.filterMap_append]
        have nonempty : ourSyns pr ≠ [] := by simpa using hs
        simp [joined, nonempty]
      simp only [phase, keep, Bool.false_eq_true, ↓reduceIte]
      split
      · simp
      · split <;> simp
  let filt := (List.range (l.length + 1)).filter fun n =>
    phase a (proj (entries (l.take n))) == .start
  let n := filt.getLast?.getD 0
  have hstart : phase a (proj (entries (l.take n))) = .start := by
    cases hl : filt.getLast? with
    | none =>
      have hzero : 0 ∈ filt := by simp [filt, entries, proj, phase, established, peerSyn, ourSyns, rxs, txs, ourFinSeq]
      exact (List.ne_nil_of_mem hzero (List.getLast?_eq_none_iff.mp hl)).elim
    | some m =>
      have hm := (List.mem_filter.mp (List.mem_of_getLast? hl)).2
      simpa only [n, hl, Option.getD_some] using (eq_of_beq hm)
  have hk : n ≤ k := by
    by_contra! hkn
    have hmore := decomp (Nat.succ_le_of_lt hkn)
    rw [atClose, List.append_assoc] at hmore
    rw [hmore] at hstart
    exact noStart _ hstart
  refine ⟨hstart, activeOpen_prefix_false calls (activeOpen_false_of_passive _ passive) prevNotEnded hk, ?_⟩
  have hpre := decomp hk
  change ended (proj (entries (l.take k))) = false at prevNotEnded
  rw [hpre] at prevNotEnded
  exact ended_prefix_false _ _ prevNotEnded

/-- Every `.sent` and `.received` entry in `entries c.log` of any incarnation
`c ∈ cs nm` in a `HostReads` has its ports and `localAddress` matching `c.pair`. -/
theorem hostReads_entries_ports_localAddr
    {L : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs) {nm : Nat} (hnm : nm ∈ names L) :
    ∀ c ∈ cs nm,
      (∀ x m, Entry.sent x m ∈ entries c.log →
        x.seg.header.srcPort = c.pair.localSocket.port ∧
        x.seg.header.dstPort = c.pair.remoteSocket.port ∧
        m.localAddress = c.pair.localSocket.address) ∧
      (∀ x m, Entry.received x m ∈ entries c.log →
        x.seg.header.dstPort = c.pair.localSocket.port ∧
        x.seg.header.srcPort = c.pair.remoteSocket.port ∧
        m.localAddress = c.pair.localSocket.address) := by
  have hRec := hR.1 nm hnm
  obtain ⟨⟨c0, r0, hcs, hfresh0, hcar0⟩, hL, hP, hRe, -, hfl, -, htag, hOkAll⟩ := hRec
  -- Helper: map index `k` in `subLog nm L` back to its index `i` in `L` with
  -- `(subLog nm (L.take i)).length = k` and `L[i]? = some (.conn nm x)`.
  have hsub_to_L : ∀ (K : List (HostEv Message)) (k : Nat) (x : Tagged Message),
      (subLog nm K)[k]? = some x →
      ∃ i < K.length, K[i]? = some (HostEv.conn nm x) ∧ (subLog nm (K.take i)).length = k := by
    intro K
    induction K with
    | nil => intro _ _ h; simp [subLog] at h
    | cons e rest ih =>
      intro k x hk
      cases e with
      | conn m y =>
        by_cases hm : m = nm
        · subst hm
          simp only [subLog, ↓reduceIte] at hk
          cases k with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
            subst hk
            exact ⟨0, Nat.succ_pos _, rfl, rfl⟩
          | succ k' =>
            simp only [List.getElem?_cons_succ] at hk
            obtain ⟨i, hilt, hi, hlen⟩ := ih k' x hk
            refine ⟨i + 1, Nat.succ_lt_succ hilt, hi, ?_⟩
            simp [subLog, hlen]
        · simp only [subLog, hm, ↓reduceIte] at hk
          obtain ⟨i, hilt, hi, hlen⟩ := ih k x hk
          refine ⟨i + 1, Nat.succ_lt_succ hilt, hi, ?_⟩
          simp [subLog, hm, hlen]
      | _ =>
        simp only [subLog] at hk
        obtain ⟨i, hilt, hi, hlen⟩ := ih k x hk
        refine ⟨i + 1, Nat.succ_lt_succ hilt, hi, ?_⟩
        simp [subLog, hlen]
  have ownAt : ∀ (before : List (Inc Message)) (a : Inc Message) (after : List (Inc Message)),
      cs nm = before ++ a :: after →
      ∀ j e, a.own[j]? = some e →
      ∃ i x, L[i]? = some (.conn nm x) ∧ x.ev = e ∧ TagOk a.pair x ∧
        current (cs nm) (subLog nm (L.take i)).length = some (a, a.carried ++ a.own.take j) := by
    intro pre_xs a post_xs hsp j e hj
    have hjlt := (List.getElem?_eq_some_iff.mp hj).1
    let k := total pre_xs + j
    have hflat_k : ((cs nm).map fun d => d.own).flatten[k]? = some e := by
      rw [hsp, List.map_append, List.map_cons, List.flatten_append, List.flatten_cons]
      have hlen_pre : ((pre_xs.map fun d => d.own).flatten).length = total pre_xs := rfl
      rw [List.getElem?_append_right (by omega), hlen_pre, Nat.add_sub_cancel_left,
        List.getElem?_append_left hjlt]
      exact hj
    rw [← hfl] at hflat_k
    rcases htk : (subLog nm L)[k]? with _ | x
    · rw [List.getElem?_map, htk] at hflat_k; cases hflat_k
    · rw [List.getElem?_map, htk] at hflat_k
      simp only [Option.map_some, Option.some.injEq] at hflat_k
      obtain ⟨d, hd_at, hxt⟩ := htag k x htk
      have hat_a : incAt (cs nm) k = some a := by
        rw [hsp, incAt_append]
        have hnot : ¬ k < total pre_xs := by omega
        simp only [hnot, ↓reduceIte, k, Nat.add_sub_cancel_left, incAt, hjlt]
      rw [hat_a] at hd_at; cases hd_at
      obtain ⟨i, _, hiL, hlen_i⟩ := hsub_to_L L k x htk
      have hcur : current (cs nm) (subLog nm (L.take i)).length = some (a, a.carried ++ a.own.take j) := by
        rw [hlen_i, hsp]
        have hgo_c : ∀ (ps : List (Inc Message)) (n : Nat),
            current (ps ++ a :: post_xs) (total ps + n) = current (a :: post_xs) n := by
          intro ps n
          induction ps with
          | nil => simp [total]
          | cons u v ihv =>
            rw [List.cons_append, total_cons, current_cons_ne (by simp)]
            have hnot : ¬ u.own.length + total v + n < u.own.length := by omega
            simp only [hnot, ↓reduceIte, show u.own.length + total v + n - u.own.length = total v + n by omega]
            exact ihv
        rw [hgo_c pre_xs j]
        cases post_xs with
        | nil => rfl
        | cons _ _ => simp [current, hjlt]
      exact ⟨i, x, hiL, hflat_k, hxt, hcur⟩
  -- Helper: any `.entry (.received r m)` in `a.own` with `a ∈ cs nm` cannot have
  -- `phase a.agreed (proj (entries (a.carried ++ a.own.take j))) = .start`, `activeOpen = false`,
  -- AND `r.d.action ≠ .process`!
  have hown_rx_start_proc : ∀ (pre_xs : List (Inc Message)) (a : Inc Message) (post_xs : List (Inc Message)),
      cs nm = pre_xs ++ a :: post_xs →
      ∀ j r m, a.own[j]? = some (.entry (.received r m)) →
        phase a.agreed (proj (entries (a.carried ++ a.own.take j))) = .start →
        activeOpen (a.carried ++ a.own.take j) = false →
        r.d.action = .process := by
    intro pre_xs a post_xs hsp j r m hj hph hnao
    obtain ⟨i, x, hiL, hev, hxt, hcur⟩ :=
      ownAt pre_xs a post_xs hsp j (.entry (.received r m)) hj
    have hpair : x.pair = some a.pair := hxt.2.1 (by simp [hev, Ev.addressed])
    have hevok := hR.2.1 i _ hiL
    simp only [EvOk, hev, hpair] at hevok
    obtain ⟨w, -, hholds, hlist⟩ := hevok
    cases w with
    | tcb p =>
      simp only [Holds, recordAt, stateOf, hcur] at hholds
      split at hholds
      · cases hholds
      · simp only [hph, beq_self_eq_true, ↓reduceIte] at hholds
        by_cases hl : listens (a.carried ++ List.take j a.own) = true
        · simp only [hl, ↓reduceIte] at hholds
          cases haw : awaitsAt nm (L.take i) <;> simp [haw] at hholds
        · simp [hl, hnao] at hholds
    | listen l => exact (hlist l rfl).1
    | closed _ => cases hholds
    | ignored => cases hholds
  have passiveHardAt : ∀ (before : List (Inc Message)) (a : Inc Message) (after : List (Inc Message)),
      cs nm = before ++ a :: after →
      ended (proj (entries a.carried)) = false →
      ∀ t, Event.closed t (.hardIcmp true) ∈ a.proto →
      ∃ k, a.log[k]? = some (.entry (.wire (.closed t (.hardIcmp true)))) ∧
        openedPassively (entries (a.log.take k)) = true := by
    intro before a after ordered carried t hard
    let finish := Event.closed t (.hardIcmp true)
    have atEntry : Entry.wire finish ∈ entries a.log := by
      obtain ⟨ev, mem, witness⟩ := List.mem_filterMap.mp hard
      cases ev with
      | wire w =>
        have eq : w = finish := Option.some.inj witness
        subst w
        exact mem
      | user _ c => cases c <;> cases witness
      | _ => cases witness
    have fromEntries : ∀ es : List (Ev Message),
        Entry.wire finish ∈ entries es → Ev.entry (.wire finish) ∈ es := by
      intro es
      induction es with
      | nil => intro impossible; cases impossible
      | cons ev tail ih =>
        cases ev <;> simp [entries]
        · intro he
          rcases he with he | he
          · exact Or.inl he
          · exact Or.inr (ih he)
        · exact ih
        · exact ih
    have owned : Ev.entry (Entry.wire finish) ∈ a.own := by
      have recorded := fromEntries _ atEntry
      unfold Conn.log at recorded
      rcases List.mem_append.mp recorded with fromCarried | fromOwn
      · have inEntries : Entry.wire finish ∈ entries a.carried :=
          entries_mem_mono (left := [Ev.entry (.wire finish)]) (fun e he => by
            simp only [List.mem_singleton] at he
            subst e
            exact fromCarried) (by simp [entries])
        have inProj : finish ∈ proj (entries a.carried) := List.mem_filterMap.mpr ⟨_, inEntries, rfl⟩
        obtain ⟨pre, post, equation⟩ := List.append_of_mem inProj
        rw [equation, show finish :: post = [finish] ++ post from rfl, ← List.append_assoc] at carried
        have endedBefore := ended_prefix_false _ _ carried
        rw [Uniq.ended_snoc] at endedBefore
        simp [finish] at endedBefore
      · exact fromOwn
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp owned
    obtain ⟨i, x, hi, shape, _, hcur⟩ := ownAt before a after ordered j _ hj
    have evidence := hR.2.1 i _ hi
    simp only [EvOk, shape, finish] at evidence
    obtain ⟨_, _, c, evs, _, _, read, _, _, _, _, _, passive, _⟩ := evidence
    rw [hcur] at read
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj read)
    let k := a.carried.length + j
    have atClose : a.log[k]? = some (.entry (.wire finish)) := by
      unfold Conn.log
      rw [List.getElem?_append_right (by dsimp [k]; omega), Nat.add_sub_cancel_left]
      exact hj
    have beforeClose : a.log.take k = a.carried ++ a.own.take j := by
      unfold Conn.log
      rw [List.take_append, List.take_of_length_le (by dsimp [k]; omega), Nat.add_sub_cancel_left]
    exact ⟨k, atClose, beforeClose.symm ▸ passive⟩
  -- First, for every `c ∈ cs nm`, every `ev ∈ c.own` satisfies `TagOk c.pair` (in particular `Ev.ends`).
  have hown_ends : ∀ c ∈ cs nm, ∀ ev ∈ c.own,
      ∀ lp rp la, ev.ends = some (lp, rp, la) →
        lp = c.pair.localSocket.port ∧ rp = c.pair.remoteSocket.port ∧ la = c.pair.localSocket.address := by
    intro c hc ev hev lp rp la hends
    have hidx : ∀ (ys : List (Inc Message)), c ∈ ys → ev ∈ c.own →
        ∃ k, ((ys.map fun d => d.own).flatten)[k]? = some ev ∧ incAt ys k = some c := by
      intro ys
      induction ys with
      | nil => intro h; cases h
      | cons a rest ih =>
        intro hmem hev'
        rcases List.mem_cons.mp hmem with rfl | hr
        · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hev'
          have hjlt := (List.getElem?_eq_some_iff.mp hj).1
          refine ⟨j, ?_, by simp [incAt, hjlt]⟩
          simp only [List.map_cons, List.flatten_cons]
          rw [List.getElem?_append_left hjlt]; exact hj
        · obtain ⟨k, hk, hat⟩ := ih hr hev'
          refine ⟨a.own.length + k, ?_, ?_⟩
          · simp only [List.map_cons, List.flatten_cons]
            rw [List.getElem?_append_right (Nat.le_add_right _ _)]
            simpa using hk
          · simp only [incAt]
            have hnot : ¬ a.own.length + k < a.own.length := by omega
            simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left]
            exact hat
    obtain ⟨k, hk_flat, hat⟩ := hidx (cs nm) hc hev
    rw [← hfl] at hk_flat
    rcases htk : (subLog nm L)[k]? with _ | x
    · rw [List.getElem?_map, htk] at hk_flat; cases hk_flat
    · rw [List.getElem?_map, htk] at hk_flat
      simp only [Option.map_some, Option.some.injEq] at hk_flat
      obtain ⟨d, hd_at, hxt⟩ := htag k x htk
      rw [hat] at hd_at; cases hd_at
      rw [← hk_flat] at hends
      exact hxt.2.2.1 lp rp la hends
  have hown_ok : ∀ c ∈ cs nm,
      (∀ x m, Entry.sent x m ∈ entries c.own →
        x.seg.header.srcPort = c.pair.localSocket.port ∧
        x.seg.header.dstPort = c.pair.remoteSocket.port ∧
        m.localAddress = c.pair.localSocket.address) ∧
      (∀ x m, Entry.received x m ∈ entries c.own →
        x.seg.header.dstPort = c.pair.localSocket.port ∧
        x.seg.header.srcPort = c.pair.remoteSocket.port ∧
        m.localAddress = c.pair.localSocket.address) := by
    intro c hc
    have hmem_ev : ∀ (es : List (Ev Message)) (ent : Entry Message),
        ent ∈ entries es →
        (∀ x m, ent = .sent x m → Ev.entry ent ∈ es) ∧
        (∀ x m, ent = .received x m → Ev.entry ent ∈ es) := by
      intro es ent
      induction es with
      | nil => intro h; cases h
      | cons a r ih =>
        intro h
        cases a with
        | entry e0 =>
          simp only [entries, List.mem_cons] at h
          rcases h with rfl | hr
          · exact ⟨fun _ _ _ => List.mem_cons_self, fun _ _ _ => List.mem_cons_self⟩
          · exact ⟨fun x m hm => List.mem_cons_of_mem _ ((ih hr).1 x m hm),
              fun x m hm => List.mem_cons_of_mem _ ((ih hr).2 x m hm)⟩
        | dropped _ _ _ =>
          exact ⟨fun x m hm => List.mem_cons_of_mem _ ((ih h).1 x m hm),
            fun x m hm => List.mem_cons_of_mem _ ((ih h).2 x m hm)⟩
        | reset _ _ _ =>
          simp only [entries, List.mem_cons] at h
          rcases h with rfl | hr
          · exact ⟨fun _ _ h0 => (by cases h0), fun _ _ h0 => (by cases h0)⟩
          · exact ⟨fun x m hm => List.mem_cons_of_mem _ ((ih hr).1 x m hm),
              fun x m hm => List.mem_cons_of_mem _ ((ih hr).2 x m hm)⟩
    refine ⟨fun x m hm => ?_, fun x m hm => ?_⟩
    · have hev := (hmem_ev c.own (.sent x m) hm).1 x m rfl
      exact hown_ends c hc _ hev _ _ _ rfl
    · have hev := (hmem_ev c.own (.received x m) hm).2 x m rfl
      exact hown_ends c hc _ hev _ _ _ rfl
  -- Induct along `cs nm`, maintaining matching ports/localAddress AND that any `phase = .start`
  -- prefix of `c.log` contains zero `.sent` and zero `.received` entries!
  have hgo : ∀ (b? : Option (Inc Message)) (pre_xs ys : List (Inc Message)),
      cs nm = pre_xs ++ ys →
      (∀ b, b? = some b →
        (∀ x m, Entry.sent x m ∈ entries b.log →
          x.seg.header.srcPort = b.pair.localSocket.port ∧
          x.seg.header.dstPort = b.pair.remoteSocket.port ∧
          m.localAddress = b.pair.localSocket.address) ∧
        (∀ x m, Entry.received x m ∈ entries b.log →
          x.seg.header.dstPort = b.pair.localSocket.port ∧
          x.seg.header.srcPort = b.pair.remoteSocket.port ∧
          m.localAddress = b.pair.localSocket.address) ∧
        (∀ k, phase b.agreed (proj (entries (b.log.take k))) = .start →
          activeOpen (b.log.take k) = false →
          ended (proj (entries (b.log.take k))) = false →
          (∀ x m, Entry.sent x m ∉ entries (b.log.take k)) ∧
          (∀ x m, Entry.received x m ∉ entries (b.log.take k))) ∧
        (∀ a r, ys = a :: r → a.start = .reopened →
          a.pair = b.pair ∧
          (peerSyn (proj (entries b.log.dropLast))).isSome = true ∧
          (ourFinSeq (proj (entries b.log.dropLast))).isSome = true ∧
          ended (proj (entries b.log.dropLast)) = false)) →
      Linked (b?.map Inc.toConn) (ys.map Inc.toConn) →
      PairsLinked ys →
      IncReopens cfgOf secret tolPpm ys →
      (∀ a r, ys = a :: r →
        (∀ x m, Entry.sent x m ∈ entries a.carried →
          x.seg.header.srcPort = a.pair.localSocket.port ∧
          x.seg.header.dstPort = a.pair.remoteSocket.port ∧
          m.localAddress = a.pair.localSocket.address) ∧
        (∀ x m, Entry.received x m ∈ entries a.carried →
          x.seg.header.dstPort = a.pair.localSocket.port ∧
          x.seg.header.srcPort = a.pair.remoteSocket.port ∧
          m.localAddress = a.pair.localSocket.address) ∧
        (∀ k, phase a.agreed (proj (entries (a.carried.take k))) = .start →
          activeOpen (a.carried.take k) = false →
          ended (proj (entries (a.carried.take k))) = false →
          (∀ x m, Entry.sent x m ∉ entries (a.carried.take k)) ∧
          (∀ x m, Entry.received x m ∉ entries (a.carried.take k))) ∧
        ended (proj (entries a.carried)) = false ∧
        (a.start.isResumed = true →
          (peerSyn (proj (entries a.carried))).isSome = true ∧
          (ourFinSeq (proj (entries a.carried))).isSome = true)) →
      ∀ c ∈ ys,
        (∀ x m, Entry.sent x m ∈ entries c.log →
          x.seg.header.srcPort = c.pair.localSocket.port ∧
          x.seg.header.dstPort = c.pair.remoteSocket.port ∧
          m.localAddress = c.pair.localSocket.address) ∧
        (∀ x m, Entry.received x m ∈ entries c.log →
          x.seg.header.dstPort = c.pair.localSocket.port ∧
          x.seg.header.srcPort = c.pair.remoteSocket.port ∧
          m.localAddress = c.pair.localSocket.address) := by
    intro b? pre_xs ys
    induction ys generalizing b? pre_xs with
    | nil => intro _ _ _ _ _ _ _ hc; cases hc
    | cons a rest ih =>
      intro hsp hb hLy hPy hRey hcar_a
      have ha_mem : a ∈ cs nm := by rw [hsp]; exact List.mem_append_right _ List.mem_cons_self
      have ⟨ha_car1, ha_car2, ha_car_start, ha_car_ended, ha_car_res⟩ := hcar_a a rest rfl
      have ha_own := hown_ok a ha_mem
      have ha_log :
          (∀ x m, Entry.sent x m ∈ entries a.log →
            x.seg.header.srcPort = a.pair.localSocket.port ∧
            x.seg.header.dstPort = a.pair.remoteSocket.port ∧
            m.localAddress = a.pair.localSocket.address) ∧
          (∀ x m, Entry.received x m ∈ entries a.log →
            x.seg.header.dstPort = a.pair.localSocket.port ∧
            x.seg.header.srcPort = a.pair.remoteSocket.port ∧
            m.localAddress = a.pair.localSocket.address) := by
        refine ⟨fun x m hm => ?_, fun x m hm => ?_⟩
        · unfold Conn.log at hm
          rw [entries_append, List.mem_append] at hm
          rcases hm with h1 | h2
          · exact ha_car1 x m h1
          · exact ha_own.1 x m h2
        · unfold Conn.log at hm
          rw [entries_append, List.mem_append] at hm
          rcases hm with h1 | h2
          · exact ha_car2 x m h1
          · exact ha_own.2 x m h2
      have ha_log_start : ∀ k, phase a.agreed (proj (entries (a.log.take k))) = .start →
          activeOpen (a.log.take k) = false →
          ended (proj (entries (a.log.take k))) = false →
          (∀ x m, Entry.sent x m ∉ entries (a.log.take k)) ∧
          (∀ x m, Entry.received x m ∉ entries (a.log.take k)) := by
        intro k hk_phase hnao_k hne_k
        by_cases hle : k ≤ a.carried.length
        · have htk : a.log.take k = a.carried.take k := List.take_append_of_le_length hle
          rw [htk] at hk_phase hnao_k hne_k ⊢
          exact ha_car_start k hk_phase hnao_k hne_k
        · -- `k > a.carried.length`, so `a.log.take k = a.carried ++ a.own.take (k - a.carried.length)`.
          obtain ⟨net_a, -, -, htr_a⟩ := hOkAll a ha_mem
          have hv_a : ValidTraceUntimed cfgOf secret net_a tolPpm a.agreed a.proto := htr_a.2.2.2.2.1
          have hUserState_a : UserCallsStateOk a.agreed (entries a.log) a.start.isReopened :=
            htr_a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have hended_pre : ∀ m, m ≤ k → ended (proj (entries (a.log.take m))) = false := by
            intro m hm
            have hsp_m : a.log.take k = a.log.take m ++ (a.log.take k).drop m := by
              conv_lhs => rw [← List.take_append_drop m (a.log.take k)]
              rw [List.take_take, Nat.min_eq_left hm]
            rw [hsp_m, entries_append, proj, List.filterMap_append] at hne_k
            exact ended_prefix_false _ _ hne_k
          have hnao_pre : ∀ m, m ≤ k → activeOpen (a.log.take m) = false :=
            fun m hm => activeOpen_prefix_false hUserState_a hnao_k hne_k hm
          set sp := proj (entries (a.log.take k))
          have hps_none : peerSyn sp = none := by
            unfold phase at hk_phase
            cases hps : (peerSyn sp).isSome with
            | false => exact Option.isNone_iff_eq_none.mp (by simpa using hps)
            | true => rw [hps] at hk_phase; split at hk_phase <;> simp at hk_phase
          have hos_nil : ourSyns sp = [] := by
            unfold phase at hk_phase
            have hps : (peerSyn sp).isSome = false := by rw [hps_none]; rfl
            simp only [hps, established, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hk_phase
            cases ho : (ourSyns sp).isEmpty with
            | true => exact List.isEmpty_iff.mp ho
            | false => rw [ho] at hk_phase; simp at hk_phase
          have hsp_pre_start : ∀ m, m ≤ sp.length → phase a.agreed (sp.take m) = .start := by
            intro m hm
            have hps_m : peerSyn (sp.take m) = none := by
              cases h1 : peerSyn (sp.take m) with
              | none => rfl
              | some r =>
                have hs : (peerSyn (sp.take m)).isSome = true := by rw [h1]; rfl
                have hmo := Uniq.peerSyn_isSome_mono (sp.take m) (sp.drop m) hs
                rw [List.take_append_drop, hps_none] at hmo; simp at hmo
            have hos_m : ourSyns (sp.take m) = [] := by
              have h1 : ourSyns sp = ourSyns (sp.take m) ++ ourSyns (sp.drop m) := by
                conv_lhs => rw [← List.take_append_drop m sp, Uniq.ourSyns_append]
              rw [hos_nil] at h1
              exact (List.append_eq_nil_iff.mp h1.symm).1
            simp [phase, established, hps_m, hos_m]
          have htk_eq : a.log.take k = a.carried ++ a.own.take (k - a.carried.length) := by
            unfold Conn.log
            rw [List.take_append]
            have h1 : a.carried.take k = a.carried := List.take_of_length_le (by omega)
            rw [h1]
          have hcar_ph : phase a.agreed (proj (entries a.carried)) = .start := by
            have h1 : sp = proj (entries a.carried) ++ proj (entries (a.own.take (k - a.carried.length))) := by
              dsimp only [sp]; rw [htk_eq, entries_append]; simp [proj, List.filterMap_append]
            have h2 := hsp_pre_start (proj (entries a.carried)).length (by rw [h1]; simp)
            rwa [h1, List.take_left] at h2
          have htk_car : a.log.take a.carried.length = a.carried := by
            unfold Conn.log; rw [List.take_left]
          have hcar_none := ha_car_start a.carried.length (by rwa [List.take_length])
            (by rw [List.take_length, ← htk_car]; exact hnao_pre a.carried.length (by omega))
            (by rw [List.take_length, ← htk_car]; exact hended_pre a.carried.length (by omega))
          rw [List.take_length] at hcar_none
          have hown_no_rx : ∀ x m, Entry.received x m ∉ entries (a.own.take (k - a.carried.length)) := by
            intro x m hmem
            -- Find index `j < k - a.carried.length` with `a.own[j]? = some (.entry (.received x m))`!
            have hex : ∃ j < (a.own.take (k - a.carried.length)).length,
                (a.own.take (k - a.carried.length))[j]? = some (.entry (.received x m)) := by
              have hgo_f : ∀ (es : List (Ev Message)), Entry.received x m ∈ entries es →
                  ∃ j < es.length, es[j]? = some (.entry (.received x m)) := by
                intro es
                induction es with
                | nil => intro h; cases h
                | cons u v ihv =>
                  intro h
                  cases u with
                  | entry e0 =>
                    simp only [entries, List.mem_cons] at h
                    rcases h with rfl | hr
                    · exact ⟨0, Nat.succ_pos _, rfl⟩
                    · obtain ⟨j, hjlt, hj⟩ := ihv hr
                      exact ⟨j + 1, Nat.succ_lt_succ hjlt, hj⟩
                  | dropped _ _ _ =>
                    obtain ⟨j, hjlt, hj⟩ := ihv h
                    exact ⟨j + 1, Nat.succ_lt_succ hjlt, hj⟩
                  | reset _ _ _ =>
                    simp only [entries, List.mem_cons] at h
                    rcases h with h0 | hr
                    · cases h0
                    · obtain ⟨j, hjlt, hj⟩ := ihv hr
                      exact ⟨j + 1, Nat.succ_lt_succ hjlt, hj⟩
              exact hgo_f _ hmem
            obtain ⟨j, hjlt, hj⟩ := hex
            have hjlt_k : j < k - a.carried.length := by
              have := (List.length_take).symm ▸ hjlt; omega
            rw [List.getElem?_take_of_lt hjlt_k] at hj
            have hph_j : phase a.agreed (proj (entries (a.carried ++ a.own.take j))) = .start := by
              have hsub_tk : a.own.take (k - a.carried.length) =
                  a.own.take j ++ (a.own.take (k - a.carried.length)).drop j := by
                conv_lhs => rw [← List.take_append_drop j (a.own.take (k - a.carried.length))]
                rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hjlt_k)]
              have hsp_j : sp = proj (entries (a.carried ++ a.own.take j)) ++
                  proj (entries ((a.own.take (k - a.carried.length)).drop j)) := by
                dsimp only [sp]
                conv_lhs => rw [htk_eq, hsub_tk, ← List.append_assoc, entries_append]
                simp [proj, List.filterMap_append]
              have h2 := hsp_pre_start (proj (entries (a.carried ++ a.own.take j))).length
                (by rw [hsp_j]; simp)
              rwa [hsp_j, List.take_left] at h2
            have hnao_j : activeOpen (a.carried ++ a.own.take j) = false := by
              have h1 : a.carried ++ a.own.take j = a.log.take (a.carried.length + j) := by
                unfold Conn.log
                rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
              rw [h1]; exact hnao_pre (a.carried.length + j) (by omega)
            have hproc : x.d.action = .process :=
              hown_rx_start_proc pre_xs a rest hsp j x m hj hph_j hnao_j
            -- Now `EventOk` at `(proj (entries (a.carried ++ a.own.take j)), .received x)` gives `x.seg.isSyn = true`!
            have hsp_pref : ∃ tl_s, a.proto = sp ++ tl_s := by
              refine ⟨proj (entries (a.log.drop k)), ?_⟩
              unfold Conn.proto
              conv_lhs => rw [← List.take_append_drop k a.log, entries_append]
              simp [sp, proj, List.filterMap_append]
            obtain ⟨tl_s, htl_s⟩ := hsp_pref
            have hsp_x : sp = proj (entries (a.carried ++ a.own.take j)) ++ [.received x] ++
                proj (entries ((a.own.take (k - a.carried.length)).drop (j + 1))) := by
              have h1 : a.own.take (k - a.carried.length) =
                  a.own.take j ++ [.entry (.received x m)] ++
                    (a.own.take (k - a.carried.length)).drop (j + 1) := by
                have htake_s : (a.own.take (k - a.carried.length)).take (j + 1) =
                    a.own.take j ++ [.entry (.received x m)] := by
                  rw [List.take_add_one, List.getElem?_take_of_lt hjlt_k, hj, Option.toList_some,
                    List.take_take, Nat.min_eq_left (Nat.le_of_lt hjlt_k)]
                conv_lhs => rw [← List.take_append_drop (j + 1) (a.own.take (k - a.carried.length)), htake_s]
              dsimp only [sp]
              conv_lhs => rw [htk_eq, h1, ← List.append_assoc, ← List.append_assoc, entries_append, entries_append]
              simp [entries, proj, List.filterMap_append, Entry.event?]
            have hwp_x : (proj (entries (a.carried ++ a.own.take j)), Event.received x) ∈ withPrefix a.proto := by
              set pre_p := proj (entries (a.carried ++ a.own.take j))
              have hget : a.proto[pre_p.length]? = some (.received x) := by
                rw [htl_s, hsp_x, List.append_assoc, List.append_assoc,
                  List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
                rfl
              have h2 := Uniq.mem_withPrefix_of_getElem? a.proto hget
              rw [show a.proto.take pre_p.length = pre_p from by
                rw [htl_s, hsp_x, List.append_assoc, List.append_assoc, List.take_left]] at h2
              exact h2
            have hev_x := hv_a.2.2.2.2.2.2.2.2.2.2 _ hwp_x
            have hact_x := hev_x.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            have hsyn_x : x.seg.isSyn = true := by
              split at hact_x
              · rw [hproc] at hact_x; cases hact_x
              · unfold ActionOk at hact_x
                simp only [hph_j, bne_self_eq_false, Bool.false_and,
                  Bool.false_eq_true, ↓reduceIte] at hact_x
                by_cases h1 : x.seg.header.flags.ack = true
                · simp only [h1, ↓reduceIte, hproc] at hact_x; split at hact_x <;> cases hact_x
                · simp only [h1, ↓reduceIte] at hact_x
                  by_cases h2 : x.seg.header.flags.rst = true
                  · simp only [h2, ↓reduceIte, hproc] at hact_x; cases hact_x
                  · simp only [h2, ↓reduceIte] at hact_x
                    by_cases h3 : x.seg.header.flags.syn = true
                    · exact h3
                    · simp only [h3, ↓reduceIte, hproc] at hact_x; cases hact_x
            -- Contradicts `peerSyn sp = none`!
            have hx_in_rxs : x ∈ rxs sp := by
              rw [hsp_x]
              simp [rxs, List.filterMap_append, Event.rx?]
            have hfind_ne : (rxs sp).find? (fun r => r.seg.isSyn && r.d.action == .process) ≠ none := by
              intro hf
              have := List.find?_eq_none.mp hf x hx_in_rxs
              simp [hsyn_x, hproc] at this
            exact hfind_ne hps_none
          have hno_rx : ∀ x m, Entry.received x m ∉ entries (a.log.take k) := by
            intro x m hm
            rw [htk_eq, entries_append, List.mem_append] at hm
            rcases hm with h1 | h2
            · exact hcar_none.2 x m h1
            · exact hown_no_rx x m h2
          -- Now `sp` has NO `.received` events (since `ShapeOk` rules out `.wire (.received _)`),
          -- so `owedReplies` is `[]` on every prefix of `sp`, hence no `.sent` event can exist in `sp`!
          have hsp_no_rx_ev : ∀ r, Event.received r ∉ sp := by
            intro r hr
            obtain ⟨ent, hent, hev_eq⟩ := List.mem_filterMap.mp hr
            cases ent with
            | received r' m =>
              simp only [Entry.event?, Option.some.injEq, Event.received.injEq] at hev_eq
              subst hev_eq
              exact hno_rx r' m hent
            | wire w =>
              simp only [Entry.event?, Option.some.injEq] at hev_eq
              subst hev_eq
              have hent_log : Entry.wire (.received r) ∈ entries a.log := by
                have h1 : a.log = a.log.take k ++ a.log.drop k := (List.take_append_drop k a.log).symm
                rw [h1, entries_append]
                exact List.mem_append_left _ hent
              exact htr_a.1 _ hent_log
            | user _ c => cases c <;> simp [Entry.event?] at hev_eq
            | _ => simp [Entry.event?] at hev_eq
          have hno_tx : ∀ x m, Entry.sent x m ∉ entries (a.log.take k) := by
            intro x m hm
            have hx_sp : Event.sent x ∈ sp :=
              List.mem_filterMap.mpr ⟨.sent x m, hm, rfl⟩
            obtain ⟨idx, hidx⟩ := List.mem_iff_getElem?.mp hx_sp
            have hidx_lt := (List.getElem?_eq_some_iff.mp hidx).1
            have hsp_pref : ∃ tl_s, a.proto = sp ++ tl_s := by
              refine ⟨proj (entries (a.log.drop k)), ?_⟩
              unfold Conn.proto
              conv_lhs => rw [← List.take_append_drop k a.log, entries_append]
              simp [sp, proj, List.filterMap_append]
            obtain ⟨tl_s, htl_s⟩ := hsp_pref
            have hwp_tx : (sp.take idx, Event.sent x) ∈ withPrefix a.proto := by
              have h1 : a.proto[idx]? = some (.sent x) := by
                rw [htl_s, List.getElem?_append_left hidx_lt]; exact hidx
              have h2 := Uniq.mem_withPrefix_of_getElem? a.proto h1
              rw [show a.proto.take idx = sp.take idx from by
                rw [htl_s, List.take_append_of_le_length (Nat.le_of_lt hidx_lt)]] at h2
              exact h2
            have hev_tx := hv_a.2.2.2.2.2.2.2.2.2.2 (sp.take idx, .sent x) hwp_tx
            have hsr := hev_tx.2.2.2.2.2.2.2.1
            have hph_idx := hsp_pre_start idx (Nat.le_of_lt hidx_lt)
            by_cases hsyn : x.seg.header.flags.syn = true
            · have hmem_syn : x.seg ∈ ourSyns sp := by
                unfold ourSyns txs
                rw [List.mem_filter]
                exact ⟨List.mem_map.mpr ⟨x, List.mem_filterMap.mpr ⟨.sent x, hx_sp, rfl⟩, rfl⟩, hsyn⟩
              rw [hos_nil] at hmem_syn; cases hmem_syn
            · by_cases hrst : x.seg.header.flags.rst = true
              · have how : owedReplies a.agreed (sp.take idx) = [] := by
                  have hgo_ow : ∀ (acc xs : List Event), (∀ r, Event.received r ∉ xs) →
                      (withPrefixAux acc xs).foldl (owedStep a.agreed) [] = [] := by
                    intro acc xs
                    induction xs generalizing acc with
                    | nil => intro _; rfl
                    | cons e0 r0 ih0 =>
                      intro hnr
                      simp only [withPrefixAux, List.foldl_cons]
                      have hstep : owedStep a.agreed [] (acc, e0) = [] := by
                        cases e0 with
                        | received r => exact absurd List.mem_cons_self (hnr r)
                        | sent _ => simp [TcpProtoSpec.owedStep, removeAnsweredRst]
                        | _ => rfl
                      rw [hstep]
                      exact ih0 (acc ++ [e0]) (fun r hr => hnr r (List.mem_cons_of_mem _ hr))
                  exact hgo_ow [] (sp.take idx) (fun r hr => hsp_no_rx_ev r (List.mem_of_mem_take hr))
                have h1 := hsr.2.2.1
                rw [how] at h1
                have hab := (h1 hrst).1
                simp [abortMayRst, synced, hph_idx] at hab
              · have hsync := (hsr.2.2.2.2.2.2.1 (Bool.eq_false_iff.mpr hsyn) (Bool.eq_false_iff.mpr hrst)).1
                simp [synced, hph_idx] at hsync
          exact ⟨hno_tx, hno_rx⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hcr
      · exact ha_log
      · cases rest with
        | nil => cases hcr
        | cons d rest' =>
          have hpair_da : d.start ≠ .fresh → d.start ≠ .listen → d.pair = a.pair := by
            intro hnf hnl
            rcases hPy.1 with h | ⟨h | h, _⟩
            · exact h
            · exact absurd h hnl
            · exact absurd h hnf
          refine ih (some a) (pre_xs ++ [a]) (by rw [hsp]; simp)
            (fun b hb' => by
              cases hb'
              refine ⟨ha_log.1, ha_log.2, ha_log_start, fun a' r' heq hreop => ?_⟩
              cases heq
              refine ⟨hpair_da (by rw [hreop]; simp) (by rw [hreop]; simp), ?_⟩
              obtain ⟨net_a, hnet_a, -, -⟩ := hOkAll a ha_mem
              have hrop := hRey.1 hreop net_a hnet_a
              obtain ⟨x', _, _, hx', hx'_reop, -, -, -, -⟩ := hrop.2.2.1
              have hfol_d := hLy.1.2.2
              rw [show d.toConn.start = d.start from rfl, hreop] at hfol_d
              obtain ⟨x0, _, m0, ha_gl, -⟩ := hfol_d
              have ha_ne : a.log ≠ [] := by intro h0; rw [h0] at ha_gl; cases ha_gl
              have ha_sp : a.log = a.log.dropLast ++ [.entry (.received x0 m0)] := by
                have h1 := List.dropLast_append_getLast ha_ne
                have h2 : a.log.getLast? = some (a.log.getLast ha_ne) := List.getLast?_eq_getLast_of_ne_nil ha_ne
                have h3 : a.log.getLast ha_ne = .entry (.received x0 m0) := Option.some.inj (h2.symm.trans ha_gl)
                rw [← h3]; exact h1.symm
              have hap : a.proto = proj (entries a.log.dropLast) ++ [.received x0] := by
                unfold Conn.proto; conv_lhs => rw [ha_sp]
                simp [entries_append, entries, proj, List.filterMap_append, Entry.event?]
              have hx_eq : x' = x0 := by rw [hap] at hx'; simp at hx'; exact hx'.symm
              rw [hx_eq] at hx' hx'_reop
              have hev_x := hrop.1.2.2.2.2.2.2.2.2.2.2 (proj (entries a.log.dropLast), .received x0)
                (by rw [hap, Uniq.withPrefix_snoc]; simp)
              have hax := hev_x.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              have hno_d : (discardsSyn x0.arrival || (x0.seg.header.flags.syn && net_a.localGroup)) = false := by
                cases hd : (discardsSyn x0.arrival || (x0.seg.header.flags.syn && net_a.localGroup)) with
                | false => rfl
                | true => simp only [hd, ↓reduceIte] at hax; rw [hx'_reop] at hax; cases hax
              simp only [hno_d, Bool.false_eq_true, ↓reduceIte] at hax
              have hre_f := actionOk_reopen_facts hax hx'_reop
              have hps_tw : (peerSyn (proj (entries a.log.dropLast))).isSome = true ∧
                  timeWait a.agreed (proj (entries a.log.dropLast)) = true :=
                ⟨hre_f.2.1, hre_f.1⟩
              refine ⟨hps_tw.1, ?_, hev_x.2.1⟩
              have hofa : ourFinAcked a.agreed (proj (entries a.log.dropLast)) = true := by
                have htw := hps_tw.2
                unfold timeWait at htw
                simp only [Bool.and_eq_true] at htw
                exact htw.1.2
              unfold ourFinAcked at hofa
              cases hfs : ourFinSeq (proj (entries a.log.dropLast)) with
              | none => rw [hfs] at hofa; cases hofa
              | some _ => rfl)
            hLy.2 hPy.2 hRey.2 ?_ c hcr
          intro a' r' heq
          cases heq
          have hfol := hLy.1.2.2
          rw [show d.toConn.start = d.start from rfl] at hfol
          cases hds : d.start with
          | fresh =>
            rw [hds] at hfol; rw [hfol]
            exact ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h),
              fun _ _ _ _ => ⟨fun _ _ h => (by simp [entries] at h), fun _ _ h => (by simp [entries] at h)⟩,
              rfl, fun h => by cases h⟩
          | listen =>
            rw [hds] at hfol; rw [hfol]
            obtain ⟨net_a, -, -, htr_a⟩ := hOkAll a ha_mem
            have hv_a : ValidTraceUntimed cfgOf secret net_a tolPpm a.agreed a.proto := htr_a.2.2.2.2.1
            have hSynReq_a : SynRequiresOpenOk a.agreed (entries a.log) a.start.isReopened :=
              htr_a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            have hns : d.toConn.start = nextStart a.toConn (b?.map Inc.toConn) := by
              rcases hLy.1.2.1 with h | ⟨_, hf⟩
              · exact h
              · rw [show d.toConn.start = d.start from rfl, hds] at hf; cases hf
            rw [show d.toConn.start = d.start from rfl, hds] at hns
            unfold nextStart at hns
            have startFacts :
                let n0 := ((List.range (a.log.length + 1)).filter fun n =>
                  phase a.agreed (proj (entries (a.log.take n))) == .start).getLast?.getD 0
                phase a.agreed (proj (entries (a.log.take n0))) = .start ∧
                activeOpen (a.log.take n0) = false ∧
                ended (proj (entries (a.log.take n0))) = false := by
              by_cases hard : ∃ t, a.proto.getLast? = some (.closed t (.hardIcmp true))
              · obtain ⟨t, last⟩ := hard
                obtain ⟨j, atHard, passive⟩ := passiveHardAt pre_xs a (d :: rest') hsp ha_car_ended
                  t (List.mem_of_getLast? last)
                have calls : UserCallsStateOk a.agreed (entries a.log) a.start.isReopened :=
                  htr_a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                exact hardPassive_startPrefix hv_a calls atHard passive
              ·
                have ⟨hlast_tl, ha_nreop⟩ :
                    ((∃ x_last, a.proto.getLast? = some (.received x_last) ∧ x_last.d.action = .toListen) ∨
                     (∃ t0, a.proto.getLast? = some (.closed t0 .toListenTimeout))) ∧
                    a.start ≠ .reopened := by
                  cases hgl : a.toConn.proto.getLast? with
                  | none => rw [hgl] at hns; cases hns
                  | some ev0 =>
                    rw [hgl] at hns
                    cases ev0 with
                    | received x0 =>
                      dsimp only at hns
                      split at hns
                      · rename_i htl
                        split at hns
                        · cases hns
                        · exact ⟨Or.inl ⟨x0, rfl, htl⟩, by assumption⟩
                      · split at hns <;> cases hns
                    | closed t0 c0 =>
                      cases c0 with
                      | toListenTimeout =>
                        dsimp only at hns
                        split at hns
                        · cases hns
                        · exact ⟨Or.inr ⟨t0, rfl⟩, by assumption⟩
                      | hardIcmp passive =>
                        cases passive with
                        | false => simp at hns
                        | true => exact (hard ⟨t0, hgl⟩).elim
                      | _ => cases hns
                    | _ => cases hns
                have ha_reop_f : a.start.isReopened = false := by
                  cases has : a.start with
                  | fresh | listen => rfl
                  | reopened => exact absurd has ha_nreop
                  | resumed r =>
                    exfalso
                    have ⟨hps_c, hof_c⟩ := ha_car_res (by rw [has]; rfl)
                    have hne_ap : a.proto ≠ [] := by
                      rcases hlast_tl with ⟨x, hx, _⟩ | ⟨t0, ht0⟩
                      · intro h0; rw [h0] at hx; cases hx
                      · intro h0; rw [h0] at ht0; cases ht0
                    obtain ⟨init, last, hsp_ap⟩ := (List.eq_nil_or_concat a.proto).resolve_left hne_ap
                    rw [List.concat_eq_append] at hsp_ap
                    have hgl_ap : a.proto.getLast? = some last := by rw [hsp_ap]; simp
                    have hph_sr : phase a.agreed init = .synReceived := by
                      rcases hlast_tl with ⟨x_l, hxl, hact_l⟩ | ⟨t0, ht0⟩
                      · rw [hgl_ap] at hxl; cases hxl
                        have hev := hv_a.2.2.2.2.2.2.2.2.2.2 (init, .received x_l)
                          (by rw [hsp_ap, Uniq.withPrefix_snoc]; simp)
                        have hax := hev.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                        have hnd : (discardsSyn x_l.arrival || (x_l.seg.header.flags.syn && net_a.localGroup)) = false := by
                          cases hd : (discardsSyn x_l.arrival || (x_l.seg.header.flags.syn && net_a.localGroup)) with
                          | false => rfl
                          | true => simp only [hd, ↓reduceIte] at hax; rw [hact_l] at hax; cases hax
                        simp only [hnd, Bool.false_eq_true, ↓reduceIte] at hax
                        exact (actionOk_toListen hax hact_l).1
                      · rw [hgl_ap] at ht0; cases ht0
                        have hev := hv_a.2.2.2.2.2.2.2.2.2.2 (init, .closed t0 .toListenTimeout)
                          (by rw [hsp_ap, Uniq.withPrefix_snoc]; simp)
                        exact hev.2.2.2.2.2.2.1
                    have hcar_pre : ∃ suf, init = proj (entries a.carried) ++ suf := by
                      have hown_ne : proj (entries a.own) ≠ [] := by
                        intro h0
                        have hap0 : a.proto = proj (entries a.carried) := by
                          unfold Conn.proto Conn.log; rw [entries_append, proj, List.filterMap_append, ← proj, ← proj, h0, List.append_nil]
                        -- Even if `a.own` has no proto events, `init ++ [last] = proj (entries a.carried)`:
                        -- Wait: `a.carried` is `b.log.dropLast`, which had `ended = false`, while `last` ends `a.proto`!
                        have hend_car : ended (proj (entries a.carried)) = true := by
                          rw [← hap0, hsp_ap]
                          unfold ended
                          rw [Uniq.withPrefix_snoc, List.any_append]
                          simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true]
                          right
                          rcases hlast_tl with ⟨x_l, hxl, hact_l⟩ | ⟨t0, ht0⟩
                          · rw [hgl_ap] at hxl; cases hxl; simp [hact_l]
                          · rw [hgl_ap] at ht0; cases ht0; rfl
                        -- `a.carried` is `b.log.dropLast` where `b` was NOT ended before its last event!
                        -- Wait: `hlast_tl` is the LAST event of `a.proto`, and `a.carried` has `ourFinSeq` and `peerSyn`!
                        -- Even simpler: if `proj (entries a.own) = []`, then `a.proto = proj (entries a.carried)`, so `last` is the last event of `a.carried` — wait, `a.carried` has `ourFinSeq = some` and `peerSyn = some`, so `a.proto` CANNOT have `last` in `.synReceived` unless `last` is the VERY event that set `peerSyn` or `ourFinSeq`, which is impossible because `last` is `.toListen` (action ≠ `.process`) or `.closed` (not `.received` and not `.sent`)!
                        have hps_in : (peerSyn init).isSome = true := by
                          rw [← hap0, hsp_ap] at hps_c
                          unfold peerSyn rxs at hps_c ⊢
                          rw [List.filterMap_append, List.find?_append] at hps_c
                          cases hf : (List.filterMap Event.rx? init).find? (fun r => r.seg.isSyn && r.d.action == .process) with
                          | some _ => rfl
                          | none =>
                            rw [hf] at hps_c
                            rcases hlast_tl with ⟨x_l, hxl, hact_l⟩ | ⟨t0, ht0⟩
                            · rw [hgl_ap] at hxl; cases hxl; simp [Event.rx?, hact_l] at hps_c
                            · rw [hgl_ap] at ht0; cases ht0; simp [Event.rx?] at hps_c
                        have hof_in : (ourFinSeq init).isSome = true := by
                          rw [← hap0, hsp_ap] at hof_c
                          unfold ourFinSeq txs at hof_c ⊢
                          rw [List.filterMap_append, List.find?_append] at hof_c
                          cases hf : (List.filterMap Event.tx? init).find? (fun t => t.seg.header.flags.fin && !t.seg.header.flags.rst) with
                          | some _ => rfl
                          | none =>
                            rw [hf] at hof_c
                            rcases hlast_tl with ⟨x_l, hxl, _⟩ | ⟨t0, ht0⟩
                            · rw [hgl_ap] at hxl; cases hxl; simp [Event.tx?] at hof_c
                            · rw [hgl_ap] at ht0; cases ht0; simp [Event.tx?] at hof_c
                        unfold phase at hph_sr
                        simp only [hps_in, hof_in, Bool.and_self, Bool.or_true, ↓reduceIte] at hph_sr
                        cases hph_sr
                      obtain ⟨oi, ol, ho_sp⟩ := (List.eq_nil_or_concat (proj (entries a.own))).resolve_left hown_ne
                      rw [List.concat_eq_append] at ho_sp
                      have hap_sp : a.proto = (proj (entries a.carried) ++ oi) ++ [ol] := by
                        unfold Conn.proto Conn.log
                        rw [entries_append, proj, List.filterMap_append, ← proj, ← proj, ho_sp, List.append_assoc]
                      rw [hsp_ap] at hap_sp
                      have heq_in := (List.append_inj_left' hap_sp rfl)
                      exact ⟨oi, heq_in⟩
                    obtain ⟨suf, hsuf⟩ := hcar_pre
                    have hps_in : (peerSyn init).isSome = true := by
                      rw [hsuf]; unfold peerSyn rxs
                      rw [List.filterMap_append, List.find?_append]
                      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hps_c
                      unfold peerSyn rxs at hv
                      rw [hv]; rfl
                    have hof_in : (ourFinSeq init).isSome = true := by
                      rw [hsuf]; unfold ourFinSeq txs
                      rw [List.filterMap_append, List.find?_append]
                      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hof_c
                      unfold ourFinSeq txs at hv
                      simp only [Option.map_eq_some_iff] at hv
                      obtain ⟨tx, htx, _⟩ := hv
                      rw [htx]; rfl
                    unfold phase at hph_sr
                    simp only [hps_in, hof_in, Bool.and_self, Bool.or_true, ↓reduceIte] at hph_sr
                    cases hph_sr
                exact startPrefix_passive_of_toListen htr_a.1 hv_a hSynReq_a ha_reop_f hlast_tl
            obtain ⟨hn0_phase, hn0_nao, hn0_ne⟩ := startFacts
            set n0 := ((List.range (a.log.length + 1)).filter fun n =>
              phase a.agreed (proj (entries (a.log.take n))) == .start).getLast?.getD 0
            have hno_sr_n0 := ha_log_start n0 hn0_phase hn0_nao hn0_ne
            have hlc_no_sr :
                (∀ x m, Entry.sent x m ∉ entries (listenCarried a.agreed a.log)) ∧
                (∀ x m, Entry.received x m ∉ entries (listenCarried a.agreed a.log)) := by
              have hfilt_no : ∀ (es : List (Ev Message)),
                  (∀ x m, Entry.sent x m ∉ entries (es.filter fun
                    | .entry (.user _ c) => isListenerSetting c
                    | _ => false)) ∧
                  (∀ x m, Entry.received x m ∉ entries (es.filter fun
                    | .entry (.user _ c) => isListenerSetting c
                    | _ => false)) := by
                intro es
                induction es with
                | nil => simp [entries]
                | cons u v ihv =>
                  cases u with
                  | entry ent =>
                    cases ent with
                    | user t c =>
                      by_cases hls : isListenerSetting c = true
                      · simp [hls, entries, ihv]
                      · simp [hls, ihv]
                    | _ => simp [ihv]
                  | _ => simp [ihv]
              unfold listenCarried startPrefix
              rw [entries_append]
              exact ⟨fun x m hm => by
                rw [List.mem_append] at hm
                rcases hm with h1 | h2
                · exact hno_sr_n0.1 x m h1
                · exact (hfilt_no _).1 x m h2,
              fun x m hm => by
                rw [List.mem_append] at hm
                rcases hm with h1 | h2
                · exact hno_sr_n0.2 x m h1
                · exact (hfilt_no _).2 x m h2⟩
            have carryEq : listenCarried a.agreed a.log = startPrefix a.agreed a.log ++
                settingsCarried (a.log.drop (startPrefix a.agreed a.log).length) := by
              unfold listenCarried settingsCarried
              apply congrArg (fun tail => startPrefix a.agreed a.log ++ tail)
              apply List.filter_congr
              intro e _
              cases e with
              | entry en => cases en <;> rfl
              | _ => rfl
            have carriedLive : ended (proj (entries (listenCarried a.agreed a.log))) = false := by
              rw [carryEq, entries_append, Uniq.proj_append, settingsCarried_proj, List.append_nil]
              exact hn0_ne
            refine ⟨fun x m hm => absurd hm (hlc_no_sr.1 x m),
              fun x m hm => absurd hm (hlc_no_sr.2 x m), fun k _ _ _ => ?_,
              carriedLive, fun h => by cases h⟩
            have hsub : ∀ ent ∈ entries ((listenCarried a.agreed a.log).take k),
                ent ∈ entries (listenCarried a.agreed a.log) := by
              intro ent hent
              have h1 : listenCarried a.agreed a.log =
                  (listenCarried a.agreed a.log).take k ++ (listenCarried a.agreed a.log).drop k :=
                (List.take_append_drop k _).symm
              rw [h1, entries_append]
              exact List.mem_append_left _ hent
            exact ⟨fun x m hm => hlc_no_sr.1 x m (hsub _ hm),
              fun x m hm => hlc_no_sr.2 x m (hsub _ hm)⟩
          | reopened =>
            rw [hds] at hfol
            obtain ⟨x0, y0, m0, ha_gl, hcar_d⟩ := hfol
            have hpair_eq := hpair_da (by rw [hds]; simp) (by rw [hds]; simp)
            rw [hcar_d, hpair_eq]
            have ha_mem_e : Entry.received x0 m0 ∈ entries a.log := by
              have h1 := List.mem_of_getLast? ha_gl
              have hgo_e : ∀ (es : List (Ev Message)), Ev.entry (.received x0 m0) ∈ es →
                  Entry.received x0 m0 ∈ entries es := by
                intro es
                induction es with
                | nil => intro h; cases h
                | cons u v ihv =>
                  intro h
                  rcases List.mem_cons.mp h with rfl | hr
                  · exact List.mem_cons_self
                  · cases u <;> simp [entries, ihv hr]
              exact hgo_e a.log h1
            have ha_x0 := ha_log.2 x0 m0 ha_mem_e
            obtain ⟨net_a, hnet_a, -, -⟩ := hOkAll a ha_mem
            have hrop := hRey.1 hds net_a hnet_a
            obtain ⟨x', y', tl', hx', hx'_reop, hop, -, -, har⟩ := hrop.2.2.1
            have hxe : x' = x0 := by
              have ha_p : a.proto.getLast? = some (.received x0) := by
                have hne : a.log ≠ [] := by intro h0; rw [h0] at ha_gl; cases ha_gl
                have hsp' : a.log = a.log.dropLast ++ [.entry (.received x0 m0)] := by
                  have h1 := List.dropLast_append_getLast hne
                  have h2 := List.getLast?_eq_getLast_of_ne_nil hne
                  have h3 : a.log.getLast hne = .entry (.received x0 m0) :=
                    Option.some.inj (h2.symm.trans ha_gl)
                  rw [← h3]; exact h1.symm
                unfold Conn.proto
                conv_lhs => rw [hsp']
                simp [entries_append, entries, proj, List.filterMap_append, Entry.event?]
              rw [ha_p] at hx'; cases hx'; rfl
            have hye : y' = y0 := by
              have hd_p : d.proto = .received y0 :: proj (entries d.own) := by
                unfold Conn.proto Conn.log
                rw [hcar_d, entries_append, Uniq.proj_append, reopenCarried_proj]
                rfl
              rw [hd_p] at hop; cases hop; rfl
            subst x'; subst y'
            have hseg : y0.seg = x0.seg := by unfold Rx.seg; rw [har]
            have hy0_syn_proc : y0.seg.isSyn = true ∧ y0.d.action = .process := by
              have hev := hrop.2.1.2.2.2.2.2.2.2.2.2.2 ([], .received y0)
                (by rw [hop]; simp [withPrefix, withPrefixAux])
              have ha_act := hev.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              have hne : a.proto ≠ [] := by intro h0; rw [h0] at hx'; cases hx'
              obtain ⟨init, last, hsp'⟩ := (List.eq_nil_or_concat a.proto).resolve_left hne
              rw [List.concat_eq_append] at hsp'
              have : a.proto.getLast? = some last := by rw [hsp']; simp
              rw [hx'] at this; cases this
              have hev_x := hrop.1.2.2.2.2.2.2.2.2.2.2 (init, .received x0)
                (by rw [hsp', Uniq.withPrefix_snoc]; simp)
              have hax := hev_x.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              have hno_disc_x : (discardsSyn x0.arrival || (x0.seg.header.flags.syn && net_a.localGroup)) = false := by
                cases hd : (discardsSyn x0.arrival || (x0.seg.header.flags.syn && net_a.localGroup)) with
                | false => rfl
                | true => simp only [hd, ↓reduceIte] at hax; rw [hx'_reop] at hax; cases hax
              have hno_disc : (discardsSyn y0.arrival || (y0.seg.header.flags.syn && net_a.localGroup)) = false := by
                rw [har, hseg]; exact hno_disc_x
              simp only [hno_disc_x, Bool.false_eq_true, ↓reduceIte] at hax
              have hre_f := actionOk_reopen_facts hax hx'_reop
              have hx0_init : x0.seg.isInitialSyn = true ∧ x0.seg.header.flags.rst = false :=
                ⟨hre_f.2.2.1, hre_f.2.2.2⟩
              have hy0_flags : y0.seg.header.flags.syn = true ∧
                  y0.seg.header.flags.ack = false ∧ y0.seg.header.flags.rst = false := by
                rw [hseg]
                have hinit := hx0_init.1
                unfold Segment.isInitialSyn at hinit
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at hinit
                exact ⟨hinit.1, hinit.2, hx0_init.2⟩
              rw [hno_disc] at ha_act
              simp only [Bool.false_eq_true, ↓reduceIte, ActionOk, phase, established,
                peerSyn, rxs, ourSyns, txs, ourFinSeq, Option.isSome_none, Bool.false_and,
                Bool.or_self, List.isEmpty_nil, bne_self_eq_false,
                hy0_flags.1, hy0_flags.2.1, hy0_flags.2.2] at ha_act
              exact ⟨hy0_flags.1, ha_act⟩
            have quiet := no_wire_entries_of_proj_eq_nil (settingsCarried_proj a.log)
            refine ⟨?_, ?_, ?_, ?_, fun h => by cases h⟩
            · intro x m hx
              rw [reopenCarried, entries_append, List.mem_append] at hx
              rcases hx with hx | hx
              · exact (quiet.1 x m hx).elim
              · simp [entries] at hx
            · intro x m hm
              rw [reopenCarried, entries_append, List.mem_append] at hm
              rcases hm with hm | hm
              · exact (quiet.2 x m hm).elim
              · simp only [entries, List.mem_singleton, Entry.received.injEq] at hm
                obtain ⟨rfl, rfl⟩ := hm
                rw [hseg]
                exact ha_x0
            · intro k hk _ _
              by_cases inside : k ≤ (settingsCarried a.log).length
              · rw [reopenCarried, List.take_append_of_le_length inside]
                exact no_wire_entries_of_proj_eq_nil (proj_entries_take_eq_nil k (settingsCarried_proj _))
              · have le : (reopenCarried a.log y0 m0).length ≤ k := by
                  simp [reopenCarried]
                  omega
                rw [List.take_of_length_le le, reopenCarried_proj] at hk
                simp only [phase, peerSyn, rxs, List.filterMap_cons,
                  List.filterMap_nil, Event.rx?, List.find?_cons,
                  hy0_syn_proc.1, hy0_syn_proc.2, beq_self_eq_true, Bool.and_self,
                  Option.isSome_some] at hk
                split at hk <;> simp at hk
            · rw [reopenCarried_proj]
              simp [ended, withPrefix, withPrefixAux, hy0_syn_proc.2]
          | resumed r =>
            rw [hds] at hfol
            obtain ⟨b_c, hb_eq, hcar_d, hag_d, -⟩ := hfol
            cases b? with
            | none => simp at hb_eq
            | some b =>
              simp only [Option.map_some, Option.some.injEq] at hb_eq
              subst hb_eq
              have ⟨hb1, hb2, hb_start, hbpair⟩ := hb b rfl
              have ha_reop : a.start = .reopened := by
                have hns : d.toConn.start = nextStart a.toConn (some b.toConn) := by
                  rcases hLy.1.2.1 with h | ⟨_, hf⟩
                  · exact h
                  · rw [show d.toConn.start = d.start from rfl, hds] at hf; cases hf
                rw [show d.toConn.start = d.start from rfl, hds] at hns
                unfold nextStart at hns
                cases hgl : a.toConn.proto.getLast? with
                | none => rw [hgl] at hns; cases hns
                | some ev0 =>
                  rw [hgl] at hns
                  cases ev0 with
                  | received x0 =>
                    dsimp only at hns
                    split at hns
                    · split at hns
                      · assumption
                      · cases hns
                    · split at hns <;> cases hns
                  | closed _ c0 =>
                    cases c0 with
                    | toListenTimeout =>
                      dsimp only at hns
                      split at hns
                      · assumption
                      · cases hns
                    | hardIcmp passive => cases passive <;> simp at hns
                    | _ => cases hns
                  | _ => cases hns
              have ⟨hb_pair_eq, hb_ps, hb_of, hb_ended⟩ := hbpair a (d :: rest') rfl ha_reop
              have hpair_db : d.pair = b.pair :=
                (hpair_da (by rw [hds]; simp) (by rw [hds]; simp)).trans hb_pair_eq
              rw [hcar_d, hpair_db]
              have hdrop_sub : ∀ ent ∈ entries b.log.dropLast, ent ∈ entries b.log := by
                intro ent hent
                have hne : b.log ≠ [] := by intro h0; rw [h0] at hent; cases hent
                have hsp' : b.log = b.log.dropLast ++ [b.log.getLast hne] :=
                  (List.dropLast_append_getLast hne).symm
                rw [hsp', entries_append]
                exact List.mem_append_left _ hent
              have quiet := no_wire_entries_of_proj_eq_nil (settingsCarried_proj a.own)
              refine ⟨?_, ?_, ?_, by rw [resumeCarried_proj]; exact hb_ended, ?_⟩
              · intro x m hm
                rw [resumeCarried, entries_append, List.mem_append] at hm
                exact hm.elim (fun h => hb1 x m (hdrop_sub _ h)) (fun h => (quiet.1 x m h).elim)
              · intro x m hm
                rw [resumeCarried, entries_append, List.mem_append] at hm
                exact hm.elim (fun h => hb2 x m (hdrop_sub _ h)) (fun h => (quiet.2 x m h).elim)
              · intro k hk hnao hne
                by_cases inside : k ≤ b.log.dropLast.length
                · have heq : (resumeCarried b.log a.own).take k =
                      b.log.take (min k (b.log.length - 1)) := by
                    rw [resumeCarried, List.take_append_of_le_length inside, List.dropLast_eq_take, List.take_take]
                  rw [heq, hag_d] at hk
                  rw [heq] at hnao hne ⊢
                  exact hb_start _ hk hnao hne
                · have heq : (resumeCarried b.log a.own).take k =
                      b.log.dropLast ++ (settingsCarried a.own).take (k - b.log.dropLast.length) := by
                    rw [resumeCarried, List.take_append, List.take_of_length_le (by omega)]
                  rw [heq, entries_append, Uniq.proj_append,
                    proj_entries_take_eq_nil _ (settingsCarried_proj _), List.append_nil, hag_d] at hk
                  simp only [phase, hb_ps, Bool.true_eq_false, ↓reduceIte, Bool.true_and] at hk
                  split at hk <;> simp at hk
              · intro _
                rw [resumeCarried_proj]
                exact ⟨hb_ps, hb_of⟩
  exact hgo none [] (cs nm) rfl (fun _ h => by cases h) hL hP hRe
    (fun a r heq => by
      rw [hcs] at heq; cases heq; rw [hcar0]
      exact ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h),
        fun _ _ _ _ => ⟨fun _ _ h => (by simp [entries] at h), fun _ _ h => (by simp [entries] at h)⟩,
        rfl, fun h => by rw [hfresh0] at h; cases h⟩)

end ExtendHelpers

/-! ## Pure `TcpProtoSpec` endpoint finishing lemmas (normal close, report, abort `<RST>`) -/

section EndpointFinish

open TcpLayerTopHandshakeUserTrace TcpLayerTopHandshakeReclaim

private theorem lt_of_inResponse {M : Type} {tr : List (Entry M)} {j i : Nat}
    (h : inResponse tr j i = true) : j < i := by
  unfold inResponse at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

private theorem inResponse_next {M : Type} (tr : List (Entry M)) (i : Nat) :
    inResponse tr i (i + 1) = true := by
  unfold inResponse
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  exact ⟨Nat.lt_succ_self _, fun k hk => by simp; omega⟩

variable {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig}

theorem ackDeferredBelow_append_right {l extra : List (HostCalls.CallsEv Message)} {nm : Nat} {r : Rx}
    (h : HostCalls.AckDeferredBelow l nm r) :
    HostCalls.AckDeferredBelow (l ++ extra) nm r := by
  obtain ⟨t_def, hmem, h1, h2⟩ := h
  exact ⟨t_def, List.mem_append_left _ hmem, h1, h2⟩

theorem ackDeadlinesOkCalls_append_right {l extra : List (HostCalls.CallsEv Message)} {nm : Nat}
    {a : Agreed} {p : List Event}
    (h : HostCalls.AckDeadlinesOkCalls l nm a p) :
    HostCalls.AckDeadlinesOkCalls (l ++ extra) nm a p := by
  intro i j r hij hi hna hge
  rcases h i j r hij hi hna hge with h1 | h2
  · exact Or.inl h1
  · exact Or.inr (ackDeferredBelow_append_right h2)

theorem finishedAckOkCalls_append_right {l extra : List (HostCalls.CallsEv Message)} {nm : Nat}
    {a : Agreed} {p : List Event}
    (h : HostCalls.FinishedAckOkCalls l nm a p) :
    HostCalls.FinishedAckOkCalls (l ++ extra) nm a p := by
  intro i r hi hna
  rcases h i r hi hna with ⟨k, tx, hik, hk, htime, hacks⟩ | ⟨k, e, hik, hk, htime, hend⟩
  · exact Or.inl ⟨k, tx, hik, hk, htime.imp id ackDeferredBelow_append_right, hacks⟩
  · exact Or.inr ⟨k, e, hik, hk, htime.imp id ackDeferredBelow_append_right, hend⟩

/-- Appending `.closed t cause` preserves `ValidTraceUntimed` for ANY `CloseCause`
satisfying `CloseOk` (and `EventOk`'s forced-close checks). -/
theorem validTraceUntimed_snoc_closed (net : Network) (a : Agreed) (p : List Event)
    (t : Nat) (cause : CloseCause)
    (hvu : ValidTraceUntimed cfgOf secret net tolPpm a p)
    (ht : ∀ ev ∈ p, ev.time ≤ t)
    (hne : ended p = false)
    (hnrst : awaitingRstClose p = false)
    (hpa : pendingAbort a p = true → cause = .abort)
    (hla : lastAck a p = true → ourFinAcked a p = true → cause = .finished)
    (htw : timeWait a p = true → twAnchor a p + 2 * mslMs ≤ t → cause = .timeWaitDone)
    (hclose : CloseOk a p t cause) :
    ValidTraceUntimed cfgOf secret net tolPpm a (p ++ [.closed t cause]) := by
  rcases hvu with ⟨hPorts, hMms1, hMms2, hCap, hPl1, hPl2, hTimes, hTsClk, hIsn, hAckCnt, hEvs⟩
  have hAg : AgreedOk net.version (cfgOf secret).rcvShiftWanted p a :=
    agreedOk_of_validTraceUntimed ⟨hPorts, hMms1, hMms2, hCap, hPl1, hPl2, hTimes, hTsClk, hIsn, hAckCnt, hEvs⟩
  refine ⟨?_, hMms1, hMms2, ?_, hPl1, hPl2, ?_, ?_, ?_, ?_, ?_⟩
  · unfold ConnectionPortsOk at hPorts ⊢
    dsimp only at hPorts ⊢
    rw [List.filterMap_append]
    simpa using hPorts
  · intro cap hc; rw [sndState_snoc_closed]; exact hCap cap hc
  · exact timesOk_snoc p (.closed t cause) hTimes ht
  · intro hany
    rw [txs_snoc_closed] at hany
    have h1 := hTsClk hany
    have hfn : bytesSent (p ++ [.closed t cause]) = bytesSent p := by
      funext t0; exact bytesSent_snoc_closed p t cause t0
    rw [hfn]; exact h1
  · intro hne_syn
    rw [ourSyns_snoc_closed] at hne_syn
    exact hIsn hne_syn
  · refine ⟨?_, ?_⟩
    · intro n
      by_cases hn : n ≤ p.length
      · rw [take_snoc_le p _ hn]; exact hAckCnt.1 n
      · have htk : (p ++ [Event.closed t cause]).take n = p ++ [Event.closed t cause] :=
          List.take_of_length_le (by simp; omega)
        rw [htk, acksSpent_snoc_closed, rxs_snoc_closed]
        have := hAckCnt.1 p.length
        rwa [List.take_length] at this
    · intro pe hpe
      rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h1 | rfl
      · exact hAckCnt.2 pe h1
      · trivial
  · intro pe hpe
    rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with h1 | rfl
    · exact hEvs pe h1
    · refine ⟨agreedOk_snoc_closed _ _ p t cause a hAg, hne,
        fun h => absurd h (by simp [hnrst]),
        fun h => ⟨t, by rw [hpa h]⟩,
        fun h1 h2 => ⟨t, by rw [hla h1 h2]⟩,
        fun h1 h2 => ⟨t, by rw [htw h1 h2]⟩,
        hclose⟩

theorem ackDeadlinesOkCalls_and_finishedAck_snoc_closed
    {l : List (HostCalls.CallsEv Message)} {nm : Nat} {a : Agreed} {p : List Event}
    {t : Nat} {cause : CloseCause}
    (hackd : HostCalls.AckDeadlinesOkCalls l nm a p)
    (hno_missed : ∀ i r, p[i]? = some (.received r) → needsAck a (p.take i) r = true →
      (∃ k tx, i < k ∧ p[k]? = some (.sent tx) ∧
        (tx.t < r.t + ackDelayMs ∨ HostCalls.AckDeferredBelow l nm r) ∧
        acksRx a (p.take i) r tx = true) ∨
      t < r.t + ackDelayMs ∨ HostCalls.AckDeferredBelow l nm r) :
    HostCalls.AckDeadlinesOkCalls l nm a (p ++ [.closed t cause]) ∧
    HostCalls.FinishedAckOkCalls l nm a (p ++ [.closed t cause]) := by
  constructor
  · intro i j r hij hi hna ⟨e, hj, hle⟩
    have hjlt : j < p.length + 1 := by
      have := (List.getElem?_eq_some_iff.mp hj).1; simpa using this
    have hilt : i < p.length := by omega
    rw [getElem?_snoc_lt hilt] at hi
    rw [take_snoc_le p _ (by omega)] at hna
    by_cases hjeq : j = p.length
    · subst hjeq
      have he' : e = .closed t cause := Option.some.inj (by simpa using hj.symm)
      subst he'
      rcases hno_missed i r hi hna with ⟨k, tx, hik, hk, htime, hacks⟩ | hlt_t | hdef
      · rcases htime with hkt | hdef
        · have hklt := (List.getElem?_eq_some_iff.mp hk).1
          exact Or.inl ⟨k, tx, hik, hklt, by rwa [getElem?_snoc_lt hklt], hkt,
            by rwa [take_snoc_le p _ (by omega)]⟩
        · exact Or.inr hdef
      · exact False.elim (by simp [Event.time] at hle; omega)
      · exact Or.inr hdef
    · have hj' : j < p.length := by omega
      rw [getElem?_snoc_lt hj'] at hj
      rcases hackd i j r hij hi hna ⟨e, hj, hle⟩ with ⟨k, tx, hik, hkj, hk, hkt, hacks⟩ | hdef
      · exact Or.inl ⟨k, tx, hik, hkj, by rwa [getElem?_snoc_lt (by omega)], hkt,
          by rwa [take_snoc_le p _ (by omega)]⟩
      · exact Or.inr hdef
  · intro i r hi hna
    have hilt := lt_of_getElem?_snoc_ne hi (by simp)
    rw [getElem?_snoc_lt hilt] at hi
    rw [take_snoc_le p _ (by omega)] at hna
    rcases hno_missed i r hi hna with ⟨k, tx, hik, hk, htime, hacks⟩ | hlt_t | hdef
    · have hklt := (List.getElem?_eq_some_iff.mp hk).1
      exact Or.inl ⟨k, tx, hik, by rwa [getElem?_snoc_lt hklt], htime,
        by rwa [take_snoc_le p _ (by omega)]⟩
    · refine Or.inr ⟨p.length, .closed t cause, hilt, by simp, Or.inl hlt_t, ?_⟩
      rw [List.take_of_length_le (by simp)]
      exact ended_snoc_closed p t cause
    · refine Or.inr ⟨p.length, .closed t cause, hilt, by simp, Or.inr hdef, ?_⟩
      rw [List.take_of_length_le (by simp)]
      exact ended_snoc_closed p t cause

/-- Appending `.wire (.closed t cause)` for `cause = .finished ∨ cause = .timeWaitDone`
preserves `EndpointTraceUntimed` (and leaves only the single `hNoClosed` obligation
at `tr.length`, immediately discharged by `.report t .closedNormally`). -/
theorem endpointTraceUntimed_snoc_closed_normal
    (net : Network) (a : Agreed) (tr : List (Entry Message)) (reopened : Bool)
    (t : Nat) (cause : CloseCause) (hc : cause = .finished ∨ cause = .timeWaitDone)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hno : NoPendingEndpointObligations cfg a tr reopened)
    (hno_abort : tr.any Entry.abortCall = false)
    (ht : ∀ x ∈ tr, x.time ≤ t)
    (hvalid' : ValidTraceUntimed cfgOf secret net tolPpm a (proj (tr ++ [.wire (.closed t cause)]))) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.wire (.closed t cause)]) reopened := by
  let e : Entry Message := .wire (.closed t cause)
  let tr' := tr ++ [e]
  have hnr : e.isReaction = false := rfl
  have htxs_eq : txs (proj tr') = txs (proj tr) := by
    rw [proj_snoc_closed, txs_snoc_closed]
  have hrxs_eq : rxs (proj tr') = rxs (proj tr) := by
    rw [proj_snoc_closed, rxs_snoc_closed]
  have hne_abort : ∀ t0, e ≠ .wire (.closed t0 .abort) := by
    intro t0 h0; rcases hc with rfl | rfl <;> simp [e] at h0
  have hne_to : ∀ t0 c, (c = .timeout ∨ c = .toListenTimeout) → e ≠ .wire (.closed t0 c) := by
    intro t0 c hct h0; rcases hc with rfl | rfl <;> (rcases hct with rfl | rfl <;> simp [e] at h0)
  have hne_uc : ∀ t0, e ≠ .wire (.closed t0 .userClose) := by
    intro t0 h0; rcases hc with rfl | rfl <;> simp [e] at h0
  have hne_cwnd : ∀ t0, e ≠ .wire (.cwndReduced t0) := by
    intro t0 h0; simp [e] at h0
  rcases htr with
    ⟨hShape, hTimes, hCfgV, hTsEq, _,
     hRttClear, hRetxTim, hTimResend, hRttSamp, hRttPerRtt,
     hR1, hR2, hTimClose, hKeepAlive, hCongRec,
     hCaPerRtt, hCwndBnd, hEceTim, hEcnResp, hCwndRed,
     hCloseRep, hUrgRep, hSendUrg, hWinUpd, hUserState,
     hOpen, hPush, ⟨hIcmp, hIcmpPmtu⟩, hIpFields, hLossRec,
     hLocAddr, hRetRoute, hSendData, hSendAfter, hFinAfter,
     hAbortCall, hRecvData, hAbortClose, hRefused, hCloseCall,
     hLossDet, hSynReq, hUserTim, hRepSound, hTsOffer, hChallenge, hIsn⟩
  rcases hno with
    ⟨hNoReset, hNoClosed, hNoUrg, hNoIcmp, hNoClose, hNoR2,
     hNoLoss1, hNoRepairs, hNoLoss2, hNoRtt, hNoUtExp, hNoUtClose⟩
  refine ⟨?_, ?_, hCfgV, hTsEq, hvalid',
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with h | rfl
    · exact hShape x h
    · trivial
  · intro i j hij x y hx hy
    have hjlt : j < tr.length + 1 := by
      have := (List.getElem?_eq_some_iff.mp hy).1; simpa [tr'] using this
    by_cases hjeq : j = tr.length
    · subst hjeq
      have hy' : y = e := Option.some.inj (by simpa [tr'] using hy.symm)
      subst hy'
      rw [getElem?_snoc_lt (by omega)] at hx
      exact ht x (List.mem_of_getElem? hx)
    · rw [getElem?_snoc_lt (by omega)] at hx
      rw [getElem?_snoc_lt (by omega)] at hy
      exact hTimes i j hij x y hx hy
  · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with h | rfl; exact hRttClear pe h; trivial
  · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with h | rfl; exact hRetxTim pe h; trivial
  · intro i j t0 hij hi hne; dsimp only; intro x m hj hsack hmid hlt hdata hretx z hz
    have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
    rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
    rw [take_snoc_le tr e (by omega)] at hne hsack
    rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)] at hlt
    rw [take_snoc_le tr e (by omega)] at hretx hz
    have hmid' : ∀ k, i < k → k < j → ∀ r m', tr[k]? = some (.received r m') →
        r.d.action = .process → r.seg.sackValues = [] := fun k hik hkj r m' hk =>
      hmid k hik hkj r m' (by rwa [getElem?_snoc_lt (by omega)])
    obtain ⟨k, y, n, hik, hkj, hk, hss, hocc⟩ :=
      hTimResend i j t0 hij hi hne x m hj hsack hmid' hlt hdata hretx z hz
    exact ⟨k, y, n, hik, hkj, by rwa [getElem?_snoc_lt (by omega)],
      by rwa [take_snoc_le tr e (by omega)], hocc⟩
  · intro k tk r hk
    have hklt := lt_of_getElem?_snoc_ne hk (by simp [e])
    rw [getElem?_snoc_lt hklt] at hk
    obtain ⟨j, x, m, hjk, htrig, hnrtt, hacks, hdisj⟩ := hRttSamp k tk r hk
    refine ⟨j, x, m, hjk, by rwa [take_snoc_le tr e (by omega)],
      by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)], ?_⟩
    rcases hdisj with ⟨i, s, n, hij, hi, hss, hout, hr, honce⟩ | ⟨hts, hticks⟩
    · exact Or.inl ⟨i, s, n, hij, by rwa [getElem?_snoc_lt (by omega)],
        by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)], hr,
        by rwa [take_snoc_le tr e (by omega)]⟩
    · exact Or.inr ⟨by rwa [take_snoc_le tr e (by omega)], hticks⟩
  · intro i j s n x m hij _ hi hj hss honce hout hsampling
    have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
    rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
    rw [take_snoc_le tr e (by omega)] at hss honce
    rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)] at hout
    have hsamp := (rttSamplingPossible_append a tr [e] i j hjlt).mp hsampling
    obtain ⟨k, hik, hkre, tk, r, hk⟩ := hNoRtt i j s n x m hij hi hj hss honce hout hsamp
    have hklt := (List.getElem?_eq_some_iff.mp hk).1
    exact ⟨k, hik, by rwa [reactionEnd_snoc_nonReaction tr e hnr hjlt], tk, r, by rwa [getElem?_snoc_lt hklt]⟩
  · exact r1Ok_snoc_nonSend cfg a tr e (by intro x m; simp [e]) hR1
  · refine ⟨fun j z n hj hss y hocc hout r2 hr2 => ?_, fun i ti hi _ y heo r2 hr2 hreach hpa => ?_⟩
    · have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
      rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hss hout hr2 ⊢
      exact hR2.1 j z n hj hss y hocc hout r2 hr2
    · have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at heo hr2 hreach hpa
      have hi1 := hNoR2 i ti hi y heo r2 hr2 hreach hpa
      obtain ⟨k, tk, hir, hk⟩ := hR2.2 i ti hi hi1 y heo r2 hr2 hreach hpa
      rcases hk with hk | ⟨hph, hpo, hk⟩
      · have hklt := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)], Or.inl (by rwa [getElem?_snoc_lt hklt])⟩
      · have hklt := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)],
          Or.inr ⟨by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)],
            by rwa [getElem?_snoc_lt hklt]⟩⟩
  · intro i ti c hct hi
    have hilt := lt_of_getElem?_snoc_ne hi (hne_to ti c hct).symm
    rw [getElem?_snoc_lt hilt] at hi
    rw [take_snoc_le tr e (by omega)]
    rcases hTimClose i ti c hct hi with
      ⟨j, te, y, r2, hir, hj, hpa, heo, hr2, hreach, hsyn⟩ | h2 | h3
    · have hjlt := lt_of_inResponse hir
      left
      refine ⟨j, te, y, r2, by rwa [inResponse_snoc_le tr e (by omega)],
        by rwa [getElem?_snoc_lt (by omega)], ?_⟩
      rw [take_snoc_le tr e (by omega)]
      exact ⟨hpa, heo, hr2, hreach, hsyn⟩
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with h | rfl; exact hKeepAlive pe h; trivial
  · refine ⟨fun pe hpe => by
      rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl; exact hCongRec.1 pe h; trivial,
      fun i ti hi hest hcs heo j x m hij hj hss hdata => ?_,
      fun i x m hi hacks hrec hlep pc hpc j s n hij hj hss hdata => ?_,
      fun i ti lim hi pc hpc hcap j s n hij hj hss hdata => ?_⟩
    · have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
      rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hest hcs heo
      rw [take_snoc_le tr e (by omega)] at hss
      obtain ⟨k, tk, cv, hik, hkj, hk, hcwnd, hss2⟩ :=
        hCongRec.2.1 i ti hi hest hcs heo j x m hij hj hss hdata
      exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_snoc_lt (by omega)], hcwnd,
        fun hnr0 => by rw [take_snoc_le tr e (by omega)] at hnr0 ⊢; exact hss2 hnr0⟩
    · have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
      rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hacks hrec hlep hpc
      rw [take_snoc_le tr e (by omega)] at hss
      obtain ⟨k, tk, cv, hik, hkj, hk, hle⟩ :=
        hCongRec.2.2.1 i x m hi hacks hrec hlep pc hpc j s n hij hj hss hdata
      exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_snoc_lt (by omega)], hle⟩
    · have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
      rw [getElem?_snoc_lt (by omega)] at hi
      rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hpc hss
      rw [take_snoc_le tr e (by omega : i + 1 ≤ tr.length)] at hcap
      obtain ⟨k, tk, cv, hik, hkj, hk⟩ :=
        hCongRec.2.2.2 i ti lim hi pc hpc hcap j s n hij hj hss hdata
      exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
  · intro i j s n x m hij hi hj hss hout
    have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
    rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
    rw [take_snoc_le tr e (by omega)] at hss
    rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)] at hout
    have hre_eq := reactionEnd_snoc_nonReaction tr e hnr hjlt
    have hre_le := reactionEnd_le_length tr hjlt
    have hhi_lt : reactionEnd tr j - 1 < tr.length := by
      have : j + 1 ≤ reactionEnd tr j := by unfold reactionEnd; dsimp only; omega
      omega
    dsimp only
    rw [hre_eq, maxSmssInRange_snoc_lt tr e hhi_lt]
    simp only [tr', List.length_append, List.length_singleton]
    rw [List.range_succ, List.filter_append]
    have hfl : (decide (i < tr.length ∧ tr.length ≤ reactionEnd tr j - 1)) = false := by simp; omega
    simp only [hfl, List.filter_cons_of_neg, List.filter_nil, List.append_nil, Bool.false_eq_true, not_false_eq_true]
    refine le_trans (le_of_eq (congrArg List.sum ?_)) (hCaPerRtt i j s n x m hij hi hj hss hout)
    apply List.map_congr_left
    intro k hk
    have hklt : k < tr.length := List.mem_range.mp (List.mem_filter.mp hk).1
    rw [getElem?_snoc_lt hklt, take_snoc_le tr e (by omega)]
  · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with h | rfl; exact hCwndBnd pe h; trivial
  · refine ⟨fun i x m hi hact hece hmay hred cv hcv hcwnd j s n hij hj hnew => ?_,
      fun i x m hi hact hece hmay hred cv hcv hcwnd k tk hik hk hmid => ?_⟩
    · have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hmay hred hcv
      rw [take_snoc_le tr e (by omega)] at hnew
      obtain ⟨k, tk, hik, hkj, hk, hle⟩ :=
        hEceTim.1 i x m hi hact hece hmay hred cv hcv hcwnd j s n hij hj hnew
      exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt (by omega)],
        by rwa [rtoAtReaction_snoc_nonReaction cfg.rto a tr e hnr hilt]⟩
    · have hklt := lt_of_getElem?_snoc_ne hk (by simp [e])
      have hilt : i < tr.length := by omega
      rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hklt] at hk
      rw [take_snoc_le tr e (by omega)] at hmay hred hcv
      have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
          (match e' with | .timerExpired _ => False | _ => True) :=
        fun j hij hjk e' hj => hmid j hij hjk e' (by rwa [getElem?_snoc_lt (by omega)])
      rw [rtoAtReaction_snoc_nonReaction cfg.rto a tr e hnr hilt]
      exact hEceTim.2 i x m hi hact hece hmay hred cv hcv hcwnd k tk hik hk hmid'
  · intro i x m pc hi hact hece hest hmay hcv hred j s n hij hj hss hdata
    have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
    rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
    rw [take_snoc_le tr e (by omega)] at hest hmay hcv hred
    rw [take_snoc_le tr e (by omega)] at hss
    obtain ⟨k, tk, cv, hik, hkj, hk, h1, h2⟩ :=
      hEcnResp i x m pc hi hact hece hest hmay hcv hred j s n hij hj hss hdata
    exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_snoc_lt (by omega)],
      by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)]⟩
  · refine ⟨fun i ti cv pc hi hcv hlt hrec hect j x m hij hj hnsyn hnd hnp => ?_,
      fun i ti hi hest hect j x m hij hj hnsyn hnd hnp => ?_,
      fun i x m pc hi hact hece hest hmay hect hcv hcwnd hred j s n hij hj hnsyn hnd hnp => ?_,
      fun i ti hi => ?_⟩
    · have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
      rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hcv hrec hect
      rw [take_snoc_le tr e (by omega)] at hnd hnp
      obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed.1 i ti cv pc hi hcv hlt hrec hect j x m hij hj hnsyn hnd hnp
      exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
    · have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
      rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hest hect
      rw [take_snoc_le tr e (by omega)] at hnd hnp
      obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed.2.1 i ti hi hest hect j x m hij hj hnsyn hnd hnp
      exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
    · have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
      rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hest hmay hect hcv hred
      rw [take_snoc_le tr e (by omega)] at hnd hnp
      obtain ⟨k, tk, hik, hkj, hk⟩ :=
        hCwndRed.2.2.1 i x m pc hi hact hece hest hmay hect hcv hcwnd hred j s n hij hj hnsyn hnd hnp
      exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
    · have hilt := lt_of_getElem?_snoc_ne hi (hne_cwnd ti).symm
      rw [getElem?_snoc_lt hilt] at hi
      obtain ⟨j, hji, hmid, hdisj⟩ := hCwndRed.2.2.2 i ti hi
      refine ⟨j, hji, fun k hjk hki tk => by rw [getElem?_snoc_lt (by omega)]; exact hmid k hjk hki tk, ?_⟩
      rcases hdisj with ⟨t', cv, pc, hj, hcv, hlt, hrec⟩ | ⟨t', hj⟩ | ⟨t', y, hj⟩ | ⟨x, m, hj, h1, h2, h3, h4⟩
      · exact Or.inl ⟨t', cv, pc, by rwa [getElem?_snoc_lt (by omega)],
          by rwa [take_snoc_le tr e (by omega)], hlt, by rwa [take_snoc_le tr e (by omega)]⟩
      · exact Or.inr (Or.inl ⟨t', by rwa [getElem?_snoc_lt (by omega)]⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨t', y, by rwa [getElem?_snoc_lt (by omega)]⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨x, m, by rwa [getElem?_snoc_lt (by omega)], h1, h2,
          by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)]⟩))
  -- CloseReportOk: notice `i + 1 < tr.length + 1` means `i < tr.length`!
  · intro i hi_lt
    have hilt : i < tr.length := by simp [tr'] at hi_lt; omega
    refine ⟨fun x m hi hact => ?_, fun ti cl hi hfin => ?_⟩
    · rw [getElem?_snoc_lt hilt] at hi
      have hi1 := hNoReset i x m hi hact
      obtain ⟨k, tk, hir, hk⟩ := (hCloseRep i hi1).1 x m hi hact
      have hklt := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)], by rw [getElem?_snoc_lt hklt, take_snoc_le tr e (by omega)]; exact hk⟩
    · rw [getElem?_snoc_lt hilt] at hi
      have hi1 := hNoClosed i ti cl hi hfin
      obtain ⟨k, tk, hir, hk⟩ := (hCloseRep i hi1).2 ti cl hi hfin
      have hklt := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
  · intro i x m hi _ hact; dsimp only; intro hest hfin uOff huo hcu hup
    have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
    rw [getElem?_snoc_lt hilt] at hi
    rw [take_snoc_le tr e (by omega)] at hest hfin huo hcu hup ⊢
    obtain ⟨k, tk, n, hik, hkre, hk, hn⟩ := hNoUrg i x m hi hact hest hfin uOff huo hcu hup
    have hklt := (List.getElem?_eq_some_iff.mp hk).1
    exact ⟨k, tk, n, hik, by rwa [reactionEnd_snoc_nonReaction tr e hnr hilt],
      by rwa [getElem?_snoc_lt hklt], hn⟩
  · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with h | rfl; exact hSendUrg pe h; trivial
  · intro i x m hi; dsimp only; intro hba hwu hall j tj n hji hj hack hnsyn hnrst hmid
    have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
    rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt (by omega)] at hj
    rw [take_snoc_le tr e (by omega)] at hba hwu hall ⊢
    rw [take_snoc_le tr e (by omega)]
    have hmid' : ∀ k, j < k → k < i → ∀ y o, tr[k]? = some (.sent y o) →
        !(y.seg.header.flags.ack && !y.seg.header.flags.syn && !y.seg.header.flags.rst) :=
      fun k hjk hki y o hk => hmid k hjk hki y o (by rwa [getElem?_snoc_lt (by omega)])
    exact hWinUpd i x m hi hba hwu hall j tj n hji hj hack hnsyn hnrst hmid'
  · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with h | rfl; exact hUserState pe h; trivial
  · refine ⟨fun i ti ci hi => ?_, fun i ti ci er hi l b r hci hbad j x m hij hj hsyn => ?_⟩
    · have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
      rw [getElem?_snoc_lt hilt] at hi
      obtain ⟨h1, h2, h3⟩ := hOpen.1 i ti ci hi
      refine ⟨(fun l hl => ?_), (fun b r hci hb hval j x m hij hj hsyn hmid => ?_), h3⟩
      · obtain ⟨hla, hs, hr⟩ := h1 l hl
        refine ⟨hla, fun x m hx => ?_, fun x m hx => ?_⟩
        · rw [List.mem_append, List.mem_singleton] at hx
          rcases hx with h | h; exact hs x m h; simp [e] at h
        · rw [List.mem_append, List.mem_singleton] at hx
          rcases hx with h | h; exact hr x m h; simp [e] at h
      · have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
        rw [getElem?_snoc_lt hjlt] at hj
        have hmid' : ∀ k, i < k → k < j → ∀ y n, tr[k]? = some (.sent y n) →
            y.seg.header.flags.syn = false :=
          fun k hik hkj y n hk => hmid k hik hkj y n (by rwa [getElem?_snoc_lt (by omega)])
        obtain ⟨k, sk, addr, hik, hkj, hk, haddr⟩ := h2 b r hci hb hval j x m hij hj hsyn hmid'
        exact ⟨k, sk, addr, hik, hkj, by rwa [getElem?_snoc_lt (by omega)],
          fun n hjn => haddr n (by rwa [getElem?_snoc_lt hjlt] at hjn)⟩
    · have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
      rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
      obtain ⟨k, tk, l', b', r', hkj, hk⟩ := hOpen.2 i ti ci er hi l b r hci hbad j x m hij hj hsyn
      exact ⟨k, tk, l', b', r', hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
  · intro hnf pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with h | rfl; exact hPush hnf pe h; trivial
  · refine ⟨⟨fun i ti ci hi => ?_, fun i ti ie hi _ => ?_⟩, ?_⟩
    · have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
      rw [getElem?_snoc_lt hilt] at hi; exact hIcmp.1 i ti ci hi
    · have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
      rw [getElem?_snoc_lt hilt] at hi
      refine ⟨fun hsoft hinf hron => ?_, fun hsoft k hik hrep => ?_⟩
      · rw [take_snoc_le tr e (by omega)] at hinf hron
        have hi1 := hNoIcmp i ti ie hi hsoft hinf hron
        obtain ⟨t', ht'⟩ := (hIcmp.2 i ti ie hi hi1).1 hsoft hinf hron
        exact ⟨t', by rwa [getElem?_snoc_lt hi1]⟩
      · refine ⟨fun x m hk hrst => ?_, fun tk hk => ?_⟩
        · have hklt := lt_of_getElem?_snoc_ne hk (by simp [e])
          rw [getElem?_snoc_lt hklt] at hk; rw [take_snoc_le tr e (by omega)]
          have hrep' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) := fun j hij hjk => by
            obtain ⟨t', r, hj⟩ := hrep j hij hjk; exact ⟨t', r, by rwa [getElem?_snoc_lt (by omega)] at hj⟩
          exact ((hIcmp.2 i ti ie hi (by omega)).2 hsoft k hik hrep').1 x m hk hrst
        · have hklt := lt_of_getElem?_snoc_ne hk (hne_abort tk).symm
          rw [getElem?_snoc_lt hklt] at hk
          have hrep' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) := fun j hij hjk => by
            obtain ⟨t', r, hj⟩ := hrep j hij hjk; exact ⟨t', r, by rwa [getElem?_snoc_lt (by omega)] at hj⟩
          exact ((hIcmp.2 i ti ie hi (by omega)).2 hsoft k hik hrep').2 tk hk
    · exact hIcmpPmtu.append_neutral [e]
        (fun idx ti ie => by cases idx <;> simp [e])
        (fun idx ti lim => by cases idx <;> simp [e])
  · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with h | rfl; exact hIpFields pe h; trivial
  · refine ⟨fun i ti y hi _ hep => ?_, ?_,
      fun i x m hi hrep _ => ?_, fun i x m hi hrep k tk cv hrek hk hcub hmid pc hpc => ?_,
      fun i j s n x m hi hrep i' hii' hi'j hi' hss x' m' hj hout hmid => ?_,
      fun i ti y hi _ => ?_,
      fun i s n ep r hi hss hep hmin => ?_⟩
    · have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
      rw [getElem?_snoc_lt hilt] at hi; rw [take_snoc_le tr e (by omega)] at hep ⊢
      obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoLoss1 i ti y hi hep
      have hklt := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, hik, by rwa [reactionEnd_snoc_nonReaction tr e hnr hilt],
        by rwa [getElem?_snoc_lt hklt], hle⟩
    · exact recoveryRoundOk_snoc_nonSend hLossRec.2.1 (fun _ _ h => by simp [e] at h)
    · have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
      rw [getElem?_snoc_lt hilt] at hi; rw [take_snoc_le tr e (by omega)] at hrep
      obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoRepairs i x m hi hrep
      have hklt := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, hik, by rwa [reactionEnd_snoc_nonReaction tr e hnr hilt],
        by rwa [getElem?_snoc_lt hklt], hle⟩
    · have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
      have hklt := lt_of_getElem?_snoc_ne hk (by simp [e])
      rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hklt] at hk
      rw [take_snoc_le tr e (by omega)] at hrep; rw [take_snoc_le tr e (by omega)] at hcub hpc
      rw [reactionEnd_snoc_nonReaction tr e hnr hilt] at hrek
      have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
          (match e' with
           | .lossDetected _ _ | .timerExpired _ => False
           | .congestion _ c' =>
               reactionEnd tr i ≤ j →
               ∀ pc', congestionNow (tr.take j) = some pc' → pc'.cwnd ≤ c'.cwnd
           | _ => True) := by
        intro j hij hjk e' hj
        have hm := hmid j hij hjk e' (by rwa [getElem?_snoc_lt (by omega)])
        cases e' with
        | congestion t' c' =>
          intro hre pc' hpc'
          exact hm (by rwa [reactionEnd_snoc_nonReaction tr e hnr hilt]) pc'
            (by rwa [take_snoc_le tr e (by omega)])
        | _ => exact hm
      exact hLossRec.2.2.2.1 i x m hi hrep k tk cv hrek hk hcub hmid' pc hpc
    · have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
      have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
      rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt (by omega)] at hi'; rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hrep; rw [take_snoc_le tr e (by omega)] at hss
      rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)] at hout
      have hre_eq := reactionEnd_snoc_nonReaction tr e hnr hjlt
      have hre_le := reactionEnd_le_length tr hjlt
      have hhi_lt : reactionEnd tr j - 1 < tr.length := by
        have : j + 1 ≤ reactionEnd tr j := by unfold reactionEnd; dsimp only; omega
        omega
      rw [hre_eq] at hmid ⊢
      rw [maxSmssInRange_snoc_lt tr e hhi_lt]
      simp only [tr', List.length_append, List.length_singleton]
      rw [List.range_succ, List.filter_append]
      have hfl : (decide (i' < tr.length ∧ tr.length ≤ reactionEnd tr j - 1)) = false := by simp; omega
      simp only [List.filter_cons, List.filter_nil, hfl, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      have hmid' : ∀ k, i < k → k ≤ reactionEnd tr j - 1 → ∀ e', tr[k]? = some e' →
          (match e' with
           | .lossDetected _ _ | .timerExpired _ => False
           | .congestion _ c' =>
               reactionEnd tr i ≤ k →
               ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
           | _ => True) := by
        intro k hik hkh e' hk
        have hm := hmid k hik hkh e' (by rwa [getElem?_snoc_lt (by omega)])
        cases e' with
        | congestion t' c' =>
          intro hre pc' hpc'
          exact hm (by rwa [reactionEnd_snoc_nonReaction tr e hnr hilt]) pc'
            (by rwa [take_snoc_le tr e (by omega)])
        | _ => exact hm
      refine le_trans (le_of_eq (congrArg List.sum ?_))
        (hLossRec.2.2.2.2.1 i j s n x m hi hrep i' hii' hi'j hi' hss x' m' hj hout hmid')
      apply List.map_congr_left
      intro k hk
      have hklt : k < tr.length := List.mem_range.mp (List.mem_filter.mp hk).1
      rw [getElem?_snoc_lt hklt, take_snoc_le tr e (by omega)]
    · dsimp only; intro hdisj
      have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
      rw [getElem?_snoc_lt hilt] at hi; rw [take_snoc_le tr e (by omega)] at hdisj ⊢
      obtain ⟨k, tk, cv, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ := hNoLoss2 i ti y hi hdisj
      have hklt := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, pc, hik, by rwa [reactionEnd_snoc_nonReaction tr e hnr hilt],
        by rwa [getElem?_snoc_lt hklt], hpc, h1, h2, h3, h4⟩
    · have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hss hep hmin
      simp only [tr', List.length_append, List.length_singleton]
      rw [List.range_succ, List.filter_append]
      simp only [List.filter_cons, List.filter_nil, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem?_cons_zero, e, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        List.append_nil]
      refine le_trans (le_of_eq (congrArg List.length ?_))
        (hLossRec.2.2.2.2.2.2 i s n ep r hi hss hep hmin)
      apply List.filter_congr
      intro k hk
      have hklt : k < tr.length := List.mem_range.mp hk
      rw [getElem?_snoc_lt hklt, take_snoc_le tr e (by omega)]
  · intro i j x m hij hj
    have hjlt := lt_of_getElem?_snoc_ne hj (by simp [e])
    rw [getElem?_snoc_lt hjlt] at hj
    obtain ⟨h1, h2⟩ := hLocAddr i j x m hij hj
    exact ⟨fun y n hi => h1 y n (by rwa [getElem?_snoc_lt (by omega)] at hi),
      fun y n hi => h2 y n (by rwa [getElem?_snoc_lt (by omega)] at hi)⟩
  · intro x m hx
    rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with h | h; exact hRetRoute x m h; simp [e] at h
  · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with h | rfl; exact hSendData pe h; trivial
  · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with h | rfl; exact hSendAfter pe h; trivial
  · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with h | rfl; exact hFinAfter pe h; trivial
  · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with h | rfl; exact hAbortCall pe h; intro hab; rw [hno_abort] at hab; cases hab
  · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with h | rfl; exact hRecvData pe h; trivial
  · intro i ti hi
    have hilt := lt_of_getElem?_snoc_ne hi (hne_abort ti).symm
    rw [getElem?_snoc_lt hilt] at hi
    rcases hAbortClose i ti hi with
      ⟨j, hji, tj, hj⟩ | ⟨j, hji, tj, bs, er, hj, hrec, ht1, hr1⟩ |
      ⟨j, hji, tj, ie, hj, hhard, hinf⟩ | ⟨j, hji, tj, hj, hrcvd⟩ | ⟨j, hji, tj, hj⟩ | ⟨j, hji, xr, mr, hj, hab⟩
    · exact Or.inl ⟨j, hji, tj, by rwa [getElem?_snoc_lt (by omega)]⟩
    · exact Or.inr (Or.inl ⟨j, hji, tj, bs, er, by rwa [getElem?_snoc_lt (by omega)], hrec,
        by rw [htxs_eq]; exact ht1, by rw [hrxs_eq]; exact hr1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨j, hji, tj, ie, by rwa [getElem?_snoc_lt (by omega)], hhard,
        by rwa [take_snoc_le tr e (by omega)]⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hji, tj, by rwa [getElem?_snoc_lt (by omega)],
        by rwa [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)]⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hji, tj, by rwa [getElem?_snoc_lt (by omega)]⟩))))
    · have hjl := TcpProtoSpec.lt_of_inResponse hji
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j,
        by rw [TcpProtoSpec.inResponse_append _ _ j i (by omega)]; exact hji, xr, mr, by rwa [getElem?_snoc_lt (by omega)],
        by rwa [take_snoc_le tr e (by omega)]⟩))))
  · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with h | rfl; exact hRefused pe h; trivial
  · refine ⟨fun i ti hi => ?_, fun i ti hi hlv hph => ?_⟩
    · have hilt := lt_of_getElem?_snoc_ne hi (hne_uc ti).symm
      rw [getElem?_snoc_lt hilt] at hi
      obtain ⟨j, tj, hij, hj, hlv⟩ := hCloseCall.1 i ti hi
      exact ⟨j, tj, hij, by rwa [getElem?_snoc_lt (by omega)], by rwa [take_snoc_le tr e (by omega)]⟩
    · have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
      rw [getElem?_snoc_lt hilt] at hi; rw [take_snoc_le tr e (by omega)] at hlv hph ⊢
      obtain ⟨hi1, hi2⟩ := hNoClose i ti hi hlv hph
      refine ⟨fun _ => ?_, fun hq _ => ?_⟩
      · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).1 hi1
        have hklt := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
      · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).2 hq (hi2 hq)
        have hklt := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
  · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with h | rfl; exact hLossDet pe h; trivial
  · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with h | rfl; exact hSynReq pe h; trivial
  · refine ⟨fun i ti hi hexp => ?_, fun i ti hi hexp _ => ?_⟩
    · have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
      rw [getElem?_snoc_lt hilt] at hi; rw [take_snoc_le tr e (by omega)] at hexp
      have hi2 := hNoUtExp i ti hi hexp
      refine ⟨fun _ => ?_, fun _ => ?_⟩
      · obtain ⟨k, tk, hir, hk, hns⟩ := (hUserTim.1 i ti hi hexp).1 (by omega)
        have hklt := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt hklt],
          fun j hij hjk x m => by rw [getElem?_snoc_lt (by omega)]; exact hns j hij hjk x m⟩
      · obtain ⟨k, tk, hir, hk⟩ := (hUserTim.1 i ti hi hexp).2 hi2
        have hklt := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
    · have hilt := lt_of_getElem?_snoc_ne hi (hne_to ti .timeout (Or.inl rfl)).symm
      rw [getElem?_snoc_lt hilt] at hi; rw [take_snoc_le tr e (by omega)] at hexp
      obtain ⟨k, tk, hk, hdisj⟩ := hNoUtClose i ti hi hexp
      have hklt := (List.getElem?_eq_some_iff.mp hk).1
      refine ⟨k, tk, by rwa [getElem?_snoc_lt hklt], ?_⟩
      rcases hdisj with hir | ⟨j, te, hji, hj, hir1, hir2⟩
      · exact Or.inl (by rwa [inResponse_snoc_le tr e (by omega)])
      · exact Or.inr ⟨j, te, hji, by rwa [getElem?_snoc_lt (by omega)],
          by rwa [inResponse_snoc_le tr e (by omega)], by rwa [inResponse_snoc_le tr e (by omega)]⟩
  · intro i ti r hi
    have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
    rw [getElem?_snoc_lt hilt] at hi
    have hrs := hRepSound i ti r hi
    cases r with
    | closedNormally =>
      obtain ⟨j, tc, cl, hir, hj, hfin⟩ := hrs
      have hji := lt_of_inResponse hir
      exact ⟨j, tc, cl, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt (by omega)], hfin⟩
    | aborted =>
      rcases hrs with ⟨j, x, m, hir, hj, hact⟩ | ⟨j, tc, hir, hj⟩ | ⟨j, tc, hir, hj⟩ |
        ⟨j, tu, hir, hj⟩ | ⟨j, trc, hir, hj⟩
      · have hji := lt_of_inResponse hir
        exact Or.inl ⟨j, x, m, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt (by omega)], hact⟩
      · have hji := lt_of_inResponse hir
        exact Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt (by omega)]⟩)
      · have hji := lt_of_inResponse hir
        exact Or.inr (Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt (by omega)]⟩))
      · have hji := lt_of_inResponse hir
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, tu, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt (by omega)]⟩)))
      · have hji := lt_of_inResponse hir
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, trc, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt (by omega)]⟩)))
    | refused =>
      obtain ⟨j, x, m, hir, hj, hact, hph⟩ := hrs
      have hji := lt_of_inResponse hir
      exact ⟨j, x, m, by rwa [inResponse_snoc_le tr e (by omega)],
        by rwa [getElem?_snoc_lt (by omega)], hact,
        by rwa [take_snoc_le tr e (by omega)]⟩
    | closing =>
      obtain ⟨j, tu, hir, hj, hph, hq⟩ := hrs
      have hji := lt_of_inResponse hir
      exact ⟨j, tu, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt (by omega)],
        by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)]⟩
    | urgent n =>
      obtain ⟨j, x, m, hji, hire, hj, hact, hest, hfin, uOff, huo, hcu, hup, hn⟩ := hrs
      exact ⟨j, x, m, hji, by rwa [reactionEnd_snoc_nonReaction tr e hnr (by omega)],
        by rwa [getElem?_snoc_lt (by omega)], hact,
        by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)],
        uOff, by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)],
        by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)]⟩
    | icmp ipv6 typ code =>
      obtain ⟨j, t0, ie, hir, hj, h1, h2, h3, h4, h5⟩ := hrs
      have hji := lt_of_inResponse hir
      exact ⟨j, t0, ie, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt (by omega)],
        h1, h2, h3, h4, by rwa [take_snoc_le tr e (by omega)]⟩
    | excessiveRetransmission => rw [take_snoc_le tr e (by omega)]; exact hrs
    | userTimeout =>
      rcases hrs with ⟨j, te, hir, hj, hexp⟩ | ⟨j, tc, hir, hj, hexp⟩
      · have hji := lt_of_inResponse hir
        exact Or.inl ⟨j, te, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt (by omega)],
          by rwa [take_snoc_le tr e (by omega)]⟩
      · have hji := lt_of_inResponse hir
        exact Or.inr ⟨j, tc, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt (by omega)],
          by rwa [take_snoc_le tr e (by omega)]⟩
    | abandoned n =>
      obtain ⟨j, x, m, hir, hj, hact, hrstq, hposq, hleq⟩ := hrs
      have hji := lt_of_inResponse hir
      exact ⟨j, x, m, by rwa [inResponse_snoc_le tr e (by omega)],
        by rwa [getElem?_snoc_lt (by omega)], hact, hrstq,
        by rwa [take_snoc_le tr e (by omega)],
        by rwa [take_snoc_le tr e (by omega)]⟩
  · exact timestampOfferOk_snoc (fun _ _ h => by cases h) (fun _ _ h => by cases h) hTsOffer
  · exact hChallenge.snoc_nonReceive (fun _ _ h => by simp [e] at h)
  · exact hIsn.snoc_nonSend (fun _ _ h => by simp [e] at h)

private theorem endpointTraceUntimed_and_noPending_snoc_report_after_close
    (net : Network) (a : Agreed) (tr : List (Entry Message)) (reopened : Bool)
    (t : Nat) (cause : CloseCause) (rep : Report) (hc : cause ≠ .timeout)
    (normal : cause = .finished ∨ cause = .timeWaitDone → rep = .closedNormally)
    (noQuench : ∀ code, rep ≠ .icmp false 4 code)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.wire (.closed t cause)]) reopened)
    (hno : NoPendingEndpointObligations cfg a tr reopened)
    (ht : ∀ x ∈ tr, x.time ≤ t)
    (sound : ∀ i u r, i = tr.length + 1 →
      let grown := tr ++ [.wire (.closed t cause)] ++ [.report t rep]
      grown[i]? = some (.report u r) →
      match r with
      | .closedNormally =>
        ∃ j tc c, inResponse grown j i = true ∧ grown[j]? = some (.wire (.closed tc c)) ∧
          (c = .finished ∨ c = .timeWaitDone)
      | .icmp ipv6 typ code =>
        ∃ j ti e, inResponse grown j i = true ∧ grown[j]? = some (.icmp ti e) ∧
          e.ipv6 = ipv6 ∧ e.type = typ ∧ e.code = code ∧
          e.sourceQuench = false ∧ e.seqInFlight a (proj (grown.take j)) = true
      | _ => False)
    (kind : rep = .closedNormally ∨ ∃ v6 typ code, rep = .icmp v6 typ code) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a
      (tr ++ [.wire (.closed t cause)] ++ [.report t rep]) reopened ∧
    NoPendingEndpointObligations cfg a
      (tr ++ [.wire (.closed t cause)] ++ [.report t rep]) reopened := by
  set tr1 := tr ++ [.wire (.closed t cause)] with htr1_def
  let rpt : Entry Message := .report t rep
  let tr2 := tr1 ++ [rpt]
  have htr1_len : tr1.length = tr.length + 1 := by simp [htr1_def]
  have hproj : proj tr2 = proj tr1 := by
    simp [tr2, rpt, proj, List.filterMap_append, Entry.event?]
  -- Key firewall: `.wire (.closed t cause)` at `tr.length` has `isReaction = false`,
  -- so for EVERY `j < tr.length`, `reactionEnd tr2 j = reactionEnd tr1 j`!
  have hre_eq : ∀ j, j < tr.length → reactionEnd tr2 j = reactionEnd tr1 j := by
    intro j hj
    unfold reactionEnd
    dsimp only
    have hdrop : tr2.drop (j + 1) = (tr.drop (j + 1) ++ [.wire (.closed t cause)]) ++ [rpt] := by
      simp [tr2, htr1_def, List.drop_append_of_le_length (show j + 1 ≤ tr.length by omega)]
    have hdrop1 : tr1.drop (j + 1) = tr.drop (j + 1) ++ [.wire (.closed t cause)] := by
      simp [htr1_def, List.drop_append_of_le_length (show j + 1 ≤ tr.length by omega)]
    rw [hdrop, hdrop1]
    have htw : ∀ (xs : List (Entry Message)),
        ((xs ++ [Entry.wire (.closed t cause)]) ++ [rpt]).takeWhile Entry.isReaction =
          (xs ++ [Entry.wire (.closed t cause)]).takeWhile Entry.isReaction := by
      intro xs
      induction xs with
      | nil => rfl
      | cons u v ihv =>
        simp only [List.cons_append, List.takeWhile_cons]
        cases Entry.isReaction u with
        | true => simp [List.append_assoc] at ihv ⊢; exact ihv
        | false => rfl
    rw [htw]
  have hre_le : ∀ j, j < tr.length → reactionEnd tr1 j ≤ tr.length := by
    intro j hj
    rw [htr1_def]
    have h1 := reactionEnd_snoc_nonReaction tr (.wire (.closed t cause)) rfl hj
    have h2 := reactionEnd_le_length tr hj
    rw [h1]; exact h2
  have hget1 : ∀ k < tr.length, tr1[k]? = tr[k]? := fun k hk => by rw [htr1_def, getElem?_snoc_lt hk]
  have htake1 : ∀ k ≤ tr.length, tr1.take k = tr.take k := fun k hk => by rw [htr1_def, take_snoc_le tr _ hk]
  have hre1_tr : ∀ j < tr.length, reactionEnd tr1 j = reactionEnd tr j := fun j hj => by
    rw [htr1_def, reactionEnd_snoc_nonReaction tr _ rfl hj]
  have hinr1 : ∀ a b, b ≤ tr.length → inResponse tr1 a b = inResponse tr a b := fun a b hb => by
    rw [htr1_def, inResponse_snoc_le tr _ hb]
  have hne_last : ∀ (x : Entry Message), x ≠ .wire (.closed t cause) → ∀ i, tr1[i]? = some x → i < tr.length := by
    intro x hne i hi
    rw [htr1_def] at hi
    exact lt_of_getElem?_snoc_ne hi hne
  rcases htr with
    ⟨hShape, hTimes, hCfgV, hTsEq, hVal,
     hRttClear, hRetxTim, hTimResend, hRttSamp, hRttPerRtt,
     hR1, hR2, hTimClose, hKeepAlive, hCongRec,
     hCaPerRtt, hCwndBnd, hEceTim, hEcnResp, hCwndRed,
     hCloseRep, hUrgRep, hSendUrg, hWinUpd, hUserState,
     hOpen, hPush, ⟨hIcmp, hIcmpPmtu⟩, hIpFields, hLossRec,
     hLocAddr, hRetRoute, hSendData, hSendAfter, hFinAfter,
     hAbortCall, hRecvData, hAbortClose, hRefused, hCloseCall,
     hLossDet, hSynReq, hUserTim, hRepSound, hTsOffer, hChallenge, hIsn⟩
  rcases hno with
    ⟨hNoReset, hNoClosed, hNoUrg, hNoIcmp, hNoClose, hNoR2,
     hNoLoss1, hNoRepairs, hNoLoss2, hNoRtt, hNoUtExp, hNoUtClose⟩
  have hne_abort : ∀ t0, rpt ≠ .wire (.closed t0 .abort) := fun _ h => by simp [rpt] at h
  have hne_to : ∀ t0 c, (c = .timeout ∨ c = .toListenTimeout) → rpt ≠ .wire (.closed t0 c) :=
    fun _ _ _ h => by simp [rpt] at h
  have hne_cl : ∀ t0 c, rpt ≠ .wire (.closed t0 c) := fun _ _ h => by simp [rpt] at h
  have hne_recv : ∀ x m, rpt ≠ .received x m := fun _ _ h => by simp [rpt] at h
  have hne_sent : ∀ x m, rpt ≠ .sent x m := fun _ _ h => by simp [rpt] at h
  have hne_icmp : ∀ t0 ie, rpt ≠ .icmp t0 ie := fun _ _ h => by simp [rpt] at h
  have hne_tim : ∀ t0, rpt ≠ .timerExpired t0 := fun _ h => by simp [rpt] at h
  have hne_loss : ∀ t0 y, rpt ≠ .lossDetected t0 y := fun _ _ h => by simp [rpt] at h
  have hne_user : ∀ t0 c, rpt ≠ .user t0 c := fun _ _ h => by simp [rpt] at h
  have hne_ref : ∀ t0 c er, rpt ≠ .refused t0 c er := fun _ _ _ h => by simp [rpt] at h
  have hne_rtt : ∀ t0 r, rpt ≠ .rtt t0 r := fun _ _ h => by simp [rpt] at h
  have hne_cong : ∀ t0 c, rpt ≠ .congestion t0 c := fun _ _ h => by simp [rpt] at h
  have hne_cwnd : ∀ t0, rpt ≠ .wire (.cwndReduced t0) := fun _ h => by simp [rpt] at h
  have ht1 : ∀ x ∈ tr1, x.time ≤ t := by
    intro x hx
    rw [htr1_def, List.mem_append, List.mem_singleton] at hx
    rcases hx with h | rfl; exact ht x h; exact Nat.le_refl _
  constructor
  · refine ⟨?_, ?_, hCfgV, hTsEq, by rw [hproj]; exact hVal,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with h | rfl; exact hShape x h; trivial
    · intro i j hij x y hx hy
      have hjlt : j < tr1.length + 1 := by
        have hlen := (List.getElem?_eq_some_iff.mp hy).1
        simp only [tr2, List.length_append, List.length_singleton] at hlen
        exact hlen
      by_cases hjeq : j = tr1.length
      · subst hjeq
        have hy' : y = rpt := by
          rw [List.getElem?_append_right (Nat.le_refl _),
            Nat.sub_self, List.getElem?_cons_zero] at hy
          exact (Option.some.inj hy).symm
        subst hy'
        rw [getElem?_snoc_lt (by omega)] at hx
        exact ht1 x (List.mem_of_getElem? hx)
      · rw [getElem?_snoc_lt (by omega)] at hx; rw [getElem?_snoc_lt (by omega)] at hy
        exact hTimes i j hij x y hx hy
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl; exact hRttClear pe h; trivial
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl; exact hRetxTim pe h; trivial
    · intro i j t0 hij hi hne; dsimp only; intro x m hj hsack hmid hlt hdata hretx z hz
      have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent x m).symm
      rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr1 rpt (by omega)] at hne hsack
      rw [take_snoc_le tr1 rpt (by omega), take_snoc_le tr1 rpt (by omega)] at hlt
      rw [take_snoc_le tr1 rpt (by omega)] at hretx hz
      have hmid' : ∀ k, i < k → k < j → ∀ r m', tr1[k]? = some (.received r m') →
          r.d.action = .process → r.seg.sackValues = [] := fun k hik hkj r m' hk =>
        hmid k hik hkj r m' (by rwa [getElem?_snoc_lt (by omega)])
      obtain ⟨k, y, n, hik, hkj, hk, hss, hocc⟩ :=
        hTimResend i j t0 hij hi hne x m hj hsack hmid' hlt hdata hretx z hz
      exact ⟨k, y, n, hik, hkj, by rwa [getElem?_snoc_lt (by omega)],
        by rwa [take_snoc_le tr1 rpt (by omega)], hocc⟩
    · intro k tk r hk
      have hklt := lt_of_getElem?_snoc_ne hk (hne_rtt tk r).symm
      rw [getElem?_snoc_lt hklt] at hk
      obtain ⟨j, x, m, hjk, htrig, hnrtt, hacks, hdisj⟩ := hRttSamp k tk r hk
      refine ⟨j, x, m, hjk, by rwa [take_snoc_le tr1 rpt (by omega)],
        by rwa [take_snoc_le tr1 rpt (by omega)], by rwa [take_snoc_le tr1 rpt (by omega)], ?_⟩
      rcases hdisj with ⟨i, s, n, hij, hi, hss, hout, hr, honce⟩ | ⟨hts, hticks⟩
      · exact Or.inl ⟨i, s, n, hij, by rwa [getElem?_snoc_lt (by omega)],
          by rwa [take_snoc_le tr1 rpt (by omega)], by rwa [take_snoc_le tr1 rpt (by omega)], hr,
          by rwa [take_snoc_le tr1 rpt (by omega)]⟩
      · exact Or.inr ⟨by rwa [take_snoc_le tr1 rpt (by omega)], hticks⟩
    · intro i j s n x m hij _ hi hj hss honce hout hsampling
      have hjlt := lt_of_getElem?_snoc_ne hj (hne_recv x m).symm
      rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
      have hjlt0 := hne_last (.received x m) (by simp) j hj
      rw [hget1 i (by omega)] at hi; rw [hget1 j hjlt0] at hj
      rw [take_snoc_le tr1 rpt (by omega)] at hss honce
      rw [take_snoc_le tr1 rpt (by omega), take_snoc_le tr1 rpt (by omega)] at hout
      rw [htake1 i (by omega)] at hss
      rw [htake1 j (by omega)] at honce
      rw [htake1 j (by omega), htake1 (j + 1) (by omega)] at hout
      have hsamp := (rttSamplingPossible_append a tr [.wire (.closed t cause)] i j hjlt0).mp
        (by simpa only [htr1_def] using
          (rttSamplingPossible_append a tr1 [rpt] i j hjlt).mp hsampling)
      obtain ⟨k, hik, hkre, tk, r, hk⟩ := hNoRtt i j s n x m hij hi hj hss honce hout hsamp
      have hklt := (List.getElem?_eq_some_iff.mp hk).1
      rw [hre_eq j hjlt0, hre1_tr j hjlt0]
      exact ⟨k, hik, hkre, tk, r, by rw [getElem?_snoc_lt (by omega), hget1 k hklt]; exact hk⟩
    · exact r1Ok_snoc_nonSend cfg a tr1 rpt hne_sent hR1
    · refine ⟨fun j z n hj hss y hocc hout r2 hr2 => ?_, fun i ti hi _ y heo r2 hr2 hreach hpa => ?_⟩
      · have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent z n).symm
        rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr1 rpt (by omega)] at hss hout hr2 ⊢
        exact hR2.1 j z n hj hss y hocc hout r2 hr2
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_tim ti).symm
        rw [getElem?_snoc_lt hilt] at hi
        have hilt0 := hne_last (.timerExpired ti) (by simp) i hi
        rw [take_snoc_le tr1 rpt (by omega)] at heo hr2 hreach hpa
        have hi1 : i + 1 < tr1.length := by simp [htr1_def]; omega
        obtain ⟨k, tk, hir, hk⟩ := hR2.2 i ti hi hi1 y heo r2 hr2 hreach hpa
        rcases hk with hk | ⟨hph, hpo, hk⟩
        · have hklt := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le tr1 rpt (by omega)], Or.inl (by rwa [getElem?_snoc_lt hklt])⟩
        · have hklt := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le tr1 rpt (by omega)],
            Or.inr ⟨by rwa [take_snoc_le tr1 rpt (by omega)], by rwa [take_snoc_le tr1 rpt (by omega)],
              by rwa [getElem?_snoc_lt hklt]⟩⟩
    · intro i ti c hct hi
      have hilt := lt_of_getElem?_snoc_ne hi (hne_to ti c hct).symm
      rw [getElem?_snoc_lt hilt] at hi; rw [take_snoc_le tr1 rpt (by omega)]
      rcases hTimClose i ti c hct hi with
        ⟨j, te, y, r2, hir, hj, hpa, heo, hr2, hreach, hsyn⟩ | h2 | h3
      · have hjlt := lt_of_inResponse hir
        left
        refine ⟨j, te, y, r2, by rwa [inResponse_snoc_le tr1 rpt (by omega)],
          by rwa [getElem?_snoc_lt (by omega)], ?_⟩
        rw [take_snoc_le tr1 rpt (by omega)]
        exact ⟨hpa, heo, hr2, hreach, hsyn⟩
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl; exact hKeepAlive pe h; trivial
    · refine ⟨fun pe hpe => by
        rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
        rcases hpe with h | rfl; exact hCongRec.1 pe h; trivial,
        fun i ti hi hest hcs heo j x m hij hj hss hdata => ?_,
        fun i x m hi hacks hrec hlep pc hpc j s n hij hj hss hdata => ?_,
        fun i ti lim hi pc hpc hcap j s n hij hj hss hdata => ?_⟩
      · have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent x m).symm
        rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr1 rpt (by omega)] at hest hcs heo; rw [take_snoc_le tr1 rpt (by omega)] at hss
        obtain ⟨k, tk, cv, hik, hkj, hk, hcwnd, hss2⟩ :=
          hCongRec.2.1 i ti hi hest hcs heo j x m hij hj hss hdata
        exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_snoc_lt (by omega)], hcwnd,
          fun hnr0 => by rw [take_snoc_le tr1 rpt (by omega)] at hnr0 ⊢; exact hss2 hnr0⟩
      · have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent s n).symm
        rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr1 rpt (by omega)] at hacks hrec hlep hpc; rw [take_snoc_le tr1 rpt (by omega)] at hss
        obtain ⟨k, tk, cv, hik, hkj, hk, hle⟩ :=
          hCongRec.2.2.1 i x m hi hacks hrec hlep pc hpc j s n hij hj hss hdata
        exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_snoc_lt (by omega)], hle⟩
      · have hjlt := lt_of_getElem?_snoc_ne hj (by simp [rpt])
        rw [getElem?_snoc_lt (by omega)] at hi
        rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr1 rpt (by omega)] at hpc hss
        rw [take_snoc_le tr1 rpt (by omega : i + 1 ≤ tr1.length)] at hcap
        obtain ⟨k, tk, cv, hik, hkj, hk⟩ :=
          hCongRec.2.2.2 i ti lim hi pc hpc hcap j s n hij hj hss hdata
        exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
    · intro i j s n x m hij hi hj hss hout
      have hjlt := lt_of_getElem?_snoc_ne hj (hne_recv x m).symm
      rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
      have hjlt0 := hne_last (.received x m) (by simp) j hj
      rw [take_snoc_le tr1 rpt (by omega)] at hss
      rw [take_snoc_le tr1 rpt (by omega), take_snoc_le tr1 rpt (by omega)] at hout
      have hre1 := hre_eq j hjlt0
      have hle1 := hre_le j hjlt0
      have hhi_lt : reactionEnd tr1 j - 1 < tr1.length := by omega
      dsimp only
      rw [hre1, maxSmssInRange_snoc_lt tr1 rpt hhi_lt]
      simp only [tr2, List.length_append, List.length_singleton]
      rw [List.range_succ, List.filter_append]
      have hfl : (decide (i < tr1.length ∧ tr1.length ≤ reactionEnd tr1 j - 1)) = false := by simp; omega
      simp only [List.filter_cons, List.filter_nil, hfl, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      refine le_trans (le_of_eq (congrArg List.sum ?_)) (hCaPerRtt i j s n x m hij hi hj hss hout)
      apply List.map_congr_left
      intro k hk
      have hklt : k < tr1.length := List.mem_range.mp (List.mem_filter.mp hk).1
      rw [getElem?_snoc_lt hklt, take_snoc_le tr1 rpt (by omega)]
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl; exact hCwndBnd pe h; trivial
    · refine ⟨fun i x m hi hact hece hmay hred cv hcv hcwnd j s n hij hj hnew => ?_,
        fun i x m hi hact hece hmay hred cv hcv hcwnd k tk hik hk hmid => ?_⟩
      · have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent s n).symm
        rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
        have hilt0 := hne_last (.received x m) (by simp) i hi
        rw [take_snoc_le tr1 rpt (by omega)] at hmay hred hcv; rw [take_snoc_le tr1 rpt (by omega)] at hnew
        obtain ⟨k, tk, hik, hkj, hk, hle⟩ :=
          hEceTim.1 i x m hi hact hece hmay hred cv hcv hcwnd j s n hij hj hnew
        have hrt : rtoAtReaction cfg.rto a tr2 i = rtoAtReaction cfg.rto a tr1 i := by
          unfold rtoAtReaction
          rw [hre_eq i hilt0, take_snoc_le tr1 rpt (by have := hre_le i hilt0; omega)]
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt (by omega)], by rwa [hrt]⟩
      · have hklt := lt_of_getElem?_snoc_ne hk (hne_tim tk).symm
        rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hklt] at hk
        have hilt0 := hne_last (.received x m) (by simp) i hi
        rw [take_snoc_le tr1 rpt (by omega)] at hmay hred hcv
        have hmid' : ∀ j, i < j → j < k → ∀ e', tr1[j]? = some e' →
            (match e' with | .timerExpired _ => False | _ => True) :=
          fun j hij hjk e' hj => hmid j hij hjk e' (by rwa [getElem?_snoc_lt (by omega)])
        have hrt : rtoAtReaction cfg.rto a tr2 i = rtoAtReaction cfg.rto a tr1 i := by
          unfold rtoAtReaction
          rw [hre_eq i hilt0, take_snoc_le tr1 rpt (by have := hre_le i hilt0; omega)]
        rw [hrt]
        exact hEceTim.2 i x m hi hact hece hmay hred cv hcv hcwnd k tk hik hk hmid'
    · intro i x m pc hi hact hece hest hmay hcv hred j s n hij hj hss hdata
      have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent s n).symm
      rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr1 rpt (by omega)] at hest hmay hcv hred; rw [take_snoc_le tr1 rpt (by omega)] at hss
      obtain ⟨k, tk, cv, hik, hkj, hk, h1, h2⟩ :=
        hEcnResp i x m pc hi hact hece hest hmay hcv hred j s n hij hj hss hdata
      exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_snoc_lt (by omega)],
        by rwa [take_snoc_le tr1 rpt (by omega)], by rwa [take_snoc_le tr1 rpt (by omega)]⟩
    · refine ⟨fun i ti cv pc hi hcv hlt hrec hect j x m hij hj hnsyn hnd hnp => ?_,
        fun i ti hi hest hect j x m hij hj hnsyn hnd hnp => ?_,
        fun i x m pc hi hact hece hest hmay hect hcv hcwnd hred j s n hij hj hnsyn hnd hnp => ?_,
        fun i ti hi => ?_⟩
      · have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent x m).symm
        rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr1 rpt (by omega)] at hcv hrec hect; rw [take_snoc_le tr1 rpt (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed.1 i ti cv pc hi hcv hlt hrec hect j x m hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
      · have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent x m).symm
        rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr1 rpt (by omega)] at hest hect; rw [take_snoc_le tr1 rpt (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed.2.1 i ti hi hest hect j x m hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
      · have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent s n).symm
        rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr1 rpt (by omega)] at hest hmay hect hcv hred; rw [take_snoc_le tr1 rpt (by omega)] at hnd hnp
        obtain ⟨k, tk, hik, hkj, hk⟩ :=
          hCwndRed.2.2.1 i x m pc hi hact hece hest hmay hect hcv hcwnd hred j s n hij hj hnsyn hnd hnp
        exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_cwnd ti).symm
        rw [getElem?_snoc_lt hilt] at hi
        obtain ⟨j, hji, hmid, hdisj⟩ := hCwndRed.2.2.2 i ti hi
        refine ⟨j, hji, fun k hjk hki tk => by rw [getElem?_snoc_lt (by omega)]; exact hmid k hjk hki tk, ?_⟩
        rcases hdisj with ⟨t', cv, pc, hj, hcv, hlt, hrec⟩ | ⟨t', hj⟩ | ⟨t', y, hj⟩ | ⟨x, m, hj, h1, h2, h3, h4⟩
        · exact Or.inl ⟨t', cv, pc, by rwa [getElem?_snoc_lt (by omega)],
            by rwa [take_snoc_le tr1 rpt (by omega)], hlt, by rwa [take_snoc_le tr1 rpt (by omega)]⟩
        · exact Or.inr (Or.inl ⟨t', by rwa [getElem?_snoc_lt (by omega)]⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨t', y, by rwa [getElem?_snoc_lt (by omega)]⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨x, m, by rwa [getElem?_snoc_lt (by omega)], h1, h2,
            by rwa [take_snoc_le tr1 rpt (by omega)], by rwa [take_snoc_le tr1 rpt (by omega)]⟩))
    -- CloseReportOk: handle `i = tr.length` via `inResponse_next` and `i < tr.length` via `hCloseRep`!
    · intro i _
      refine ⟨fun x m hi hact => ?_, fun ti cl hi hfin => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
        rw [getElem?_snoc_lt hilt] at hi
        have hilt0 := hne_last (.received x m) (by simp) i hi
        have hi1 : i + 1 < tr1.length := by simp [htr1_def]; omega
        obtain ⟨k, tk, hir, hk⟩ := (hCloseRep i hi1).1 x m hi hact
        have hklt := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_snoc_le tr1 rpt (by omega)], by rw [getElem?_snoc_lt hklt, take_snoc_le tr1 rpt (by omega)]; exact hk⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_cl ti cl).symm
        rw [getElem?_snoc_lt hilt] at hi
        by_cases hieq : i = tr.length
        · subst hieq
          have closeEq : some (Entry.wire (.closed t cause) : Entry Message) =
              some (.wire (.closed ti cl)) := by
            simpa [tr1] using hi
          cases closeEq
          exact ⟨tr.length + 1, t, inResponse_next tr2 tr.length, by
            simp [tr2, tr1, rpt, normal hfin]⟩
        · have hilt0 : i < tr.length := by simp [htr1_def] at hilt; omega
          have hi1 : i + 1 < tr1.length := by simp [htr1_def]; omega
          obtain ⟨k, tk, hir, hk⟩ := (hCloseRep i hi1).2 ti cl hi hfin
          have hklt := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le tr1 rpt (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
    · intro i x m hi _ hact; dsimp only; intro hest hfin uOff huo hcu hup
      have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
      rw [getElem?_snoc_lt hilt] at hi
      have hilt0 := hne_last (.received x m) (by simp) i hi
      rw [hget1 _ hilt0] at hi
      rw [take_snoc_le tr1 rpt (by omega), htake1 _ (by omega)] at hest hfin huo hcu hup ⊢
      obtain ⟨k, tk, n, hik, hkre, hk, hn⟩ := hNoUrg i x m hi hact hest hfin uOff huo hcu hup
      have hklt := (List.getElem?_eq_some_iff.mp hk).1
      rw [hre_eq i hilt0, hre1_tr i hilt0]
      exact ⟨k, tk, n, hik, hkre, by rw [getElem?_snoc_lt (by omega), hget1 k hklt]; exact hk, hn⟩
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl; exact hSendUrg pe h; trivial
    · intro i x m hi; dsimp only; intro hba hwu hall j tj n hji hj hack hnsyn hnrst hmid
      have hilt := lt_of_getElem?_snoc_ne hi (hne_sent x m).symm
      rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt (by omega)] at hj
      rw [take_snoc_le tr1 rpt (by omega)] at hba hwu hall ⊢; rw [take_snoc_le tr1 rpt (by omega)]
      have hmid' : ∀ k, j < k → k < i → ∀ y o, tr1[k]? = some (.sent y o) →
          !(y.seg.header.flags.ack && !y.seg.header.flags.syn && !y.seg.header.flags.rst) :=
        fun k hjk hki y o hk => hmid k hjk hki y o (by rwa [getElem?_snoc_lt (by omega)])
      exact hWinUpd i x m hi hba hwu hall j tj n hji hj hack hnsyn hnrst hmid'
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl; exact hUserState pe h; trivial
    · refine ⟨fun i ti ci hi => ?_, fun i ti ci er hi l b r hci hbad j x m hij hj hsyn => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_user ti ci).symm
        rw [getElem?_snoc_lt hilt] at hi
        obtain ⟨h1, h2, h3⟩ := hOpen.1 i ti ci hi
        refine ⟨(fun l hl => ?_), (fun b r hci hb hval j x m hij hj hsyn hmid => ?_), h3⟩
        · obtain ⟨hla, hs, hr⟩ := h1 l hl
          refine ⟨hla, fun x m hx => ?_, fun x m hx => ?_⟩
          · rw [List.mem_append, List.mem_singleton] at hx
            rcases hx with h | h; exact hs x m h; simp [rpt] at h
          · rw [List.mem_append, List.mem_singleton] at hx
            rcases hx with h | h; exact hr x m h; simp [rpt] at h
        · have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent x m).symm
          rw [getElem?_snoc_lt hjlt] at hj
          have hmid' : ∀ k, i < k → k < j → ∀ y n, tr1[k]? = some (.sent y n) →
              y.seg.header.flags.syn = false :=
            fun k hik hkj y n hk => hmid k hik hkj y n (by rwa [getElem?_snoc_lt (by omega)])
          obtain ⟨k, sk, addr, hik, hkj, hk, haddr⟩ := h2 b r hci hb hval j x m hij hj hsyn hmid'
          exact ⟨k, sk, addr, hik, hkj, by rwa [getElem?_snoc_lt (by omega)],
            fun n hjn => haddr n (by rwa [getElem?_snoc_lt hjlt] at hjn)⟩
      · have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent x m).symm
        rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
        obtain ⟨k, tk, l', b', r', hkj, hk⟩ := hOpen.2 i ti ci er hi l b r hci hbad j x m hij hj hsyn
        exact ⟨k, tk, l', b', r', hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
    · intro hnf pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl; exact hPush hnf pe h; trivial
    · refine ⟨⟨fun i ti ci hi => ?_, fun i ti ie hi _ => ?_⟩, ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (by
          intro same
          exact noQuench ci (Entry.report.inj same.symm).2)
        rw [getElem?_snoc_lt hilt] at hi; exact hIcmp.1 i ti ci hi
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_icmp ti ie).symm
        rw [getElem?_snoc_lt hilt] at hi
        have hilt0 := hne_last (.icmp ti ie) (by simp) i hi
        have hi1 : i + 1 < tr1.length := by simp [htr1_def]; omega
        refine ⟨fun hsoft hinf hron => ?_, fun hsoft k hik hrep => ?_⟩
        · rw [take_snoc_le tr1 rpt (by omega)] at hinf hron
          obtain ⟨t', ht'⟩ := (hIcmp.2 i ti ie hi hi1).1 hsoft hinf hron
          exact ⟨t', by rwa [getElem?_snoc_lt hi1]⟩
        · refine ⟨fun x m hk hrst => ?_, fun tk hk => ?_⟩
          · have hklt := lt_of_getElem?_snoc_ne hk (hne_sent x m).symm
            rw [getElem?_snoc_lt hklt] at hk; rw [take_snoc_le tr1 rpt (by omega)]
            have hrep' : ∀ j, i < j → j < k → ∃ t' r, tr1[j]? = some (.report t' r) := fun j hij hjk => by
              obtain ⟨t', r, hj⟩ := hrep j hij hjk; exact ⟨t', r, by rwa [getElem?_snoc_lt (by omega)] at hj⟩
            exact ((hIcmp.2 i ti ie hi hi1).2 hsoft k hik hrep').1 x m hk hrst
          · have hklt := lt_of_getElem?_snoc_ne hk (hne_abort tk).symm
            rw [getElem?_snoc_lt hklt] at hk
            have hrep' : ∀ j, i < j → j < k → ∃ t' r, tr1[j]? = some (.report t' r) := fun j hij hjk => by
              obtain ⟨t', r, hj⟩ := hrep j hij hjk; exact ⟨t', r, by rwa [getElem?_snoc_lt (by omega)] at hj⟩
            exact ((hIcmp.2 i ti ie hi hi1).2 hsoft k hik hrep').2 tk hk
      · exact hIcmpPmtu.append_neutral [rpt]
          (fun idx ti ie => by cases idx <;> simp [rpt])
          (fun idx ti lim => by cases idx <;> simp [rpt])
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl; exact hIpFields pe h; trivial
    · refine ⟨fun i ti y hi _ hep => ?_, ?_,
        fun i x m hi hrep _ => ?_, fun i x m hi hrep k tk cv hrek hk hcub hmid pc hpc => ?_,
        fun i j s n x m hi hrep i' hii' hi'j hi' hss x' m' hj hout hmid => ?_,
        fun i ti y hi _ => ?_,
        fun i s n ep r hi hss hep hmin => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_loss ti y).symm
        rw [getElem?_snoc_lt hilt] at hi
        have hilt0 := hne_last (.lossDetected ti y) (by simp) i hi
        rw [hget1 _ hilt0] at hi
        rw [take_snoc_le tr1 rpt (by omega), htake1 _ (by omega)] at hep ⊢
        obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoLoss1 i ti y hi hep
        have hklt := (List.getElem?_eq_some_iff.mp hk).1
        rw [hre_eq i hilt0, hre1_tr i hilt0]
        exact ⟨k, tk, cv, hik, hkre, by rw [getElem?_snoc_lt (by omega), hget1 k hklt]; exact hk, hle⟩
      · exact recoveryRoundOk_snoc_nonSend hLossRec.2.1 (fun _ _ h => by simp [rpt] at h)
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
        rw [getElem?_snoc_lt hilt] at hi
        have hilt0 := hne_last (.received x m) (by simp) i hi
        rw [hget1 _ hilt0] at hi
        rw [take_snoc_le tr1 rpt (by omega), htake1 _ (by omega)] at hrep
        obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoRepairs i x m hi hrep
        have hklt := (List.getElem?_eq_some_iff.mp hk).1
        rw [hre_eq i hilt0, hre1_tr i hilt0]
        exact ⟨k, tk, cv, hik, hkre, by rw [getElem?_snoc_lt (by omega), hget1 k hklt]; exact hk, hle⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
        have hklt := lt_of_getElem?_snoc_ne hk (hne_cong tk cv).symm
        rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hklt] at hk
        have hilt0 := hne_last (.received x m) (by simp) i hi
        rw [take_snoc_le tr1 rpt (by omega)] at hrep; rw [take_snoc_le tr1 rpt (by omega)] at hcub hpc
        rw [hre_eq i hilt0] at hrek
        have hmid' : ∀ j, i < j → j < k → ∀ e', tr1[j]? = some e' →
            (match e' with
             | .lossDetected _ _ | .timerExpired _ => False
             | .congestion _ c' =>
                 reactionEnd tr1 i ≤ j →
                 ∀ pc', congestionNow (tr1.take j) = some pc' → pc'.cwnd ≤ c'.cwnd
             | _ => True) := by
          intro j hij hjk e' hj
          have hm := hmid j hij hjk e' (by rwa [getElem?_snoc_lt (by omega)])
          cases e' with
          | congestion t' c' =>
            intro hre pc' hpc'
            exact hm (by rwa [hre_eq i hilt0]) pc' (by rwa [take_snoc_le tr1 rpt (by omega)])
          | _ => exact hm
        exact hLossRec.2.2.2.1 i x m hi hrep k tk cv hrek hk hcub hmid' pc hpc
      · have hjlt := lt_of_getElem?_snoc_ne hj (hne_recv x' m').symm
        have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
        rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt (by omega)] at hi'; rw [getElem?_snoc_lt hjlt] at hj
        have hilt0 := hne_last (.received x m) (by simp) i hi
        have hjlt0 := hne_last (.received x' m') (by simp) j hj
        rw [take_snoc_le tr1 rpt (by omega)] at hrep; rw [take_snoc_le tr1 rpt (by omega)] at hss
        rw [take_snoc_le tr1 rpt (by omega), take_snoc_le tr1 rpt (by omega)] at hout
        have hre1 := hre_eq j hjlt0
        have hle1 := hre_le j hjlt0
        have hhi_lt : reactionEnd tr1 j - 1 < tr1.length := by omega
        rw [hre1] at hmid ⊢
        rw [maxSmssInRange_snoc_lt tr1 rpt hhi_lt]
        simp only [tr2, List.length_append, List.length_singleton]
        rw [List.range_succ, List.filter_append]
        have hfl : (decide (i' < tr1.length ∧ tr1.length ≤ reactionEnd tr1 j - 1)) = false := by simp; omega
        simp only [List.filter_cons, List.filter_nil, hfl, Bool.false_eq_true, ↓reduceIte, List.append_nil]
        have hmid' : ∀ k, i < k → k ≤ reactionEnd tr1 j - 1 → ∀ e', tr1[k]? = some e' →
            (match e' with
             | .lossDetected _ _ | .timerExpired _ => False
             | .congestion _ c' =>
                 reactionEnd tr1 i ≤ k →
                 ∀ pc', congestionNow (tr1.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
             | _ => True) := by
          intro k hik hkh e' hk
          have hm := hmid k hik hkh e' (by rwa [getElem?_snoc_lt (by omega)])
          cases e' with
          | congestion t' c' =>
            intro hre pc' hpc'
            exact hm (by rwa [hre_eq i hilt0]) pc' (by rwa [take_snoc_le tr1 rpt (by omega)])
          | _ => exact hm
        refine le_trans (le_of_eq (congrArg List.sum ?_))
          (hLossRec.2.2.2.2.1 i j s n x m hi hrep i' hii' hi'j hi' hss x' m' hj hout hmid')
        apply List.map_congr_left
        intro k hk
        have hklt : k < tr1.length := List.mem_range.mp (List.mem_filter.mp hk).1
        rw [getElem?_snoc_lt hklt, take_snoc_le tr1 rpt (by omega)]
      · dsimp only; intro hdisj
        have hilt := lt_of_getElem?_snoc_ne hi (hne_loss ti y).symm
        rw [getElem?_snoc_lt hilt] at hi
        have hilt0 := hne_last (.lossDetected ti y) (by simp) i hi
        rw [hget1 _ hilt0] at hi
        rw [take_snoc_le tr1 rpt (by omega), htake1 _ (by omega)] at hdisj ⊢
        obtain ⟨k, tk, cv, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ := hNoLoss2 i ti y hi hdisj
        have hklt := (List.getElem?_eq_some_iff.mp hk).1
        rw [hre_eq i hilt0, hre1_tr i hilt0]
        exact ⟨k, tk, cv, pc, hik, hkre, by rw [getElem?_snoc_lt (by omega), hget1 k hklt]; exact hk,
          hpc, h1, h2, h3, h4⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_sent s n).symm
        rw [getElem?_snoc_lt hilt] at hi
        rw [take_snoc_le tr1 rpt (by omega)] at hss hep hmin
        simp only [tr2, List.length_append, List.length_singleton]
        rw [List.range_succ, List.filter_append]
        simp only [List.filter_cons, List.filter_nil, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, rpt, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          List.append_nil]
        refine le_trans (le_of_eq (congrArg List.length ?_))
          (hLossRec.2.2.2.2.2.2 i s n ep r hi hss hep hmin)
        apply List.filter_congr
        intro k hk
        have hklt : k < tr1.length := List.mem_range.mp hk
        rw [getElem?_snoc_lt hklt, take_snoc_le tr1 rpt (by omega)]
    · intro i j x m hij hj
      have hjlt := lt_of_getElem?_snoc_ne hj (hne_sent x m).symm
      rw [getElem?_snoc_lt hjlt] at hj
      obtain ⟨h1, h2⟩ := hLocAddr i j x m hij hj
      exact ⟨fun y n hi => h1 y n (by rwa [getElem?_snoc_lt (by omega)] at hi),
        fun y n hi => h2 y n (by rwa [getElem?_snoc_lt (by omega)] at hi)⟩
    · intro x m hx
      rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with h | h; exact hRetRoute x m h; simp [rpt] at h
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl; exact hSendData pe h; trivial
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl; exact hSendAfter pe h; trivial
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl; exact hFinAfter pe h; trivial
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl; exact hAbortCall pe h; intro _; trivial
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl; exact hRecvData pe h; trivial
    · intro i ti hi
      have hilt := lt_of_getElem?_snoc_ne hi (hne_abort ti).symm
      rw [getElem?_snoc_lt hilt] at hi
      rcases hAbortClose i ti hi with
        ⟨j, hji, tj, hj⟩ | ⟨j, hji, tj, bs, er, hj, hrec, ht1', hr1'⟩ |
        ⟨j, hji, tj, ie, hj, hhard, hinf⟩ | ⟨j, hji, tj, hj, hrcvd⟩ | ⟨j, hji, tj, hj⟩ | ⟨j, hji, xr, mr, hj, hab⟩
      · exact Or.inl ⟨j, hji, tj, by rwa [getElem?_snoc_lt (by omega)]⟩
      · exact Or.inr (Or.inl ⟨j, hji, tj, bs, er, by rwa [getElem?_snoc_lt (by omega)], hrec,
          by rw [hproj]; exact ht1', by rw [hproj]; exact hr1'⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨j, hji, tj, ie, by rwa [getElem?_snoc_lt (by omega)], hhard,
          by rwa [take_snoc_le tr1 rpt (by omega)]⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hji, tj, by rwa [getElem?_snoc_lt (by omega)],
          by rwa [take_snoc_le tr1 rpt (by omega), take_snoc_le tr1 rpt (by omega)]⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hji, tj, by rwa [getElem?_snoc_lt (by omega)]⟩))))
      · have hjl := TcpProtoSpec.lt_of_inResponse hji
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j,
          by rw [TcpProtoSpec.inResponse_append _ _ j i (by omega)]; exact hji, xr, mr, by rwa [getElem?_snoc_lt (by omega)],
          by rwa [take_snoc_le tr1 rpt (by omega)]⟩))))
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl; exact hRefused pe h; trivial
    · refine ⟨fun i ti hi => ?_, fun i ti hi hlv hph => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (by simp [rpt])
        rw [getElem?_snoc_lt hilt] at hi
        obtain ⟨j, tj, hij, hj, hlv⟩ := hCloseCall.1 i ti hi
        exact ⟨j, tj, hij, by rwa [getElem?_snoc_lt (by omega)], by rwa [take_snoc_le tr1 rpt (by omega)]⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_user ti .close).symm
        rw [getElem?_snoc_lt hilt] at hi
        have hilt0 := hne_last (.user ti .close) (by simp) i hi
        rw [take_snoc_le tr1 rpt (by omega)] at hlv hph ⊢
        have hi1 : i + 1 < tr1.length := by simp [htr1_def]; omega
        have hi2 : i + 2 < tr1.length := by
          rw [htake1 _ (by omega)] at hlv hph
          rw [hget1 _ hilt0] at hi
          have := (hNoClose i ti hi hlv hph).1
          simp [htr1_def]; omega
        refine ⟨fun _ => ?_, fun hq _ => ?_⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).1 hi1
          have hklt := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le tr1 rpt (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
        · have hi2' : i + 2 < tr1.length := by
            rw [htake1 _ (by omega)] at hlv hph hq
            have hi' : tr[i]? = some (.user ti .close) := by rwa [hget1 _ hilt0] at hi
            have := (hNoClose i ti hi' hlv hph).2 hq
            simp [htr1_def]; omega
          obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).2 hq hi2'
          have hklt := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le tr1 rpt (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl; exact hLossDet pe h; trivial
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl; exact hSynReq pe h; trivial
    · refine ⟨fun i ti hi hexp => ?_, fun i ti hi hexp _ => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_tim ti).symm
        rw [getElem?_snoc_lt hilt] at hi
        have hilt0 := hne_last (.timerExpired ti) (by simp) i hi
        rw [take_snoc_le tr1 rpt (by omega)] at hexp
        have hi2 : i + 2 < tr1.length := by
          have hi' : tr[i]? = some (.timerExpired ti) := by rwa [hget1 _ hilt0] at hi
          have hexp' : userTimeoutExpiredAt a (tr.take i) ti = true := by rwa [htake1 _ (by omega)] at hexp
          have := hNoUtExp i ti hi' hexp'
          simp [htr1_def]; omega
        refine ⟨fun _ => ?_, fun _ => ?_⟩
        · obtain ⟨k, tk, hir, hk, hns⟩ := (hUserTim.1 i ti hi hexp).1 (by omega)
          have hklt := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le tr1 rpt (by omega)], by rwa [getElem?_snoc_lt hklt],
            fun j hij hjk x m => by rw [getElem?_snoc_lt (by omega)]; exact hns j hij hjk x m⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hUserTim.1 i ti hi hexp).2 hi2
          have hklt := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le tr1 rpt (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_to ti .timeout (Or.inl rfl)).symm
        rw [getElem?_snoc_lt hilt] at hi
        have hilt0 := hne_last (.wire (.closed ti .timeout)) (by intro h; cases h; exact hc rfl) i hi
        rw [hget1 _ hilt0] at hi
        rw [take_snoc_le tr1 rpt (by omega), htake1 _ (by omega)] at hexp
        obtain ⟨k, tk, hk, hdisj⟩ := hNoUtClose i ti hi hexp
        have hklt := (List.getElem?_eq_some_iff.mp hk).1
        refine ⟨k, tk, by rw [getElem?_snoc_lt (by simp [htr1_def]; omega), htr1_def, getElem?_snoc_lt hklt]; exact hk, ?_⟩
        rcases hdisj with hir | ⟨j, te, hji, hj, hir1, hir2⟩
        · exact Or.inl (by rw [inResponse_snoc_le tr1 rpt (by simp [htr1_def]; omega),
            htr1_def, inResponse_snoc_le tr _ (by omega)]; exact hir)
        · exact Or.inr ⟨j, te, hji, by rw [getElem?_snoc_lt (by simp [htr1_def]; omega), htr1_def, getElem?_snoc_lt (by omega)]; exact hj,
            by rw [inResponse_snoc_le tr1 rpt (by simp [htr1_def]; omega), htr1_def, inResponse_snoc_le tr _ (by omega)]; exact hir1,
            by rw [inResponse_snoc_le tr1 rpt (by simp [htr1_def]; omega), htr1_def, inResponse_snoc_le tr _ (by omega)]; exact hir2⟩
    -- ReportSoundOk: at `i = tr1.length`, witness `j = tr.length` via `inResponse_next`!
    · intro i ti r hi
      by_cases hilt : i < tr1.length
      · rw [getElem?_snoc_lt hilt] at hi
        have hrs := hRepSound i ti r hi
        cases r with
        | closedNormally =>
          obtain ⟨j, tc, cl, hir, hj, hfin⟩ := hrs
          have hji := lt_of_inResponse hir
          exact ⟨j, tc, cl, by rwa [inResponse_snoc_le tr1 rpt (by omega)], by rwa [getElem?_snoc_lt (by omega)], hfin⟩
        | aborted =>
          rcases hrs with ⟨j, x, m, hir, hj, hact⟩ | ⟨j, tc, hir, hj⟩ | ⟨j, tc, hir, hj⟩ |
            ⟨j, tu, hir, hj⟩ | ⟨j, trc, hir, hj⟩
          · have hji := lt_of_inResponse hir
            exact Or.inl ⟨j, x, m, by rwa [inResponse_snoc_le tr1 rpt (by omega)], by rwa [getElem?_snoc_lt (by omega)], hact⟩
          · have hji := lt_of_inResponse hir
            exact Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_snoc_le tr1 rpt (by omega)], by rwa [getElem?_snoc_lt (by omega)]⟩)
          · have hji := lt_of_inResponse hir
            exact Or.inr (Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_snoc_le tr1 rpt (by omega)], by rwa [getElem?_snoc_lt (by omega)]⟩))
          · have hji := lt_of_inResponse hir
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, tu, by rwa [inResponse_snoc_le tr1 rpt (by omega)], by rwa [getElem?_snoc_lt (by omega)]⟩)))
          · have hji := lt_of_inResponse hir
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, trc, by rwa [inResponse_snoc_le tr1 rpt (by omega)], by rwa [getElem?_snoc_lt (by omega)]⟩)))
        | refused =>
          obtain ⟨j, x, m, hir, hj, hact, hph⟩ := hrs
          have hji := lt_of_inResponse hir
          exact ⟨j, x, m, by rwa [inResponse_snoc_le tr1 rpt (by omega)],
            by rwa [getElem?_snoc_lt (by omega)], hact,
            by rwa [take_snoc_le tr1 rpt (by omega)]⟩
        | closing =>
          obtain ⟨j, tu, hir, hj, hph, hq⟩ := hrs
          have hji := lt_of_inResponse hir
          exact ⟨j, tu, by rwa [inResponse_snoc_le tr1 rpt (by omega)], by rwa [getElem?_snoc_lt (by omega)],
            by rwa [take_snoc_le tr1 rpt (by omega)], by rwa [take_snoc_le tr1 rpt (by omega)]⟩
        | urgent n =>
          obtain ⟨j, x, m, hji, hire, hj, hact, hest, hfin, uOff, huo, hcu, hup, hn⟩ := hrs
          have hjlt0 := hne_last (.received x m) (by simp) j hj
          exact ⟨j, x, m, hji, by rwa [hre_eq j hjlt0],
            by rwa [getElem?_snoc_lt (by omega)], hact,
            by rwa [take_snoc_le tr1 rpt (by omega)], by rwa [take_snoc_le tr1 rpt (by omega)],
            uOff, by rwa [take_snoc_le tr1 rpt (by omega)], by rwa [take_snoc_le tr1 rpt (by omega)],
            by rwa [take_snoc_le tr1 rpt (by omega)], by rwa [take_snoc_le tr1 rpt (by omega)]⟩
        | icmp ipv6 typ code =>
          obtain ⟨j, t0, ie, hir, hj, h1, h2, h3, h4, h5⟩ := hrs
          have hji := lt_of_inResponse hir
          exact ⟨j, t0, ie, by rwa [inResponse_snoc_le tr1 rpt (by omega)], by rwa [getElem?_snoc_lt (by omega)],
            h1, h2, h3, h4, by rwa [take_snoc_le tr1 rpt (by omega)]⟩
        | excessiveRetransmission => rw [take_snoc_le tr1 rpt (by omega)]; exact hrs
        | userTimeout =>
          rcases hrs with ⟨j, te, hir, hj, hexp⟩ | ⟨j, tc, hir, hj, hexp⟩
          · have hji := lt_of_inResponse hir
            exact Or.inl ⟨j, te, by rwa [inResponse_snoc_le tr1 rpt (by omega)], by rwa [getElem?_snoc_lt (by omega)],
              by rwa [take_snoc_le tr1 rpt (by omega)]⟩
          · have hji := lt_of_inResponse hir
            exact Or.inr ⟨j, tc, by rwa [inResponse_snoc_le tr1 rpt (by omega)], by rwa [getElem?_snoc_lt (by omega)],
              by rwa [take_snoc_le tr1 rpt (by omega)]⟩
        | abandoned n =>
          obtain ⟨j, x, m, hir, hj, hact, hrstq, hposq, hleq⟩ := hrs
          have hji := lt_of_inResponse hir
          exact ⟨j, x, m, by rwa [inResponse_snoc_le tr1 rpt (by omega)],
            by rwa [getElem?_snoc_lt (by omega)], hact, hrstq,
            by rwa [take_snoc_le tr1 rpt (by omega)],
            by rwa [take_snoc_le tr1 rpt (by omega)]⟩
      · have hieq : i = tr1.length := by
          have := (List.getElem?_eq_some_iff.mp hi).1; simp [tr2] at this; omega
        subst hieq
        have reportEq : some rpt = some (Entry.report ti r) := by
          simpa only [tr2, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero] using hi
        obtain ⟨rfl, rfl⟩ := Entry.report.inj (Option.some.inj reportEq)
        have witness := sound tr1.length t rep htr1_len hi
        rcases kind with rfl | ⟨_, _, _, rfl⟩ <;> exact witness
    -- ListenSynAckTsOk
    · exact timestampOfferOk_snoc (fun _ _ h => by cases h) (fun _ _ h => by cases h) hTsOffer
    · exact hChallenge.snoc_nonReceive (fun _ _ h => by simp [rpt] at h)
    · exact hIsn.snoc_nonSend (fun _ _ h => by simp [rpt] at h)
  -- NoPendingEndpointObligations on `tr2 = tr ++ [.wire (.closed t cause)] ++ [.report t .closedNormally]`!
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i x m hi hact
      have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
      rw [getElem?_snoc_lt hilt] at hi
      have hilt0 := hne_last (.received x m) (by simp) i hi
      simp [tr2, tr1]; omega
    · intro i ti cl hi hfin
      have hilt := lt_of_getElem?_snoc_ne hi (hne_cl ti cl).symm
      simp [tr2, tr1] at hilt ⊢; omega
    · intro i x m hi hact; dsimp only; intro hest hfin uOff huo hcu hup
      have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
      rw [getElem?_snoc_lt hilt] at hi
      have hilt0 := hne_last (.received x m) (by simp) i hi
      rw [hget1 _ hilt0] at hi
      rw [take_snoc_le tr1 rpt (by omega), htake1 _ (by omega)] at hest hfin huo hcu hup ⊢
      obtain ⟨k, tk, n, hik, hkre, hk, hn⟩ := hNoUrg i x m hi hact hest hfin uOff huo hcu hup
      have hklt := (List.getElem?_eq_some_iff.mp hk).1
      rw [hre_eq i hilt0, hre1_tr i hilt0]
      exact ⟨k, tk, n, hik, hkre, by rw [getElem?_snoc_lt (by omega), hget1 k hklt]; exact hk, hn⟩
    · intro i ti ie hi hsoft hinf hron
      have hilt := lt_of_getElem?_snoc_ne hi (hne_icmp ti ie).symm
      rw [getElem?_snoc_lt hilt] at hi
      have hilt0 := hne_last (.icmp ti ie) (by simp) i hi
      simp [tr2, tr1]; omega
    · intro i ti hi hlv hph
      have hilt := lt_of_getElem?_snoc_ne hi (hne_user ti .close).symm
      rw [getElem?_snoc_lt hilt] at hi
      have hilt0 := hne_last (.user ti .close) (by simp) i hi
      rw [hget1 _ hilt0] at hi
      rw [take_snoc_le tr1 rpt (by omega), htake1 _ (by omega)] at hlv hph ⊢
      obtain ⟨h1, h2⟩ := hNoClose i ti hi hlv hph
      simp only [tr2, tr1, List.length_append, List.length_singleton]
      exact ⟨by omega, fun hq => by have := h2 hq; omega⟩
    · intro i ti hi y heo r2 hr2 hreach hpa
      have hilt := lt_of_getElem?_snoc_ne hi (hne_tim ti).symm
      rw [getElem?_snoc_lt hilt] at hi
      have hilt0 := hne_last (.timerExpired ti) (by simp) i hi
      simp [tr2, tr1]; omega
    · intro i ti y hi hep
      have hilt := lt_of_getElem?_snoc_ne hi (hne_loss ti y).symm
      rw [getElem?_snoc_lt hilt] at hi
      have hilt0 := hne_last (.lossDetected ti y) (by simp) i hi
      rw [hget1 _ hilt0] at hi
      rw [take_snoc_le tr1 rpt (by omega), htake1 _ (by omega)] at hep ⊢
      obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoLoss1 i ti y hi hep
      have hklt := (List.getElem?_eq_some_iff.mp hk).1
      rw [hre_eq i hilt0, hre1_tr i hilt0]
      exact ⟨k, tk, cv, hik, hkre, by rw [getElem?_snoc_lt (by omega), hget1 k hklt]; exact hk, hle⟩
    · intro i x m hi hrep
      have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x m).symm
      rw [getElem?_snoc_lt hilt] at hi
      have hilt0 := hne_last (.received x m) (by simp) i hi
      rw [hget1 _ hilt0] at hi
      rw [take_snoc_le tr1 rpt (by omega), htake1 _ (by omega)] at hrep
      obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoRepairs i x m hi hrep
      have hklt := (List.getElem?_eq_some_iff.mp hk).1
      rw [hre_eq i hilt0, hre1_tr i hilt0]
      exact ⟨k, tk, cv, hik, hkre, by rw [getElem?_snoc_lt (by omega), hget1 k hklt]; exact hk, hle⟩
    · intro i ti y hi; dsimp only; intro hdisj
      have hilt := lt_of_getElem?_snoc_ne hi (hne_loss ti y).symm
      rw [getElem?_snoc_lt hilt] at hi
      have hilt0 := hne_last (.lossDetected ti y) (by simp) i hi
      rw [hget1 _ hilt0] at hi
      rw [take_snoc_le tr1 rpt (by omega), htake1 _ (by omega)] at hdisj ⊢
      obtain ⟨k, tk, cv, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ := hNoLoss2 i ti y hi hdisj
      have hklt := (List.getElem?_eq_some_iff.mp hk).1
      rw [hre_eq i hilt0, hre1_tr i hilt0]
      exact ⟨k, tk, cv, pc, hik, hkre, by rw [getElem?_snoc_lt (by omega), hget1 k hklt]; exact hk,
        hpc, h1, h2, h3, h4⟩
    · intro i j s n x m hij hi hj hss honce hout hsampling
      have hjlt := lt_of_getElem?_snoc_ne hj (hne_recv x m).symm
      rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
      have hjlt0 := hne_last (.received x m) (by simp) j hj
      rw [htr1_def, getElem?_snoc_lt (by omega)] at hi; rw [htr1_def, getElem?_snoc_lt hjlt0] at hj
      rw [take_snoc_le tr1 rpt (by omega), htake1 _ (by omega)] at hss honce
      rw [take_snoc_le tr1 rpt (by omega), htake1 _ (by omega)] at hout
      rw [take_snoc_le tr1 rpt (by omega), htake1 _ (by omega)] at hout
      have hsamp := (rttSamplingPossible_append a tr [.wire (.closed t cause)] i j hjlt0).mp
        (by simpa only [htr1_def] using
          (rttSamplingPossible_append a tr1 [rpt] i j hjlt).mp hsampling)
      obtain ⟨k, hik, hkre, tk, r, hk⟩ := hNoRtt i j s n x m hij hi hj hss honce hout hsamp
      have hklt := (List.getElem?_eq_some_iff.mp hk).1
      rw [hre_eq j hjlt0, hre1_tr j hjlt0]
      exact ⟨k, hik, hkre, tk, r, by rw [getElem?_snoc_lt (by omega), hget1 k hklt]; exact hk⟩
    · intro i ti hi hexp
      have hilt := lt_of_getElem?_snoc_ne hi (hne_tim ti).symm
      rw [getElem?_snoc_lt hilt] at hi
      have hilt0 := hne_last (.timerExpired ti) (by simp) i hi
      rw [hget1 _ hilt0] at hi
      rw [take_snoc_le tr1 rpt (by omega), htake1 _ (by omega)] at hexp
      have := hNoUtExp i ti hi hexp
      simp [tr2, tr1]; omega
    · intro i ti hi hexp
      have hilt := lt_of_getElem?_snoc_ne hi (hne_to ti .timeout (Or.inl rfl)).symm
      rw [getElem?_snoc_lt hilt] at hi
      have hilt0 := hne_last (.wire (.closed ti .timeout)) (by intro h; cases h; exact hc rfl) i hi
      rw [hget1 _ hilt0] at hi
      rw [take_snoc_le tr1 rpt (by omega), htake1 _ (by omega)] at hexp
      obtain ⟨k, tk, hk, hdisj⟩ := hNoUtClose i ti hi hexp
      have hklt := (List.getElem?_eq_some_iff.mp hk).1
      refine ⟨k, tk, by rw [getElem?_snoc_lt (by simp [htr1_def]; omega), htr1_def, getElem?_snoc_lt hklt]; exact hk, ?_⟩
      rcases hdisj with hir | ⟨j, te, hji, hj, hir1, hir2⟩
      · exact Or.inl (by rw [inResponse_snoc_le tr1 rpt (by simp [htr1_def]; omega),
          htr1_def, inResponse_snoc_le tr _ (by omega)]; exact hir)
      · exact Or.inr ⟨j, te, hji, by rw [getElem?_snoc_lt (by simp [htr1_def]; omega), htr1_def, getElem?_snoc_lt (by omega)]; exact hj,
          by rw [inResponse_snoc_le tr1 rpt (by simp [htr1_def]; omega), htr1_def, inResponse_snoc_le tr _ (by omega)]; exact hir1,
          by rw [inResponse_snoc_le tr1 rpt (by simp [htr1_def]; omega), htr1_def, inResponse_snoc_le tr _ (by omega)]; exact hir2⟩

/-- Appending `.report t .closedNormally` right after `.wire (.closed t cause)`
(where `cause = .finished ∨ cause = .timeWaitDone`) preserves `EndpointTraceUntimed`
AND restores full `NoPendingEndpointObligations`! -/
theorem endpointTraceUntimed_and_noPending_snoc_report_closedNormally
    (net : Network) (a : Agreed) (tr : List (Entry Message)) (reopened : Bool)
    (t : Nat) (cause : CloseCause) (hc : cause = .finished ∨ cause = .timeWaitDone)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.wire (.closed t cause)]) reopened)
    (hno : NoPendingEndpointObligations cfg a tr reopened)
    (ht : ∀ x ∈ tr, x.time ≤ t) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a
      (tr ++ [.wire (.closed t cause)] ++ [.report t .closedNormally]) reopened ∧
    NoPendingEndpointObligations cfg a
      (tr ++ [.wire (.closed t cause)] ++ [.report t .closedNormally]) reopened := by
  refine endpointTraceUntimed_and_noPending_snoc_report_after_close net a tr reopened t cause
    .closedNormally (by rcases hc with rfl | rfl <;> (intro h; cases h))
    (fun _ => rfl) (fun _ h => by cases h) htr hno ht ?_ (Or.inl rfl)
  intro i ti r index
  dsimp only
  intro reportAt
  subst i
  have same : some (Entry.report t .closedNormally : Entry Message) = some (.report ti r) := by
    rw [← reportAt]
    simp
  obtain ⟨rfl, rfl⟩ := Entry.report.inj (Option.some.inj same)
  refine ⟨tr.length, t, cause, inResponse_next _ _, by simp, hc⟩

/-- The report queued by a hard ICMP handler is in the response to the same
quoted error that closed the opening incarnation. -/
theorem endpointTraceUntimed_and_noPending_snoc_report_hardIcmp
    (net : Network) (a : Agreed) (tr : List (Entry Message)) (reopened : Bool)
    (t : Nat) (ie : IcmpError Message) (passive : Bool)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a
      (tr ++ [.icmp t ie] ++ [.wire (.closed t (.hardIcmp passive))]) reopened)
    (hno : NoPendingEndpointObligations cfg a (tr ++ [.icmp t ie]) reopened)
    (ht : ∀ x ∈ tr, x.time ≤ t)
    (hquench : ie.sourceQuench = false) (hflight : ie.seqInFlight a (proj tr) = true) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a
      (tr ++ [.icmp t ie] ++ [.wire (.closed t (.hardIcmp passive))] ++
        [.report t (.icmp ie.ipv6 ie.type ie.code)]) reopened ∧
    NoPendingEndpointObligations cfg a
      (tr ++ [.icmp t ie] ++ [.wire (.closed t (.hardIcmp passive))] ++
        [.report t (.icmp ie.ipv6 ie.type ie.code)]) reopened := by
  refine endpointTraceUntimed_and_noPending_snoc_report_after_close net a (tr ++ [.icmp t ie])
    reopened t (.hardIcmp passive) (.icmp ie.ipv6 ie.type ie.code)
    (by intro h; cases h) (by rintro (h | h) <;> cases h) ?_ htr hno ?_ ?_
    (Or.inr ⟨_, _, _, rfl⟩)
  · intro code same
    have fields := Report.icmp.inj same
    simp [IcmpError.sourceQuench, fields.1, fields.2.1] at hquench
  · intro e he
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact ht _ he
    · exact Nat.le_refl _
  · intro i ti r index
    dsimp only
    intro reportAt
    subst i
    have same : some (Entry.report t (.icmp ie.ipv6 ie.type ie.code) : Entry Message) =
        some (.report ti r) := by
      have reportIndex : (tr ++ [Entry.icmp t ie]).length + 1 =
          ((tr ++ [Entry.icmp t ie]) ++ [Entry.wire (.closed t (.hardIcmp passive))]).length := by simp
      rw [reportIndex, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at reportAt
      exact reportAt
    obtain ⟨rfl, rfl⟩ := Entry.report.inj (Option.some.inj same)
    let grown := tr ++ [.icmp t ie] ++ [.wire (.closed t (.hardIcmp passive))] ++
      [.report t (.icmp ie.ipv6 ie.type ie.code)]
    have hlen : (tr ++ [Entry.icmp t ie]).length + 1 = tr.length + 2 := by simp
    change ∃ j ti e, inResponse grown j ((tr ++ [Entry.icmp t ie]).length + 1) = true ∧
      grown[j]? = some (.icmp ti e) ∧ e.ipv6 = ie.ipv6 ∧ e.type = ie.type ∧ e.code = ie.code ∧
      e.sourceQuench = false ∧ e.seqInFlight a (proj (grown.take j)) = true
    rw [hlen]
    refine ⟨tr.length, t, ie, ?_, ?_, rfl, rfl, rfl, hquench, ?_⟩
    · unfold inResponse
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        List.mem_range, Bool.or_eq_true]
      refine ⟨by omega, ?_⟩
      intro j hj
      by_cases hj' : j ≤ tr.length
      · exact Or.inl hj'
      · have next : j = tr.length + 1 := by omega
        subst j
        right
        simp [grown, List.append_assoc, Entry.input]
    · simp [grown, List.append_assoc]
    · have takeOld : grown.take tr.length = tr := by
        simp [grown, List.append_assoc, List.take_append_of_le_length]
      rw [takeOld]
      exact hflight

/-! ### Synchronized-state abort `<RST>` construction and preservation -/

/-- Unframed abort `<RST>` segment `<SEQ=SND.NXT><CTL=RST>` for `pair`. -/
def abortSeg (pair : Pair Address) (seqNo : UInt32) : Segment :=
  { header :=
      { srcPort := pair.localSocket.port
        dstPort := pair.remoteSocket.port
        seq := seqNo
        ack := 0
        dataOffset := 5
        reserved := 0
        flags := { cwr := false, ece := false, urg := false, ack := false,
                   psh := false, rst := true, syn := false, fin := false }
        window := 0
        checksum := 0
        urgent := 0 }
    options := []
    data := [] }

/-- Framed and encoded abort `<RST>` transmission at time `t`. -/
def abortTx (net : Network) (pair : Pair Address) (seqNo : UInt32) (t : Nat) : Tx :=
  let s := abortSeg pair seqNo
  { t := t
    seg := WireRoundTrip.sent net s
    bytes := WireRoundTrip.encode net s
    ect := false
    dontFragment := true
    loc := { rcvWnd := 0, held := fun _ => false, sndUp := none, ipOptionSize := 0 } }

/-- IP send metadata (`ttl`, `diffserv`, `localAddress`, `sourceRoute`) for the abort `<RST>`. -/
def abortMore (cfg : EndpointConfig) (tr : List (Entry Message)) (pair : Pair Address) : SendMore :=
  { ttl := ttlNow cfg tr
    diffserv := diffservNow cfg tr
    localAddress := pair.localSocket.address
    sourceRoute :=
      match userRoute tr with
      | some r => some r
      | none => if openedPassively tr then (returnRoutes tr).head? else none }

theorem abortTx_encodes (net : Network) (pair : Pair Address) (seqNo : UInt32) (t : Nat) :
    Encodes net (abortTx net pair seqNo t).seg (abortTx net pair seqNo t).bytes := by
  apply WireRoundTrip.encode_encodes
  · exact ⟨fun _ h => (by cases h), by simp [abortSeg, WireRoundTrip.optionAreaOf, WireRoundTrip.optionBytes]⟩
  · unfold maxSegmentLen; cases net <;> simp [abortSeg, WireRoundTrip.optionAreaOf, WireRoundTrip.optionBytes]

theorem abortTx_fields (net : Network) (pair : Pair Address) (seqNo : UInt32) (t : Nat) :
    (abortTx net pair seqNo t).seg.header.srcPort = pair.localSocket.port ∧
    (abortTx net pair seqNo t).seg.header.dstPort = pair.remoteSocket.port ∧
    (abortTx net pair seqNo t).seg.header.seq = seqNo ∧
    (abortTx net pair seqNo t).seg.header.ack = 0 ∧
    (abortTx net pair seqNo t).seg.header.flags =
      { cwr := false, ece := false, urg := false, ack := false,
        psh := false, rst := true, syn := false, fin := false } ∧
    (abortTx net pair seqNo t).seg.header.window = 0 ∧
    (abortTx net pair seqNo t).seg.options = [] ∧
    (abortTx net pair seqNo t).seg.data = [] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem abortTx_sndState (net : Network) (pair : Pair Address) (a : Agreed) (p : List Event)
    (seqNo : UInt32) (t : Nat) :
    sndState a (p ++ [.sent (abortTx net pair seqNo t)]) = sndState a p := by
  unfold sndState
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append]
  simp [sndStep, abortTx, WireRoundTrip.sent, WireRoundTrip.frame, abortSeg]

theorem abortTx_rxs (net : Network) (pair : Pair Address) (p : List Event)
    (seqNo : UInt32) (t : Nat) :
    rxs (p ++ [.sent (abortTx net pair seqNo t)]) = rxs p := by
  simp [rxs, List.filterMap_append, Event.rx?]

theorem abortTx_ourSyns (net : Network) (pair : Pair Address) (p : List Event)
    (seqNo : UInt32) (t : Nat) :
    ourSyns (p ++ [.sent (abortTx net pair seqNo t)]) = ourSyns p := by
  simp [ourSyns, txs, List.filterMap_append, Event.tx?, List.filter_append,
    abortTx, WireRoundTrip.sent, WireRoundTrip.frame, abortSeg, Segment.isSyn]

theorem abortTx_ourFinSeq (net : Network) (pair : Pair Address) (p : List Event)
    (seqNo : UInt32) (t : Nat) :
    ourFinSeq (p ++ [.sent (abortTx net pair seqNo t)]) = ourFinSeq p := by
  simp [ourFinSeq, txs, List.filterMap_append, Event.tx?, List.find?_append,
    abortTx, WireRoundTrip.sent, WireRoundTrip.frame, abortSeg]

theorem abortTx_established (net : Network) (pair : Pair Address) (a : Agreed) (p : List Event)
    (seqNo : UInt32) (t : Nat) :
    established a (p ++ [.sent (abortTx net pair seqNo t)]) = established a p := by
  unfold established
  rw [show peerSyn (p ++ [.sent (abortTx net pair seqNo t)]) = peerSyn p from by
    unfold peerSyn; rw [abortTx_rxs], abortTx_sndState]

theorem abortTx_phase (net : Network) (pair : Pair Address) (a : Agreed) (p : List Event)
    (seqNo : UInt32) (t : Nat) :
    phase a (p ++ [.sent (abortTx net pair seqNo t)]) = phase a p := by
  unfold phase
  rw [abortTx_established, show peerSyn (p ++ [.sent (abortTx net pair seqNo t)]) = peerSyn p from by
    unfold peerSyn; rw [abortTx_rxs], abortTx_ourFinSeq, abortTx_ourSyns]

theorem abortTx_ended (net : Network) (pair : Pair Address) (p : List Event)
    (seqNo : UInt32) (t : Nat) (hnrst : awaitingRstClose p = false) (hne : ended p = false) :
    ended (p ++ [.sent (abortTx net pair seqNo t)]) = false := by
  rw [Uniq.ended_snoc, hne, hnrst]; rfl

theorem abortTx_awaitingRstClose (net : Network) (pair : Pair Address) (p : List Event)
    (seqNo : UInt32) (t : Nat) :
    awaitingRstClose (p ++ [.sent (abortTx net pair seqNo t)]) = false := by
  simp [awaitingRstClose, lastRxTx, List.filter_append]

theorem abortTx_pendingAbort (net : Network) (pair : Pair Address) (a : Agreed) (p : List Event)
    (seqNo : UInt32) (t : Nat)
    (hno_rst : ∀ o, Reply.rst o ∉ owedReplies a p) :
    pendingAbort a (p ++ [.sent (abortTx net pair seqNo t)]) = true := by
  unfold pendingAbort
  simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
    List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton,
    List.append_nil]
  have hrst : (abortTx net pair seqNo t).seg.header.flags.rst = true := rfl
  rw [hrst, Bool.true_and]
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false]
  intro q hq
  cases q with
  | rst o => exact absurd hq (hno_rst o)
  | ack _ | ackData | synAck => simp

theorem abortTx_activeClose (net : Network) (pair : Pair Address) (a : Agreed) (p : List Event)
    (seqNo : UInt32) (t : Nat) :
    activeClose a (p ++ [.sent (abortTx net pair seqNo t)]) = activeClose a p := by
  unfold activeClose
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.find?_append]
  cases List.find? (fun pe => match pe.2 with
      | .closeRequested _ => true
      | .sent x => x.seg.header.flags.fin && !x.seg.header.flags.rst
      | _ => false) (withPrefix p) with
  | some _ => rfl
  | none => simp [abortTx, WireRoundTrip.sent, WireRoundTrip.frame, abortSeg]

theorem abortTx_lastAck (net : Network) (pair : Pair Address) (a : Agreed) (p : List Event)
    (seqNo : UInt32) (t : Nat) :
    lastAck a (p ++ [.sent (abortTx net pair seqNo t)]) = lastAck a p := by
  unfold lastAck peerFinSeq
  rw [abortTx_activeClose, abortTx_ourFinSeq]
  cases h1 : receiveState a p with
  | none =>
    have h2 : receiveState a (p ++ [.sent (abortTx net pair seqNo t)]) = none := by
      rw [Uniq.receiveState_snoc, h1]; rfl
    rw [h2]
  | some q =>
    have h2 : receiveState a (p ++ [.sent (abortTx net pair seqNo t)]) =
        some { q with queued := q.queued.filter fun y =>
          (abortTx net pair seqNo t).loc.held y || q.fin == some y } := by
      rw [Uniq.receiveState_snoc, h1]; rfl
    rw [h2]; rfl

theorem abortTx_timeWait (net : Network) (pair : Pair Address) (a : Agreed) (p : List Event)
    (seqNo : UInt32) (t : Nat) :
    timeWait a (p ++ [.sent (abortTx net pair seqNo t)]) = timeWait a p := by
  unfold timeWait ourFinAcked peerFinSeq
  rw [abortTx_activeClose, abortTx_ourFinSeq, abortTx_sndState]
  cases h1 : receiveState a p with
  | none =>
    have h2 : receiveState a (p ++ [.sent (abortTx net pair seqNo t)]) = none := by
      rw [Uniq.receiveState_snoc, h1]; rfl
    rw [h2]
  | some q =>
    have h2 : receiveState a (p ++ [.sent (abortTx net pair seqNo t)]) =
        some { q with queued := q.queued.filter fun y =>
          (abortTx net pair seqNo t).loc.held y || q.fin == some y } := by
      rw [Uniq.receiveState_snoc, h1]; rfl
    rw [h2]; rfl

theorem agreedOk_snoc_abortTx (v : IpVersion) (r : Nat) (net : Network) (pair : Pair Address)
    (p : List Event) (seqNo : UInt32) (t : Nat) (a : Agreed)
    (h : AgreedOk v r p a) :
    AgreedOk v r (p ++ [.sent (abortTx net pair seqNo t)]) a := by
  have hrxs := abortTx_rxs net pair p seqNo t
  have hoss := abortTx_ourSyns net pair p seqNo t
  have hps : peerSyn (p ++ [.sent (abortTx net pair seqNo t)]) = peerSyn p := by
    unfold peerSyn; rw [hrxs]
  have hpss : peerSyns (p ++ [.sent (abortTx net pair seqNo t)]) = peerSyns p := by
    unfold peerSyns
    rw [hrxs, TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.findSome?_append]
    simp
  have hhs : handshakeSeen (p ++ [.sent (abortTx net pair seqNo t)]) = handshakeSeen p := by
    unfold handshakeSeen; rw [hps, hoss]
  have hcs : crossingSyns (p ++ [.sent (abortTx net pair seqNo t)]) = crossingSyns p := by
    unfold crossingSyns; rw [hoss, hrxs]
  have hws : windowScaleSeen (p ++ [.sent (abortTx net pair seqNo t)]) = windowScaleSeen p := by
    unfold windowScaleSeen; rw [hpss, hoss]
  have hcas : crossingAckSeen (p ++ [.sent (abortTx net pair seqNo t)]) = crossingAckSeen p := by
    unfold crossingAckSeen
    have htx_init : (txs (p ++ [.sent (abortTx net pair seqNo t)])).find? (·.seg.isInitialSyn) =
        (txs p).find? (·.seg.isInitialSyn) := by
      simp [txs, List.filterMap_append, Event.tx?, List.find?_append,
        abortTx, WireRoundTrip.sent, WireRoundTrip.frame, abortSeg, Segment.isInitialSyn]
    have htx_syn : (txs (p ++ [.sent (abortTx net pair seqNo t)])).filter
        (fun x => x.seg.isSyn && x.seg.header.seq == ((txs p).find? (·.seg.isInitialSyn) |>.map (·.seg.header.seq)).getD 0) =
        (txs p).filter (fun x => x.seg.isSyn && x.seg.header.seq == ((txs p).find? (·.seg.isInitialSyn) |>.map (·.seg.header.seq)).getD 0) := by
      simp [txs, List.filterMap_append, Event.tx?, List.filter_append,
        abortTx, WireRoundTrip.sent, WireRoundTrip.frame, abortSeg, Segment.isSyn]
    rw [htx_init, hrxs]
    cases (txs p).find? (·.seg.isInitialSyn) with
    | none => rfl
    | some ours =>
      simp [txs, List.filterMap_append, Event.tx?, List.filter_append,
        abortTx, WireRoundTrip.sent, WireRoundTrip.frame, abortSeg, Segment.isSyn]
  have hcos : crossingOptionsSettled (p ++ [.sent (abortTx net pair seqNo t)]) = crossingOptionsSettled p := by
    unfold crossingOptionsSettled; rw [hcas, hoss, hpss]
  unfold AgreedOk at h ⊢
  rw [hps, hhs, hpss, hoss, hcs, hws, hcos]
  exact h

/-- `ValidTraceUntimed` preserved when appending `.sent (abortTx net pair (sndState a p).nxt t)`. -/
theorem validTraceUntimed_snoc_abortTx (net : Network) (pair : Pair Address) (a : Agreed)
    (p : List Event) (t : Nat)
    (hvu : ValidTraceUntimed cfgOf secret net tolPpm a p)
    (ht : ∀ ev ∈ p, ev.time ≤ t)
    (hne : ended p = false)
    (hnrst : awaitingRstClose p = false)
    (hnpa : pendingAbort a p = false)
    (hab : abortMayRst a p = true)
    (hports : (∀ x, Event.sent x ∈ p →
        x.seg.header.srcPort = pair.localSocket.port ∧ x.seg.header.dstPort = pair.remoteSocket.port) ∧
      (∀ x, Event.received x ∈ p →
        x.seg.header.dstPort = pair.localSocket.port ∧ x.seg.header.srcPort = pair.remoteSocket.port)) :
    ValidTraceUntimed cfgOf secret net tolPpm a
      (p ++ [.sent (abortTx net pair (sndState a p).nxt t)]) := by
  set tx := abortTx net pair (sndState a p).nxt t
  rcases hvu with ⟨hPorts, hMms1, hMms2, hCap, hPl1, hPl2, hTimes, hTsClk, hIsn, hAckCnt, hEvs⟩
  have hAg : AgreedOk net.version (cfgOf secret).rcvShiftWanted p a :=
    agreedOk_of_validTraceUntimed ⟨hPorts, hMms1, hMms2, hCap, hPl1, hPl2, hTimes, hTsClk, hIsn, hAckCnt, hEvs⟩
  have hns : lastAck a p = false ∧ timeWait a p = false := by
    unfold abortMayRst at hab
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hab
    exact ⟨hab.1.2, hab.2⟩
  refine ⟨?_, hMms1, hMms2, ?_, hPl1, hPl2, ?_, ?_, ?_, ?_, ?_⟩
  · -- ConnectionPortsOk
    unfold ConnectionPortsOk
    dsimp only
    rw [List.filterMap_append]
    have hall : ∀ q ∈ p.filterMap (fun e => match e with
        | .sent t => some (t.seg.header.srcPort, t.seg.header.dstPort)
        | .received r => some (r.seg.header.dstPort, r.seg.header.srcPort)
        | _ => none), q = (pair.localSocket.port, pair.remoteSocket.port) := by
      intro q hq
      obtain ⟨e, he, hfe⟩ := List.mem_filterMap.mp hq
      cases e with
      | sent x =>
        simp only [Option.some.injEq] at hfe
        have ⟨h1, h2⟩ := hports.1 x he
        rw [← hfe, h1, h2]
      | received x =>
        simp only [Option.some.injEq] at hfe
        have ⟨h1, h2⟩ := hports.2 x he
        rw [← hfe, h1, h2]
      | _ => simp at hfe
    intro x hx y hy
    rw [List.mem_append] at hx hy
    have hxe : x = (pair.localSocket.port, pair.remoteSocket.port) := by
      rcases hx with h1 | h2
      · exact hall x h1
      · simp [tx, abortTx, WireRoundTrip.sent, WireRoundTrip.frame, abortSeg] at h2; exact h2
    have hye : y = (pair.localSocket.port, pair.remoteSocket.port) := by
      rcases hy with h1 | h2
      · exact hall y h1
      · simp [tx, abortTx, WireRoundTrip.sent, WireRoundTrip.frame, abortSeg] at h2; exact h2
    rw [hxe, hye]
  · intro cap hc; rw [abortTx_sndState]; exact hCap cap hc
  · exact timesOk_snoc p (.sent tx) hTimes ht
  · intro hany
    have hany' : (txs p).any (fun t => t.seg.tsValues.any (fun q => !t.seg.header.flags.rst || q.1 != 0)) = true := by
      simp only [txs, List.filterMap_append, List.any_append] at hany
      rcases Bool.or_eq_true _ _ |>.mp hany with h1 | h2
      · exact h1
      · simp [Event.tx?, tx, abortTx, WireRoundTrip.sent, WireRoundTrip.frame, abortSeg, Segment.tsValues] at h2
    have h1 := hTsClk hany'
    have hfn : bytesSent (p ++ [.sent tx]) = bytesSent p := by
      funext t0
      simp only [bytesSent, txs, List.filterMap_append, Event.tx?, List.filter_append,
        List.map_append, List.sum_append]
      have h0 : ((([Event.sent tx].filterMap Event.tx?).filter (·.t ≤ t0)).map (·.seg.data.length)).sum = 0 := by
        simp only [List.filterMap_cons, Event.tx?, List.filterMap_nil, List.filter_cons, List.filter_nil]
        split <;> simp [tx, abortTx, WireRoundTrip.sent, WireRoundTrip.frame, abortSeg]
      rw [h0, Nat.add_zero]
    rw [hfn]; exact h1
  · intro hne_syn
    rw [abortTx_ourSyns] at hne_syn
    exact hIsn hne_syn
  · refine ⟨?_, ?_⟩
    · intro n
      by_cases hn : n ≤ p.length
      · rw [take_snoc_le p _ hn]; exact hAckCnt.1 n
      · have htk : (p ++ [Event.sent tx]).take n = p ++ [Event.sent tx] :=
          List.take_of_length_le (by simp; omega)
        have has : acksSpent a (p ++ [.sent tx]) = acksSpent a p := by
          unfold acksSpent
          rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.filter_append]
          simp [bareAck, tx, abortTx, WireRoundTrip.sent, WireRoundTrip.frame, abortSeg]
        rw [htk, has, abortTx_rxs]
        have := hAckCnt.1 p.length
        rwa [List.take_length] at this
    · intro pe hpe
      rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h1 | rfl
      · exact hAckCnt.2 pe h1
      · intro hba; simp [bareAck, tx, abortTx, WireRoundTrip.sent, WireRoundTrip.frame, abortSeg] at hba
  · intro pe hpe
    rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with h1 | rfl
    · exact hEvs pe h1
    · have hlen_tx : tx.bytes.length = 20 := by
        show (WireRoundTrip.encode net (abortSeg pair (sndState a p).nxt)).length = 20
        rw [WireRoundTrip.encode_length]
        simp [abortSeg, WireRoundTrip.optionAreaOf, WireRoundTrip.optionBytes]
      have hpl_ge : fixedHeaderLen ≤ pathLimit ((cfgOf secret).pathVersion net.version) p := by
        have hgo_pl : ∀ (acc : Nat) (xs : List Event), fixedHeaderLen ≤ acc →
            (∀ e ∈ xs, match e with
              | .pathMtuReduced _ n | .pathMtuConfirmed _ n => fixedHeaderLen ≤ n
              | _ => True) →
            fixedHeaderLen ≤ xs.foldl (fun limit e =>
              match e with
              | .pathMtuReduced _ n => min limit n
              | .pathMtuConfirmed _ n => min ((cfgOf secret).pathVersion net.version).initialPathLimit n
              | _ => limit) acc := by
          intro acc xs
          induction xs generalizing acc with
          | nil => intro h _; exact h
          | cons e0 r0 ih0 =>
            intro hacc hall
            simp only [List.foldl_cons]
            apply ih0 _ _ (fun e he => hall e (List.mem_cons_of_mem _ he))
            have h0 := hall e0 List.mem_cons_self
            cases e0 with
            | pathMtuReduced _ n => exact Nat.le_min.mpr ⟨hacc, h0⟩
            | pathMtuConfirmed _ n => exact Nat.le_min.mpr ⟨hPl1, h0⟩
            | _ => exact hacc
        apply hgo_pl _ p hPl1
        intro e he
        obtain ⟨idx, hidx⟩ := List.mem_iff_getElem?.mp he
        have hev := hEvs (p.take idx, e) (Uniq.mem_withPrefix_of_getElem? p hidx)
        cases e with
        | pathMtuReduced _ n => exact hev.2.2.2.2.2.2.1
        | pathMtuConfirmed _ n => exact hev.2.2.2.2.2.2.1
        | _ => trivial
      refine ⟨agreedOk_snoc_abortTx _ _ net pair p _ t a hAg, hne,
        fun h => absurd h (by simp [hnrst]),
        fun h => absurd h (by simp [hnpa]),
        fun h1 _ => absurd h1 (by simp [hns.1]),
        fun h1 _ => absurd h1 (by simp [hns.2]),
        abortTx_encodes net pair _ t, ?_,
        fun _ _ => ⟨rfl, by rw [hlen_tx]; simp only [tx, abortTx, Nat.add_zero]; exact hpl_ge⟩,
        by rw [hlen_tx]; cases net <;> simp [maxSegmentLen, tx, abortTx],
        by rw [hlen_tx]; simpa [mmsSFor, tx, abortTx, fixedHeaderLen] using hpl_ge,
        by simp [SegmentSizeOk, tx, abortTx, WireRoundTrip.sent, WireRoundTrip.frame, abortSeg]⟩
      -- `SendRules (cfgOf secret) a p tx`
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [SendSequenceOk, keepAliveForm, tx, abortTx, WireRoundTrip.sent, WireRoundTrip.frame, abortSeg]
      · intro _; exact ⟨rfl, rfl, rfl⟩
      · cases owedReplies a p with
        | nil => intro _; exact ⟨hab, rfl, rfl, rfl⟩
        | cons _ _ => exact Or.inr (Or.inr ⟨rfl, hab, rfl, rfl, rfl⟩)
      · intro h; cases h
      · intro h; cases h
      · intro h; cases h
      · intro _ h; cases h
      · intro v hv; simp [tx, abortTx, WireRoundTrip.sent, WireRoundTrip.frame, abortSeg, Segment.mssValues] at hv
      · intro c hc; simp [tx, abortTx, WireRoundTrip.sent, WireRoundTrip.frame, abortSeg, Segment.wsValues] at hc
      · simp [tx, abortTx, WireRoundTrip.sent, WireRoundTrip.frame, abortSeg]
      · intro h; simp [tx, abortTx, WireRoundTrip.sent, WireRoundTrip.frame, abortSeg, Segment.isSynAck] at h
      · intro _ h; cases h
      · intro q hq; simp [tx, abortTx, WireRoundTrip.sent, WireRoundTrip.frame, abortSeg, Segment.tsValues] at hq
      · intro h; simp [tx, abortTx, WireRoundTrip.sent, WireRoundTrip.frame, abortSeg, Segment.hasSackPermitted] at h
      · intro bs hbs; simp [tx, abortTx, WireRoundTrip.sent, WireRoundTrip.frame, abortSeg, Segment.sackValues] at hbs
      · intro y hy; simp [tx, abortTx] at hy
      · intro h; cases h
      · intro _ _ _ h; cases h
      · simp [DataWindowOk, keepAliveForm, tx, abortTx, WireRoundTrip.sent, WireRoundTrip.frame, abortSeg]
      · intro h; simp [tx, abortTx, WireRoundTrip.sent, WireRoundTrip.frame, abortSeg, Segment.isEcnSetupSynAck] at h
      · intro h; cases h
      · intro h; cases h
      · intro _ _ _ hnd; simp [newData, tx, abortTx, WireRoundTrip.sent, WireRoundTrip.frame, abortSeg] at hnd
      · intro _ _ _; rfl
      · intro _ h; cases h
      · simp [OfferedEdgeOk, keepAliveForm, tx, abortTx, WireRoundTrip.sent, WireRoundTrip.frame, abortSeg]

theorem ackDeadlinesOkCalls_and_no_missed_snoc_abortTx
    {l : List (HostCalls.CallsEv Message)} {nm : Nat} {net : Network} {pair : Pair Address}
    {a : Agreed} {p : List Event} {seqNo : UInt32} {t : Nat}
    (hackd : HostCalls.AckDeadlinesOkCalls l nm a p)
    (hno_missed : ∀ i r, p[i]? = some (.received r) → needsAck a (p.take i) r = true →
      (∃ k tx, i < k ∧ p[k]? = some (.sent tx) ∧
        (tx.t < r.t + ackDelayMs ∨ HostCalls.AckDeferredBelow l nm r) ∧
        acksRx a (p.take i) r tx = true) ∨
      t < r.t + ackDelayMs ∨ HostCalls.AckDeferredBelow l nm r) :
    let p' := p ++ [.sent (abortTx net pair seqNo t)]
    HostCalls.AckDeadlinesOkCalls l nm a p' ∧
    ∀ i r, p'[i]? = some (.received r) → needsAck a (p'.take i) r = true →
      (∃ k tx, i < k ∧ p'[k]? = some (.sent tx) ∧
        (tx.t < r.t + ackDelayMs ∨ HostCalls.AckDeferredBelow l nm r) ∧
        acksRx a (p'.take i) r tx = true) ∨
      t < r.t + ackDelayMs ∨ HostCalls.AckDeferredBelow l nm r := by
  set tx0 := abortTx net pair seqNo t
  constructor
  · intro i j r hij hi hna ⟨e, hj, hle⟩
    have hjlt : j < p.length + 1 := by
      have := (List.getElem?_eq_some_iff.mp hj).1; simpa using this
    have hilt : i < p.length := by omega
    rw [getElem?_snoc_lt hilt] at hi
    rw [take_snoc_le p _ (by omega)] at hna
    by_cases hjeq : j = p.length
    · subst hjeq
      have he' : e = .sent tx0 := Option.some.inj (by simpa using hj.symm)
      subst he'
      rcases hno_missed i r hi hna with ⟨k, tx, hik, hk, htime, hacks⟩ | hlt_t | hdef
      · rcases htime with hkt | hdef
        · have hklt := (List.getElem?_eq_some_iff.mp hk).1
          exact Or.inl ⟨k, tx, hik, hklt, by rwa [getElem?_snoc_lt hklt], hkt,
            by rwa [take_snoc_le p _ (by omega)]⟩
        · exact Or.inr hdef
      · exact False.elim (by simp [Event.time, tx0, abortTx] at hle; omega)
      · exact Or.inr hdef
    · have hj' : j < p.length := by omega
      rw [getElem?_snoc_lt hj'] at hj
      rcases hackd i j r hij hi hna ⟨e, hj, hle⟩ with ⟨k, tx, hik, hkj, hk, hkt, hacks⟩ | hdef
      · exact Or.inl ⟨k, tx, hik, hkj, by rwa [getElem?_snoc_lt (by omega)], hkt,
          by rwa [take_snoc_le p _ (by omega)]⟩
      · exact Or.inr hdef
  · intro i r hi hna
    have hilt := lt_of_getElem?_snoc_ne hi (by simp)
    rw [getElem?_snoc_lt hilt] at hi
    rw [take_snoc_le p _ (by omega)] at hna
    rcases hno_missed i r hi hna with ⟨k, tx, hik, hk, htime, hacks⟩ | hlt_t | hdef
    · have hklt := (List.getElem?_eq_some_iff.mp hk).1
      exact Or.inl ⟨k, tx, hik, by rwa [getElem?_snoc_lt hklt], htime,
        by rwa [take_snoc_le p _ (by omega)]⟩
    · exact Or.inr (Or.inl hlt_t)
    · exact Or.inr (Or.inr hdef)

/-- Appending `.sent (abortTx net pair (sndState a (proj tr)).nxt t) (abortMore cfg tr pair)`
after `.reclaimed t` preserves `EndpointTraceUntimed` and `NoPendingEndpointObligations`! -/
theorem endpointTraceUntimed_and_noPending_snoc_abortRst
    (net : Network) (pair : Pair Address) (hnet : network pair = some net)
    (a : Agreed) (tr : List (Entry Message)) (reopened : Bool) (t : Nat) (j_recl : Nat)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hno : NoPendingEndpointObligations cfg a tr reopened)
    (ht : ∀ x ∈ tr, x.time ≤ t)
    (hrecl_lt : j_recl < tr.length)
    (hrecl_at : tr[j_recl]? = some (.reclaimed t))
    (hno_icmp_after : ∀ i t0 ie, j_recl < i → tr[i]? ≠ some (.icmp t0 ie))
    (hvalid' : ValidTraceUntimed cfgOf secret net tolPpm a
      (proj (tr ++ [.sent (abortTx net pair (sndState a (proj tr)).nxt t) (abortMore cfg tr pair)])))
    (hloc : (∀ y n, Entry.sent y n ∈ tr → n.localAddress = pair.localSocket.address) ∧
      (∀ y n, Entry.received y n ∈ tr → n.localAddress = pair.localSocket.address)) :
    let tx := abortTx net pair (sndState a (proj tr)).nxt t
    let m := abortMore cfg tr pair
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.sent tx m]) reopened ∧
    NoPendingEndpointObligations cfg a (tr ++ [.sent tx m]) reopened := by
  let tx := abortTx net pair (sndState a (proj tr)).nxt t
  let m := abortMore cfg tr pair
  let e : Entry Message := .sent tx m
  let tr' := tr ++ [e]
  have hnr : e.isReaction = false := rfl
  have hss_false : ∀ p0, streamSend a p0 tx.seg = false := fun _ => rfl
  have hka_false : ∀ st0, keepAliveForm st0 tx.seg = false := fun _ => by
    simp [keepAliveForm, tx, abortTx, WireRoundTrip.sent, WireRoundTrip.frame, abortSeg]
  have hdata_nil : tx.seg.data = [] := rfl
  have hsyn_false : tx.seg.header.flags.syn = false := rfl
  have hfin_false : tx.seg.header.flags.fin = false := rfl
  have hrst_true : tx.seg.header.flags.rst = true := rfl
  have hba_false : ∀ p0, bareAck a p0 tx.seg = false := fun _ => rfl
  have hnd_false : ∀ p0, newData a p0 tx.seg = false := fun _ => rfl
  have hno_zero : ∀ p0, newOctets a p0 tx.seg = 0 := fun _ => rfl
  have hne_recv : ∀ x n, e ≠ .received x n := fun _ _ h => by simp [e] at h
  have hne_user : ∀ t0 c, e ≠ .user t0 c := fun _ _ h => by simp [e] at h
  have hne_ref : ∀ t0 c er, e ≠ .refused t0 c er := fun _ _ _ h => by simp [e] at h
  have hne_tim : ∀ t0, e ≠ .timerExpired t0 := fun _ h => by simp [e] at h
  have hne_rtt : ∀ t0 r, e ≠ .rtt t0 r := fun _ _ h => by simp [e] at h
  have hne_cong : ∀ t0 c, e ≠ .congestion t0 c := fun _ _ h => by simp [e] at h
  have hne_cwnd : ∀ t0, e ≠ .wire (.cwndReduced t0) := fun _ h => by simp [e] at h
  have hne_rep : ∀ t0 r, e ≠ .report t0 r := fun _ _ h => by simp [e] at h
  have hne_icmp : ∀ t0 ie, e ≠ .icmp t0 ie := fun _ _ h => by simp [e] at h
  have hne_loss : ∀ t0 y, e ≠ .lossDetected t0 y := fun _ _ h => by simp [e] at h
  have hne_cl : ∀ t0 c, e ≠ .wire (.closed t0 c) := fun _ _ h => by simp [e] at h
  have hproj' : proj tr' = proj tr ++ [.sent tx] := by
    simp [tr', e, proj, List.filterMap_append, Entry.event?]
  have hrxs_eq : rxs (proj tr') = rxs (proj tr) := by rw [hproj']; exact abortTx_rxs _ _ _ _ _
  rcases htr with
    ⟨hShape, hTimes, hCfgV, hTsEq, _,
     hRttClear, hRetxTim, hTimResend, hRttSamp, hRttPerRtt,
     hR1, hR2, hTimClose, hKeepAlive, hCongRec,
     hCaPerRtt, hCwndBnd, hEceTim, hEcnResp, hCwndRed,
     hCloseRep, hUrgRep, hSendUrg, hWinUpd, hUserState,
     hOpen, hPush, ⟨hIcmp, hIcmpPmtu⟩, hIpFields, hLossRec,
     hLocAddr, hRetRoute, hSendData, hSendAfter, hFinAfter,
     hAbortCall, hRecvData, hAbortClose, hRefused, hCloseCall,
     hLossDet, hSynReq, hUserTim, hRepSound, hTsOffer, hChallenge, hIsn⟩
  rcases hno with
    ⟨hNoReset, hNoClosed, hNoUrg, hNoIcmp, hNoClose, hNoR2,
     hNoLoss1, hNoRepairs, hNoLoss2, hNoRtt, hNoUtExp, hNoUtClose⟩
  constructor
  · refine ⟨?_, ?_, hCfgV, hTsEq, hvalid',
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with h | rfl; exact hShape x h; trivial
    · intro i j hij x y hx hy
      have hjlt : j < tr.length + 1 := by
        have := (List.getElem?_eq_some_iff.mp hy).1; simpa [tr'] using this
      by_cases hjeq : j = tr.length
      · subst hjeq
        have hy' : y = e := Option.some.inj (by simpa [tr'] using hy.symm)
        subst hy'
        rw [getElem?_snoc_lt (by omega)] at hx
        exact ht x (List.mem_of_getElem? hx)
      · rw [getElem?_snoc_lt (by omega)] at hx; rw [getElem?_snoc_lt (by omega)] at hy
        exact hTimes i j hij x y hx hy
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl; exact hRttClear pe h; trivial
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl
      · exact hRetxTim pe h
      · intro _ y hret
        unfold retransmits at hret
        change (streamSend a (proj tr) tx.seg && occupies tx.seg y && outstanding (sndState a (proj tr)) y) = true at hret
        rw [hss_false] at hret; cases hret
    · intro i j t0 hij hi hne; dsimp only; intro x n hj hsack hmid hlt hdata hretx z hz
      by_cases hjlt : j < tr.length
      · rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr e (by omega)] at hne hsack
        rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)] at hlt
        rw [take_snoc_le tr e (by omega)] at hretx hz
        have hmid' : ∀ k, i < k → k < j → ∀ r m', tr[k]? = some (.received r m') →
            r.d.action = .process → r.seg.sackValues = [] := fun k hik hkj r m' hk =>
          hmid k hik hkj r m' (by rwa [getElem?_snoc_lt (by omega)])
        obtain ⟨k, y, n', hik, hkj, hk, hss, hocc⟩ :=
          hTimResend i j t0 hij hi hne x n hj hsack hmid' hlt hdata hretx z hz
        exact ⟨k, y, n', hik, hkj, by rwa [getElem?_snoc_lt (by omega)],
          by rwa [take_snoc_le tr e (by omega)], hocc⟩
      · have hjeq : j = tr.length := by
          have := (List.getElem?_eq_some_iff.mp hj).1; simp [tr'] at this; omega
        subst hjeq
        simp only [tr', List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq, e, Entry.sent.injEq] at hj
        obtain ⟨rfl, rfl⟩ := hj
        exact absurd hdata_nil hdata
    · intro k tk r hk
      have hklt := lt_of_getElem?_snoc_ne hk (hne_rtt tk r).symm
      rw [getElem?_snoc_lt hklt] at hk
      obtain ⟨j, x, n, hjk, htrig, hnrtt, hacks, hdisj⟩ := hRttSamp k tk r hk
      refine ⟨j, x, n, hjk, by rwa [take_snoc_le tr e (by omega)],
        by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)], ?_⟩
      rcases hdisj with ⟨i, s, n', hij, hi, hss, hout, hr, honce⟩ | ⟨hts, hticks⟩
      · exact Or.inl ⟨i, s, n', hij, by rwa [getElem?_snoc_lt (by omega)],
          by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)], hr,
          by rwa [take_snoc_le tr e (by omega)]⟩
      · exact Or.inr ⟨by rwa [take_snoc_le tr e (by omega)], hticks⟩
    · intro i j s n x n' hij _ hi hj hss honce hout hsampling
      have hjlt := lt_of_getElem?_snoc_ne hj (hne_recv x n').symm
      rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hss honce
      rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)] at hout
      have hsamp := (rttSamplingPossible_append a tr [e] i j hjlt).mp hsampling
      obtain ⟨k, hik, hkre, tk, r, hk⟩ := hNoRtt i j s n x n' hij hi hj hss honce hout hsamp
      have hklt := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, hik, by rwa [reactionEnd_snoc_nonReaction tr e hnr hjlt], tk, r, by rwa [getElem?_snoc_lt hklt]⟩
    · intro i j x n z n' y hij hi hj hss1 hocc1 hss2 hocc2 hreach hpa hmid
      by_cases hjlt : j < tr.length
      · rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr e (by omega)] at hss1
        rw [take_snoc_le tr e (by omega)] at hss2 hreach hpa
        have hmid' : ∀ k, i < k → k < j → ∀ w o, tr[k]? = some (.sent w o) →
            streamSend a (proj (tr.take k)) w.seg = true → occupies w.seg y = false :=
          fun k hik hkj w o hk hsw =>
            hmid k hik hkj w o (by rwa [getElem?_snoc_lt (by omega)])
              (by rwa [take_snoc_le tr e (by omega)])
        obtain ⟨⟨k1, t1, h1a, h1b, hk1⟩, hrep⟩ := hR1 i j x n z n' y hij hi hj hss1 hocc1 hss2 hocc2 hreach hpa hmid'
        refine ⟨⟨k1, t1, h1a, h1b, by rwa [getElem?_snoc_lt (by omega)]⟩, fun hron => ?_⟩
        rw [take_snoc_le tr e (by omega)] at hron
        obtain ⟨k2, t2, h2s, h2r, hk2⟩ := hrep hron
        have hk2lt : k2 < tr.length := Nat.lt_trans (h2s.elim (·.1) (·.1)) hjlt
        exact ⟨k2, t2, sameR1Stall_of_take_eq a tr (tr ++ [e]) y k2 j
          (take_snoc_le tr e (Nat.le_of_lt hjlt)).symm h2s,
          by rwa [take_snoc_le tr e (Nat.le_of_lt hk2lt)], by rwa [getElem?_snoc_lt hk2lt]⟩
      · have hjeq : j = tr.length := by
          have := (List.getElem?_eq_some_iff.mp hj).1; simp [tr'] at this; omega
        subst hjeq
        simp only [tr', List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq, e, Entry.sent.injEq] at hj
        obtain ⟨rfl, rfl⟩ := hj
        rw [hss_false] at hss2; cases hss2
    · refine ⟨fun j z n hj hss y hocc hout r2 hr2 => ?_, fun i ti hi _ y heo r2 hr2 hreach hpa => ?_⟩
      · by_cases hjlt : j < tr.length
        · rw [getElem?_snoc_lt hjlt] at hj
          rw [take_snoc_le tr e (by omega)] at hss hout hr2 ⊢
          exact hR2.1 j z n hj hss y hocc hout r2 hr2
        · have hjeq : j = tr.length := by
            have := (List.getElem?_eq_some_iff.mp hj).1; simp [tr'] at this; omega
          subst hjeq
          simp only [tr', List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.some.injEq, e, Entry.sent.injEq] at hj
          obtain ⟨rfl, rfl⟩ := hj
          rw [hss_false] at hss; cases hss
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_tim ti).symm
        rw [getElem?_snoc_lt hilt] at hi
        rw [take_snoc_le tr e (by omega)] at heo hr2 hreach hpa
        have hi1 := hNoR2 i ti hi y heo r2 hr2 hreach hpa
        obtain ⟨k, tk, hir, hk⟩ := hR2.2 i ti hi hi1 y heo r2 hr2 hreach hpa
        rcases hk with hk | ⟨hph, hpo, hk⟩
        · have hklt := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)], Or.inl (by rwa [getElem?_snoc_lt hklt])⟩
        · have hklt := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)],
            Or.inr ⟨by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)],
              by rwa [getElem?_snoc_lt hklt]⟩⟩
    · intro i ti c hct hi
      have hilt := lt_of_getElem?_snoc_ne hi (hne_cl ti c).symm
      rw [getElem?_snoc_lt hilt] at hi; rw [take_snoc_le tr e (by omega)]
      rcases hTimClose i ti c hct hi with
        ⟨j, te, y, r2, hir, hj, hpa, heo, hr2, hreach, hsyn⟩ | h2 | h3
      · have hjlt := lt_of_inResponse hir
        left
        refine ⟨j, te, y, r2, by rwa [inResponse_snoc_le tr e (by omega)],
          by rwa [getElem?_snoc_lt (by omega)], ?_⟩
        rw [take_snoc_le tr e (by omega)]
        exact ⟨hpa, heo, hr2, hreach, hsyn⟩
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl
      · exact hKeepAlive pe h
      · intro hka; rw [hka_false] at hka; cases hka
    · refine ⟨fun pe hpe => by
        rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
        rcases hpe with h | rfl; exact hCongRec.1 pe h; trivial,
        fun i ti hi hest hcs heo j x n hij hj hss hdata => ?_,
        fun i x n hi hacks hrec hlep pc hpc j s n' hij hj hss hdata => ?_,
        fun i ti lim hi pc hpc hcap j s n hij hj hss hdata => ?_⟩
      · by_cases hjlt : j < tr.length
        · rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
          rw [take_snoc_le tr e (by omega)] at hest hcs heo; rw [take_snoc_le tr e (by omega)] at hss
          obtain ⟨k, tk, cv, hik, hkj, hk, hcwnd, hss2⟩ :=
            hCongRec.2.1 i ti hi hest hcs heo j x n hij hj hss hdata
          exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_snoc_lt (by omega)], hcwnd,
            fun hnr0 => by rw [take_snoc_le tr e (by omega)] at hnr0 ⊢; exact hss2 hnr0⟩
        · have hjeq : j = tr.length := by
            have := (List.getElem?_eq_some_iff.mp hj).1; simp [tr'] at this; omega
          subst hjeq
          simp only [tr', List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.some.injEq, e, Entry.sent.injEq] at hj
          obtain ⟨rfl, rfl⟩ := hj; exact absurd hdata_nil hdata
      · by_cases hjlt : j < tr.length
        · rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
          rw [take_snoc_le tr e (by omega)] at hacks hrec hlep hpc; rw [take_snoc_le tr e (by omega)] at hss
          obtain ⟨k, tk, cv, hik, hkj, hk, hle⟩ :=
            hCongRec.2.2.1 i x n hi hacks hrec hlep pc hpc j s n' hij hj hss hdata
          exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_snoc_lt (by omega)], hle⟩
        · have hjeq : j = tr.length := by
            have := (List.getElem?_eq_some_iff.mp hj).1; simp [tr'] at this; omega
          subst hjeq
          simp only [tr', List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.some.injEq, e, Entry.sent.injEq] at hj
          obtain ⟨rfl, rfl⟩ := hj; exact absurd hdata_nil hdata
      · by_cases hjlt : j < tr.length
        · rw [getElem?_snoc_lt (by omega)] at hi
          rw [getElem?_snoc_lt hjlt] at hj
          rw [take_snoc_le tr e (by omega)] at hpc hss
          rw [take_snoc_le tr e (by omega : i + 1 ≤ tr.length)] at hcap
          obtain ⟨k, tk, cv, hik, hkj, hk⟩ :=
            hCongRec.2.2.2 i ti lim hi pc hpc hcap j s n hij hj hss hdata
          exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
        · have hjeq : j = tr.length := by
            have := (List.getElem?_eq_some_iff.mp hj).1; simp [tr'] at this; omega
          subst j
          simp only [tr', List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.some.injEq, e, Entry.sent.injEq] at hj
          obtain ⟨rfl, rfl⟩ := hj
          exact absurd hdata_nil hdata
    · intro i j s n x n' hij hi hj hss hout
      have hjlt := lt_of_getElem?_snoc_ne hj (hne_recv x n').symm
      rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hss
      rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)] at hout
      have hre_eq := reactionEnd_snoc_nonReaction tr e hnr hjlt
      have hre_le := reactionEnd_le_length tr hjlt
      have hhi_lt : reactionEnd tr j - 1 < tr.length := by
        have : j + 1 ≤ reactionEnd tr j := by unfold reactionEnd; dsimp only; omega
        omega
      dsimp only
      rw [hre_eq, maxSmssInRange_snoc_lt tr e hhi_lt]
      simp only [tr', List.length_append, List.length_singleton]
      rw [List.range_succ, List.filter_append]
      have hfl : (decide (i < tr.length ∧ tr.length ≤ reactionEnd tr j - 1)) = false := by simp; omega
      simp only [List.filter_cons, List.filter_nil, hfl, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      refine le_trans (le_of_eq (congrArg List.sum ?_)) (hCaPerRtt i j s n x n' hij hi hj hss hout)
      apply List.map_congr_left
      intro k hk
      have hklt : k < tr.length := List.mem_range.mp (List.mem_filter.mp hk).1
      rw [getElem?_snoc_lt hklt, take_snoc_le tr e (by omega)]
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl
      · exact hCwndBnd pe h
      · intro hss; rw [hss_false] at hss; cases hss
    · refine ⟨fun i x n hi hact hece hmay hred cv hcv hcwnd j s n' hij hj hnew => ?_,
        fun i x n hi hact hece hmay hred cv hcv hcwnd k tk hik hk hmid => ?_⟩
      · by_cases hjlt : j < tr.length
        · have hilt : i < tr.length := by omega
          rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hjlt] at hj
          rw [take_snoc_le tr e (by omega)] at hmay hred hcv; rw [take_snoc_le tr e (by omega)] at hnew
          obtain ⟨k, tk, hik, hkj, hk, hle⟩ :=
            hEceTim.1 i x n hi hact hece hmay hred cv hcv hcwnd j s n' hij hj hnew
          exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt (by omega)],
            by rwa [rtoAtReaction_snoc_nonReaction cfg.rto a tr e hnr hilt]⟩
        · have hjeq : j = tr.length := by
            have := (List.getElem?_eq_some_iff.mp hj).1; simp [tr'] at this; omega
          subst hjeq
          simp only [tr', List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.some.injEq, e, Entry.sent.injEq] at hj
          obtain ⟨rfl, rfl⟩ := hj; change 0 < newOctets a _ tx.seg at hnew; rw [hno_zero] at hnew; omega
      · have hklt := lt_of_getElem?_snoc_ne hk (hne_tim tk).symm
        have hilt : i < tr.length := by omega
        rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hklt] at hk
        rw [take_snoc_le tr e (by omega)] at hmay hred hcv
        have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
            (match e' with | .timerExpired _ => False | _ => True) :=
          fun j hij hjk e' hj => hmid j hij hjk e' (by rwa [getElem?_snoc_lt (by omega)])
        rw [rtoAtReaction_snoc_nonReaction cfg.rto a tr e hnr hilt]
        exact hEceTim.2 i x n hi hact hece hmay hred cv hcv hcwnd k tk hik hk hmid'
    · intro i x n pc hi hact hece hest hmay hcv hred j s n' hij hj hss hdata
      by_cases hjlt : j < tr.length
      · rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr e (by omega)] at hest hmay hcv hred; rw [take_snoc_le tr e (by omega)] at hss
        obtain ⟨k, tk, cv, hik, hkj, hk, h1, h2⟩ :=
          hEcnResp i x n pc hi hact hece hest hmay hcv hred j s n' hij hj hss hdata
        exact ⟨k, tk, cv, hik, hkj, by rwa [getElem?_snoc_lt (by omega)],
          by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)]⟩
      · have hjeq : j = tr.length := by
          have := (List.getElem?_eq_some_iff.mp hj).1; simp [tr'] at this; omega
        subst hjeq
        simp only [tr', List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq, e, Entry.sent.injEq] at hj
        obtain ⟨rfl, rfl⟩ := hj; exact absurd hdata_nil hdata
    · refine ⟨fun i ti cv pc hi hcv hlt hrec hect j x n hij hj hnsyn hnd hnp => ?_,
        fun i ti hi hest hect j x n hij hj hnsyn hnd hnp => ?_,
        fun i x n pc hi hact hece hest hmay hect hcv hcwnd hred j s n' hij hj hnsyn hnd hnp => ?_,
        fun i ti hi => ?_⟩
      · by_cases hjlt : j < tr.length
        · rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
          rw [take_snoc_le tr e (by omega)] at hcv hrec hect; rw [take_snoc_le tr e (by omega)] at hnd hnp
          obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed.1 i ti cv pc hi hcv hlt hrec hect j x n hij hj hnsyn hnd hnp
          exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
        · have hjeq : j = tr.length := by
            have := (List.getElem?_eq_some_iff.mp hj).1; simp [tr'] at this; omega
          subst hjeq
          simp only [tr', List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.some.injEq, e, Entry.sent.injEq] at hj
          obtain ⟨rfl, rfl⟩ := hj; change newData a _ tx.seg = true at hnd; rw [hnd_false] at hnd; cases hnd
      · by_cases hjlt : j < tr.length
        · rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
          rw [take_snoc_le tr e (by omega)] at hest hect; rw [take_snoc_le tr e (by omega)] at hnd hnp
          obtain ⟨k, tk, hik, hkj, hk⟩ := hCwndRed.2.1 i ti hi hest hect j x n hij hj hnsyn hnd hnp
          exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
        · have hjeq : j = tr.length := by
            have := (List.getElem?_eq_some_iff.mp hj).1; simp [tr'] at this; omega
          subst hjeq
          simp only [tr', List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.some.injEq, e, Entry.sent.injEq] at hj
          obtain ⟨rfl, rfl⟩ := hj; change newData a _ tx.seg = true at hnd; rw [hnd_false] at hnd; cases hnd
      · by_cases hjlt : j < tr.length
        · rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
          rw [take_snoc_le tr e (by omega)] at hest hmay hect hcv hred; rw [take_snoc_le tr e (by omega)] at hnd hnp
          obtain ⟨k, tk, hik, hkj, hk⟩ :=
            hCwndRed.2.2.1 i x n pc hi hact hece hest hmay hect hcv hcwnd hred j s n' hij hj hnsyn hnd hnp
          exact ⟨k, tk, hik, hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
        · have hjeq : j = tr.length := by
            have := (List.getElem?_eq_some_iff.mp hj).1; simp [tr'] at this; omega
          subst hjeq
          simp only [tr', List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.some.injEq, e, Entry.sent.injEq] at hj
          obtain ⟨rfl, rfl⟩ := hj; change newData a _ tx.seg = true at hnd; rw [hnd_false] at hnd; cases hnd
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_cwnd ti).symm
        rw [getElem?_snoc_lt hilt] at hi
        obtain ⟨j, hji, hmid, hdisj⟩ := hCwndRed.2.2.2 i ti hi
        refine ⟨j, hji, fun k hjk hki tk => by rw [getElem?_snoc_lt (by omega)]; exact hmid k hjk hki tk, ?_⟩
        rcases hdisj with ⟨t', cv, pc, hj, hcv, hlt, hrec⟩ | ⟨t', hj⟩ | ⟨t', y, hj⟩ | ⟨x, n, hj, h1, h2, h3, h4⟩
        · exact Or.inl ⟨t', cv, pc, by rwa [getElem?_snoc_lt (by omega)],
            by rwa [take_snoc_le tr e (by omega)], hlt, by rwa [take_snoc_le tr e (by omega)]⟩
        · exact Or.inr (Or.inl ⟨t', by rwa [getElem?_snoc_lt (by omega)]⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨t', y, by rwa [getElem?_snoc_lt (by omega)]⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨x, n, by rwa [getElem?_snoc_lt (by omega)], h1, h2,
            by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)]⟩))
    · intro i _
      refine ⟨fun x n hi hact => ?_, fun ti cl hi hfin => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x n).symm
        rw [getElem?_snoc_lt hilt] at hi
        have hi1 := hNoReset i x n hi hact
        obtain ⟨k, tk, hir, hk⟩ := (hCloseRep i hi1).1 x n hi hact
        have hklt := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)], by rw [getElem?_snoc_lt hklt, take_snoc_le tr e (by omega)]; exact hk⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_cl ti cl).symm
        rw [getElem?_snoc_lt hilt] at hi
        have hi1 := hNoClosed i ti cl hi hfin
        obtain ⟨k, tk, hir, hk⟩ := (hCloseRep i hi1).2 ti cl hi hfin
        have hklt := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
    · intro i x n hi _ hact; dsimp only; intro hest hfin uOff huo hcu hup
      have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x n).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hest hfin huo hcu hup ⊢
      obtain ⟨k, tk, nv, hik, hkre, hk, hn⟩ := hNoUrg i x n hi hact hest hfin uOff huo hcu hup
      have hklt := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, nv, hik, by rwa [reactionEnd_snoc_nonReaction tr e hnr hilt],
        by rwa [getElem?_snoc_lt hklt], hn⟩
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl
      · exact hSendUrg pe h
      · intro hrst; rw [hrst_true] at hrst; cases hrst
    · intro i x n hi; dsimp only; intro hba hwu hall j tj n' hji hj hack hnsyn hnrst hmid
      by_cases hilt : i < tr.length
      · rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt (by omega)] at hj
        rw [take_snoc_le tr e (by omega)] at hba hwu hall ⊢; rw [take_snoc_le tr e (by omega)]
        have hmid' : ∀ k, j < k → k < i → ∀ y o, tr[k]? = some (.sent y o) →
            !(y.seg.header.flags.ack && !y.seg.header.flags.syn && !y.seg.header.flags.rst) :=
          fun k hjk hki y o hk => hmid k hjk hki y o (by rwa [getElem?_snoc_lt (by omega)])
        exact hWinUpd i x n hi hba hwu hall j tj n' hji hj hack hnsyn hnrst hmid'
      · have hieq : i = tr.length := by
          have := (List.getElem?_eq_some_iff.mp hi).1; simp [tr'] at this; omega
        subst hieq
        simp only [tr', List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq, e, Entry.sent.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi; rw [hba_false] at hba; cases hba
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl; exact hUserState pe h; trivial
    -- OpenOk: `m.localAddress = pair.localSocket.address = net.localAddress = l`, and `syn = false`!
    · refine ⟨fun i ti ci hi => ?_, fun i ti ci er hi l b r hci hbad j x n hij hj hsyn => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_user ti ci).symm
        rw [getElem?_snoc_lt hilt] at hi
        obtain ⟨h1, h2, h3⟩ := hOpen.1 i ti ci hi
        refine ⟨(fun l hl => ?_), (fun b r hci hb hval j x n hij hj hsyn hmid => ?_), h3⟩
        · obtain ⟨hla, hs, hr⟩ := h1 l hl
          refine ⟨hla, fun x n hx => ?_, fun x n hx => ?_⟩
          · rw [List.mem_append, List.mem_singleton] at hx
            rcases hx with h | h
            · exact hs x n h
            · simp only [e, Entry.sent.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              show pair.localSocket.address = l
              rw [← network_localAddress hnet, hla]
          · rw [List.mem_append, List.mem_singleton] at hx
            rcases hx with h | h; exact hr x n h; simp [e] at h
        · by_cases hjlt : j < tr.length
          · rw [getElem?_snoc_lt hjlt] at hj
            have hmid' : ∀ k, i < k → k < j → ∀ y o, tr[k]? = some (.sent y o) →
                y.seg.header.flags.syn = false :=
              fun k hik hkj y o hk => hmid k hik hkj y o (by rwa [getElem?_snoc_lt (by omega)])
            obtain ⟨k, sk, addr, hik, hkj, hk, haddr⟩ := h2 b r hci hb hval j x n hij hj hsyn hmid'
            exact ⟨k, sk, addr, hik, hkj, by rwa [getElem?_snoc_lt (by omega)],
              fun o hjn => haddr o (by rwa [getElem?_snoc_lt hjlt] at hjn)⟩
          · have hjeq : j = tr.length := by
              have := (List.getElem?_eq_some_iff.mp hj).1; simp [tr'] at this; omega
            subst hjeq
            simp only [tr', List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero, Option.some.injEq, e, Entry.sent.injEq] at hj
            obtain ⟨rfl, rfl⟩ := hj; rw [hsyn_false] at hsyn; cases hsyn
      · by_cases hjlt : j < tr.length
        · rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
          obtain ⟨k, tk, l', b', r', hkj, hk⟩ := hOpen.2 i ti ci er hi l b r hci hbad j x n hij hj hsyn
          exact ⟨k, tk, l', b', r', hkj, by rwa [getElem?_snoc_lt (by omega)]⟩
        · have hjeq : j = tr.length := by
            have := (List.getElem?_eq_some_iff.mp hj).1; simp [tr'] at this; omega
          subst hjeq
          simp only [tr', List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.some.injEq, e, Entry.sent.injEq] at hj
          obtain ⟨rfl, rfl⟩ := hj
          simp [tx, abortTx, WireRoundTrip.sent, WireRoundTrip.frame, abortSeg, Segment.isInitialSyn] at hsyn
    · intro hnf pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl
      · exact hPush hnf pe h
      · intro hpos; rw [hno_zero] at hpos; omega
    -- IcmpOk: `j_recl` with `.reclaimed t` breaks any all-reports chain between earlier `.icmp` and `tr.length`!
    · refine ⟨⟨fun i ti ci hi => ?_, fun i ti ie hi _ => ?_⟩, ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_rep ti _).symm
        rw [getElem?_snoc_lt hilt] at hi; exact hIcmp.1 i ti ci hi
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_icmp ti ie).symm
        rw [getElem?_snoc_lt hilt] at hi
        refine ⟨fun hsoft hinf hron => ?_, fun hsoft k hik hrep => ?_⟩
        · rw [take_snoc_le tr e (by omega)] at hinf hron
          have hi1 := hNoIcmp i ti ie hi hsoft hinf hron
          obtain ⟨t', ht'⟩ := (hIcmp.2 i ti ie hi hi1).1 hsoft hinf hron
          exact ⟨t', by rwa [getElem?_snoc_lt hi1]⟩
        · refine ⟨fun x n hk hrst => ?_, fun tk hk => ?_⟩
          · by_cases hklt : k < tr.length
            · rw [getElem?_snoc_lt hklt] at hk; rw [take_snoc_le tr e (by omega)]
              have hrep' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) := fun j hij hjk => by
                obtain ⟨t', r, hj⟩ := hrep j hij hjk; exact ⟨t', r, by rwa [getElem?_snoc_lt (by omega)] at hj⟩
              exact ((hIcmp.2 i ti ie hi (by omega)).2 hsoft k hik hrep').1 x n hk hrst
            · have hkeq : k = tr.length := by
                have := (List.getElem?_eq_some_iff.mp hk).1; simp [tr'] at this; omega
              subst hkeq
              have hi_lt_recl : i < j_recl := by
                by_contra hge
                by_cases heq : i = j_recl
                · subst heq; rw [hrecl_at] at hi; cases hi
                · exact hno_icmp_after i ti ie (by omega) hi
              obtain ⟨t', r, hrep_j⟩ := hrep j_recl hi_lt_recl hrecl_lt
              rw [getElem?_snoc_lt hrecl_lt, hrecl_at] at hrep_j; cases hrep_j
          · have hklt := lt_of_getElem?_snoc_ne hk (hne_cl tk .abort).symm
            rw [getElem?_snoc_lt hklt] at hk
            have hrep' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) := fun j hij hjk => by
              obtain ⟨t', r, hj⟩ := hrep j hij hjk; exact ⟨t', r, by rwa [getElem?_snoc_lt (by omega)] at hj⟩
            exact ((hIcmp.2 i ti ie hi (by omega)).2 hsoft k hik hrep').2 tk hk
      · exact hIcmpPmtu.append_neutral [e]
          (fun idx ti ie => by cases idx <;> simp [e])
          (fun idx ti lim => by cases idx <;> simp [e])
    -- IpFieldsOk: `abortMore` directly matches `ttlNow`, `userRoute`, and `returnRoutes.head?`!
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl
      · exact hIpFields pe h
      · refine ⟨rfl, ?_⟩
        dsimp only [m, abortMore]
        cases hur : userRoute tr with
        | some r => rfl
        | none =>
          intro hop hne_rr
          simp only [hop, ↓reduceIte]
          cases hrr : returnRoutes tr with
          | nil => exact absurd hrr hne_rr
          | cons r0 rest => exact ⟨r0, List.mem_cons_self, rfl⟩
    · refine ⟨fun i ti y hi _ hep => ?_, ?_,
        fun i x n hi hrep _ => ?_, fun i x n hi hrep k tk cv hrek hk hcub hmid pc hpc => ?_,
        fun i j s n x n' hi hrep i' hii' hi'j hi' hss x' m' hj hout hmid => ?_,
        fun i ti y hi _ => ?_,
        fun i s n ep r hi hss hep hmin => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_loss ti y).symm
        rw [getElem?_snoc_lt hilt] at hi; rw [take_snoc_le tr e (by omega)] at hep ⊢
        obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoLoss1 i ti y hi hep
        have hklt := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, hik, by rwa [reactionEnd_snoc_nonReaction tr e hnr hilt],
          by rwa [getElem?_snoc_lt hklt], hle⟩
      · exact recoveryRoundOk_snoc_noStreamSend hLossRec.2.1 (fun y n h => by
          obtain ⟨rfl, _⟩ := Entry.sent.inj h.symm
          exact hss_false _)
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x n).symm
        rw [getElem?_snoc_lt hilt] at hi; rw [take_snoc_le tr e (by omega)] at hrep
        obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoRepairs i x n hi hrep
        have hklt := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, hik, by rwa [reactionEnd_snoc_nonReaction tr e hnr hilt],
          by rwa [getElem?_snoc_lt hklt], hle⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x n).symm
        have hklt := lt_of_getElem?_snoc_ne hk (hne_cong tk cv).symm
        rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt hklt] at hk
        rw [take_snoc_le tr e (by omega)] at hrep; rw [take_snoc_le tr e (by omega)] at hcub hpc
        rw [reactionEnd_snoc_nonReaction tr e hnr hilt] at hrek
        have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
            (match e' with
             | .lossDetected _ _ | .timerExpired _ => False
             | .congestion _ c' =>
                 reactionEnd tr i ≤ j →
                 ∀ pc', congestionNow (tr.take j) = some pc' → pc'.cwnd ≤ c'.cwnd
             | _ => True) := by
          intro j hij hjk e' hj
          have hm := hmid j hij hjk e' (by rwa [getElem?_snoc_lt (by omega)])
          cases e' with
          | congestion t' c' =>
            intro hre pc' hpc'
            exact hm (by rwa [reactionEnd_snoc_nonReaction tr e hnr hilt]) pc'
              (by rwa [take_snoc_le tr e (by omega)])
          | _ => exact hm
        exact hLossRec.2.2.2.1 i x n hi hrep k tk cv hrek hk hcub hmid' pc hpc
      · have hjlt := lt_of_getElem?_snoc_ne hj (hne_recv x' m').symm
        have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x n').symm
        rw [getElem?_snoc_lt hilt] at hi; rw [getElem?_snoc_lt (by omega)] at hi'; rw [getElem?_snoc_lt hjlt] at hj
        rw [take_snoc_le tr e (by omega)] at hrep; rw [take_snoc_le tr e (by omega)] at hss
        rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)] at hout
        have hre_eq := reactionEnd_snoc_nonReaction tr e hnr hjlt
        have hre_le := reactionEnd_le_length tr hjlt
        have hhi_lt : reactionEnd tr j - 1 < tr.length := by
          have : j + 1 ≤ reactionEnd tr j := by unfold reactionEnd; dsimp only; omega
          omega
        rw [hre_eq] at hmid ⊢
        rw [maxSmssInRange_snoc_lt tr e hhi_lt]
        simp only [tr', List.length_append, List.length_singleton]
        rw [List.range_succ, List.filter_append]
        have hfl : (decide (i' < tr.length ∧ tr.length ≤ reactionEnd tr j - 1)) = false := by simp; omega
        simp only [List.filter_cons, List.filter_nil, hfl, Bool.false_eq_true, ↓reduceIte, List.append_nil]
        have hmid' : ∀ k, i < k → k ≤ reactionEnd tr j - 1 → ∀ e', tr[k]? = some e' →
            (match e' with
             | .lossDetected _ _ | .timerExpired _ => False
             | .congestion _ c' =>
                 reactionEnd tr i ≤ k →
                 ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
             | _ => True) := by
          intro k hik hkh e' hk
          have hm := hmid k hik hkh e' (by rwa [getElem?_snoc_lt (by omega)])
          cases e' with
          | congestion t' c' =>
            intro hre pc' hpc'
            exact hm (by rwa [reactionEnd_snoc_nonReaction tr e hnr hilt]) pc'
              (by rwa [take_snoc_le tr e (by omega)])
          | _ => exact hm
        refine le_trans (le_of_eq (congrArg List.sum ?_))
          (hLossRec.2.2.2.2.1 i j s n x n' hi hrep i' hii' hi'j hi' hss x' m' hj hout hmid')
        apply List.map_congr_left
        intro k hk
        have hklt : k < tr.length := List.mem_range.mp (List.mem_filter.mp hk).1
        rw [getElem?_snoc_lt hklt, take_snoc_le tr e (by omega)]
      · dsimp only; intro hdisj
        have hilt := lt_of_getElem?_snoc_ne hi (hne_loss ti y).symm
        rw [getElem?_snoc_lt hilt] at hi; rw [take_snoc_le tr e (by omega)] at hdisj ⊢
        obtain ⟨k, tk, cv, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ := hNoLoss2 i ti y hi hdisj
        have hklt := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, pc, hik, by rwa [reactionEnd_snoc_nonReaction tr e hnr hilt],
          by rwa [getElem?_snoc_lt hklt], hpc, h1, h2, h3, h4⟩
      · by_cases hilt : i < tr.length
        · rw [getElem?_snoc_lt hilt] at hi
          rw [take_snoc_le tr e (by omega)] at hss hep hmin
          simp only [tr', List.length_append, List.length_singleton]
          rw [List.range_succ, List.filter_append]
          have hfilt_last : List.filter (fun k => decide (i ≤ k) &&
              match (tr ++ [e])[k]? with
              | some (.sent z _) => decide (z.t < s.t + r) &&
                  streamSend a (proj ((tr ++ [e]).take k)) z.seg && decide (0 < z.seg.segLen) &&
                  (lossEpisode a ((tr ++ [e]).take k)).1.isSome
              | _ => false) [tr.length] = [] := by
            simp only [List.filter_cons, List.filter_nil, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self, List.getElem?_cons_zero, List.take_left, e]
            rw [hss_false]
            simp
          change (List.filter (fun k => decide (i ≤ k) &&
              match (tr ++ [e])[k]? with
              | some (.sent z _) => decide (z.t < s.t + r) &&
                  streamSend a (proj ((tr ++ [e]).take k)) z.seg && decide (0 < z.seg.segLen) &&
                  (lossEpisode a ((tr ++ [e]).take k)).1.isSome
              | _ => false) (List.range tr.length) ++
            List.filter (fun k => decide (i ≤ k) &&
              match (tr ++ [e])[k]? with
              | some (.sent z _) => decide (z.t < s.t + r) &&
                  streamSend a (proj ((tr ++ [e]).take k)) z.seg && decide (0 < z.seg.segLen) &&
                  (lossEpisode a ((tr ++ [e]).take k)).1.isSome
              | _ => false) [tr.length]).length ≤ _
          rw [hfilt_last, List.append_nil]
          refine le_trans (le_of_eq (congrArg List.length ?_))
            (hLossRec.2.2.2.2.2.2 i s n ep r hi hss hep hmin)
          apply List.filter_congr
          intro k hk
          have hklt : k < tr.length := List.mem_range.mp hk
          simp only [getElem?_snoc_lt hklt, take_snoc_le tr e (k := k) (Nat.le_of_lt hklt)]
          rfl
        · have hieq : i = tr.length := by
            have := (List.getElem?_eq_some_iff.mp hi).1; simp [tr'] at this; omega
          subst hieq
          simp only [tr', List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.some.injEq, e, Entry.sent.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          rw [List.take_left, hss_false] at hss; cases hss
    -- LocalAddressOk: `m.localAddress = pair.localSocket.address`, matching `hloc`!
    · intro i j x n hij hj
      by_cases hjlt : j < tr.length
      · rw [getElem?_snoc_lt hjlt] at hj
        obtain ⟨h1, h2⟩ := hLocAddr i j x n hij hj
        exact ⟨fun y o hi => h1 y o (by rwa [getElem?_snoc_lt (by omega)] at hi),
          fun y o hi => h2 y o (by rwa [getElem?_snoc_lt (by omega)] at hi)⟩
      · have hjeq : j = tr.length := by
          have := (List.getElem?_eq_some_iff.mp hj).1; simp [tr'] at this; omega
        subst hjeq
        simp only [tr', List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq, e, Entry.sent.injEq] at hj
        obtain ⟨rfl, rfl⟩ := hj
        refine ⟨fun y o hi => ?_, fun y o hi => ?_⟩
        · rw [getElem?_snoc_lt (by omega)] at hi
          exact (hloc.1 y o (List.mem_of_getElem? hi)).symm
        · rw [getElem?_snoc_lt (by omega)] at hi
          exact (hloc.2 y o (List.mem_of_getElem? hi)).symm
    · intro x n hx
      rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with h | h; exact hRetRoute x n h; simp [e] at h
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl
      · exact hSendData pe h
      · intro hss; rw [hss_false] at hss; cases hss
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl; exact hSendAfter pe h; trivial
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl
      · exact hFinAfter pe h
      · intro hfin; rw [hfin_false] at hfin; cases hfin
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl; exact hAbortCall pe h; intro _; exact hrst_true
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl; exact hRecvData pe h; trivial
    · intro i ti hi
      have hilt := lt_of_getElem?_snoc_ne hi (hne_cl ti .abort).symm
      rw [getElem?_snoc_lt hilt] at hi
      rcases hAbortClose i ti hi with
        ⟨j, hji, tj, hj⟩ | ⟨j, hji, tj, bs, er, hj, hrec, ht1, hr1⟩ |
        ⟨j, hji, tj, ie, hj, hhard, hinf⟩ | ⟨j, hji, tj, hj, hrcvd⟩ | ⟨j, hji, tj, hj⟩ | ⟨j, hji, xr, mr, hj, hab⟩
      · exact Or.inl ⟨j, hji, tj, by rwa [getElem?_snoc_lt (by omega)]⟩
      · -- Wait: `txs` grew by `tx`! Does `hAbortClose`'s second disjunct say `txs = []`?
        -- In that disjunct, `ended (proj tr) = true` already (because `.closed ti .abort` is at `i < tr.length`),
        -- wait: our `tr` has `ended (proj tr) = false` or `hAbortClose` is vacuous!
        -- Wait: we didn't pass `ended (proj tr) = false` to this lemma, so let's check:
        -- `ht1 : txs (proj tr) = []`, wait if `i < tr.length` has `.closed ti .abort` then `ended (proj tr) = true`!
        -- Actually `ValidTraceUntimed` on `tr ++ [.sent tx]` (`hvalid'`) ALREADY proves `ended (proj tr) = false`!
        exfalso
        have hmem_wp : (proj tr, Event.sent tx) ∈ withPrefix (proj tr') := by
          rw [hproj', TcpLayerTopHandshakeReclaim.withPrefix_snoc]; simp
        have hne_tr : ended (proj tr) = false := (hvalid'.2.2.2.2.2.2.2.2.2.2 _ hmem_wp).2.1
        have hcl_mem : Event.closed ti .abort ∈ proj tr :=
          List.mem_filterMap.mpr ⟨.wire (.closed ti .abort), List.mem_of_getElem? hi, rfl⟩
        have hend_tr : ended (proj tr) = true := by
          unfold ended
          rw [List.any_eq_true]
          obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hcl_mem
          exact ⟨((proj tr).take k, .closed ti .abort), Uniq.mem_withPrefix_of_getElem? _ hk, rfl⟩
        rw [hne_tr] at hend_tr; cases hend_tr
      · exact Or.inr (Or.inr (Or.inl ⟨j, hji, tj, ie, by rwa [getElem?_snoc_lt (by omega)], hhard,
          by rwa [take_snoc_le tr e (by omega)]⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hji, tj, by rwa [getElem?_snoc_lt (by omega)],
          by rwa [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)]⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hji, tj, by rwa [getElem?_snoc_lt (by omega)]⟩))))
      · have hjl := TcpProtoSpec.lt_of_inResponse hji
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j,
          by rw [TcpProtoSpec.inResponse_append _ _ j i (by omega)]; exact hji, xr, mr, by rwa [getElem?_snoc_lt (by omega)],
          by rwa [take_snoc_le tr e (by omega)]⟩))))
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl; exact hRefused pe h; trivial
    · refine ⟨fun i ti hi => ?_, fun i ti hi hlv hph => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_cl ti .userClose).symm
        rw [getElem?_snoc_lt hilt] at hi
        obtain ⟨j, tj, hij, hj, hlv⟩ := hCloseCall.1 i ti hi
        exact ⟨j, tj, hij, by rwa [getElem?_snoc_lt (by omega)], by rwa [take_snoc_le tr e (by omega)]⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_user ti .close).symm
        rw [getElem?_snoc_lt hilt] at hi; rw [take_snoc_le tr e (by omega)] at hlv hph ⊢
        obtain ⟨hi1, hi2⟩ := hNoClose i ti hi hlv hph
        refine ⟨fun _ => ?_, fun hq _ => ?_⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).1 hi1
          have hklt := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).2 hq (hi2 hq)
          have hklt := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl; exact hLossDet pe h; trivial
    · intro pe hpe; rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h | rfl; exact hSynReq pe h; trivial
    · refine ⟨fun i ti hi hexp => ?_, fun i ti hi hexp _ => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_tim ti).symm
        rw [getElem?_snoc_lt hilt] at hi; rw [take_snoc_le tr e (by omega)] at hexp
        have hi2 := hNoUtExp i ti hi hexp
        refine ⟨fun _ => ?_, fun _ => ?_⟩
        · obtain ⟨k, tk, hir, hk, hns⟩ := (hUserTim.1 i ti hi hexp).1 (by omega)
          have hklt := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt hklt],
            fun j hij hjk x n => by rw [getElem?_snoc_lt (by omega)]; exact hns j hij hjk x n⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hUserTim.1 i ti hi hexp).2 hi2
          have hklt := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt hklt]⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_cl ti .timeout).symm
        rw [getElem?_snoc_lt hilt] at hi; rw [take_snoc_le tr e (by omega)] at hexp
        obtain ⟨k, tk, hk, hdisj⟩ := hNoUtClose i ti hi hexp
        have hklt := (List.getElem?_eq_some_iff.mp hk).1
        refine ⟨k, tk, by rwa [getElem?_snoc_lt hklt], ?_⟩
        rcases hdisj with hir | ⟨j, te, hji, hj, hir1, hir2⟩
        · exact Or.inl (by rwa [inResponse_snoc_le tr e (by omega)])
        · exact Or.inr ⟨j, te, hji, by rwa [getElem?_snoc_lt (by omega)],
            by rwa [inResponse_snoc_le tr e (by omega)], by rwa [inResponse_snoc_le tr e (by omega)]⟩
    · intro i ti r hi
      have hilt := lt_of_getElem?_snoc_ne hi (hne_rep ti r).symm
      rw [getElem?_snoc_lt hilt] at hi
      have hrs := hRepSound i ti r hi
      cases r with
      | closedNormally =>
        obtain ⟨j, tc, cl, hir, hj, hfin⟩ := hrs
        have hji := lt_of_inResponse hir
        exact ⟨j, tc, cl, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt (by omega)], hfin⟩
      | aborted =>
        rcases hrs with ⟨j, x, n, hir, hj, hact⟩ | ⟨j, tc, hir, hj⟩ | ⟨j, tc, hir, hj⟩ |
          ⟨j, tu, hir, hj⟩ | ⟨j, trc, hir, hj⟩
        · have hji := lt_of_inResponse hir
          exact Or.inl ⟨j, x, n, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt (by omega)], hact⟩
        · have hji := lt_of_inResponse hir
          exact Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt (by omega)]⟩)
        · have hji := lt_of_inResponse hir
          exact Or.inr (Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt (by omega)]⟩))
        · have hji := lt_of_inResponse hir
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, tu, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt (by omega)]⟩)))
        · have hji := lt_of_inResponse hir
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, trc, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt (by omega)]⟩)))
      | refused =>
        obtain ⟨j, x, m, hir, hj, hact, hph⟩ := hrs
        have hji := lt_of_inResponse hir
        exact ⟨j, x, m, by rwa [inResponse_snoc_le tr e (by omega)],
          by rwa [getElem?_snoc_lt (by omega)], hact,
          by rwa [take_snoc_le tr e (by omega)]⟩
      | closing =>
        obtain ⟨j, tu, hir, hj, hph, hq⟩ := hrs
        have hji := lt_of_inResponse hir
        exact ⟨j, tu, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt (by omega)],
          by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)]⟩
      | urgent n =>
        obtain ⟨j, x, n', hji, hire, hj, hact, hest, hfin, uOff, huo, hcu, hup, hn⟩ := hrs
        exact ⟨j, x, n', hji, by rwa [reactionEnd_snoc_nonReaction tr e hnr (by omega)],
          by rwa [getElem?_snoc_lt (by omega)], hact,
          by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)],
          uOff, by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)],
          by rwa [take_snoc_le tr e (by omega)], by rwa [take_snoc_le tr e (by omega)]⟩
      | icmp ipv6 typ code =>
        obtain ⟨j, t0, ie, hir, hj, h1, h2, h3, h4, h5⟩ := hrs
        have hji := lt_of_inResponse hir
        exact ⟨j, t0, ie, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt (by omega)],
          h1, h2, h3, h4, by rwa [take_snoc_le tr e (by omega)]⟩
      | excessiveRetransmission => rw [take_snoc_le tr e (by omega)]; exact hrs
      | userTimeout =>
        rcases hrs with ⟨j, te, hir, hj, hexp⟩ | ⟨j, tc, hir, hj, hexp⟩
        · have hji := lt_of_inResponse hir
          exact Or.inl ⟨j, te, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt (by omega)],
            by rwa [take_snoc_le tr e (by omega)]⟩
        · have hji := lt_of_inResponse hir
          exact Or.inr ⟨j, tc, by rwa [inResponse_snoc_le tr e (by omega)], by rwa [getElem?_snoc_lt (by omega)],
            by rwa [take_snoc_le tr e (by omega)]⟩
      | abandoned n =>
        obtain ⟨j, x, m, hir, hj, hact, hrstq, hposq, hleq⟩ := hrs
        have hji := lt_of_inResponse hir
        exact ⟨j, x, m, by rwa [inResponse_snoc_le tr e (by omega)],
          by rwa [getElem?_snoc_lt (by omega)], hact, hrstq,
          by rwa [take_snoc_le tr e (by omega)],
          by rwa [take_snoc_le tr e (by omega)]⟩
    · refine timestampOfferOk_snoc (fun _ _ h => ?_) (fun _ _ h => by cases h) hTsOffer
      cases h
      show tx.seg.isSynAck = false
      simp only [Segment.isSynAck, hsyn_false, Bool.false_and]
    · exact hChallenge.snoc_nonReceive hne_recv
    · intro fresh pe hpe
      rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with old | rfl
      · exact hIsn fresh pe old
      · intro hs
        rw [hsyn_false] at hs
        cases hs
  -- NoPendingEndpointObligations preserved!
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i x n hi hact
      have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x n).symm
      rw [getElem?_snoc_lt hilt] at hi
      have := hNoReset i x n hi hact; simp [tr']; omega
    · intro i ti cl hi hfin
      have hilt := lt_of_getElem?_snoc_ne hi (hne_cl ti cl).symm
      rw [getElem?_snoc_lt hilt] at hi
      have := hNoClosed i ti cl hi hfin; simp [tr']; omega
    · intro i x n hi hact; dsimp only; intro hest hfin uOff huo hcu hup
      have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x n).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hest hfin huo hcu hup ⊢
      obtain ⟨k, tk, nv, hik, hkre, hk, hn⟩ := hNoUrg i x n hi hact hest hfin uOff huo hcu hup
      have hklt := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, nv, hik, by rwa [reactionEnd_snoc_nonReaction tr e hnr hilt],
        by rwa [getElem?_snoc_lt hklt], hn⟩
    · intro i ti ie hi hsoft hinf hron
      have hilt := lt_of_getElem?_snoc_ne hi (hne_icmp ti ie).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hinf hron
      have := hNoIcmp i ti ie hi hsoft hinf hron; simp [tr']; omega
    · intro i ti hi hlv hph
      have hilt := lt_of_getElem?_snoc_ne hi (hne_user ti .close).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hlv hph ⊢
      obtain ⟨h1, h2⟩ := hNoClose i ti hi hlv hph
      simp only [tr', List.length_append, List.length_singleton]
      exact ⟨by omega, fun hq => by have := h2 hq; omega⟩
    · intro i ti hi y heo r2 hr2 hreach hpa
      have hilt := lt_of_getElem?_snoc_ne hi (hne_tim ti).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at heo hr2 hreach hpa
      have := hNoR2 i ti hi y heo r2 hr2 hreach hpa; simp [tr']; omega
    · intro i ti y hi hep
      have hilt := lt_of_getElem?_snoc_ne hi (hne_loss ti y).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hep ⊢
      obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoLoss1 i ti y hi hep
      have hklt := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, hik, by rwa [reactionEnd_snoc_nonReaction tr e hnr hilt],
        by rwa [getElem?_snoc_lt hklt], hle⟩
    · intro i x n hi hrep
      have hilt := lt_of_getElem?_snoc_ne hi (hne_recv x n).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hrep
      obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoRepairs i x n hi hrep
      have hklt := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, hik, by rwa [reactionEnd_snoc_nonReaction tr e hnr hilt],
        by rwa [getElem?_snoc_lt hklt], hle⟩
    · intro i ti y hi; dsimp only; intro hdisj
      have hilt := lt_of_getElem?_snoc_ne hi (hne_loss ti y).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hdisj ⊢
      obtain ⟨k, tk, cv, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ := hNoLoss2 i ti y hi hdisj
      have hklt := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, pc, hik, by rwa [reactionEnd_snoc_nonReaction tr e hnr hilt],
        by rwa [getElem?_snoc_lt hklt], hpc, h1, h2, h3, h4⟩
    · intro i j s n x n' hij hi hj hss honce hout hsampling
      have hjlt := lt_of_getElem?_snoc_ne hj (hne_recv x n').symm
      rw [getElem?_snoc_lt (by omega)] at hi; rw [getElem?_snoc_lt hjlt] at hj
      rw [take_snoc_le tr e (by omega)] at hss honce
      rw [take_snoc_le tr e (by omega), take_snoc_le tr e (by omega)] at hout
      have hsamp := (rttSamplingPossible_append a tr [e] i j hjlt).mp hsampling
      obtain ⟨k, hik, hkre, tk, r, hk⟩ := hNoRtt i j s n x n' hij hi hj hss honce hout hsamp
      have hklt := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, hik, by rwa [reactionEnd_snoc_nonReaction tr e hnr hjlt], tk, r, by rwa [getElem?_snoc_lt hklt]⟩
    · intro i ti hi hexp
      have hilt := lt_of_getElem?_snoc_ne hi (hne_tim ti).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hexp
      have := hNoUtExp i ti hi hexp; simp [tr']; omega
    · intro i ti hi hexp
      have hilt := lt_of_getElem?_snoc_ne hi (hne_cl ti .timeout).symm
      rw [getElem?_snoc_lt hilt] at hi
      rw [take_snoc_le tr e (by omega)] at hexp
      obtain ⟨k, tk, hk, hdisj⟩ := hNoUtClose i ti hi hexp
      have hklt := (List.getElem?_eq_some_iff.mp hk).1
      refine ⟨k, tk, by rwa [getElem?_snoc_lt hklt], ?_⟩
      rcases hdisj with hir | ⟨j, te, hji, hj, hir1, hir2⟩
      · exact Or.inl (by rwa [inResponse_snoc_le tr e (by omega)])
      · exact Or.inr ⟨j, te, hji, by rwa [getElem?_snoc_lt (by omega)],
          by rwa [inResponse_snoc_le tr e (by omega)], by rwa [inResponse_snoc_le tr e (by omega)]⟩

end EndpointFinish

/-! ## Host-level finisher for live records and master `Recoverable` / `OnTime` theorems -/

section FinishRecords

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopHandshakeUserTrace TcpLayerTopHandshakeReclaim

/-- Reclaim entry tag (`pair := none, opens := none`). -/
def reclaimTag (t : Nat) : Tagged Msg :=
  { pair := none, opens := none, ev := .entry (.reclaimed t) }

/-- Report entry tag (`pair := none, opens := none`). -/
def reportTag (t : Nat) (r : Report) : Tagged Msg :=
  { pair := none, opens := none, ev := .entry (.report t r) }

/-- Sent segment tag (`pair := some p, opens := none`). -/
def sentTag (p : Pair Address) (tx : Tx) (m : SendMore) : Tagged Msg :=
  { pair := some p, opens := none, ev := .entry (.sent tx m) }

theorem tagOk_reclaim (p : Pair Address) (t : Nat) : TagOk p (reclaimTag t) := by
  unfold TagOk Fits
  refine ⟨fun _ h => by simp [reclaimTag] at h, fun h => by simp [reclaimTag, Ev.addressed] at h,
    fun _ _ _ h => by simp [reclaimTag, Ev.ends] at h, by simp [reclaimTag, Ev.openCall, OpensOk]⟩

theorem tagOk_report (p : Pair Address) (t : Nat) (r : Report) : TagOk p (reportTag t r) := by
  unfold TagOk Fits
  refine ⟨fun _ h => by simp [reportTag] at h, fun h => by simp [reportTag, Ev.addressed] at h,
    fun _ _ _ h => by simp [reportTag, Ev.ends] at h, by simp [reportTag, Ev.openCall, OpensOk]⟩

theorem tagOk_abortRst (net : Network) (cfg : EndpointConfig) (tr : List (Entry Msg))
    (p : Pair Address) (seqNo : UInt32) (t : Nat) :
    TagOk p (sentTag p (abortTx net p seqNo t) (abortMore cfg tr p)) := by
  unfold TagOk Fits
  refine ⟨fun q hq => by simp [sentTag] at hq; exact hq.symm,
    fun _ => rfl,
    fun lp rp la h => by
      simp only [sentTag, Ev.ends, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨rfl, rfl, rfl⟩,
    by simp [sentTag, Ev.openCall, OpensOk]⟩

/-- Every `Entry` in `entries c.log` of any `c ∈ cs nm` in a `HostReads` has its
timestamp bounded by `t` whenever every host event in `L` has time `≤ t`. -/
theorem entries_time_le_of_hostReads {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {L : List (HostEv Msg)} {cs : Nat → List (Inc Msg)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs)
    {t : Nat} (ht : ∀ e ∈ L, ∀ ta, e.time = some ta → ta ≤ t)
    {nm : Nat} (hnm : nm ∈ names L) :
    ∀ c ∈ cs nm, ∀ x ∈ entries c.log, x.time ≤ t := by
  obtain ⟨⟨c0, r0, hcs, -, hcar0⟩, hL, -, hRe, -, hfl, -, -, hOkAll⟩ := hR.1 nm hnm
  have hown_le : ∀ c ∈ cs nm, ∀ x ∈ entries c.own, x.time ≤ t := by
    intro c hc x hx
    have hex : ∃ ev ∈ c.own, ev.time = some x.time := by
      have hgo : ∀ (es : List (Ev Msg)), x ∈ entries es → ∃ ev ∈ es, ev.time = some x.time := by
        intro es
        induction es with
        | nil => intro h; cases h
        | cons a r ih =>
          intro h
          cases a with
          | entry e0 =>
            simp only [entries, List.mem_cons] at h
            rcases h with rfl | hr
            · exact ⟨.entry x, List.mem_cons_self, rfl⟩
            · obtain ⟨ev, hev, ht'⟩ := ih hr
              exact ⟨ev, List.mem_cons_of_mem _ hev, ht'⟩
          | dropped _ _ _ =>
            obtain ⟨ev, hev, ht'⟩ := ih h
            exact ⟨ev, List.mem_cons_of_mem _ hev, ht'⟩
          | reset t0 s err =>
            simp only [entries, List.mem_cons] at h
            rcases h with rfl | hr
            · exact ⟨.reset t0 s err, List.mem_cons_self, rfl⟩
            · obtain ⟨ev, hev, ht'⟩ := ih hr
              exact ⟨ev, List.mem_cons_of_mem _ hev, ht'⟩
      exact hgo c.own hx
    obtain ⟨ev, hev_own, hev_t⟩ := hex
    have hev_flat : ev ∈ ((cs nm).map fun d => d.own).flatten := by
      rw [List.mem_flatten]
      exact ⟨c.own, List.mem_map.mpr ⟨c, hc, rfl⟩, hev_own⟩
    rw [← hfl] at hev_flat
    obtain ⟨y, hy, hye⟩ := List.mem_map.mp hev_flat
    exact ht (HostEv.conn nm y) (mem_subLog hy) x.time (by rw [HostEv.time, hye]; exact hev_t)
  have hgo : ∀ (b? : Option (Inc Msg)) (ys : List (Inc Msg)),
      (∀ b, b? = some b → ∀ x ∈ entries b.log, x.time ≤ t) →
      (∀ c ∈ ys, c ∈ cs nm) →
      Linked (b?.map Inc.toConn) (ys.map Inc.toConn) →
      IncReopens cfgOf secret tolPpm ys →
      (∀ a r, ys = a :: r → ∀ x ∈ entries a.carried, x.time ≤ t) →
      ∀ c ∈ ys, ∀ x ∈ entries c.log, x.time ≤ t := by
    intro b? ys
    induction ys generalizing b? with
    | nil => intro _ _ _ _ _ _ hc; cases hc
    | cons a rest ih =>
      intro hb hsub hLy hRey hcar_a
      have ha_mem := hsub a List.mem_cons_self
      have ha_log : ∀ x ∈ entries a.log, x.time ≤ t := by
        intro x hx
        unfold Conn.log at hx
        rw [entries_append, List.mem_append] at hx
        rcases hx with h1 | h2
        · exact hcar_a a rest rfl x h1
        · exact hown_le a ha_mem x h2
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hcr
      · exact ha_log
      · cases rest with
        | nil => cases hcr
        | cons d rest' =>
          refine ih (some a) (fun b hb' => by cases hb'; exact ha_log)
            (fun e he => hsub e (List.mem_cons_of_mem _ he)) hLy.2 hRey.2 ?_ c hcr
          intro a' r' heq x hx
          cases heq
          have hfol := hLy.1.2.2
          rw [show d.toConn.start = d.start from rfl] at hfol
          cases hds : d.start with
          | fresh => rw [hds] at hfol; rw [hfol] at hx; cases hx
          | listen =>
            rw [hds] at hfol; rw [hfol] at hx
            have hsub_sp : x ∈ entries a.log := by
              unfold listenCarried startPrefix at hx
              rw [entries_append, List.mem_append] at hx
              rcases hx with h1 | h2
              · have h1' : a.log = a.log.take (((List.range (a.log.length + 1)).filter fun n =>
                    phase a.agreed (proj (entries (a.log.take n))) == .start).getLast?.getD 0) ++
                    a.log.drop (((List.range (a.log.length + 1)).filter fun n =>
                    phase a.agreed (proj (entries (a.log.take n))) == .start).getLast?.getD 0) :=
                  (List.take_append_drop _ _).symm
                rw [h1', entries_append]; exact List.mem_append_left _ h1
              · have hgo_ent : ∀ (es : List (Ev Msg)), x ∈ entries es → ∃ ev ∈ es, x ∈ entries [ev] := by
                  intro es
                  induction es with
                  | nil => intro h; cases h
                  | cons u v ihv =>
                    intro h
                    rw [show u :: v = [u] ++ v from rfl, entries_append, List.mem_append] at h
                    rcases h with h1 | h2
                    · exact ⟨u, List.mem_cons_self, h1⟩
                    · obtain ⟨ev, hev, hx'⟩ := ihv h2
                      exact ⟨ev, List.mem_cons_of_mem _ hev, hx'⟩
                obtain ⟨ev, hev, hx'⟩ := hgo_ent _ h2
                have hev_log : ev ∈ a.log := List.mem_of_mem_drop (List.mem_filter.mp hev).1
                obtain ⟨l1, l2, hsp⟩ := List.append_of_mem hev_log
                rw [hsp, entries_append, show ev :: l2 = [ev] ++ l2 from rfl, entries_append]
                exact List.mem_append_right _ (List.mem_append_left _ hx')
            exact ha_log x hsub_sp
          | reopened =>
            rw [hds] at hfol
            obtain ⟨x0, y0, m0, ha_gl, hcar_d⟩ := hfol
            obtain ⟨net_a, hnet_a, -, -⟩ := hOkAll a ha_mem
            have hrop := hRey.1 hds net_a hnet_a
            obtain ⟨x', y', tl', hx', -, hop, ht1, -, -⟩ := hrop.2.2.1
            have hye : y' = y0 := by
              have hd_p : d.proto = .received y0 :: proj (entries d.own) := by
                unfold Conn.proto Conn.log
                rw [hcar_d, entries_append, Uniq.proj_append, reopenCarried_proj]
                rfl
              rw [hd_p] at hop; cases hop; rfl
            subst hye
            rw [hcar_d, reopenCarried, entries_append, List.mem_append] at hx
            rcases hx with hx | hx
            · exact ha_log x (mem_entries_settingsCarried hx)
            · simp only [entries, List.mem_singleton] at hx
              subst hx
              have hx'_t := Uniq.proto_event_time_le hR ht hnm ha_mem (List.mem_of_getLast? hx')
              simpa [Entry.time, Event.time, ht1] using hx'_t
          | resumed =>
            rw [hds] at hfol
            obtain ⟨b_c, hb_eq, hcar_d, -⟩ := hfol
            cases b? with
            | none => simp at hb_eq
            | some b =>
              simp only [Option.map_some, Option.some.injEq] at hb_eq
              subst hb_eq
              rw [hcar_d, resumeCarried, entries_append, List.mem_append] at hx
              rcases hx with hx | hx
              · exact hb b rfl x (entries_mem_mono (fun _ he => List.mem_of_mem_dropLast he) hx)
              · exact ha_log x (entries_mem_mono
                  (fun e he => List.mem_append_right a.carried he) (mem_entries_settingsCarried hx))
  exact hgo none (cs nm) (fun _ h => by cases h) (fun _ h => h) hL hRe
    (fun a r heq x hx => by rw [hcs] at heq; cases heq; rw [hcar0] at hx; cases hx)

/-- Helper: `HostReads` preserved when appending `.reclaimed t` to record `nm`'s last live incarnation. -/
theorem hostReads_snoc_reclaimed {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig}
    {L : List (HostEv Msg)} {cs : Nat → List (Inc Msg)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs) {nm : Nat} (hnm : nm ∈ names L)
    {pre : List (Inc Msg)} {c : Inc Msg} (hcs : cs nm = pre ++ [c])
    {t : Nat} (ht : ∀ e ∈ L, ∀ ta, e.time = some ta → ta ≤ t)
    (hne : ended c.proto = false)
    (hno : NoPendingEndpointObligations cfg c.agreed (entries c.log) c.start.isReopened) :
    HostReads cfgOf secret tolPpm cfg (L ++ [HostEv.conn nm (reclaimTag t)])
      (csSnoc cs nm pre c (.entry (.reclaimed t))) ∧
    NoPendingEndpointObligations cfg c.agreed
      (entries (extendLast c (.entry (.reclaimed t))).log) c.start.isReopened := by
  have hRec := hR.1 nm hnm
  rw [hcs] at hRec
  obtain ⟨net, hnet, hown_ok, htr⟩ := hRec.2.2.2.2.2.2.2.2 c (by simp)
  have ht_tr : ∀ x ∈ entries c.log, x.time ≤ t :=
    entries_time_le_of_hostReads hR ht hnm c (by rw [hcs]; simp)
  have hstep := endpointTraceUntimed_and_noPending_snoc_reclaimed cfgOf secret net tolPpm cfg
    c.agreed (entries c.log) c.start.isReopened t htr hno ht_tr
  have hent_eq : entries (extendLast c (.entry (.reclaimed t))).log =
      entries c.log ++ [.reclaimed t] := by
    unfold Conn.log extendLast; simp [← List.append_assoc, entries_append, entries]
  have hproto_eq : (extendLast c (.entry (.reclaimed t))).proto = c.proto := by
    unfold Conn.proto; rw [hent_eq, proj_snoc_reclaimed]
  have hok' : (extendLast c (.entry (.reclaimed t))).Ok cfgOf secret tolPpm cfg := by
    refine ⟨net, hnet, fun ev hev => ?_, ?_⟩
    · simp only [extendLast, List.mem_append, List.mem_singleton] at hev
      rcases hev with h1 | rfl; exact hown_ok ev h1; trivial
    · rw [hent_eq]; exact hstep.1
  have hre' : IncReopens cfgOf secret tolPpm (pre ++ [extendLast c (.entry (.reclaimed t))]) := by
    apply incReopens_extendLast hnet hRec.2.1 hRec.2.2.1 hRec.2.2.2.1
    · rw [hproto_eq]; exact htr.2.2.2.2.1
    · rw [hproto_eq]
    · intro z hz htl
      rw [hproto_eq] at hz
      have hend : ended c.proto = true := by
        have hne_p : c.proto ≠ [] := by intro h0; rw [h0] at hz; cases hz
        obtain ⟨init, last, hsp⟩ := (List.eq_nil_or_concat c.proto).resolve_left hne_p
        rw [List.concat_eq_append] at hsp
        have : c.proto.getLast? = some last := by rw [hsp]; simp
        rw [hz] at this; cases this
        rw [hsp, Uniq.ended_snoc]; simp [htl]
      rw [hne] at hend; cases hend
    · intro t0 ht0
      rw [hproto_eq] at ht0
      have hend : ended c.proto = true := by
        have hne_p : c.proto ≠ [] := by intro h0; rw [h0] at ht0; cases ht0
        obtain ⟨init, last, hsp⟩ := (List.eq_nil_or_concat c.proto).resolve_left hne_p
        rw [List.concat_eq_append] at hsp
        have : c.proto.getLast? = some last := by rw [hsp]; simp
        rw [ht0] at this; cases this
        rw [hsp, Uniq.ended_snoc]; simp
      rw [hne] at hend; cases hend
    · intro _ _ _ _ ev hev; simp [proj_entries_reclaimed] at hev
  refine ⟨hostReads_snoc hR hnm hcs (reclaimTag t) ht rfl (tagOk_reclaim _ t) rfl rfl
    (fun _ _ => by simp [EvOk, reclaimTag]) ?_ ?_ hok' hre', ?_⟩
  · intro hend
    dsimp only [reclaimTag] at hend
    rw [show (extendLast c _).toConn.proto = c.proto from hproto_eq, hne] at hend; cases hend
  · intro p hp
    dsimp only [reclaimTag] at hp
    have hk : total pre + c.own.length + 1 = total pre + (extendLast c (.entry (.reclaimed t))).own.length := by
      simp [extendLast]; omega
    have hlast1 := current_last c pre
    have hlast2 := current_last (extendLast c (.entry (.reclaimed t))) pre
    rw [← hk] at hlast2
    unfold stateOf at hp ⊢
    rw [hlast2] at hp; rw [hlast1]
    dsimp only at hp ⊢
    have hpe : proj (entries ((extendLast c (.entry (.reclaimed t))).carried ++
        (extendLast c (.entry (.reclaimed t))).own)) = proj (entries (c.carried ++ c.own)) := hproto_eq
    rw [hpe] at hp
    rw [show ended (proj (entries (c.carried ++ c.own))) = false from hne] at hp ⊢
    by_cases hph : (phase c.agreed (proj (entries (c.carried ++ c.own))) == Phase.start) = true
    · simp only [Bool.false_eq_true, ↓reduceIte,
        show (extendLast c (.entry (.reclaimed t))).agreed = c.agreed from rfl, hph] at hp ⊢
      have hlist_eq : listens ((extendLast c (.entry (.reclaimed t))).carried ++
          (extendLast c (.entry (.reclaimed t))).own) = listens (c.carried ++ c.own) := by
        unfold listens extendLast lastCall
        simp [← List.append_assoc, entries_append, entries]
      have hao_eq : activeOpen ((extendLast c (.entry (.reclaimed t))).carried ++
          (extendLast c (.entry (.reclaimed t))).own) = activeOpen (c.carried ++ c.own) := by
        unfold activeOpen extendLast lastCall
        simp [← List.append_assoc, entries_append, entries]
      rw [hlist_eq, hao_eq] at hp
      exact hp
    · simp only [Bool.false_eq_true, ↓reduceIte,
        show (extendLast c (.entry (.reclaimed t))).agreed = c.agreed from rfl, hph,
        show (extendLast c (.entry (.reclaimed t))).pair = c.pair from rfl] at hp ⊢
      exact hp
  · rw [hent_eq]; exact hstep.2

/-- Helper: `HostReads` preserved when appending `.sent (abortTx ...) (abortMore ...)` to record `nm`'s last live incarnation (right after `.reclaimed t`). -/
theorem hostReads_snoc_abortRst {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig}
    {L : List (HostEv Msg)} {cs : Nat → List (Inc Msg)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs) {nm : Nat} (hnm : nm ∈ names L)
    {pre : List (Inc Msg)} {c : Inc Msg} (hcs : cs nm = pre ++ [c])
    {net : Network} (hnet : network c.pair = some net)
    {t : Nat} (ht : ∀ e ∈ L, ∀ ta, e.time = some ta → ta ≤ t)
    (hne : ended c.proto = false) (hnrst : awaitingRstClose c.proto = false)
    (hnpa : pendingAbort c.agreed c.proto = false) (hab : abortMayRst c.agreed c.proto = true)
    (hno : NoPendingEndpointObligations cfg c.agreed (entries c.log) c.start.isReopened)
    (j_recl : Nat) (hrecl_lt : j_recl < (entries c.log).length)
    (hrecl_at : (entries c.log)[j_recl]? = some (.reclaimed t))
    (hno_icmp_after : ∀ i t0 ie, j_recl < i → (entries c.log)[i]? ≠ some (.icmp t0 ie)) :
    let tx := abortTx net c.pair (sndState c.agreed c.proto).nxt t
    let m := abortMore cfg (entries c.log) c.pair
    HostReads cfgOf secret tolPpm cfg (L ++ [HostEv.conn nm (sentTag c.pair tx m)])
      (csSnoc cs nm pre c (.entry (.sent tx m))) ∧
    NoPendingEndpointObligations cfg c.agreed
      (entries (extendLast c (.entry (.sent tx m))).log) c.start.isReopened := by
  set tx := abortTx net c.pair (sndState c.agreed c.proto).nxt t
  set m := abortMore cfg (entries c.log) c.pair
  have hRec := hR.1 nm hnm
  rw [hcs] at hRec
  obtain ⟨net0, hnet0, hown_ok, htr⟩ := hRec.2.2.2.2.2.2.2.2 c (by simp)
  have hnet_eq : net0 = net := Option.some.inj (hnet0.symm.trans hnet)
  subst net0
  have ht_tr : ∀ x ∈ entries c.log, x.time ≤ t :=
    entries_time_le_of_hostReads hR ht hnm c (by rw [hcs]; simp)
  have hpl := hostReads_entries_ports_localAddr hR hnm c (by rw [hcs]; simp)
  have hports_proto : (∀ x, Event.sent x ∈ c.proto →
        x.seg.header.srcPort = c.pair.localSocket.port ∧ x.seg.header.dstPort = c.pair.remoteSocket.port) ∧
      (∀ x, Event.received x ∈ c.proto →
        x.seg.header.dstPort = c.pair.localSocket.port ∧ x.seg.header.srcPort = c.pair.remoteSocket.port) := by
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨ent, hent, hev⟩ := List.mem_filterMap.mp hx
      cases ent with
      | sent y n =>
        simp only [Entry.event?, Option.some.injEq, Event.sent.injEq] at hev; subst y
        exact ⟨(hpl.1 x n hent).1, (hpl.1 x n hent).2.1⟩
      | wire w =>
        simp only [Entry.event?, Option.some.injEq] at hev; subst hev
        exact False.elim (htr.1 _ hent)
      | user _ u => cases u <;> simp [Entry.event?] at hev
      | _ => simp [Entry.event?] at hev
    · obtain ⟨ent, hent, hev⟩ := List.mem_filterMap.mp hx
      cases ent with
      | received y n =>
        simp only [Entry.event?, Option.some.injEq, Event.received.injEq] at hev; subst y
        exact ⟨(hpl.2 x n hent).1, (hpl.2 x n hent).2.1⟩
      | wire w =>
        simp only [Entry.event?, Option.some.injEq] at hev; subst hev
        exact False.elim (htr.1 _ hent)
      | user _ u => cases u <;> simp [Entry.event?] at hev
      | _ => simp [Entry.event?] at hev
  have hval' : ValidTraceUntimed cfgOf secret net tolPpm c.agreed (c.proto ++ [.sent tx]) :=
    validTraceUntimed_snoc_abortTx net c.pair c.agreed c.proto t
      htr.2.2.2.2.1 (entry_time_le_of_proj ht_tr) hne hnrst hnpa hab hports_proto
  have hent_eq : entries (extendLast c (.entry (.sent tx m))).log =
      entries c.log ++ [.sent tx m] := by
    unfold Conn.log extendLast; simp [← List.append_assoc, entries_append, entries]
  have hproto_eq : (extendLast c (.entry (.sent tx m))).proto = c.proto ++ [.sent tx] := by
    unfold Conn.proto; rw [hent_eq]; simp [proj, List.filterMap_append, Entry.event?]
  have hstep := endpointTraceUntimed_and_noPending_snoc_abortRst net c.pair hnet c.agreed
    (entries c.log) c.start.isReopened t j_recl htr hno ht_tr hrecl_lt hrecl_at hno_icmp_after
    (by simp [proj, List.filterMap_append, Entry.event?]; exact hval')
    ⟨fun y n hm => (hpl.1 y n hm).2.2, fun y n hm => (hpl.2 y n hm).2.2⟩
  have hok' : (extendLast c (.entry (.sent tx m))).Ok cfgOf secret tolPpm cfg := by
    refine ⟨net, hnet, fun ev hev => ?_, ?_⟩
    · simp only [extendLast, List.mem_append, List.mem_singleton] at hev
      rcases hev with h1 | rfl; exact hown_ok ev h1; trivial
    · rw [hent_eq]; exact hstep.1
  have hre' : IncReopens cfgOf secret tolPpm (pre ++ [extendLast c (.entry (.sent tx m))]) := by
    apply incReopens_extendLast hnet hRec.2.1 hRec.2.2.1 hRec.2.2.2.1
    · rw [hproto_eq]; exact hval'
    · rw [hproto_eq, abortTx_sndState]
    · intro z hz; rw [hproto_eq] at hz; simp at hz
    · intro t0 ht0; rw [hproto_eq] at ht0; simp at ht0
    · intro r hr last hlast ev hev
      simp only [proj_entries_sent, List.mem_singleton] at hev; subst hev
      exact Uniq.proto_event_time_le hR ht hnm (by rw [hcs]; exact List.mem_append_left _ hr)
        (List.mem_of_getLast? hlast)
  have hne' : ended (extendLast c (.entry (.sent tx m))).toConn.proto = false := by
    rw [show (extendLast c _).toConn.proto = c.proto ++ [.sent tx] from hproto_eq]
    exact abortTx_ended net c.pair c.proto _ t hnrst hne
  refine ⟨hostReads_snoc hR hnm hcs (sentTag c.pair tx m) ht rfl
    (tagOk_abortRst net cfg (entries c.log) c.pair _ t) rfl rfl
    (fun _ _ => by simp [EvOk, sentTag]) ?_ ?_ hok' hre', ?_⟩
  · intro hend; dsimp only [sentTag] at hend; rw [hne'] at hend; cases hend
  · intro p hp
    dsimp only [sentTag] at hp
    have hk : total pre + c.own.length + 1 = total pre + (extendLast c (.entry (.sent tx m))).own.length := by
      simp [extendLast]; omega
    have hlast1 := current_last c pre
    have hlast2 := current_last (extendLast c (.entry (.sent tx m))) pre
    rw [← hk] at hlast2
    unfold stateOf at hp ⊢
    rw [hlast2] at hp; rw [hlast1]
    dsimp only at hp ⊢
    have hpe : proj (entries ((extendLast c (.entry (.sent tx m))).carried ++
        (extendLast c (.entry (.sent tx m))).own)) = c.proto ++ [.sent tx] := hproto_eq
    have hpe0 : proj (entries (c.carried ++ c.own)) = c.proto := rfl
    rw [hpe] at hp; rw [hpe0]
    rw [show ended (c.proto ++ [.sent tx]) = false from by rwa [← hproto_eq]] at hp
    rw [hne] at ⊢
    rw [abortTx_phase] at hp
    by_cases hph : (phase c.agreed c.proto == Phase.start) = true
    · simp only [Bool.false_eq_true, ↓reduceIte,
        show (extendLast c (.entry (.sent tx m))).agreed = c.agreed from rfl, hph] at hp ⊢
      have hlist_eq : listens ((extendLast c (.entry (.sent tx m))).carried ++
          (extendLast c (.entry (.sent tx m))).own) = listens (c.carried ++ c.own) := by
        unfold listens extendLast lastCall
        simp [← List.append_assoc, entries_append, entries]
      have hao_eq : activeOpen ((extendLast c (.entry (.sent tx m))).carried ++
          (extendLast c (.entry (.sent tx m))).own) = activeOpen (c.carried ++ c.own) := by
        unfold activeOpen extendLast lastCall
        simp [← List.append_assoc, entries_append, entries]
      rw [hlist_eq, hao_eq] at hp
      exact hp
    · simp only [Bool.false_eq_true, ↓reduceIte,
        show (extendLast c (.entry (.sent tx m))).agreed = c.agreed from rfl, hph,
        show (extendLast c (.entry (.sent tx m))).pair = c.pair from rfl] at hp ⊢
      exact hp
  · rw [hent_eq]; exact hstep.2

/-- Helper: `HostReads` preserved when appending `.report t .closedNormally` right after `.wire (.closed t cause)`. -/
theorem hostReads_snoc_report_closedNormally {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {L : List (HostEv Msg)} {cs : Nat → List (Inc Msg)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs) {nm : Nat} (hnm : nm ∈ names L)
    {pre : List (Inc Msg)} {c0 : Inc Msg} {t : Nat} {cause : CloseCause}
    (hc : cause = .finished ∨ cause = .timeWaitDone)
    (hcs : cs nm = pre ++ [extendLast c0 (closeEv t cause)])
    (ht : ∀ e ∈ L, ∀ ta, e.time = some ta → ta ≤ t)
    (hno0 : NoPendingEndpointObligations cfg c0.agreed (entries c0.log) c0.start.isReopened)
    (ht0 : ∀ x ∈ entries c0.log, x.time ≤ t) :
    let c1 := extendLast c0 (closeEv t cause)
    let c2 := extendLast c1 (.entry (.report t .closedNormally))
    HostReads cfgOf secret tolPpm cfg (L ++ [HostEv.conn nm (reportTag t .closedNormally)])
      (csSnoc cs nm pre c1 (.entry (.report t .closedNormally))) ∧
    NoPendingEndpointObligations cfg c2.agreed (entries c2.log) c2.start.isReopened := by
  set c1 := extendLast c0 (closeEv t cause)
  set c2 := extendLast c1 (.entry (.report t .closedNormally))
  have hRec := hR.1 nm hnm
  rw [hcs] at hRec
  obtain ⟨net, hnet, hown_ok, htr1⟩ := hRec.2.2.2.2.2.2.2.2 c1 (by simp)
  have hent1 : entries c1.log = entries c0.log ++ [.wire (.closed t cause)] := by
    unfold Conn.log c1 extendLast closeEv; simp [← List.append_assoc, entries_append, entries]
  have hent2 : entries c2.log = entries c0.log ++ [.wire (.closed t cause)] ++ [.report t .closedNormally] := by
    unfold Conn.log c2 extendLast
    rw [← List.append_assoc, entries_append]
    show entries c1.log ++ entries [.entry (.report t .closedNormally)] = _
    rw [hent1]; rfl
  have hproto2 : c2.proto = c1.proto := by
    unfold Conn.proto; rw [hent2, hent1]; simp [proj, List.filterMap_append, Entry.event?]
  have htr1' : EndpointTraceUntimed cfgOf secret net tolPpm cfg c0.agreed
      (entries c0.log ++ [.wire (.closed t cause)]) c0.start.isReopened := by
    rw [← hent1]; exact htr1
  have hstep := endpointTraceUntimed_and_noPending_snoc_report_closedNormally
    (cfgOf := cfgOf) (secret := secret) (tolPpm := tolPpm) (cfg := cfg)
    net c0.agreed (entries c0.log) c0.start.isReopened t cause hc htr1' hno0 ht0
  have hok2 : c2.Ok cfgOf secret tolPpm cfg := by
    refine ⟨net, hnet, fun ev hev => ?_, ?_⟩
    · simp only [c2, extendLast, List.mem_append, List.mem_singleton] at hev
      rcases hev with h1 | rfl; exact hown_ok ev h1; trivial
    · rw [hent2]; exact hstep.1
  have hre2 : IncReopens cfgOf secret tolPpm (pre ++ [c2]) := by
    apply incReopens_extendLast hnet hRec.2.1 hRec.2.2.1 hRec.2.2.2.1
    · rw [hproto2]; exact htr1.2.2.2.2.1
    · rw [hproto2]
    · intro z hz
      rw [hproto2, show c1.proto = c0.proto ++ [.closed t cause] from proto_extend c0 t cause] at hz
      simp at hz
    · intro t0 ht0
      rw [hproto2, show c1.proto = c0.proto ++ [.closed t cause] from proto_extend c0 t cause] at ht0
      rcases hc with rfl | rfl <;> simp at ht0
    · intro _ _ _ _ ev hev; simp [proj_entries_report] at hev
  have hnext2 : nextStart c2.toConn = .fresh := by
    unfold nextStart
    rw [show c2.toConn.proto = c0.proto ++ [.closed t cause] from hproto2.trans (proto_extend c0 t cause)]
    rcases hc with rfl | rfl <;> simp
  refine ⟨hostReads_snoc hR hnm hcs (reportTag t .closedNormally) ht rfl (tagOk_report _ t _) rfl rfl
    (fun _ _ => by simp [EvOk, reportTag]) (fun _ => hnext2) ?_ hok2 hre2, ?_⟩
  · intro p hp
    dsimp only [reportTag] at hp
    have hk : total pre + c1.own.length + 1 = total pre + c2.own.length := by
      simp [c2, extendLast]; omega
    have hlast := current_last c2 pre
    rw [← hk] at hlast
    unfold stateOf at hp
    rw [show extendLast c1 (.entry (.report t .closedNormally)) = c2 from rfl] at hp
    rw [hlast] at hp
    have hend : ended (proj (entries (c2.carried ++ c2.own))) = true := by
      change ended c2.proto = true
      rw [hproto2]; exact ended_extend c0 t cause
    simp [hend] at hp
  · rw [hent2]; exact hstep.2

/-- **Single-record finisher:** given a host-calls log `l` with `owedState = empty`,
`pendingReports = []`, `NonDecreasing l`, `HostReads (toHostLog l) cs`, and a live last
incarnation `c` of record `nm` (`cs nm = pre ++ [c]`) with `ended = false`,
`awaitingRstClose = false`, `pendingAbort = false`, `no_owed_rst`, `no_pending_obl`,
`no_abort_call`, `AckDeadlinesOkCalls`, and no missed `needsAck` deadline by `t`,
appends a pure `Own` extension `ext` at time `t` that finishes `c` (`IncFinishedCalls`
+ `AckDeadlinesOkCalls`), preserves `HostReads` / `owedState` / `pendingReports` /
`NonDecreasing`, and leaves every other record `n ≠ nm` and every earlier incarnation
in `pre` untouched! -/
theorem finish_one_live_record {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    (hR : HostReads cfgOf secret tolPpm cfg (toHostLog l) cs)
    (how : owedState l = some OwedState.empty)
    (hpr : pendingReports l = some [])
    (hnd : NonDecreasing l)
    {t : Nat}
    (ht_l : (HostCalls.form Msg cfgOf secret tolPpm cfg).latest l ≤ t)
    (ht_h : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ t)
    {nm : Nat} (hnm : nm ∈ names (toHostLog l))
    {pre : List (Inc Msg)} {c : Inc Msg} (hcs : cs nm = pre ++ [c])
    (hne : ended c.proto = false)
    (hnrst : awaitingRstClose c.proto = false)
    (hnpa : pendingAbort c.agreed c.proto = false)
    (hno_rst : ∀ o, Reply.rst o ∉ owedReplies c.agreed c.proto)
    (hno_obl : NoPendingEndpointObligations cfg c.agreed (entries c.log) c.start.isReopened)
    (hno_abort : (entries c.log).any Entry.abortCall = false)
    (hack : AckDeadlinesOkCalls l nm c.agreed c.proto)
    (hno_missed : ∀ i r, c.proto[i]? = some (.received r) → needsAck c.agreed (c.proto.take i) r = true →
      (∃ k tx, i < k ∧ c.proto[k]? = some (.sent tx) ∧
        (tx.t < r.t + ackDelayMs ∨ AckDeferredBelow l nm r) ∧
        acksRx c.agreed (c.proto.take i) r tx = true) ∨
      t < r.t + ackDelayMs ∨ AckDeferredBelow l nm r) :
    ∃ (ext : List (CallsEv Msg)) (c' : Inc Msg),
      (∀ e ∈ ext, (HostCalls.form Msg cfgOf secret tolPpm cfg).Own e ∧ e.time = some t) ∧
      HostReads cfgOf secret tolPpm cfg (toHostLog (l ++ ext))
        (fun n => if n = nm then pre ++ [c'] else cs n) ∧
      owedState (l ++ ext) = some OwedState.empty ∧
      pendingReports (l ++ ext) = some [] ∧
      NonDecreasing (l ++ ext) ∧
      (∀ e ∈ toHostLog (l ++ ext), ∀ ta, e.time = some ta → ta ≤ t) ∧
      (HostCalls.form Msg cfgOf secret tolPpm cfg).latest (l ++ ext) ≤ t ∧
      (∀ n, n ∈ names (toHostLog (l ++ ext)) ↔ n ∈ names (toHostLog l)) ∧
      AckDeadlinesOkCalls (l ++ ext) nm c'.agreed c'.proto ∧
      IncFinishedCalls cfgOf secret tolPpm cfg (l ++ ext) nm c' := by
  have hRec := hR.1 nm hnm
  rw [hcs] at hRec
  obtain ⟨net, hnet, hown_ok, htr⟩ := hRec.2.2.2.2.2.2.2.2 c (by simp)
  have ht_tr : ∀ x ∈ entries c.log, x.time ≤ t :=
    entries_time_le_of_hostReads hR ht_h hnm c (by rw [hcs]; simp)
  -- Helper: prove the common `owedState`, `pendingReports`, `NonDecreasing`, `latest`, `ht_h'`, `names`
  -- facts for `l ++ ext` once we have `HostReads` and `ext` all at time `t`!
  have hlatest_app : ∀ (ext : List (CallsEv Msg)), (∀ e ∈ ext, e.time = some t) →
      (HostCalls.form Msg cfgOf secret tolPpm cfg).latest (l ++ ext) ≤ t := by
    intro ext hext
    have hgo : ∀ (xs : List (CallsEv Msg)),
        (∀ e ∈ xs, ∀ ta, e.time = some ta → ta ≤ t) →
        (HostCalls.form Msg cfgOf secret tolPpm cfg).latest xs ≤ t := by
      intro xs
      induction xs with
      | nil => intro _; exact Nat.zero_le _
      | cons a r ih =>
        intro hall
        simp only [Rfc.latest, HostCalls.form]
        have hr := ih (fun e he => hall e (List.mem_cons_of_mem _ he))
        cases ha : a.time with
        | none => exact Nat.max_le.mpr ⟨Nat.zero_le _, hr⟩
        | some ta => exact Nat.max_le.mpr ⟨hall a List.mem_cons_self ta ha, hr⟩
    apply hgo (l ++ ext)
    intro e he ta hta
    rcases List.mem_append.mp he with h1 | h2
    · exact Nat.le_trans (latest_ge_of_mem (cfgOf := cfgOf) (secret := secret) (tolPpm := tolPpm)
        (cfg := cfg) h1 hta) ht_l
    · rw [hext e h2] at hta; cases hta; exact Nat.le_refl _
  -- Helper for `IncFinishedCalls` on any ended `c'`!
  have hmk_fin : ∀ (l' : List (CallsEv Msg)) (c' : Inc Msg),
      network c'.pair = some net →
      EndpointTraceUntimed cfgOf secret net tolPpm cfg c'.agreed (entries c'.log) c'.start.isReopened →
      AckDeadlinesOkCalls l' nm c'.agreed c'.proto →
      FinishedAckOkCalls l' nm c'.agreed c'.proto →
      NoPendingEndpointObligations cfg c'.agreed (entries c'.log) c'.start.isReopened →
      (∃ t0 cl0, c'.proto = c.proto ++ [.closed t0 cl0] ∨
        ∃ tx0, c'.proto = c.proto ++ [.sent tx0, .closed t0 cl0]) →
      IncFinishedCalls cfgOf secret tolPpm cfg l' nm c' := by
    intro l' c' hnet' htr' hack' hfinAck' hno' hshape_p
    have hend' : ended c'.proto = true := by
      rcases hshape_p with ⟨t0, cl0, h1 | ⟨tx0, h2⟩⟩
      · rw [h1]; exact ended_snoc_closed _ _ _
      · rw [h2, show c.proto ++ [.sent tx0, .closed t0 cl0] = (c.proto ++ [.sent tx0]) ++ [.closed t0 cl0] by simp]
        exact ended_snoc_closed _ _ _
    have how' : owedReplies c'.agreed c'.proto = [] := by
      rcases hshape_p with ⟨t0, cl0, h1 | ⟨tx0, h2⟩⟩
      · rw [h1]; exact owedReplies_snoc_closed _ _ _ _
      · rw [h2, show c.proto ++ [.sent tx0, .closed t0 cl0] = (c.proto ++ [.sent tx0]) ++ [.closed t0 cl0] by simp]
        exact owedReplies_snoc_closed _ _ _ _
    have hpab' : pendingAbort c'.agreed c'.proto = false := by
      rcases hshape_p with ⟨t0, cl0, h1 | ⟨tx0, h2⟩⟩
      · rw [h1]; exact pendingAbort_snoc_closed _ _ _ _
      · rw [h2, show c.proto ++ [.sent tx0, .closed t0 cl0] = (c.proto ++ [.sent tx0]) ++ [.closed t0 cl0] by simp]
        exact pendingAbort_snoc_closed _ _ _ _
    exact ⟨net, hnet', htr', hack', how', hpab', hfinAck', fun _ => hend', hno',
      fun _ => Or.inr hend', fun _ => hend', fun _ _ _ _ _ => Or.inr (Or.inr hend'),
      fun _ _ _ _ _ _ _ => Or.inr hend'⟩
  -- Helper for Cases 1 & 2 (`cause = .finished` or `cause = .timeWaitDone`)!
  have hcase_normal : ∀ (cause : CloseCause), (cause = .finished ∨ cause = .timeWaitDone) →
      (lastAck c.agreed c.proto = true → ourFinAcked c.agreed c.proto = true → cause = .finished) →
      (timeWait c.agreed c.proto = true → twAnchor c.agreed c.proto + 2 * mslMs ≤ t → cause = .timeWaitDone) →
      CloseOk c.agreed c.proto t cause →
      ∃ (ext : List (CallsEv Msg)) (c' : Inc Msg),
        (∀ e ∈ ext, (HostCalls.form Msg cfgOf secret tolPpm cfg).Own e ∧ e.time = some t) ∧
        HostReads cfgOf secret tolPpm cfg (toHostLog (l ++ ext))
          (fun n => if n = nm then pre ++ [c'] else cs n) ∧
        owedState (l ++ ext) = some OwedState.empty ∧
        pendingReports (l ++ ext) = some [] ∧
        NonDecreasing (l ++ ext) ∧
        (∀ e ∈ toHostLog (l ++ ext), ∀ ta, e.time = some ta → ta ≤ t) ∧
        (HostCalls.form Msg cfgOf secret tolPpm cfg).latest (l ++ ext) ≤ t ∧
        (∀ n, n ∈ names (toHostLog (l ++ ext)) ↔ n ∈ names (toHostLog l)) ∧
        AckDeadlinesOkCalls (l ++ ext) nm c'.agreed c'.proto ∧
        IncFinishedCalls cfgOf secret tolPpm cfg (l ++ ext) nm c' := by
    intro cause hc hla htw hclose_ok
    let ext : List (CallsEv Msg) :=
      [.host (.conn nm (closeTag t cause)), .queueReport nm t .closedNormally, .pullReport t nm .closedNormally]
    let c1 := extendLast c (closeEv t cause)
    let c2 := extendLast c1 (.entry (.report t .closedNormally))
    have hval1 : ValidTraceUntimed cfgOf secret net tolPpm c.agreed (c.proto ++ [.closed t cause]) :=
      validTraceUntimed_snoc_closed net c.agreed c.proto t cause htr.2.2.2.2.1
        (entry_time_le_of_proj ht_tr) hne hnrst (fun h => absurd h (by simp [hnpa])) hla htw hclose_ok
    have hent1 : entries c1.log = entries c.log ++ [.wire (.closed t cause)] := by
      unfold Conn.log c1 extendLast closeEv; simp [← List.append_assoc, entries_append, entries]
    have hproto1 : c1.proto = c.proto ++ [.closed t cause] := proto_extend c t cause
    have htr1 : EndpointTraceUntimed cfgOf secret net tolPpm cfg c1.agreed (entries c1.log) c1.start.isReopened := by
      rw [hent1]
      exact endpointTraceUntimed_snoc_closed_normal net c.agreed (entries c.log) c.start.isReopened
        t cause hc htr hno_obl hno_abort ht_tr (by rw [proj_snoc_closed]; exact hval1)
    have hok1 : c1.Ok cfgOf secret tolPpm cfg := by
      refine ⟨net, hnet, fun ev hev => ?_, htr1⟩
      simp only [c1, extendLast, List.mem_append, List.mem_singleton] at hev
      rcases hev with h1 | rfl; exact hown_ok ev h1; trivial
    have hre1 : IncReopens cfgOf secret tolPpm (pre ++ [c1]) := by
      apply incReopens_extendLast hnet hRec.2.1 hRec.2.2.1 hRec.2.2.2.1
      · rw [hproto1]; exact hval1
      · rw [hproto1, sndState_snoc_closed]
      · intro z hz; rw [hproto1] at hz; simp at hz
      · intro t0 ht0; rw [hproto1] at ht0; rcases hc with rfl | rfl <;> simp at ht0
      · intro r hr last hlast ev hev
        simp only [closeEv, proj_entries_closed, List.mem_singleton] at hev; subst hev
        exact Uniq.proto_event_time_le hR ht_h hnm (by rw [hcs]; exact List.mem_append_left _ hr)
          (List.mem_of_getLast? hlast)
    have hR1 : HostReads cfgOf secret tolPpm cfg (toHostLog l ++ [HostEv.conn nm (closeTag t cause)])
        (csSnoc cs nm pre c (closeEv t cause)) :=
      hostReads_close hR hnm hcs (by rcases hc with rfl | rfl <;> decide)
        (by intro passive; rcases hc with rfl | rfl <;> simp) ht_h hok1 hre1
    have ht_h1 : ∀ e ∈ toHostLog l ++ [HostEv.conn nm (closeTag t cause)], ∀ ta, e.time = some ta → ta ≤ t := by
      intro e he ta hta
      rcases List.mem_append.mp he with h1 | h2
      · exact ht_h e h1 ta hta
      · simp only [List.mem_singleton] at h2; subst h2
        simp [HostEv.time, closeTag, closeEv, TcpProtoSpec.Ev.time, Entry.time, Event.time] at hta; omega
    have hnm1 : nm ∈ names (toHostLog l ++ [HostEv.conn nm (closeTag t cause)]) := by
      rw [names_append]; exact List.mem_append_left _ hnm
    have hcs1 : csSnoc cs nm pre c (closeEv t cause) nm = pre ++ [c1] := by
      unfold csSnoc; simp [c1]
    have ⟨hR2, hno2⟩ := hostReads_snoc_report_closedNormally hR1 hnm1 hc hcs1 ht_h1 hno_obl ht_tr
    have hhost_ext : toHostLog (l ++ ext) =
        (toHostLog l ++ [HostEv.conn nm (closeTag t cause)]) ++
          [HostEv.conn nm (reportTag t .closedNormally)] := by
      rw [toHostLog_append]
      simp [ext, toHostLog, reportTag, List.append_assoc]
    have hcs2_eq : csSnoc (csSnoc cs nm pre c (closeEv t cause)) nm pre c1 (.entry (.report t .closedNormally)) =
        fun n => if n = nm then pre ++ [c2] else cs n := by
      funext n; unfold csSnoc; by_cases hn : n = nm <;> simp [hn, c2]
    have hproto2 : c2.proto = c.proto ++ [.closed t cause] := by
      unfold Conn.proto Conn.log c2 c1 extendLast closeEv
      simp [← List.append_assoc, entries_append, entries, proj, List.filterMap_append, Entry.event?]
    have ⟨hack1, hfinAck1⟩ := ackDeadlinesOkCalls_and_finishedAck_snoc_closed (cause := cause) hack hno_missed
    have hR2' : HostReads cfgOf secret tolPpm cfg (toHostLog (l ++ ext))
        (fun n => if n = nm then pre ++ [c2] else cs n) := by
      rw [hhost_ext, ← hcs2_eq]; exact hR2
    have htr2 : EndpointTraceUntimed cfgOf secret net tolPpm cfg c2.agreed (entries c2.log) c2.start.isReopened := by
      have hRec2 := hR2'.1 nm (by rw [hhost_ext, names_append, names_append]; exact List.mem_append_left _ (List.mem_append_left _ hnm))
      simp only [↓reduceIte] at hRec2
      obtain ⟨net2, hnet2, -, htr2'⟩ := hRec2.2.2.2.2.2.2.2.2 c2 (by simp)
      have heq_n : net2 = net := Option.some.inj (hnet2.symm.trans hnet)
      rwa [heq_n] at htr2'
    refine ⟨ext, c2, ?_, hR2', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he
      simp only [ext, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact ⟨⟨by simp [HostCalls.form, CallsEv.below, HostEv.below, Tagged.below, closeTag, closeEv, TcpProtoSpec.Ev.below],
          by simp [HostCalls.form, CallsEv.above, HostEv.above, Tagged.above, closeTag, closeEv, TcpProtoSpec.Ev.above]⟩,
          by simp [CallsEv.time, HostEv.time, closeTag, closeEv, TcpProtoSpec.Ev.time, Entry.time, Event.time]⟩
      · exact ⟨⟨rfl, rfl⟩, rfl⟩
      · exact ⟨⟨rfl, rfl⟩, rfl⟩
    · unfold owedState at how ⊢; rw [owedFrom_append, how]; simp [ext, owedFrom, HostCalls.owedStep, noDeferredReply, Option.bind_some]
    · unfold pendingReports at hpr ⊢
      rw [pendingReportsFrom_append, hpr]
      simp [ext, pendingReportsFrom, reportsStep, upsertReport, upsertReport.go, removeReport, Option.bind_some, beq_self_eq_true]
    · exact nonDecreasing_append_const (cfgOf := cfgOf) (secret := secret) (tolPpm := tolPpm) (cfg := cfg)
        hnd ht_l (fun e he => by
          simp only [ext, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl
          · simp [CallsEv.time, HostEv.time, closeTag, closeEv, TcpProtoSpec.Ev.time, Entry.time, Event.time]
          · rfl
          · rfl)
    · intro e he ta hta
      rw [hhost_ext] at he
      rcases List.mem_append.mp he with h1 | h2
      · exact ht_h1 e h1 ta hta
      · simp only [List.mem_singleton] at h2; subst h2
        simp [HostEv.time, reportTag, TcpProtoSpec.Ev.time, Entry.time] at hta; omega
    · exact hlatest_app ext (fun e he => by
        simp only [ext, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · simp [CallsEv.time, HostEv.time, closeTag, closeEv, TcpProtoSpec.Ev.time, Entry.time, Event.time]
        · rfl
        · rfl)
    · intro n
      rw [hhost_ext, names_append, names_append]
      simp only [List.mem_append, names, List.mem_singleton]
      exact ⟨fun h => by rcases h with (h | rfl) | rfl; exact h; exact hnm; exact hnm,
        fun h => Or.inl (Or.inl h)⟩
    · rw [hproto2]; exact ackDeadlinesOkCalls_append_right hack1
    · exact hmk_fin (l ++ ext) c2 hnet htr2 (by rw [hproto2]; exact ackDeadlinesOkCalls_append_right hack1)
        (by rw [hproto2]; exact finishedAckOkCalls_append_right hfinAck1) hno2 ⟨t, cause, Or.inl hproto2⟩
  -- Now split into the 4 exhaustive cases!
  by_cases hla : lastAck c.agreed c.proto = true ∧ ourFinAcked c.agreed c.proto = true
  · exact hcase_normal .finished (Or.inl rfl) (fun _ _ => rfl)
      (fun htw _ => by
        unfold lastAck at hla; unfold timeWait at htw
        cases h : activeClose c.agreed c.proto <;> simp [h] at hla htw)
      hla
  · by_cases htw : timeWait c.agreed c.proto = true ∧ twAnchor c.agreed c.proto + 2 * mslMs ≤ t
    · exact hcase_normal .timeWaitDone (Or.inr rfl)
        (fun h1 h2 => False.elim (hla ⟨h1, h2⟩)) (fun _ _ => rfl) htw
    · by_cases hab : abortMayRst c.agreed c.proto = true
      · -- Case 4: `abortMayRst = true` -> `[reclaimed t, sent abortTx abortMore, closed t .abort]`!
        have ⟨hR1, hno1⟩ := hostReads_snoc_reclaimed hR hnm hcs ht_h hne hno_obl
        set c1 := extendLast c (.entry (.reclaimed t))
        have hcs1 : csSnoc cs nm pre c (.entry (.reclaimed t)) nm = pre ++ [c1] := by
          unfold csSnoc; simp [c1]
        have hnm1 : nm ∈ names (toHostLog l ++ [HostEv.conn nm (reclaimTag t)]) := by
          rw [names_append]; exact List.mem_append_left _ hnm
        have ht_h1 : ∀ e ∈ toHostLog l ++ [HostEv.conn nm (reclaimTag t)], ∀ ta, e.time = some ta → ta ≤ t := by
          intro e he ta hta
          rcases List.mem_append.mp he with h1 | h2
          · exact ht_h e h1 ta hta
          · simp only [List.mem_singleton] at h2; subst h2
            simp [HostEv.time, reclaimTag, Ev.time, Entry.time] at hta; omega
        have hent1 : entries c1.log = entries c.log ++ [.reclaimed t] := by
          unfold Conn.log c1 extendLast; simp [← List.append_assoc, entries_append, entries]
        have hproto1 : c1.proto = c.proto := by
          unfold Conn.proto; rw [hent1, proj_snoc_reclaimed]
        set tx := abortTx net c1.pair (sndState c1.agreed c1.proto).nxt t
        set m := abortMore cfg (entries c1.log) c1.pair
        have ⟨hR2, hno2⟩ := hostReads_snoc_abortRst hR1 hnm1 hcs1 hnet ht_h1
          (by rw [hproto1]; exact hne) (by rw [hproto1]; exact hnrst)
          (by rw [hproto1]; exact hnpa) (by rw [hproto1]; exact hab) hno1
          (entries c.log).length (by rw [hent1]; simp) (by rw [hent1]; simp)
          (fun i t0 ie hgt hi => by
            have := (List.getElem?_eq_some_iff.mp hi).1; rw [hent1] at this; simp at this; omega)
        set c2 := extendLast c1 (.entry (.sent tx m))
        set c3 := extendLast c2 (closeEv t .abort)
        have hcs2 : csSnoc (csSnoc cs nm pre c (.entry (.reclaimed t))) nm pre c1 (.entry (.sent tx m)) nm =
            pre ++ [c2] := by
          unfold csSnoc; simp [c2]
        have hnm2 : nm ∈ names ((toHostLog l ++ [HostEv.conn nm (reclaimTag t)]) ++
            [HostEv.conn nm (sentTag c1.pair tx m)]) := by
          rw [names_append]; exact List.mem_append_left _ hnm1
        have ht_h2 : ∀ e ∈ (toHostLog l ++ [HostEv.conn nm (reclaimTag t)]) ++
            [HostEv.conn nm (sentTag c1.pair tx m)], ∀ ta, e.time = some ta → ta ≤ t := by
          intro e he ta hta
          rcases List.mem_append.mp he with h1 | h2
          · exact ht_h1 e h1 ta hta
          · simp only [List.mem_singleton] at h2; subst h2
            simp [HostEv.time, sentTag, TcpProtoSpec.Ev.time, Entry.time, tx, abortTx] at hta; omega
        have hent2 : entries c2.log = entries c.log ++ [.reclaimed t] ++ [.sent tx m] := by
          unfold Conn.log c2 extendLast
          rw [← List.append_assoc, entries_append]
          show entries c1.log ++ entries [.entry (.sent tx m)] = _
          rw [hent1]; rfl
        have hproto2 : c2.proto = c.proto ++ [.sent tx] := by
          unfold Conn.proto; rw [hent2]
          simp [proj, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, Entry.event?]
        have hRec2 := hR2.1 nm hnm2
        rw [hcs2] at hRec2
        obtain ⟨net2, hnet2, hown2, htr2⟩ := hRec2.2.2.2.2.2.2.2.2 c2 (by simp)
        have hnet2_eq : net2 = net := Option.some.inj (hnet2.symm.trans hnet)
        subst net2
        have ht_tr2 : ∀ x ∈ entries c2.log, x.time ≤ t :=
          entries_time_le_of_hostReads hR2 ht_h2 hnm2 c2 (by rw [hcs2]; simp)
        have hval3 : ValidTraceUntimed cfgOf secret net tolPpm c2.agreed (c2.proto ++ [.closed t .abort]) :=
          validTraceUntimed_snoc_closed net c2.agreed c2.proto t .abort htr2.2.2.2.2.1
            (entry_time_le_of_proj ht_tr2)
            (by rw [hproto2]; exact abortTx_ended net c.pair c.proto _ t hnrst hne)
            (by rw [hproto2]; exact abortTx_awaitingRstClose net c.pair c.proto _ t)
            (fun _ => rfl)
            (fun h1 h2 => by
              rw [hproto2, abortTx_lastAck, show c2.agreed = c.agreed from rfl] at h1
              unfold abortMayRst at hab; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hab
              rw [hab.1.2] at h1; cases h1)
            (fun h1 _ => by
              rw [hproto2, abortTx_timeWait, show c2.agreed = c.agreed from rfl] at h1
              unfold abortMayRst at hab; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hab
              rw [hab.2] at h1; cases h1)
            (fun _ => by rw [hproto2]; exact abortTx_pendingAbort net c.pair c.agreed c.proto _ t hno_rst)
        have hstep3 := endpointTraceUntimed_and_noPending_snoc_reclaim_or_abort cfgOf secret net tolPpm cfg
          c2.agreed (entries c2.log) c2.start.isReopened t (.wire (.closed t .abort)) (Or.inr rfl)
          htr2 hno2 ht_tr2 (by rw [proj_snoc_closed]; exact hval3)
          (fun _ => ⟨(entries c.log).length, by rw [hent2]; simp, by rw [hent2]; simp,
            fun i t0 ie hgt hi => by
              rw [hent2] at hi
              have hlt : i < (entries c.log).length + 2 := by
                have := (List.getElem?_eq_some_iff.mp hi).1; simp at this; omega
              have hieq : i = (entries c.log).length + 1 := by omega
              subst hieq
              simp [List.append_assoc] at hi⟩)
        have hent3 : entries c3.log = entries c2.log ++ [.wire (.closed t .abort)] := by
          unfold Conn.log c3 extendLast closeEv; simp [← List.append_assoc, entries_append, entries]
        have hproto3 : c3.proto = c2.proto ++ [.closed t .abort] := proto_extend c2 t .abort
        have hok3 : c3.Ok cfgOf secret tolPpm cfg := by
          refine ⟨net, hnet, fun ev hev => ?_, ?_⟩
          · simp only [c3, extendLast, List.mem_append, List.mem_singleton] at hev
            rcases hev with h1 | rfl; exact hown2 ev h1; trivial
          · rw [hent3]; exact hstep3.1
        have hre3 : IncReopens cfgOf secret tolPpm (pre ++ [c3]) := by
          apply incReopens_extendLast (show network c2.pair = some net from hnet) hRec2.2.1 hRec2.2.2.1 hRec2.2.2.2.1
          · rw [hproto3]; exact hval3
          · rw [hproto3, sndState_snoc_closed]
          · intro z hz; rw [hproto3] at hz; simp at hz
          · intro t0 ht0; rw [hproto3] at ht0; simp at ht0
          · intro r hr last hlast ev hev
            simp only [closeEv, proj_entries_closed, List.mem_singleton] at hev; subst hev
            exact Uniq.proto_event_time_le hR2 ht_h2 hnm2 (by rw [hcs2]; exact List.mem_append_left _ hr)
              (List.mem_of_getLast? hlast)
        have hR3 := hostReads_close hR2 hnm2 hcs2 (by decide) (by simp) ht_h2 hok3 hre3
        let ext : List (CallsEv Msg) :=
          [.host (.conn nm (reclaimTag t)), .host (.conn nm (sentTag c1.pair tx m)),
           .host (.conn nm (closeTag t .abort))]
        have hhost_ext : toHostLog (l ++ ext) =
            ((toHostLog l ++ [HostEv.conn nm (reclaimTag t)]) ++
              [HostEv.conn nm (sentTag c1.pair tx m)]) ++ [HostEv.conn nm (closeTag t .abort)] := by
          rw [toHostLog_append]; simp [ext, toHostLog, List.append_assoc]
        have hcs3_eq : csSnoc (csSnoc (csSnoc cs nm pre c (.entry (.reclaimed t))) nm pre c1 (.entry (.sent tx m)))
            nm pre c2 (closeEv t .abort) = fun n => if n = nm then pre ++ [c3] else cs n := by
          funext n; unfold csSnoc; by_cases hn : n = nm <;> simp [hn, c3]
        have ⟨hack2, hnm2_ok⟩ := ackDeadlinesOkCalls_and_no_missed_snoc_abortTx
          (net := net) (pair := c.pair) (seqNo := (sndState c.agreed c.proto).nxt) hack hno_missed
        have ⟨hack3, hfinAck3⟩ := ackDeadlinesOkCalls_and_finishedAck_snoc_closed (cause := .abort) hack2 hnm2_ok
        have htx_eq : tx = abortTx net c.pair (sndState c.agreed c.proto).nxt t := by
          simp only [tx, hproto1]; rfl
        have hproto3' : c3.proto = c.proto ++ [.sent tx, .closed t .abort] := by
          rw [hproto3, hproto2, List.append_assoc]; rfl
        have hproto3_eq : c3.proto = (c.proto ++ [.sent tx]) ++ [.closed t .abort] := by
          rw [hproto3, hproto2]
        refine ⟨ext, c3, ?_, by rw [hhost_ext, ← hcs3_eq]; exact hR3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro e he
          simp only [ext, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl
          · exact ⟨⟨by simp [HostCalls.form, CallsEv.below, HostEv.below, Tagged.below, reclaimTag, TcpProtoSpec.Ev.below],
              by simp [HostCalls.form, CallsEv.above, HostEv.above, Tagged.above, reclaimTag, TcpProtoSpec.Ev.above]⟩,
              by simp [CallsEv.time, HostEv.time, reclaimTag, TcpProtoSpec.Ev.time, Entry.time]⟩
          · exact ⟨⟨by simp [HostCalls.form, CallsEv.below, HostEv.below, Tagged.below, sentTag, TcpProtoSpec.Ev.below],
              by simp [HostCalls.form, CallsEv.above, HostEv.above, Tagged.above, sentTag, TcpProtoSpec.Ev.above]⟩,
              by simp [CallsEv.time, HostEv.time, sentTag, TcpProtoSpec.Ev.time, Entry.time, tx, abortTx]⟩
          · exact ⟨⟨by simp [HostCalls.form, CallsEv.below, HostEv.below, Tagged.below, closeTag, closeEv, TcpProtoSpec.Ev.below],
              by simp [HostCalls.form, CallsEv.above, HostEv.above, Tagged.above, closeTag, closeEv, TcpProtoSpec.Ev.above]⟩,
              by simp [CallsEv.time, HostEv.time, closeTag, closeEv, TcpProtoSpec.Ev.time, Entry.time, Event.time]⟩
        · unfold owedState at how ⊢; rw [owedFrom_append, how]; simp [ext, owedFrom, HostCalls.owedStep, noDeferredReply, Option.bind_some]
        · unfold pendingReports at hpr ⊢; rw [pendingReportsFrom_append, hpr]; simp [ext, pendingReportsFrom, reportsStep, Option.bind_some]
        · exact nonDecreasing_append_const (cfgOf := cfgOf) (secret := secret) (tolPpm := tolPpm) (cfg := cfg)
            hnd ht_l (fun e he => by
              simp only [ext, List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl | rfl
              · simp [CallsEv.time, HostEv.time, reclaimTag, TcpProtoSpec.Ev.time, Entry.time]
              · simp [CallsEv.time, HostEv.time, sentTag, TcpProtoSpec.Ev.time, Entry.time, tx, abortTx]
              · simp [CallsEv.time, HostEv.time, closeTag, closeEv, TcpProtoSpec.Ev.time, Entry.time, Event.time])
        · intro e he ta hta
          rw [hhost_ext] at he
          rcases List.mem_append.mp he with h1 | h2
          · exact ht_h2 e h1 ta hta
          · simp only [List.mem_singleton] at h2; subst h2
            simp [HostEv.time, closeTag, closeEv, TcpProtoSpec.Ev.time, Entry.time, Event.time] at hta; omega
        · exact hlatest_app ext (fun e he => by
            simp only [ext, List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl
            · simp [CallsEv.time, HostEv.time, reclaimTag, TcpProtoSpec.Ev.time, Entry.time]
            · simp [CallsEv.time, HostEv.time, sentTag, TcpProtoSpec.Ev.time, Entry.time, tx, abortTx]
            · simp [CallsEv.time, HostEv.time, closeTag, closeEv, TcpProtoSpec.Ev.time, Entry.time, Event.time])
        · intro n
          rw [hhost_ext, names_append, names_append, names_append]
          simp only [List.mem_append, names, List.mem_singleton]
          exact ⟨fun h => by rcases h with ((h | rfl) | rfl) | rfl; exact h; exact hnm; exact hnm; exact hnm,
            fun h => Or.inl (Or.inl (Or.inl h))⟩
        · rw [hproto3_eq, htx_eq]; exact ackDeadlinesOkCalls_append_right hack3
        · exact hmk_fin (l ++ ext) c3 hnet (by rw [hent3]; exact hstep3.1)
            (by rw [hproto3_eq, htx_eq]; exact ackDeadlinesOkCalls_append_right hack3)
            (by rw [hproto3_eq, htx_eq]; exact finishedAckOkCalls_append_right hfinAck3)
            (by rw [hent3]; exact hstep3.2) ⟨t, .abort, Or.inr ⟨tx, hproto3'⟩⟩
      · -- Case 3: `abortMayRst = false` -> `[reclaimed t, closed t .abort]`!
        have hno_ab : abortMayRst c.agreed c.proto = false := Bool.eq_false_iff.mpr hab
        have ⟨hR1, hno1⟩ := hostReads_snoc_reclaimed hR hnm hcs ht_h hne hno_obl
        set c1 := extendLast c (.entry (.reclaimed t))
        set c2 := extendLast c1 (closeEv t .abort)
        have hcs1 : csSnoc cs nm pre c (.entry (.reclaimed t)) nm = pre ++ [c1] := by
          unfold csSnoc; simp [c1]
        have hnm1 : nm ∈ names (toHostLog l ++ [HostEv.conn nm (reclaimTag t)]) := by
          rw [names_append]; exact List.mem_append_left _ hnm
        have ht_h1 : ∀ e ∈ toHostLog l ++ [HostEv.conn nm (reclaimTag t)], ∀ ta, e.time = some ta → ta ≤ t := by
          intro e he ta hta
          rcases List.mem_append.mp he with h1 | h2
          · exact ht_h e h1 ta hta
          · simp only [List.mem_singleton] at h2; subst h2
            simp [HostEv.time, reclaimTag, Ev.time, Entry.time] at hta; omega
        have hent1 : entries c1.log = entries c.log ++ [.reclaimed t] := by
          unfold Conn.log c1 extendLast; simp [← List.append_assoc, entries_append, entries]
        have hproto1 : c1.proto = c.proto := by
          unfold Conn.proto; rw [hent1, proj_snoc_reclaimed]
        have hRec1 := hR1.1 nm hnm1
        rw [hcs1] at hRec1
        obtain ⟨net1, hnet1, hown1, htr1⟩ := hRec1.2.2.2.2.2.2.2.2 c1 (by simp)
        have hnet1_eq : net1 = net := Option.some.inj (hnet1.symm.trans hnet)
        subst net1
        have ht_tr1 : ∀ x ∈ entries c1.log, x.time ≤ t :=
          entries_time_le_of_hostReads hR1 ht_h1 hnm1 c1 (by rw [hcs1]; simp)
        have hval2 : ValidTraceUntimed cfgOf secret net tolPpm c1.agreed (c1.proto ++ [.closed t .abort]) :=
          validTraceUntimed_snoc_closed net c1.agreed c1.proto t .abort htr1.2.2.2.2.1
            (entry_time_le_of_proj ht_tr1) (by rw [hproto1]; exact hne)
            (by rw [hproto1]; exact hnrst) (fun _ => rfl)
            (fun h1 h2 => False.elim (hla ⟨by rwa [hproto1] at h1, by rwa [hproto1] at h2⟩))
            (fun h1 h2 => False.elim (htw ⟨by rwa [hproto1] at h1, by rwa [hproto1] at h2⟩))
            (fun h => by rw [hproto1, show c1.agreed = c.agreed from rfl, hno_ab] at h; cases h)
        have hstep2 := endpointTraceUntimed_and_noPending_snoc_reclaim_or_abort cfgOf secret net tolPpm cfg
          c1.agreed (entries c1.log) c1.start.isReopened t (.wire (.closed t .abort)) (Or.inr rfl)
          htr1 hno1 ht_tr1 (by rw [proj_snoc_closed]; exact hval2)
          (fun _ => ⟨(entries c.log).length, by rw [hent1]; simp, by rw [hent1]; simp,
            fun i t0 ie hgt hi => by
              have := (List.getElem?_eq_some_iff.mp hi).1; rw [hent1] at this; simp at this; omega⟩)
        have hent2 : entries c2.log = entries c1.log ++ [.wire (.closed t .abort)] := by
          unfold Conn.log c2 extendLast closeEv; simp [← List.append_assoc, entries_append, entries]
        have hproto2 : c2.proto = c.proto ++ [.closed t .abort] := by
          rw [proto_extend c1 t .abort, hproto1]
        have hok2 : c2.Ok cfgOf secret tolPpm cfg := by
          refine ⟨net, hnet, fun ev hev => ?_, ?_⟩
          · simp only [c2, extendLast, List.mem_append, List.mem_singleton] at hev
            rcases hev with h1 | rfl; exact hown1 ev h1; trivial
          · rw [hent2]; exact hstep2.1
        have hre2 : IncReopens cfgOf secret tolPpm (pre ++ [c2]) := by
          apply incReopens_extendLast (show network c1.pair = some net from hnet) hRec1.2.1 hRec1.2.2.1 hRec1.2.2.2.1
          · rw [hproto2, ← hproto1]; exact hval2
          · rw [hproto2, hproto1, sndState_snoc_closed]
          · intro z hz; rw [hproto2] at hz; simp at hz
          · intro t0 ht0; rw [hproto2] at ht0; simp at ht0
          · intro r hr last hlast ev hev
            simp only [closeEv, proj_entries_closed, List.mem_singleton] at hev; subst hev
            exact Uniq.proto_event_time_le hR1 ht_h1 hnm1 (by rw [hcs1]; exact List.mem_append_left _ hr)
              (List.mem_of_getLast? hlast)
        have hR2 := hostReads_close hR1 hnm1 hcs1 (by decide) (by simp) ht_h1 hok2 hre2
        let ext : List (CallsEv Msg) :=
          [.host (.conn nm (reclaimTag t)), .host (.conn nm (closeTag t .abort))]
        have hhost_ext : toHostLog (l ++ ext) =
            (toHostLog l ++ [HostEv.conn nm (reclaimTag t)]) ++ [HostEv.conn nm (closeTag t .abort)] := by
          rw [toHostLog_append]; simp [ext, toHostLog, List.append_assoc]
        have hcs2_eq : csSnoc (csSnoc cs nm pre c (.entry (.reclaimed t))) nm pre c1 (closeEv t .abort) =
            fun n => if n = nm then pre ++ [c2] else cs n := by
          funext n; unfold csSnoc; by_cases hn : n = nm <;> simp [hn, c2]
        have ⟨hack2, hfinAck2⟩ := ackDeadlinesOkCalls_and_finishedAck_snoc_closed (cause := .abort) hack hno_missed
        refine ⟨ext, c2, ?_, by rw [hhost_ext, ← hcs2_eq]; exact hR2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro e he
          simp only [ext, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · exact ⟨⟨by simp [HostCalls.form, CallsEv.below, HostEv.below, Tagged.below, reclaimTag, TcpProtoSpec.Ev.below],
              by simp [HostCalls.form, CallsEv.above, HostEv.above, Tagged.above, reclaimTag, TcpProtoSpec.Ev.above]⟩,
              by simp [CallsEv.time, HostEv.time, reclaimTag, TcpProtoSpec.Ev.time, Entry.time]⟩
          · exact ⟨⟨by simp [HostCalls.form, CallsEv.below, HostEv.below, Tagged.below, closeTag, closeEv, TcpProtoSpec.Ev.below],
              by simp [HostCalls.form, CallsEv.above, HostEv.above, Tagged.above, closeTag, closeEv, TcpProtoSpec.Ev.above]⟩,
              by simp [CallsEv.time, HostEv.time, closeTag, closeEv, TcpProtoSpec.Ev.time, Entry.time, Event.time]⟩
        · unfold owedState at how ⊢; rw [owedFrom_append, how]; simp [ext, owedFrom, HostCalls.owedStep, noDeferredReply, Option.bind_some]
        · unfold pendingReports at hpr ⊢; rw [pendingReportsFrom_append, hpr]; simp [ext, pendingReportsFrom, reportsStep, Option.bind_some]
        · exact nonDecreasing_append_const (cfgOf := cfgOf) (secret := secret) (tolPpm := tolPpm) (cfg := cfg)
            hnd ht_l (fun e he => by
              simp only [ext, List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl
              · simp [CallsEv.time, HostEv.time, reclaimTag, TcpProtoSpec.Ev.time, Entry.time]
              · simp [CallsEv.time, HostEv.time, closeTag, closeEv, TcpProtoSpec.Ev.time, Entry.time, Event.time])
        · intro e he ta hta
          rw [hhost_ext] at he
          rcases List.mem_append.mp he with h1 | h2
          · exact ht_h1 e h1 ta hta
          · simp only [List.mem_singleton] at h2; subst h2
            simp [HostEv.time, closeTag, closeEv, TcpProtoSpec.Ev.time, Entry.time, Event.time] at hta; omega
        · exact hlatest_app ext (fun e he => by
            simp only [ext, List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl
            · simp [CallsEv.time, HostEv.time, reclaimTag, TcpProtoSpec.Ev.time, Entry.time]
            · simp [CallsEv.time, HostEv.time, closeTag, closeEv, TcpProtoSpec.Ev.time, Entry.time, Event.time])
        · intro n
          rw [hhost_ext, names_append, names_append]
          simp only [List.mem_append, names, List.mem_singleton]
          exact ⟨fun h => by rcases h with (h | rfl) | rfl; exact h; exact hnm; exact hnm,
            fun h => Or.inl (Or.inl h)⟩
        · rw [hproto2]; exact ackDeadlinesOkCalls_append_right hack2
        · exact hmk_fin (l ++ ext) c2 hnet (by rw [hent2]; exact hstep2.1)
            (by rw [hproto2]; exact ackDeadlinesOkCalls_append_right hack2)
            (by rw [hproto2]; exact finishedAckOkCalls_append_right hfinAck2)
            (by rw [hent2]; exact hstep2.2) ⟨t, .abort, Or.inl hproto2⟩

/-- Helper: `IncLive P (pre ++ [c])` when `P c` holds and every `d ∈ pre` satisfies `P d`. -/
theorem incLive_append_singleton {P : Inc Msg → Prop} {pre : List (Inc Msg)} {c : Inc Msg}
    (hpre : ∀ d ∈ pre, P d) (hc : P c) :
    IncLive P (pre ++ [c]) := by
  induction pre with
  | nil => exact ⟨fun _ => hc, trivial⟩
  | cons a rest ih =>
    exact ⟨fun _ => hpre a List.mem_cons_self, ih (fun d hd => hpre d (List.mem_cons_of_mem _ hd))⟩

theorem incLive_of_forall {P : Inc Msg → Prop} {xs : List (Inc Msg)} (h : ∀ c ∈ xs, P c) :
    IncLive P xs := by
  induction xs with
  | nil => trivial
  | cons a rest ih => exact ⟨fun _ => h a List.mem_cons_self, ih (fun c hc => h c (List.mem_cons_of_mem _ hc))⟩

theorem incLive_mono {P Q : Inc Msg → Prop} (himp : ∀ c, P c → Q c) {xs : List (Inc Msg)}
    (h : IncLive P xs) : IncLive Q xs := by
  induction xs with
  | nil => trivial
  | cons a rest ih => exact ⟨fun hns => himp a (h.1 hns), ih h.2⟩

theorem incFinishedCalls_append_right {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {l ext : List (CallsEv Msg)} {nm : Nat} {c : Inc Msg}
    (h : IncFinishedCalls cfgOf secret tolPpm cfg l nm c) :
    IncFinishedCalls cfgOf secret tolPpm cfg (l ++ ext) nm c := by
  obtain ⟨net, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  exact ⟨net, h1, h2, ackDeadlinesOkCalls_append_right h3, h4, h5,
    finishedAckOkCalls_append_right h6, h7, h8, h9, h10, h11, h12⟩

theorem hostChallengeThrottleOk_without_host_limit
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
    {cfg : EndpointConfig} {l : List (CallsEv Msg)}
    (limit : (cfgOf secret).hostChallengeLimit = none) :
    HostChallengeThrottleOk cfgOf secret tolPpm cfg l := by
  intro cs reads i nm tag r more atTag event throttled
  have member := List.mem_of_getElem? atTag
  have inNames : nm ∈ names (toHostLog l) := by
    obtain ⟨pre, post, eq⟩ := List.append_of_mem member
    rw [eq, names_append]
    exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨-, -, -, -, -, own, -, -, correct⟩ := reads.1 nm inNames
  have inEvents : .entry (.received r more) ∈ (subLog nm (toHostLog l)).map Tagged.ev := by
    rw [← event]
    exact List.mem_map_of_mem (subLog_of_mem member)
  rw [own] at inEvents
  obtain ⟨events, inLogs, inEvents⟩ := List.mem_flatten.mp inEvents
  obtain ⟨c, inRecord, rfl⟩ := List.mem_map.mp inLogs
  obtain ⟨net, -, -, trace⟩ := correct c inRecord
  have inEntries : .received r more ∈ entries c.log := by
    obtain ⟨pre, post, ownEq⟩ := List.append_of_mem inEvents
    simp [Conn.log, ownEq, entries_append, entries]
  obtain ⟨k, get⟩ := List.mem_iff_getElem?.mp inEntries
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, challenge, -⟩ := trace
  have impossible := (challenge k r more get).1 throttled
  simp [limit] at impossible

theorem unmatchedIcmpOk_of_recoverable
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
    {cfg : EndpointConfig} {l : List (CallsEv Msg)} {t : Nat}
    (h : (HostCalls.form Msg cfgOf secret tolPpm cfg).Recoverable l t) :
    UnmatchedIcmpOk cfgOf secret tolPpm cfg l := by
  obtain ⟨ext, -, -, -, -, -, -, safe, -⟩ := h
  intro i t e atEvent protocol pair quote reading reads
  have before := (List.getElem?_eq_some_iff.mp atEvent).1
  have history : (l ++ ext).take i = l.take i :=
    List.take_append_of_le_length (Nat.le_of_lt before)
  have finding := safe i t e (by rwa [List.getElem?_append_left before]) protocol pair quote reading
  rw [history] at finding
  exact finding reads

/-- **Master Shared Finisher (`recoverable_of_rel_at`):**
Every `TcpTopRel` state with `s.clock.val ≤ t`, `AckDeadlinesOkCalls` on all incarnations,
`FinishedAckOkCalls` on all closed incarnations, `no_abort_call` on live incarnations,
and no missed `needsAck` deadline by `t` on any active row is `Recoverable l t`! -/
theorem recoverable_of_rel_at
    {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {t : Nat}
    (hClk : ClockInv mem laws config.receive_bytes key s l)
    (hQ : HostQueueInv mem laws s l)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (ht : s.clock.val ≤ t)
    (hack_all : ∀ nm ∈ names (toHostLog l), ∀ c ∈ cs nm,
      AckDeadlinesOkCalls l nm c.agreed c.proto)
    (hfin_closed : ∀ nm ∈ names (toHostLog l), ∀ c ∈ cs nm,
      ¬ ActiveRowOwns mem laws s l nm c → FinishedAckOkCalls l nm c.agreed c.proto)
    (hno_missed : ∀ i row inc, ActiveRowInc mem laws s cs l i row inc →
      ∀ idx r, inc.proto[idx]? = some (.received r) →
        needsAck inc.agreed (inc.proto.take idx) r = true →
        (∃ k tx, idx < k ∧ inc.proto[k]? = some (.sent tx) ∧
          (tx.t < r.t + ackDelayMs ∨ AckDeferredBelow l (slotRecordId i row) r) ∧
          acksRx inc.agreed (inc.proto.take idx) r tx = true) ∨
        t < r.t + ackDelayMs ∨ AckDeferredBelow l (slotRecordId i row) r)
    (icmp : UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig l) :
    (tcpHostForm config.receive_bytes key).Recoverable l t := by
  classical
  -- Step 1: Drain all owed resets and pending reports via `drainAll t ost prs`.
  obtain ⟨ost, host, -⟩ := hQ.owed_match
  obtain ⟨prs, hprs, -⟩ := hQ.pending_reports_match
  let dr := drainAll (Message := Msg) t ost prs
  let l1 := l ++ dr
  have hlat_l : (tcpHostForm config.receive_bytes key).latest l ≤ t := by
    rw [← hClk.clock_eq]; exact ht
  have hhost1 : toHostLog l1 = toHostLog l := by
    simp [l1, dr, toHostLog_append, drainAll_toHostLog]
  have how1 : owedState l1 = some OwedState.empty := by
    unfold owedState at host ⊢
    rw [owedFrom_append, host]
    simp only [Option.bind_some]
    unfold dr drainAll
    rw [owedFrom_append, owedFrom_append, drainReplies_owedFrom]
    simp only [Option.bind_some]
    rw [drainAborts_owedFrom]
    simp only [Option.bind_some]
    exact drainReports_owedFrom t _ prs
  have hpr1 : pendingReports l1 = some [] := by
    unfold pendingReports at hprs ⊢
    rw [pendingReportsFrom_append, hprs]
    simp only [Option.bind_some]
    unfold dr drainAll
    rw [pendingReportsFrom_append, pendingReportsFrom_append, drainReplies_pendingReports]
    simp only [Option.bind_some]
    rw [drainAborts_pendingReports]
    simp only [Option.bind_some]
    exact drainReports_pendingReports t prs
  have hnd1 : NonDecreasing l1 :=
    nonDecreasing_append_const (cfgOf := tcpLocalConfigOf config.receive_bytes) (secret := key)
      (tolPpm := 0) (cfg := tcpEndpointConfig) hClk.non_decreasing hlat_l (drainAll_time t ost prs)
  have hlat1 : (tcpHostForm config.receive_bytes key).latest l1 ≤ t := by
    have hgo : ∀ (xs : List (CallsEv Msg)),
        (∀ e ∈ xs, ∀ ta, e.time = some ta → ta ≤ t) →
        (tcpHostForm config.receive_bytes key).latest xs ≤ t := by
      intro xs
      induction xs with
      | nil => intro _; exact Nat.zero_le _
      | cons a r ih =>
        intro hall
        simp only [Rfc.latest, tcpHostForm, HostCalls.form]
        have hr := ih (fun e he => hall e (List.mem_cons_of_mem _ he))
        cases ha : a.time with
        | none => exact Nat.max_le.mpr ⟨Nat.zero_le _, hr⟩
        | some ta => exact Nat.max_le.mpr ⟨hall a List.mem_cons_self ta ha, hr⟩
    apply hgo l1
    intro e he ta hta
    rcases List.mem_append.mp he with h1 | h2
    · exact Nat.le_trans (latest_ge_of_mem (cfgOf := tcpLocalConfigOf config.receive_bytes)
        (secret := key) (tolPpm := 0) (cfg := tcpEndpointConfig) h1 hta) hlat_l
    · have hte := drainAll_time t ost prs e h2
      rw [hte] at hta; cases hta; exact Nat.le_refl _
  have hth1 : ∀ e ∈ toHostLog l1, ∀ ta, e.time = some ta → ta ≤ t := by
    rw [hhost1]
    intro e he ta hta
    exact Nat.le_trans (hClk.host_time_le e he ta hta) ht
  -- Step 2: Collect the finite Nodup list of active record IDs `liveNms` from slots `0 .. n-1`.
  obtain ⟨n, hcount, -⟩ := hRows.count_ok
  let liveNms : List Nat :=
    ((List.range n.val).filterMap fun k =>
      if hk : k < n.val then
        let i : Usize := UScalar.ofNatCore k (by scalar_tac)
        if h : ∃ row, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i = ok (some row) ∧
            row.state ≠ .Closed then
          some (slotRecordId i (Classical.choose h))
        else none
      else none).dedup
  have hlive_nodup : liveNms.Nodup := List.nodup_dedup _
  have hlive_iff : ∀ nm, nm ∈ liveNms ↔
      ∃ i row inc, ActiveRowInc mem laws s cs l i row inc ∧ slotRecordId i row = nm := by
    intro nm
    simp only [liveNms, List.mem_dedup, List.mem_filterMap, List.mem_range]
    constructor
    · rintro ⟨k, hk, hfm⟩
      simp only [hk, ↓reduceDIte] at hfm
      set i : Usize := UScalar.ofNatCore k (by scalar_tac)
      split at hfm
      · rename_i hex
        simp only [Option.some.injEq] at hfm
        set row := Classical.choose hex
        have ⟨hrow, hne_cl⟩ := Classical.choose_spec hex
        have hslot : SlotSome mem s i row := ⟨n, hcount, hk, hrow⟩
        have hwf := hRows.slot_wf i row hslot
        have hex_inc : ∃ inc, (cs (slotRecordId i row)).getLast? = some inc ∧
            RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc := by
          cases hst : row.state with
          | Closed => exact absurd hst hne_cl
          | Listen =>
            obtain ⟨inc, hgl, hm, -⟩ := (hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hst).2
            exact ⟨inc, hgl, hm⟩
          | _ =>
            have h4 : HasFourTuple row.state := by simp [HasFourTuple, hst]
            obtain ⟨inc, hgl, hm, -⟩ := (hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h4).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
            exact ⟨inc, hgl, hm⟩
        obtain ⟨inc, hgl, hm⟩ := hex_inc
        exact ⟨i, row, inc, ⟨hslot, hne_cl, hgl, hm⟩, hfm⟩
      · cases hfm
    · rintro ⟨i, row, inc, ⟨⟨n', hcount', hilt, hrow⟩, hne_cl, -, -⟩, rfl⟩
      have hneq : n' = n := TcpLayerScoreboard.ok_inj (hcount'.symm.trans hcount)
      subst n'
      refine ⟨i.val, hilt, ?_⟩
      simp only [hilt, ↓reduceDIte]
      have hieq : (UScalar.ofNatCore i.val (by scalar_tac) : Usize) = i := by
        cases i; rfl
      have hex : ∃ r0, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows
          (UScalar.ofNatCore i.val (by scalar_tac)) = ok (some r0) ∧ r0.state ≠ .Closed :=
        ⟨row, by rw [hieq]; exact hrow, hne_cl⟩
      simp only [hex, ↓reduceDIte]
      have hrow_eq : Classical.choose hex = row := by
        have h1 := (Classical.choose_spec hex).1
        have h2 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows
            (UScalar.ofNatCore i.val (by scalar_tac)) = ok (some row) := by
          rw [hieq]; exact hrow
        exact Option.some.inj (TcpLayerScoreboard.ok_inj (h1.symm.trans h2))
      rw [hrow_eq, hieq]
  -- Helper: any closed incarnation `c ∈ cs nm` (not owned by any active row) already satisfies `IncFinishedCalls`!
  have hclosed_fin : ∀ (l' : List (CallsEv Msg)) (nm : Nat), nm ∈ names (toHostLog l) →
      ∀ c ∈ cs nm, ¬ ActiveRowOwns mem laws s l nm c →
      (∀ c' ∈ cs nm, AckDeadlinesOkCalls l' nm c'.agreed c'.proto) →
      (∀ r, AckDeferredBelow l nm r → AckDeferredBelow l' nm r) →
      IncFinishedCalls (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig l' nm c := by
    intro l' nm hnm c hc hna hack' hdef_mono
    have hcl := hRows.closed_inc_ended nm hnm c hc hna
    obtain ⟨net, hnet, htr_c, how_c, hpab_c, htw_c, hno_c, hcl_c, hab_c, hret_c, hact_c⟩ := hcl.2.1
    have hfinAck : FinishedAckOkCalls l' nm c.agreed c.proto := by
      have h0 := hfin_closed nm hnm c hc hna
      intro i r hi hneeds
      rcases h0 i r hi hneeds with ⟨k, tx, hik, hk, htime, hacks⟩ | ⟨k, e, hik, hk, htime, hend⟩
      · exact Or.inl ⟨k, tx, hik, hk, htime.imp id (hdef_mono r), hacks⟩
      · exact Or.inr ⟨k, e, hik, hk, htime.imp id (hdef_mono r), hend⟩
    exact ⟨net, hnet, htr_c, hack' c hc, how_c, hpab_c, hfinAck, htw_c, hno_c, hcl_c, hab_c, hret_c, hact_c⟩
  -- Step 3: Induct over `todo ⊆ liveNms` (with `todo.Nodup`), finishing each active record in turn!
  have hstep_all : ∀ (todo done : List Nat), todo.Nodup →
      (∀ nm ∈ todo, nm ∈ liveNms) →
      (∀ nm ∈ done, nm ∈ liveNms) →
      (∀ nm, nm ∈ todo → nm ∉ done) →
      ∀ (l_cur : List (CallsEv Msg)) (cs_cur : Nat → List (Inc Msg)),
        (∀ nm r, AckDeferredBelow l nm r → AckDeferredBelow l_cur nm r) →
        HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l_cur) cs_cur →
        owedState l_cur = some OwedState.empty →
        pendingReports l_cur = some [] →
        NonDecreasing l_cur →
        (∀ e ∈ toHostLog l_cur, ∀ ta, e.time = some ta → ta ≤ t) →
        (tcpHostForm config.receive_bytes key).latest l_cur ≤ t →
        (∀ n, n ∈ names (toHostLog l_cur) ↔ n ∈ names (toHostLog l)) →
        (∀ n, n ∉ done → cs_cur n = cs n) →
        (∀ n ∈ done, (∀ c ∈ cs_cur n, AckDeadlinesOkCalls l_cur n c.agreed c.proto) ∧
          IncLive (IncFinishedCalls (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig l_cur n) (cs_cur n)) →
        ∃ (ext : List (CallsEv Msg)) (cs_fin : Nat → List (Inc Msg)),
          (∀ e ∈ ext, (tcpHostForm config.receive_bytes key).Own e ∧ e.time = some t) ∧
          HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l_cur ++ ext)) cs_fin ∧
          owedState (l_cur ++ ext) = some OwedState.empty ∧
          pendingReports (l_cur ++ ext) = some [] ∧
          NonDecreasing (l_cur ++ ext) ∧
          (∀ n, n ∈ names (toHostLog (l_cur ++ ext)) ↔ n ∈ names (toHostLog l)) ∧
          (∀ n, n ∉ (todo ++ done) → cs_fin n = cs n) ∧
          (∀ n ∈ (todo ++ done),
            (∀ c ∈ cs_fin n, AckDeadlinesOkCalls (l_cur ++ ext) n c.agreed c.proto) ∧
            IncLive (IncFinishedCalls (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (l_cur ++ ext) n) (cs_fin n)) ∧
          (∀ nm r, AckDeferredBelow l nm r → AckDeferredBelow (l_cur ++ ext) nm r) := by
    intro todo
    induction todo with
    | nil =>
      intro done _ _ _ _ l_cur cs_cur hdef hR_c how_c hpr_c hnd_c hth_c hlat_c hnames_c hsame_c hdone_c
      exact ⟨[], cs_cur, fun _ h => (by cases h), by simpa using hR_c, by simpa using how_c,
        by simpa using hpr_c, by simpa using hnd_c, by simpa using hnames_c, hsame_c,
        by simpa using hdone_c, fun nm r hr => by simpa using hdef nm r hr⟩
    | cons nm rest ih =>
      intro done hnd_td hsub_td hsub_dn hdisj l_cur cs_cur hdef hR_c how_c hpr_c hnd_c hth_c hlat_c
        hnames_c hsame_c hdone_c
      have hnm_live : nm ∈ liveNms := hsub_td nm List.mem_cons_self
      obtain ⟨i, row, inc, hact_i, hnm_eq⟩ := (hlive_iff nm).mp hnm_live
      have hnm_not_done : nm ∉ done := hdisj nm List.mem_cons_self
      have hcs_nm_eq : cs_cur nm = cs nm := hsame_c nm hnm_not_done
      have hgl : (cs nm).getLast? = some inc := by rw [← hnm_eq]; exact hact_i.2.2.1
      have hcs_ne : cs nm ≠ [] := by intro h0; rw [h0] at hgl; cases hgl
      obtain ⟨pre, last, hsplit⟩ := (List.eq_nil_or_concat (cs nm)).resolve_left hcs_ne
      rw [List.concat_eq_append] at hsplit
      have hlast_eq : last = inc := by
        have : (cs nm).getLast? = some last := by rw [hsplit]; simp
        rw [hgl] at this; exact Option.some.inj this.symm
      subst last
      have hcs_cur_split : cs_cur nm = pre ++ [inc] := hcs_nm_eq.trans hsplit
      have hm_i : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc := by
        rw [← hnm_eq]; exact hact_i.2.2.2
      have hnm_in_cur : nm ∈ names (toHostLog l_cur) := (hnames_c nm).mpr hm_i.in_names
      have hack_nm : AckDeadlinesOkCalls l_cur nm inc.agreed inc.proto := by
        have h0 := hack_all nm hm_i.in_names inc (by rw [hsplit]; simp)
        intro idx j r hij hi hna hge
        rcases h0 idx j r hij hi hna hge with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (hdef nm r h2)
      have hno_missed_nm : ∀ idx r, inc.proto[idx]? = some (.received r) →
          needsAck inc.agreed (inc.proto.take idx) r = true →
          (∃ k tx, idx < k ∧ inc.proto[k]? = some (.sent tx) ∧
            (tx.t < r.t + ackDelayMs ∨ AckDeferredBelow l_cur nm r) ∧
            acksRx inc.agreed (inc.proto.take idx) r tx = true) ∨
          t < r.t + ackDelayMs ∨ AckDeferredBelow l_cur nm r := by
        intro idx r hi hna
        have h0 := hno_missed i row inc hact_i idx r hi hna
        rw [hnm_eq] at h0
        rcases h0 with ⟨k, tx, hik, hk, htime, hacks⟩ | hlt | hdb
        · exact Or.inl ⟨k, tx, hik, hk, htime.imp id (hdef nm r), hacks⟩
        · exact Or.inr (Or.inl hlt)
        · exact Or.inr (Or.inr (hdef nm r hdb))
      obtain ⟨ext1, c', hext1_own, hR1, how1', hpr1', hnd1', hth1', hlat1', hnames1', hack_c', hfin_c'⟩ :=
        finish_one_live_record hR_c how_c hpr_c hnd_c hlat_c hth_c hnm_in_cur hcs_cur_split
          hm_i.not_ended hm_i.not_awaiting_rst hm_i.not_pending_abort hm_i.no_owed_rst
          hm_i.no_pending_obl hm_i.no_abort_call hack_nm hno_missed_nm
      let cs_next : Nat → List (Inc Msg) := fun n => if n = nm then pre ++ [c'] else cs_cur n
      have hdef1 : ∀ nm0 r, AckDeferredBelow l nm0 r → AckDeferredBelow (l_cur ++ ext1) nm0 r :=
        fun nm0 r hr => ackDeferredBelow_append_right (hdef nm0 r hr)
      have hpre_closed : ∀ d ∈ pre, ¬ ActiveRowOwns mem laws s l nm d := by
        intro d hd hown_d
        obtain ⟨_, _, _, _, _, hm'⟩ := hown_d
        have hRec_nm := hR.1 nm hm_i.in_names
        rw [hsplit] at hRec_nm
        have hd_ended : ended d.proto = true := by
          have hgo_end : ∀ (b? : Option (Conn Msg)) (xs : List (Conn Msg)) (z : Conn Msg),
              Linked b? (xs ++ [z]) → ∀ u ∈ xs, ended u.proto = true := by
            intro b? xs z
            induction xs generalizing b? with
            | nil => intro _ _ h; cases h
            | cons a r ih_e =>
              intro hLk u hu
              rcases List.mem_cons.mp hu with rfl | hur
              · cases r with
                | nil => exact hLk.1.1
                | cons _ _ => exact hLk.1.1
              · cases r with
                | nil => cases hur
                | cons _ _ => exact ih_e (some a) hLk.2 u hur
          have hLk := hRec_nm.2.1
          rw [List.map_append] at hLk
          exact hgo_end none (pre.map Inc.toConn) inc.toConn hLk d.toConn (List.mem_map.mpr ⟨d, hd, rfl⟩)
        rw [hm'.not_ended] at hd_ended; cases hd_ended
      have hdone_next : ∀ n ∈ (nm :: done),
          (∀ c0 ∈ cs_next n, AckDeadlinesOkCalls (l_cur ++ ext1) n c0.agreed c0.proto) ∧
          IncLive (IncFinishedCalls (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (l_cur ++ ext1) n)
            (cs_next n) := by
        intro n hn
        rcases List.mem_cons.mp hn with hne_eq | hndn
        · subst n
          simp only [cs_next, ↓reduceIte]
          have hpre_ack : ∀ d ∈ pre, AckDeadlinesOkCalls (l_cur ++ ext1) nm d.agreed d.proto := by
            intro d hd
            have h0 := hack_all nm hm_i.in_names d (by rw [hsplit]; exact List.mem_append_left _ hd)
            intro idx j r hij hi hna hge
            rcases h0 idx j r hij hi hna hge with h1 | h2
            · exact Or.inl h1
            · exact Or.inr (hdef1 nm r h2)
          refine ⟨fun c0 hc0 => ?_, incLive_append_singleton ?_ hfin_c'⟩
          · rcases List.mem_append.mp hc0 with h1 | h2
            · exact hpre_ack c0 h1
            · simp only [List.mem_singleton] at h2; subst h2; exact hack_c'
          · intro d hd
            have hd_in : d ∈ cs nm := by rw [hsplit]; exact List.mem_append_left _ hd
            exact hclosed_fin (l_cur ++ ext1) nm hm_i.in_names d hd_in (hpre_closed d hd)
              (fun c0 hc0 => by
                have h0 := hack_all nm hm_i.in_names c0 hc0
                intro idx j r hij hi hna hge
                rcases h0 idx j r hij hi hna hge with h1 | h2
                · exact Or.inl h1
                · exact Or.inr (hdef1 nm r h2))
              (hdef1 nm)
        · have hne_nm : n ≠ nm := fun heq => by subst heq; exact hnm_not_done hndn
          simp only [cs_next, hne_nm, ↓reduceIte]
          obtain ⟨h1, h2⟩ := hdone_c n hndn
          exact ⟨fun c0 hc0 => ackDeadlinesOkCalls_append_right (h1 c0 hc0),
            incLive_mono (fun c0 => incFinishedCalls_append_right) h2⟩
      have hnd_rest : rest.Nodup := (List.nodup_cons.mp hnd_td).2
      have hnm_not_rest : nm ∉ rest := (List.nodup_cons.mp hnd_td).1
      obtain ⟨ext2, cs_fin, hext2_own, hR2, how2, hpr2, hnd2, hnames2, hsame2, hdone2, hdef2⟩ :=
        ih (nm :: done) hnd_rest (fun x hx => hsub_td x (List.mem_cons_of_mem _ hx))
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | h; exact hnm_live; exact hsub_dn x h)
          (fun x hx hmem => by
            rcases List.mem_cons.mp hmem with rfl | h
            · exact hnm_not_rest hx
            · exact hdisj x (List.mem_cons_of_mem _ hx) h)
          (l_cur ++ ext1) cs_next hdef1 hR1 how1' hpr1' hnd1' hth1' hlat1'
          (fun n => (hnames1' n).trans (hnames_c n))
          (fun n hn => by
            have hne1 : n ≠ nm := fun h => hn (by subst h; exact List.mem_cons_self)
            have hnd1 : n ∉ done := fun h => hn (List.mem_cons_of_mem _ h)
            simp only [cs_next, hne1, ↓reduceIte]
            exact hsame_c n hnd1)
          hdone_next
      have heq_l : (l_cur ++ ext1) ++ ext2 = l_cur ++ (ext1 ++ ext2) := List.append_assoc _ _ _
      rw [heq_l] at hR2 how2 hpr2 hnd2 hnames2 hdone2 hdef2
      refine ⟨ext1 ++ ext2, cs_fin, fun e he => ?_, hR2, how2, hpr2, hnd2, hnames2, ?_, ?_, hdef2⟩
      · rcases List.mem_append.mp he with h1 | h2
        · exact hext1_own e h1
        · exact hext2_own e h2
      · intro n hn
        apply hsame2 n
        intro hm; apply hn
        simp only [List.mem_append, List.mem_cons] at hm ⊢
        rcases hm with h | rfl | h
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr h
      · intro n hn
        apply hdone2 n
        simp only [List.mem_append, List.mem_cons] at hn ⊢
        rcases hn with (rfl | h) | h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
  -- Invoke `hstep_all` on `todo = liveNms, done = []`!
  obtain ⟨ext_live, cs_fin, hext_own, hR_fin, how_fin, hpr_fin, hnd_fin, hnames_fin, hsame_fin, hdone_fin, hdef_fin⟩ :=
    hstep_all liveNms [] hlive_nodup (fun _ h => h) (fun _ h => by cases h) (fun _ _ h => by cases h)
      l1 cs (fun nm r hr => ackDeferredBelow_append_right hr) (by rw [hhost1]; exact hR)
      how1 hpr1 hnd1 hth1 hlat1 (fun n => by rw [hhost1]) (fun _ _ => rfl) (fun _ h => by cases h)
  -- Combine `dr ++ ext_live`!
  refine ⟨dr ++ ext_live, ?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with h1 | h2
    · exact drainAll_own t ost prs e h1
    · exact (hext_own e h2).1
  · intro e he ta hta
    change e.time = some ta at hta
    rcases List.mem_append.mp he with h1 | h2
    · rw [drainAll_time t ost prs e h1] at hta; cases hta; exact Nat.le_refl _
    · rw [(hext_own e h2).2] at hta; cases hta; exact Nat.le_refl _
  · have hle_eq : l ++ (dr ++ ext_live) = l1 ++ ext_live := (List.append_assoc l dr ext_live).symm
    rw [hle_eq]
    have safe : UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (l ++ (dr ++ ext_live)) := by
      apply unmatchedIcmpOk_append icmp
      intro e mem when feedback eq
      have owned : (tcpHostForm config.receive_bytes key).Own e := by
        rcases List.mem_append.mp mem with drained | generated
        · exact drainAll_own t ost prs e drained
        · exact (hext_own e generated).1
      subst e
      cases owned.1
    refine ⟨⟨cs_fin, hR_fin, ?_, ?_⟩, how_fin, hpr_fin, hnd_fin,
      by rwa [← hle_eq], hostChallengeThrottleOk_without_host_limit rfl⟩
    · intro nm hnm c hc
      by_cases hlv : nm ∈ liveNms
      · exact (hdone_fin nm (by simp [hlv])).1 c hc
      · have hsame : cs_fin nm = cs nm := hsame_fin nm (by simp [hlv])
        rw [hsame] at hc
        have h0 := hack_all nm ((hnames_fin nm).mp hnm) c hc
        intro idx j r hij hi hna hge
        rcases h0 idx j r hij hi hna hge with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (hdef_fin nm r h2)
    · intro nm hnm
      by_cases hlv : nm ∈ liveNms
      · exact (hdone_fin nm (by simp [hlv])).2
      · have hsame : cs_fin nm = cs nm := hsame_fin nm (by simp [hlv])
        rw [hsame]
        apply incLive_of_forall
        intro c hc
        have hna : ¬ ActiveRowOwns mem laws s l nm c := by
          rintro ⟨i, row, hslot, hne, hnm_eq, hm⟩
          apply hlv
          rw [hlive_iff]
          have hwf := hRows.slot_wf i row hslot
          have hex_inc : ∃ inc, (cs (slotRecordId i row)).getLast? = some inc ∧
              RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc := by
            cases hst : row.state with
            | Closed => exact absurd hst hne
            | Listen =>
              obtain ⟨inc, hgl, hm', -⟩ := (hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hst).2
              exact ⟨inc, hgl, hm'⟩
            | _ =>
              have h4 : HasFourTuple row.state := by simp [HasFourTuple, hst]
              obtain ⟨inc, hgl, hm', -⟩ := (hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h4).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
              exact ⟨inc, hgl, hm'⟩
          obtain ⟨inc, hgl, hm'⟩ := hex_inc
          exact ⟨i, row, inc, ⟨hslot, hne, hgl, hm'⟩, hnm_eq⟩
        exact hclosed_fin (l1 ++ ext_live) nm ((hnames_fin nm).mp hnm) c hc hna
          (fun c0 hc0 => by
            have h0 := hack_all nm ((hnames_fin nm).mp hnm) c0 hc0
            intro idx j r hij hi hna0 hge
            rcases h0 idx j r hij hi hna0 hge with h1 | h2
            · exact Or.inl h1
            · exact Or.inr (hdef_fin nm r h2))
          (hdef_fin nm)

end FinishRecords

/-! ## `RfcFormTcpUniq`-powered `OnTime` & `Recoverable` step lemmas for Phases 1–4 -/

section OnTimeHelpers

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopHandshakeUserTrace TcpLayerTopHandshakeReclaim

/-- Monotonicity of `Recoverable` in the lower time bound: `t₁ ≤ t₂ → Recoverable l t₂ → Recoverable l t₁`. -/
theorem recoverable_mono_le {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {l : List (CallsEv Msg)} {t₁ t₂ : Nat} (hle : t₁ ≤ t₂)
    (hrec : (HostCalls.form Msg cfgOf secret tolPpm cfg).Recoverable l t₂) :
    (HostCalls.form Msg cfgOf secret tolPpm cfg).Recoverable l t₁ := by
  obtain ⟨ext, hown, hfrom, hfin⟩ := hrec
  exact ⟨ext, hown, fun e he ta hta => Nat.le_trans hle (hfrom e he ta hta), hfin⟩

/-- Extract `AckDeadlinesOkCalls`, closed `FinishedAckOkCalls`, and live `needsAck` deadlines
directly from `TcpTopRel` + `Recoverable l t` via `RfcFormTcpUniq`! -/
theorem ackDeadlines_and_live_of_rel_recoverable
    {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {t : Nat}
    (hClk : ClockInv mem laws config.receive_bytes key s l)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (ht : s.clock.val ≤ t)
    (hrec : (tcpHostForm config.receive_bytes key).Recoverable l t) :
    (∀ nm ∈ names (toHostLog l), ∀ c ∈ cs nm, AckDeadlinesOkCalls l nm c.agreed c.proto) ∧
    (∀ nm ∈ names (toHostLog l), ∀ c ∈ cs nm, ¬ ActiveRowOwns mem laws s l nm c →
      FinishedAckOkCalls l nm c.agreed c.proto) ∧
    (∀ i row inc, ActiveRowInc mem laws s cs l i row inc →
      ∀ idx r, inc.proto[idx]? = some (.received r) →
        needsAck inc.agreed (inc.proto.take idx) r = true →
        (∃ k tx, idx < k ∧ inc.proto[k]? = some (.sent tx) ∧
          (tx.t < r.t + ackDelayMs ∨ AckDeferredBelow l (slotRecordId i row) r) ∧
          acksRx inc.agreed (inc.proto.take idx) r tx = true) ∨
        t < r.t + ackDelayMs ∨ AckDeferredBelow l (slotRecordId i row) r) := by
  have ht_h : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ t :=
    fun e he ta hta => Nat.le_trans (hClk.host_time_le e he ta hta) ht
  have hrec_lat : (tcpHostForm config.receive_bytes key).Recoverable l
      ((tcpHostForm config.receive_bytes key).latest l) :=
    recoverable_mono_le (by rw [← hClk.clock_eq]; exact ht) hrec
  refine ⟨?_, ?_, ?_⟩
  · intro nm hnm c hc
    exact Uniq.ackDeadlinesOkCalls_of_recoverable hR ht_h hrec hnm
      (hRows.reopen_no_syn_data nm hnm) (hRows.listen_start_clean nm hnm) hc (hRows.all_syns_ws nm hnm c hc)
  · intro nm hnm c hc hna
    exact ((hRows.closed_inc_ended nm hnm c hc hna).2.2 hrec_lat).2
  · intro i row inc hact
    exact Uniq.unacked_needsAck_deadline_of_recoverable hR ht_h hrec hact.2.2.2.in_names
      (hRows.reopen_no_syn_data _ hact.2.2.2.in_names) (hRows.listen_start_clean _ hact.2.2.2.in_names)
      hact.2.2.1 hact.2.2.2.not_ended
      (hRows.all_syns_ws _ hact.2.2.2.in_names inc (List.mem_of_getLast? hact.2.2.1))

/-- **1-line `OnTime` discharger when `toHostLog (l ++ es) = toHostLog l` with the same `cs`**
(covers `clockTick`, `pullReport`, `sendReply`, `unsentReply`, `deferred`, `hostRefused`,
`localSetting`, `upperRefusal`, `flushAbort`, etc.)! -/
theorem onTime_of_rel_same_host
    {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {t : Nat}
    (hClk : ClockInv mem laws config.receive_bytes key s l)
    (hClk' : ClockInv mem laws config.receive_bytes key s' (l ++ es))
    (hQ' : HostQueueInv mem laws s' (l ++ es))
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hRows' : RowsInv mem laws config key s' cs (l ++ es))
    (hsame_host : toHostLog (l ++ es) = toHostLog l)
    (ht : s.clock.val ≤ t) (ht' : s'.clock.val ≤ t)
    (icmp : UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (l ++ es)) :
    OnTime (tcpHostForm config.receive_bytes key) l es t t := by
  intro hrec
  obtain ⟨hack_l, hfin_l, _⟩ := ackDeadlines_and_live_of_rel_recoverable hClk hR hRows ht hrec
  have ht_h : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ t :=
    fun e he ta hta => Nat.le_trans (hClk.host_time_le e he ta hta) ht
  have hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ es)) cs := by rwa [hsame_host]
  have hack_all : ∀ nm ∈ names (toHostLog (l ++ es)), ∀ c ∈ cs nm,
      AckDeadlinesOkCalls (l ++ es) nm c.agreed c.proto := by
    intro nm hnm c hc
    rw [hsame_host] at hnm
    exact ackDeadlinesOkCalls_append_right (hack_l nm hnm c hc)
  have hfin_closed : ∀ nm ∈ names (toHostLog (l ++ es)), ∀ c ∈ cs nm,
      ¬ ActiveRowOwns mem laws s' (l ++ es) nm c →
      FinishedAckOkCalls (l ++ es) nm c.agreed c.proto := by
    intro nm hnm c hc hna'
    have hend_c : ended c.proto = true := (hRows'.closed_inc_ended nm hnm c hc hna').1
    have hna : ¬ ActiveRowOwns mem laws s l nm c := by
      rintro ⟨_, _, _, _, _, hm⟩
      rw [hm.not_ended] at hend_c; cases hend_c
    rw [hsame_host] at hnm
    exact finishedAckOkCalls_append_right (hfin_l nm hnm c hc hna)
  have hno_missed : ∀ i row inc, ActiveRowInc mem laws s' cs (l ++ es) i row inc →
      ∀ idx r, inc.proto[idx]? = some (.received r) →
        needsAck inc.agreed (inc.proto.take idx) r = true →
        (∃ k tx, idx < k ∧ inc.proto[k]? = some (.sent tx) ∧
          (tx.t < r.t + ackDelayMs ∨ AckDeferredBelow (l ++ es) (slotRecordId i row) r) ∧
          acksRx inc.agreed (inc.proto.take idx) r tx = true) ∨
        t < r.t + ackDelayMs ∨ AckDeferredBelow (l ++ es) (slotRecordId i row) r := by
    intro i row inc hact idx r hi hna
    have hnm_l : slotRecordId i row ∈ names (toHostLog l) := by
      rw [← hsame_host]; exact hact.2.2.2.in_names
    have h0 := Uniq.unacked_needsAck_deadline_of_recoverable hR ht_h hrec hnm_l
      (hRows.reopen_no_syn_data _ hnm_l) (hRows.listen_start_clean _ hnm_l)
      hact.2.2.1 hact.2.2.2.not_ended
      (hRows.all_syns_ws _ hnm_l inc (List.mem_of_getLast? hact.2.2.1))
      idx r hi hna
    rcases h0 with ⟨k, tx, hik, hk, htime, hacks⟩ | hlt | hdb
    · exact Or.inl ⟨k, tx, hik, hk, htime.imp id ackDeferredBelow_append_right, hacks⟩
    · exact Or.inr (Or.inl hlt)
    · exact Or.inr (Or.inr (ackDeferredBelow_append_right hdb))
  exact recoverable_of_rel_at hClk' hQ' hR' hRows' ht' hack_all hfin_closed hno_missed icmp

/-- **`DueInv`-powered `Recoverable` theorem (for `wake_step` and `prepare = none`):**
If `TcpTopRel` holds with `Recoverable l (latest l)`, and at target time `t ≥ s.clock.val`
every active row with an armed ACK deadline satisfies `¬ (row.ack_owed ∧ row.owes)` and
`(row.timers.ack ≠ FAR → t ≤ row.timers.ack.val)`, then `Recoverable l t` holds! -/
theorem recoverable_of_rel_due_at
    {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {t : Nat}
    (hClk : ClockInv mem laws config.receive_bytes key s l)
    (hQ : HostQueueInv mem laws s l)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hDue : DueInv mem laws s cs l)
    (ht : s.clock.val ≤ t)
    (hrec_lat : (tcpHostForm config.receive_bytes key).Recoverable l
      ((tcpHostForm config.receive_bytes key).latest l))
    (hrows_ok : ∀ i row inc, ActiveRowInc mem laws s cs l i row inc →
      ¬ (row.ack_owed = true ∧ row.owes = true) ∧
      (row.timers.ack ≠ seq.FAR → t ≤ row.timers.ack.val)) :
    (tcpHostForm config.receive_bytes key).Recoverable l t := by
  have hrec_clk : (tcpHostForm config.receive_bytes key).Recoverable l s.clock.val := by
    rw [hClk.clock_eq]; exact hrec_lat
  obtain ⟨hack_all, hfin_closed, hlive_clk⟩ :=
    ackDeadlines_and_live_of_rel_recoverable hClk hR hRows (Nat.le_refl _) hrec_clk
  refine recoverable_of_rel_at hClk hQ hR hRows ht hack_all hfin_closed ?_
    (unmatchedIcmpOk_of_recoverable hrec_lat)
  intro i row inc hact idx r hi hna
  by_cases hex : ∃ k tx, idx < k ∧ inc.proto[k]? = some (.sent tx) ∧
      acksRx inc.agreed (inc.proto.take idx) r tx = true
  · -- Already acked in `inc.proto`! Extract its timing from `hlive_clk` (or `hack_all`!).
    -- Actually, wait: `hlive_clk` gives either a timely ACK, or `s.clock.val < r.t + ackDelayMs`, or `AckDeferredBelow`!
    -- Wait: if `hex` gives an ACK `k` with `r.t + ackDelayMs ≤ tx.t`, then `hack_all` at `(idx, k)` ALREADY gives
    -- either an EARLIER timely ACK `k' < k`, OR `AckDeferredBelow l nm r`!
    obtain ⟨k, tx, hik, hk, hacks⟩ := hex
    by_cases hlt : tx.t < r.t + ackDelayMs
    · exact Or.inl ⟨k, tx, hik, hk, Or.inl hlt, hacks⟩
    · rcases hack_all _ hact.2.2.2.in_names inc (List.mem_of_getLast? hact.2.2.1)
          idx k r hik hi hna ⟨.sent tx, hk, by simp [Event.time]; omega⟩ with
        ⟨k', tx', hik', _, hk', hkt', hacks'⟩ | hdef
      · exact Or.inl ⟨k', tx', hik', hk', Or.inl hkt', hacks'⟩
      · exact Or.inr (Or.inr hdef)
  · -- Unacked in `inc.proto`: `DueInv.ack_deadline_armed` applies directly!
    have hunacked : ∀ k tx, idx < k → inc.proto[k]? = some (.sent tx) →
        acksRx inc.agreed (inc.proto.take idx) r tx = false := by
      intro k tx hik hk
      cases ha : acksRx inc.agreed (inc.proto.take idx) r tx with
      | false => rfl
      | true => exact False.elim (hex ⟨k, tx, hik, hk, ha⟩)
    obtain ⟨_, _, _, hcases⟩ := hDue.ack_deadline_armed i row inc idx r hact hi hna hunacked
    obtain ⟨hno_owes, hack_ge⟩ := hrows_ok i row inc hact
    rcases hcases with h1 | ⟨_, _, hdef⟩ | ⟨hne_far, hlt_ack⟩
    · exact False.elim (hno_owes h1)
    · rcases hdef with hdb | hclk_ge
      · exact Or.inr (Or.inr hdb)
      · rcases hlive_clk i row inc hact idx r hi hna with
          ⟨k, tx, hik, hk, _, hacks⟩ | hlt_clk | hdb
        · exact False.elim (hex ⟨k, tx, hik, hk, hacks⟩)
        · omega
        · exact Or.inr (Or.inr hdb)
    · have := hack_ge hne_far
      exact Or.inr (Or.inl (by omega))

#print axioms recoverable_of_rel_at
#print axioms onTime_of_rel_same_host
#print axioms recoverable_of_rel_due_at

end OnTimeHelpers

end TcpLayerTopRecoverable
