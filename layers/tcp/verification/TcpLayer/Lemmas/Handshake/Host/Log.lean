import TcpLayer.Lemmas.Handshake.UserTrace
import RfcFormTcpHost

/-! # Pure `RfcFormTcpHost` host-log stepping & alpha-renaming lemmas

100% pure `TcpProtoSpec.HostForm` / `RfcFormTcpHost` lemmas (ZERO dependence on
`TcpLayerTopInv` or `RfcFormTcpCalls`) used across all Phase 1 transitions:

* `names_append`, `subLog_append`, `subLog_snoc_eq`, `subLog_snoc_ne`,
  `subLog_eq_nil_of_not_mem_names`, `awaitsAt_snoc_ne`, `awaitsAt_snoc_non_open`,
  `awaitsAt_snoc_passive`, `awaitsAt_snoc_active`
* `incAt_append_left`, `incAt_append_right`, `current_append_left`,
  `current_append_right`, `current_snoc_own_extend_le`, `stateOf_snoc_own_extend_le`
* `linked_snoc_own_extend`, `pairsLinked_snoc_own_extend`
* `hostReads_snoc_fresh_conn`: appends `.conn nm x` for a fresh record `nm ∉ names log`
  (`OpenPassive`, `OpenActive`)
* `hostReads_snoc_existing_conn`: appends `.conn nm x` to the current live incarnation
  of an existing record `nm ∈ names log` (`Status`, `Set`, `Listen → SynReceived`,
  `SynSent`, `SynReceived`, matched ICMP, listener close)
* `swapId`, `HostEv.swapName`, `hostReads_swapName`, `hostEv_swapName_eq_of_not_mem`:
  involution alpha-renaming of record IDs preserving `HostReads`, `AckDeadlinesOk`,
  and `IncLive Inc.Finished` (for collision-free `OnTime` on fresh records).
-/

open TcpProtoSpec TcpProtoSpec.HostForm

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeHostLog

private theorem wire_close_mem_of_entries {M : Type} {t : Nat}
    {events : List (Ev M)} (member : Entry.wire (.closeRequested t) ∈ entries events) :
    Ev.entry (.wire (.closeRequested t)) ∈ events := by
  induction events with
  | nil => simp [entries] at member
  | cons event rest ih =>
    cases event with
    | entry e =>
      simp only [entries, List.mem_cons] at member ⊢
      exact member.imp (congrArg Ev.entry) ih
    | dropped _ _ _ => exact List.mem_cons_of_mem _ (ih member)
    | reset _ _ _ =>
      simp [entries] at member
      exact List.mem_cons_of_mem _ (ih member)

private theorem linked_no_wire_close {M : Type} {t : Nat} :
    ∀ (previous : Option (Conn M)) (incs : List (Inc M)),
      Linked previous (incs.map Inc.toConn) →
      (∀ p, previous = some p → Ev.entry (.wire (.closeRequested t)) ∉ p.log) →
      (∀ c ∈ incs, Ev.entry (.wire (.closeRequested t)) ∉ c.own) →
      (∀ c rest, incs = c :: rest → Ev.entry (.wire (.closeRequested t)) ∉ c.carried) →
      ∀ c ∈ incs, Ev.entry (.wire (.closeRequested t)) ∉ c.log := by
  intro previous incs
  induction incs generalizing previous with
  | nil => intro _ _ _ _ _ member; cases member
  | cons first rest ih =>
    intro linked previousClean own carried c member
    have firstClean : Ev.entry (.wire (.closeRequested t)) ∉ first.log := by
      intro bad
      rcases List.mem_append.mp bad with inherited | local_
      · exact carried first rest rfl inherited
      · exact own first List.mem_cons_self local_
    rcases List.mem_cons.mp member with rfl | later
    · exact firstClean
    · cases rest with
      | nil => cases later
      | cons next tail =>
        have follows := linked.1.2.2
        change (match next.start with
          | .fresh => next.carried = []
          | .listen => next.carried = listenCarried first.agreed first.log
          | .reopened => ∃ x y m, first.log.getLast? = some (.entry (.received x m)) ∧
              y.d.action = .process ∧ next.carried = reopenCarried first.log y m
          | .resumed r => ∃ b, previous = some b ∧ next.carried = resumeCarried b.log first.own ∧
              next.agreed = b.agreed ∧ r = b.start.isReopened) at follows
        apply ih (some first.toConn) linked.2
          (fun p equal => by cases equal; exact firstClean)
          (fun c member => own c (List.mem_cons_of_mem _ member)) _ c later
        intro d tail' equal bad
        cases equal
        cases start : next.start with
        | fresh => rw [start] at follows; rw [follows] at bad; cases bad
        | listen =>
          rw [start] at follows
          rw [follows] at bad
          rcases List.mem_append.mp bad with before | after
          · exact firstClean (List.mem_of_mem_take before)
          · exact firstClean (List.mem_of_mem_drop (List.mem_of_mem_filter after))
        | reopened =>
          rw [start] at follows
          obtain ⟨x, y, m, _, _, shape⟩ := follows
          rw [shape, reopenCarried] at bad
          rcases List.mem_append.mp bad with hsettings | hsyn
          · exact firstClean (List.mem_of_mem_filter hsettings)
          · rw [List.mem_singleton] at hsyn
            cases hsyn
        | resumed r =>
          rw [start] at follows
          obtain ⟨p, equal, shape, _, _⟩ := follows
          rw [shape, resumeCarried] at bad
          rcases List.mem_append.mp bad with hold | hsettings
          · exact previousClean p equal (List.mem_of_mem_dropLast hold)
          · exact own first List.mem_cons_self (List.mem_of_mem_filter hsettings)

/-- A CLOSE in the wire-entry form must come from an actual event of the
record. Reopen only synthesizes a received segment. -/
theorem wire_close_origin {Secret M : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {tolerance : Nat} {cfg : EndpointConfig}
    {log : List (Tagged M)} {incs : List (Inc M)} {inc : Inc M} {t : Nat}
    (reads : RecReads cfgOf secret tolerance cfg log incs) (present : inc ∈ incs)
    (wireClose : Entry.wire (.closeRequested t) ∈ entries inc.log) :
    ∃ event ∈ log, event.ev = .entry (.wire (.closeRequested t)) := by
  by_contra absent
  have own : ∀ c ∈ incs, Ev.entry (.wire (.closeRequested t)) ∉ c.own := by
    intro c member bad
    have flattened : Ev.entry (.wire (.closeRequested t)) ∈ (incs.map fun d => d.own).flatten :=
      List.mem_flatten.mpr ⟨c.own, List.mem_map.mpr ⟨c, member, rfl⟩, bad⟩
    rw [← reads.2.2.2.2.2.1] at flattened
    exact absent (List.mem_map.mp flattened)
  have carried : ∀ c rest, incs = c :: rest → Ev.entry (.wire (.closeRequested t)) ∉ c.carried := by
    intro c rest shape
    obtain ⟨first, tail, tracked, _, empty⟩ := reads.1
    rw [shape] at tracked
    cases tracked
    rw [empty]
    simp
  exact linked_no_wire_close none incs reads.2.1 (fun _ impossible => by cases impossible)
    own carried inc present (wire_close_mem_of_entries wireClose)

#print axioms wire_close_origin

private theorem rtt_cleared_mem_of_entries {M : Type} {t : Nat}
    {events : List (Ev M)} (member : Entry.rttCleared t ∈ entries events) :
    Ev.entry (.rttCleared t) ∈ events := by
  induction events with
  | nil => simp [entries] at member
  | cons event rest ih =>
    cases event with
    | entry e =>
      simp only [entries, List.mem_cons] at member ⊢
      exact member.imp (congrArg Ev.entry) ih
    | dropped _ _ _ => exact List.mem_cons_of_mem _ (ih member)
    | reset _ _ _ =>
      simp [entries] at member
      exact List.mem_cons_of_mem _ (ih member)

private theorem linked_no_rtt_cleared {M : Type} {t : Nat} :
    ∀ (previous : Option (Conn M)) (incs : List (Inc M)),
      Linked previous (incs.map Inc.toConn) →
      (∀ p, previous = some p → Ev.entry (.rttCleared t) ∉ p.log) →
      (∀ c ∈ incs, Ev.entry (.rttCleared t) ∉ c.own) →
      (∀ c rest, incs = c :: rest → Ev.entry (.rttCleared t) ∉ c.carried) →
      ∀ c ∈ incs, Ev.entry (.rttCleared t) ∉ c.log := by
  intro previous incs
  induction incs generalizing previous with
  | nil => intro _ _ _ _ _ member; cases member
  | cons first rest ih =>
    intro linked previousClean own carried c member
    have firstClean : Ev.entry (.rttCleared t) ∉ first.log := by
      intro bad
      rcases List.mem_append.mp bad with inherited | local_
      · exact carried first rest rfl inherited
      · exact own first List.mem_cons_self local_
    rcases List.mem_cons.mp member with rfl | later
    · exact firstClean
    · cases rest with
      | nil => cases later
      | cons next tail =>
        have follows := linked.1.2.2
        change (match next.start with
          | .fresh => next.carried = []
          | .listen => next.carried = listenCarried first.agreed first.log
          | .reopened => ∃ x y m, first.log.getLast? = some (.entry (.received x m)) ∧
              y.d.action = .process ∧ next.carried = reopenCarried first.log y m
          | .resumed r => ∃ b, previous = some b ∧ next.carried = resumeCarried b.log first.own ∧
              next.agreed = b.agreed ∧ r = b.start.isReopened) at follows
        apply ih (some first.toConn) linked.2
          (fun p equal => by cases equal; exact firstClean)
          (fun c member => own c (List.mem_cons_of_mem _ member)) _ c later
        intro d tail' equal bad
        cases equal
        cases start : next.start with
        | fresh => rw [start] at follows; rw [follows] at bad; cases bad
        | listen =>
          rw [start] at follows
          rw [follows] at bad
          rcases List.mem_append.mp bad with before | after
          · exact firstClean (List.mem_of_mem_take before)
          · exact firstClean (List.mem_of_mem_drop (List.mem_of_mem_filter after))
        | reopened =>
          rw [start] at follows
          obtain ⟨x, y, m, _, _, shape⟩ := follows
          rw [shape, reopenCarried] at bad
          rcases List.mem_append.mp bad with hsettings | hsyn
          · exact firstClean (List.mem_of_mem_filter hsettings)
          · rw [List.mem_singleton] at hsyn
            cases hsyn
        | resumed r =>
          rw [start] at follows
          obtain ⟨p, equal, shape, _, _⟩ := follows
          rw [shape, resumeCarried] at bad
          rcases List.mem_append.mp bad with hold | hsettings
          · exact previousClean p equal (List.mem_of_mem_dropLast hold)
          · exact own first List.mem_cons_self (List.mem_of_mem_filter hsettings)

/-- A cleared RTT estimate in a connection log must come from an actual event of the
record. Reopen only synthesizes a received segment. -/
theorem rtt_cleared_origin {Secret M : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {tolerance : Nat} {cfg : EndpointConfig}
    {log : List (Tagged M)} {incs : List (Inc M)} {inc : Inc M} {t : Nat}
    (reads : RecReads cfgOf secret tolerance cfg log incs) (present : inc ∈ incs)
    (wireClose : Entry.rttCleared t ∈ entries inc.log) :
    ∃ event ∈ log, event.ev = .entry (.rttCleared t) := by
  by_contra absent
  have own : ∀ c ∈ incs, Ev.entry (.rttCleared t) ∉ c.own := by
    intro c member bad
    have flattened : Ev.entry (.rttCleared t) ∈ (incs.map fun d => d.own).flatten :=
      List.mem_flatten.mpr ⟨c.own, List.mem_map.mpr ⟨c, member, rfl⟩, bad⟩
    rw [← reads.2.2.2.2.2.1] at flattened
    exact absent (List.mem_map.mp flattened)
  have carried : ∀ c rest, incs = c :: rest → Ev.entry (.rttCleared t) ∉ c.carried := by
    intro c rest shape
    obtain ⟨first, tail, tracked, _, empty⟩ := reads.1
    rw [shape] at tracked
    cases tracked
    rw [empty]
    simp
  exact linked_no_rtt_cleared none incs reads.2.1 (fun _ impossible => by cases impossible)
    own carried inc present (rtt_cleared_mem_of_entries wireClose)

#print axioms rtt_cleared_origin

/-! ## `names`, `subLog`, `awaitsAt` basic list lemmas -/

theorem names_append {M : Type} (l1 l2 : List (HostEv M)) :
    names (l1 ++ l2) = names l1 ++ names l2 := by
  induction l1 with
  | nil => rfl
  | cons e rest ih =>
    cases e <;> simp [names, ih]

theorem subLog_append {M : Type} (nm : Nat) (l1 l2 : List (HostEv M)) :
    subLog nm (l1 ++ l2) = subLog nm l1 ++ subLog nm l2 := by
  induction l1 with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | conn n x =>
      by_cases h : n = nm <;> simp [subLog, h, ih]
    | _ => simp [subLog, ih]

theorem subLog_snoc_eq {M : Type} (nm : Nat) (l : List (HostEv M)) (x : Tagged M) :
    subLog nm (l ++ [.conn nm x]) = subLog nm l ++ [x] := by
  rw [subLog_append]; simp [subLog]

theorem subLog_snoc_ne {M : Type} {nm n : Nat} (hne : n ≠ nm)
    (l : List (HostEv M)) (x : Tagged M) :
    subLog nm (l ++ [.conn n x]) = subLog nm l := by
  rw [subLog_append]; simp [subLog, hne]

theorem subLog_eq_nil_of_not_mem_names {M : Type} {nm : Nat} {l : List (HostEv M)}
    (h : nm ∉ names l) : subLog nm l = [] := by
  induction l with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | conn n x =>
      simp only [names, List.mem_cons, not_or] at h
      have hne : n ≠ nm := Ne.symm h.1
      simp [subLog, hne, ih h.2]
    | _ => exact ih h

theorem mem_names_of_subLog_ne_nil {M : Type} {nm : Nat} {l : List (HostEv M)}
    (h : subLog nm l ≠ []) : nm ∈ names l := by
  by_contra hnm
  exact h (subLog_eq_nil_of_not_mem_names hnm)

theorem mem_names_of_conn_mem {M : Type} {nm : Nat} {x : Tagged M} {l : List (HostEv M)}
    (h : HostEv.conn nm x ∈ l) : nm ∈ names l := by
  induction l with
  | nil => cases h
  | cons e rest ih =>
    rcases List.mem_cons.mp h with rfl | hr
    · simp [names]
    · cases e <;> simp [names, ih hr]

theorem mem_names_of_getElem?_conn {M : Type} {nm : Nat} {x : Tagged M}
    {l : List (HostEv M)} {i : Nat} (h : l[i]? = some (.conn nm x)) : nm ∈ names l :=
  mem_names_of_conn_mem (List.mem_of_getElem? h)

theorem mem_names_of_awaitsAt_some {M : Type} {nm : Nat} {l : List (HostEv M)} {w}
    (h : awaitsAt nm l = some w) : nm ∈ names l := by
  apply mem_names_of_subLog_ne_nil
  intro hnil
  simp [awaitsAt, hnil] at h

theorem mem_names_take {M : Type} {nm : Nat} {l : List (HostEv M)} {i : Nat}
    (h : nm ∈ names (l.take i)) : nm ∈ names l := by
  have hsp : l = l.take i ++ l.drop i := (List.take_append_drop i l).symm
  rw [hsp, names_append]
  exact List.mem_append_left _ h

theorem subLog_length_take_le {M : Type} (nm : Nat) (l : List (HostEv M)) (i : Nat) :
    (subLog nm (l.take i)).length ≤ (subLog nm l).length := by
  have hsp : l = l.take i ++ l.drop i := (List.take_append_drop i l).symm
  conv_rhs => rw [hsp, subLog_append]
  simp

theorem awaitsAt_snoc_ne {M : Type} {nm n : Nat} (hne : n ≠ nm)
    (l : List (HostEv M)) (x : Tagged M) :
    awaitsAt nm (l ++ [.conn n x]) = awaitsAt nm l := by
  simp [awaitsAt, subLog_snoc_ne hne]

theorem awaitsAt_snoc_non_open {M : Type} (nm : Nat) (l : List (HostEv M)) (x : Tagged M)
    (hno : x.ev.isOpen = false) :
    awaitsAt nm (l ++ [.conn nm x]) = awaitsAt nm l := by
  unfold awaitsAt
  rw [subLog_snoc_eq, List.filterMap_append]
  simp [hno]

theorem awaitsAt_snoc_passive {M : Type} (nm : Nat) (l : List (HostEv M)) (x : Tagged M)
    (aw : Lookup.Awaits AddressesRoutes.Address)
    (ho : x.ev.isOpen = true) (hop : x.opens = some (.passive aw)) :
    awaitsAt nm (l ++ [.conn nm x]) = some aw := by
  unfold awaitsAt
  rw [subLog_snoc_eq, List.filterMap_append]
  simp [ho, hop]

theorem awaitsAt_snoc_active {M : Type} (nm : Nat) (l : List (HostEv M)) (x : Tagged M)
    (port : UInt16) (remote : Lookup.Socket AddressesRoutes.Address)
    (ho : x.ev.isOpen = true) (hop : x.opens = some (.active port remote)) :
    awaitsAt nm (l ++ [.conn nm x]) = awaitsAt nm l := by
  unfold awaitsAt
  rw [subLog_snoc_eq, List.filterMap_append]
  simp [ho, hop]

theorem mem_subLog_of_mem_conn {M : Type} {nm : Nat} {x : Tagged M} {l : List (HostEv M)}
    (h : HostEv.conn nm x ∈ l) : x ∈ subLog nm l := by
  induction l with
  | nil => cases h
  | cons e rest ih =>
    rcases List.mem_cons.mp h with rfl | hr
    · simp [subLog]
    · cases e with
      | conn n y =>
        by_cases hne : n = nm <;> simp [subLog, hne, ih hr]
      | _ => exact ih hr

theorem mem_conn_of_mem_subLog {M : Type} {nm : Nat} {x : Tagged M} {l : List (HostEv M)}
    (h : x ∈ subLog nm l) : HostEv.conn nm x ∈ l := by
  induction l with
  | nil => simp [subLog] at h
  | cons e rest ih =>
    cases e with
    | conn n y =>
      by_cases hne : n = nm
      · subst hne
        simp only [subLog, ↓reduceIte, List.mem_cons] at h
        rcases h with rfl | hr
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih hr)
      · simp only [subLog, hne, ↓reduceIte] at h
        exact List.mem_cons_of_mem _ (ih h)
    | _ => exact List.mem_cons_of_mem _ (ih h)

/-! ## `incAt`, `current`, `Linked`, `PairsLinked` helpers -/

def totalOwn {M : Type} (cs : List (Inc M)) : Nat :=
  ((cs.map fun c => c.own).flatten).length

theorem totalOwn_nil {M : Type} : totalOwn ([] : List (Inc M)) = 0 := rfl

theorem totalOwn_cons {M : Type} (c : Inc M) (rest : List (Inc M)) :
    totalOwn (c :: rest) = c.own.length + totalOwn rest := by
  simp [totalOwn]

theorem totalOwn_append {M : Type} (cs1 cs2 : List (Inc M)) :
    totalOwn (cs1 ++ cs2) = totalOwn cs1 + totalOwn cs2 := by
  induction cs1 with
  | nil => simp [totalOwn]
  | cons c rest ih => simp [totalOwn, ih, Nat.add_assoc]

theorem incAt_append_left {M : Type} (cs1 cs2 : List (Inc M)) {k : Nat}
    (hk : k < totalOwn cs1) :
    incAt (cs1 ++ cs2) k = incAt cs1 k := by
  induction cs1 generalizing k with
  | nil => simp [totalOwn] at hk
  | cons c rest ih =>
    rw [totalOwn_cons] at hk
    simp only [List.cons_append, incAt]
    by_cases hlt : k < c.own.length
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      exact ih (by omega)

theorem incAt_append_right {M : Type} (cs1 cs2 : List (Inc M)) {k : Nat}
    (hk : totalOwn cs1 ≤ k) :
    incAt (cs1 ++ cs2) k = incAt cs2 (k - totalOwn cs1) := by
  induction cs1 generalizing k with
  | nil => simp [totalOwn]
  | cons c rest ih =>
    rw [totalOwn_cons] at hk ⊢
    simp only [List.cons_append, incAt]
    have hnot : ¬ (k < c.own.length) := by omega
    simp only [hnot, ↓reduceIte]
    have hsub : k - c.own.length - totalOwn rest = k - (c.own.length + totalOwn rest) := by omega
    rw [ih (by omega), hsub]

theorem current_append_left {M : Type} (cs1 cs2 : List (Inc M)) {k : Nat}
    (hk : k < totalOwn cs1) :
    current (cs1 ++ cs2) k = current cs1 k := by
  induction cs1 generalizing k with
  | nil => simp [totalOwn] at hk
  | cons c rest ih =>
    rw [totalOwn_cons] at hk
    cases rest with
    | nil =>
      simp only [totalOwn_nil, Nat.add_zero] at hk
      cases cs2 with
      | nil => rfl
      | cons d ds => simp [current, hk]
    | cons d ds =>
      simp only [List.cons_append, current]
      by_cases hlt : k < c.own.length
      · simp [hlt]
      · simp only [hlt, ↓reduceIte]
        exact ih (by omega)

theorem current_append_right {M : Type} (cs1 cs2 : List (Inc M)) (hne : cs2 ≠ []) {k : Nat}
    (hk : totalOwn cs1 ≤ k) :
    current (cs1 ++ cs2) k = current cs2 (k - totalOwn cs1) := by
  induction cs1 generalizing k with
  | nil => simp [totalOwn]
  | cons c rest ih =>
    rw [totalOwn_cons] at hk ⊢
    have hnot : ¬ (k < c.own.length) := by omega
    cases rest with
    | nil =>
      cases cs2 with
      | nil => exact False.elim (hne rfl)
      | cons d ds =>
        simp only [List.cons_append, List.nil_append, current, hnot, ↓reduceIte, totalOwn_nil,
          Nat.add_zero]
    | cons d ds =>
      simp only [List.cons_append, current, hnot, ↓reduceIte]
      have hsub : k - c.own.length - totalOwn (d :: ds) =
          k - (c.own.length + totalOwn (d :: ds)) := by omega
      rw [← List.cons_append, ih (by omega), hsub]

theorem current_snoc_own_extend_le {M : Type} (init : List (Inc M)) (inc : Inc M) (ev : Ev M)
    {k : Nat} (hk : k ≤ totalOwn (init ++ [inc])) :
    current (init ++ [{ inc with own := inc.own ++ [ev] }]) k =
      (current (init ++ [inc]) k).map fun (c, l) =>
        if k < totalOwn init then (c, l) else ({ inc with own := inc.own ++ [ev] }, l) := by
  by_cases hlt : k < totalOwn init
  · rw [current_append_left init [{ inc with own := inc.own ++ [ev] }] hlt,
      current_append_left init [inc] hlt]
    cases current init k <;> simp [hlt]
  · have hge : totalOwn init ≤ k := by omega
    rw [current_append_right init [{ inc with own := inc.own ++ [ev] }] (by simp) hge,
      current_append_right init [inc] (by simp) hge]
    simp only [current, Option.map_some, hlt, ↓reduceIte]
    have hkle : k - totalOwn init ≤ inc.own.length := by
      rw [totalOwn_append, totalOwn_cons, totalOwn_nil] at hk; omega
    simp [List.take_append_of_le_length hkle]

/-- Extending the last connection log's own events keeps the connection log
the record is in after its first `k` events, up to its events: its agreed
values are the same. -/
theorem tsForNew_current_snoc_own_extend_le {M : Type} (init : List (Inc M)) (inc : Inc M)
    (ev : Ev M) {k : Nat} (hk : k ≤ totalOwn (init ++ [inc])) :
    (match current (init ++ [{ inc with own := inc.own ++ [ev] }]) k with
      | some (c, log) => timestampOfferNow c.agreed (entries log)
      | none => false) =
    (match current (init ++ [inc]) k with
      | some (c, log) => timestampOfferNow c.agreed (entries log)
      | none => false) := by
  rw [current_snoc_own_extend_le init inc ev hk]
  cases hc : current (init ++ [inc]) k with
  | none => rfl
  | some p =>
    rcases p with ⟨c, l⟩
    by_cases hlt : k < totalOwn init
    · simp [hlt]
    · simp only [Option.map_some, hlt, ↓reduceIte]
      rw [current_append_right init [inc] (by simp) (by omega)] at hc
      simp only [current, Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      rfl

theorem stateOf_snoc_own_extend_le {M : Type} (init : List (Inc M)) (inc : Inc M) (ev : Ev M)
    {k : Nat} (hk : k ≤ totalOwn (init ++ [inc]))
    (aw : Option (Lookup.Awaits AddressesRoutes.Address)) :
    stateOf (init ++ [{ inc with own := inc.own ++ [ev] }]) k aw =
      stateOf (init ++ [inc]) k aw := by
  unfold stateOf
  rw [current_snoc_own_extend_le init inc ev hk]
  cases hc : current (init ++ [inc]) k with
  | none => rfl
  | some p =>
    rcases p with ⟨c, l⟩
    dsimp only
    by_cases hlt : k < totalOwn init
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      have hge : totalOwn init ≤ k := by omega
      rw [current_append_right init [inc] (by simp) hge] at hc
      simp only [current, Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      rfl

theorem stateOf_singleton_zero_empty {M : Type} (inc : Inc M) (hcar : inc.carried = []) :
    stateOf [inc] 0 none = ⟨[], []⟩ := by
  unfold stateOf current
  simp [hcar, entries, proj, ended, phase, withPrefix, withPrefixAux,
    established, peerSyn, ourSyns, ourFinSeq, rxs, txs, listens, activeOpen, lastCall]

theorem linked_snoc_own_extend {M : Type} (before : Option (Conn M))
    (init : List (Conn M)) (c : Conn M) (ev : Ev M)
    (h : Linked before (init ++ [c])) :
    Linked before (init ++ [{ c with own := c.own ++ [ev] }]) := by
  induction init generalizing before with
  | nil => simp [Linked]
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, Linked] at h ⊢
      refine ⟨?_, trivial⟩
      rcases h.1 with ⟨he, hns, hcar⟩
      exact ⟨he, hns, hcar⟩
    | cons b ds =>
      simp only [List.cons_append, Linked] at h ⊢
      exact ⟨h.1, ih (some a) h.2⟩

theorem pairsLinked_snoc_own_extend {M : Type} (init : List (Inc M)) (c : Inc M) (ev : Ev M)
    (h : PairsLinked (init ++ [c])) :
    PairsLinked (init ++ [{ c with own := c.own ++ [ev] }]) := by
  induction init with
  | nil => simp [PairsLinked]
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, PairsLinked] at h ⊢
      refine ⟨?_, trivial⟩
      rcases h.1 with hp | ⟨hst, _⟩
      · exact Or.inl hp
      · exact Or.inr ⟨hst, by simp⟩
    | cons b ds =>
      simp only [List.cons_append, PairsLinked] at h ⊢
      exact ⟨h.1, ih h.2⟩

def hardIcmpKey {M : Type} (x : Inc M × List (Ev M)) :=
  (x.1.agreed, x.1.pair, x.2)

theorem hardIcmpKey_current_snoc_own_extend_le {M : Type}
    (init : List (Inc M)) (inc : Inc M) (ev : Ev M) {j : Nat}
    (hle : j ≤ totalOwn (init ++ [inc])) :
    (current (init ++ [{ inc with own := inc.own ++ [ev] }]) j).map hardIcmpKey =
      (current (init ++ [inc]) j).map hardIcmpKey := by
  rw [current_snoc_own_extend_le init inc ev hle]
  by_cases hj : j < totalOwn init
  · cases current (init ++ [inc]) j <;> simp [hj]
  · rw [current_append_right init [inc] (by simp) (by omega)]
    simp [current, hj, hardIcmpKey]

private theorem hardIcmpCloseOk_congr {M : Type} {cs1 cs2 : Nat → List (Inc M)}
    {pre : List (HostEv M)} {nm t : Nat} {passive : Bool}
    (hcurrent : (current (cs1 nm) (subLog nm pre).length).map hardIcmpKey =
      (current (cs2 nm) (subLog nm pre).length).map hardIcmpKey) :
    HardIcmpCloseOk cs1 pre nm t passive → HardIcmpCloseOk cs2 pre nm t passive := by
  rintro ⟨tag, e, c, evs, hlast, he, hcur, htcp, hquote, hhard, hcode, hin, hopen, hclose⟩
  rw [hcur] at hcurrent
  cases hc : current (cs2 nm) (subLog nm pre).length with
  | none => rw [hc] at hcurrent; cases hcurrent
  | some cur =>
    obtain ⟨c', evs'⟩ := cur
    rw [hc] at hcurrent
    have hfields : c.agreed = c'.agreed ∧ c.pair = c'.pair ∧ evs = evs' := by
      simpa only [hardIcmpKey, Prod.mk.injEq] using Option.some.inj hcurrent
    obtain ⟨hagreed, hpair, hlog⟩ := hfields
    subst evs'
    refine ⟨tag, e, c', evs, hlast, he, hc, htcp, hpair ▸ hquote, hhard, hcode, ?_, hopen, ?_⟩
    · rwa [← hagreed]
    · rwa [← hagreed]

theorem evOk_congr {M : Type} {cs1 cs2 : Nat → List (Inc M)} {pre : List (HostEv M)}
    {e : HostEv M}
    (hheld : held cs1 pre = held cs2 pre)
    (hrec : ∀ n, n ∈ names pre → recordAt cs1 pre n = recordAt cs2 pre n)
    (hconn : ∀ n x, e = .conn n x → recordAt cs1 pre n = recordAt cs2 pre n)
    (hts : ∀ n, n ∈ names pre → tsForNewAt cs1 pre n = tsForNewAt cs2 pre n)
    (hts_conn : ∀ n x, e = .conn n x → tsForNewAt cs1 pre n = tsForNewAt cs2 pre n)
    (hcurrent : ∀ n x, e = .conn n x →
      (current (cs1 n) (subLog n pre).length).map hardIcmpKey =
        (current (cs2 n) (subLog n pre).length).map hardIcmpKey) :
    EvOk cs1 pre e → EvOk cs2 pre e := by
  intro hev
  cases e with
  | conn n x =>
    have hr := hconn n x rfl
    rcases x with ⟨xp, xo, xev⟩
    unfold EvOk at hev ⊢
    dsimp only at hev ⊢
    cases xev with
    | entry ent =>
      cases ent with
      | received r m =>
        cases xp with
        | none => exact hev
        | some p =>
          obtain ⟨w, hdisp, hhold, hlis⟩ := hev
          refine ⟨w, by rwa [← hheld], ?_, by rw [← hts_conn n _ rfl]; exact hlis⟩
          cases w with
          | tcb q => unfold Holds at hhold ⊢; rwa [← hr]
          | listen l => unfold Holds at hhold ⊢; rwa [← hr]
          | _ => exact hhold
      | icmp t ie =>
        obtain ⟨p, hpr, hqp, hhold, hpq⟩ := hev
        refine ⟨p, hpr, hqp, ?_, hpq⟩
        unfold Holds at hhold ⊢; rwa [← hr]
      | wire event =>
        cases event with
        | closed t cause =>
          cases cause with
          | hardIcmp passive => exact hardIcmpCloseOk_congr (hcurrent n _ rfl) hev
          | _ => exact hev
        | _ => exact hev
      | _ => exact hev
    | dropped t bs e' =>
      cases xp with
      | none => exact hev
      | some p => unfold Holds at hev ⊢; rwa [← hr]
    | reset t bs e' =>
      cases xp with
      | none => exact hev
      | some p => unfold Holds at hev ⊢; rwa [← hr]
  | closed t a r =>
    unfold EvOk at hev ⊢
    rwa [← hheld]
  | listen t n a r =>
    unfold EvOk at hev ⊢
    obtain ⟨h1, h2, h3, l, hdisp, hhold, hok⟩ := hev
    have hn_mem : n ∈ names pre := by
      unfold Holds recordAt stateOf at hhold
      cases hc : current (cs1 n) (subLog n pre).length with
      | none => rw [hc] at hhold; simp at hhold
      | some p =>
        rcases p with ⟨c, lv⟩
        rw [hc] at hhold; dsimp only at hhold
        split at hhold
        · simp at hhold
        · split at hhold
          · split at hhold
            · cases haw : awaitsAt n pre with
              | none => rw [haw] at hhold; simp at hhold
              | some w => exact mem_names_of_awaitsAt_some haw
            · split at hhold <;> simp at hhold
          · simp at hhold
    refine ⟨h1, h2, h3, l, by rwa [← hheld], ?_, by rw [← hts n hn_mem]; exact hok⟩
    unfold Holds at hhold ⊢; rwa [← hrec n hn_mem]
  | ignored t a =>
    unfold EvOk at hev ⊢
    rwa [← hheld]
  | discarded t src dst s e' => exact hev
  | refused t l la why => exact hev

/-! ## Listener rules: `awaitsOverlap`, the listening state of an extended log, `ToListenOk` -/

private theorem withPrefixAux_append_any (acc l m : List Event) :
    withPrefixAux acc (l ++ m) = withPrefixAux acc l ++ withPrefixAux (acc ++ l) m := by
  induction l generalizing acc with
  | nil => simp [withPrefixAux]
  | cons x l ih => simp [withPrefixAux, ih, List.append_assoc]

theorem ended_false_of_append {p q : List Event} (h : ended (p ++ q) = false) :
    ended p = false := by
  cases he : ended p with
  | false => rfl
  | true =>
    exfalso
    unfold ended withPrefix at he h
    rw [withPrefixAux_append_any, List.any_append, he] at h
    simp at h

theorem peerSyn_none_of_append {p q : List Event} (h : peerSyn (p ++ q) = none) :
    peerSyn p = none := by
  unfold peerSyn rxs at h ⊢
  rw [List.filterMap_append, List.find?_append] at h
  cases hf : (p.filterMap Event.rx?).find? (fun r => r.seg.isSyn && r.d.action == .process) with
  | none => rfl
  | some r => rw [hf] at h; simp at h

theorem ourSyns_isEmpty_of_append {p q : List Event} (h : (ourSyns (p ++ q)).isEmpty = true) :
    (ourSyns p).isEmpty = true := by
  unfold ourSyns txs at h ⊢
  rw [List.filterMap_append, List.map_append, List.filter_append] at h
  simp only [List.isEmpty_iff, List.append_eq_nil_iff] at h ⊢
  exact h.1

theorem phase_start_iff (a : Agreed) (p : List Event) :
    phase a p = .start ↔ peerSyn p = none ∧ (ourSyns p).isEmpty = true := by
  unfold phase established
  cases hp : peerSyn p <;> cases h1 : (sndState a p).synAcked <;>
    cases h2 : (ourFinSeq p).isSome <;> cases h3 : (ourSyns p).isEmpty <;> simp

theorem entries_append_hl {M : Type} (l1 l2 : List (Ev M)) :
    entries (l1 ++ l2) = entries l1 ++ entries l2 := by
  induction l1 with
  | nil => rfl
  | cons e es ih => cases e <;> simp [entries, ih]

theorem lastCall_append_hl {M α : Type} (tr tr2 : List (Entry M)) (f : UserCall → Option α) :
    lastCall (tr ++ tr2) f = (lastCall tr2 f).or (lastCall tr f) := by
  unfold lastCall
  rw [List.reverse_append, List.filterMap_append, List.head?_append]

/-- A log that listens after one more event that is not a passive OPEN: the
event is no OPEN at all, and the log listened before it. -/
theorem listens_snoc_of_true {M : Type} (l : List (Ev M)) (ev : Ev M)
    (hnp : ∀ t la, ev ≠ .entry (.user t (.openPassive la)))
    (h : listens (l ++ [ev]) = true) : ev.isOpen = false ∧ listens l = true := by
  unfold listens at h ⊢
  rw [entries_append_hl, lastCall_append_hl] at h
  cases ev with
  | entry e =>
    cases e with
    | user t c =>
      cases c with
      | openPassive la => exact absurd rfl (hnp t la)
      | openActive => simp [entries, lastCall] at h
      | _ => simpa [entries, lastCall, Ev.isOpen] using h
    | _ => simpa [entries, lastCall, Ev.isOpen] using h
  | _ => simpa [entries, lastCall, Ev.isOpen] using h

theorem current_end {M : Type} (init : List (Inc M)) (inc : Inc M) :
    current (init ++ [inc]) (totalOwn (init ++ [inc])) = some (inc, inc.carried ++ inc.own) := by
  have htot : totalOwn (init ++ [inc]) = totalOwn init + inc.own.length := by
    rw [totalOwn_append, totalOwn_cons, totalOwn_nil, Nat.add_zero]
  rw [current_append_right init _ (by simp) (by omega)]
  have hk : totalOwn (init ++ [inc]) - totalOwn init = inc.own.length := by rw [htot]; omega
  rw [hk]
  simp [current]

theorem current_end_snoc {M : Type} (init : List (Inc M)) (inc : Inc M) (ev : Ev M) :
    current (init ++ [{ inc with own := inc.own ++ [ev] }]) (totalOwn (init ++ [inc]) + 1) =
      some ({ inc with own := inc.own ++ [ev] }, inc.carried ++ (inc.own ++ [ev])) := by
  have htot : totalOwn (init ++ [inc]) = totalOwn init + inc.own.length := by
    rw [totalOwn_append, totalOwn_cons, totalOwn_nil, Nat.add_zero]
  rw [current_append_right init _ (by simp) (by omega)]
  have hk : totalOwn (init ++ [inc]) + 1 - totalOwn init = inc.own.length + 1 := by rw [htot]; omega
  rw [hk]
  simp [current, List.take_of_length_le]

/-- Extending a record's live log by an event that is not a passive OPEN adds
no listening entry: whatever the record listens on after it, it listened on
before (RFC 9293 §3.10.1: only a passive OPEN puts a record in LISTEN). -/
theorem listening_snoc_extend_sub {M : Type} (init : List (Inc M)) (inc : Inc M) (ev : Ev M)
    (aw aw' : Option (Lookup.Awaits AddressesRoutes.Address))
    (hnp : ∀ t la, ev ≠ .entry (.user t (.openPassive la)))
    (haw : ev.isOpen = false → aw' = aw) (w : Lookup.Awaits AddressesRoutes.Address)
    (hw : w ∈ (stateOf (init ++ [{ inc with own := inc.own ++ [ev] }])
      (totalOwn (init ++ [inc]) + 1) aw').listening) :
    w ∈ (stateOf (init ++ [inc]) (totalOwn (init ++ [inc])) aw).listening := by
  unfold stateOf at hw ⊢
  rw [current_end_snoc] at hw
  rw [current_end]
  dsimp only at hw ⊢
  have hL : inc.carried ++ (inc.own ++ [ev]) = (inc.carried ++ inc.own) ++ [ev] := by simp
  rw [hL] at hw
  generalize inc.carried ++ inc.own = L at hw ⊢
  have hp : proj (entries (L ++ [ev])) = proj (entries L) ++ proj (entries [ev]) := by
    rw [entries_append_hl]; unfold proj; rw [List.filterMap_append]
  rw [hp] at hw
  by_cases he' : ended (proj (entries L) ++ proj (entries [ev])) = true
  · simp [he'] at hw
  have he : ended (proj (entries L)) = false :=
    ended_false_of_append (Bool.eq_false_iff.mpr he')
  by_cases hph' : phase inc.agreed (proj (entries L) ++ proj (entries [ev])) = .start
  · by_cases hl' : listens (L ++ [ev]) = true
    · obtain ⟨hno, hl⟩ := listens_snoc_of_true L ev hnp hl'
      have hph : phase inc.agreed (proj (entries L)) = .start := by
        rw [phase_start_iff] at hph' ⊢
        exact ⟨peerSyn_none_of_append hph'.1, ourSyns_isEmpty_of_append hph'.2⟩
      rw [haw hno] at hw
      simpa [he', he, hph', hph, hl', hl] using hw
    · simp only [he', hph', hl', Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hw
      split at hw <;> simp at hw
  · simp [he', hph'] at hw

theorem blocked_snoc_iff {M : Type} (log : List (HostEv M)) (e : HostEv M)
    (cs cs' : Nat → List (Inc M)) (n k : Nat)
    (hk1 : 1 ≤ k) (hkle : k ≤ (subLog n log).length)
    (hrec : ∀ m ≤ log.length, ∀ n', n' ∈ names (log.take m) →
      recordAt cs' (log.take m) n' = recordAt cs (log.take m) n') :
    ((∃ aw, awaitsAt n (hostPrefixAt n (log ++ [e]) k) = some aw ∧
        otherListenerAt cs' (hostPrefixAt n (log ++ [e]) k) n aw) ↔
      (∃ aw, awaitsAt n (hostPrefixAt n log k) = some aw ∧
        otherListenerAt cs (hostPrefixAt n log k) n aw)) := by
  rw [hostPrefixAt_append_left n log [e] k hk1 hkle]
  obtain ⟨m, hm, htk⟩ := hostPrefixAt_eq_take n log k
  rw [htk]
  constructor
  · rintro ⟨aw, haw, nm', hnm', hne', aw', hmem', hov⟩
    exact ⟨aw, haw, nm', hnm', hne', aw', by rwa [← hrec m hm nm' hnm'], hov⟩
  · rintro ⟨aw, haw, nm', hnm', hne', aw', hmem', hov⟩
    exact ⟨aw, haw, nm', hnm', hne', aw', by rwa [hrec m hm nm' hnm'], hov⟩

theorem toListen_k_bounds {M : Type} (sub : List (Tagged M)) (csn : List (Inc M)) (idx : Nat)
    (c : Inc M)
    (hfirst : ∃ c0 rest, csn = c0 :: rest ∧ c0.start = .fresh ∧ c0.carried = [])
    (hlink : Linked none (csn.map Inc.toConn))
    (hflat : sub.map Tagged.ev = (csn.map fun c => c.own).flatten)
    (hget : csn[idx]? = some c) (hend : ended c.proto = true) :
    1 ≤ (csn.take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0 ∧
    (csn.take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0 ≤ sub.length := by
  refine ⟨foldl_own_length_pos_of_ended hfirst hlink hget hend, ?_⟩
  rw [foldl_own_length_eq, Nat.zero_add]
  have hm := congrArg List.length hflat
  simp only [List.length_map] at hm
  rw [hm]
  conv_rhs => rw [← List.take_append_drop (idx + 1) csn]
  simp only [List.map_append, List.flatten_append, List.length_append]
  omega

/-- `ToListenOk`'s clause for a record whose logs did not change, across one
more host event that leaves every earlier record state as it was. -/
theorem toListenOk_at_old {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (HostEv M)} {cs cs' : Nat → List (Inc M)} (e : HostEv M) (n : Nat)
    (hrecs : RecReads cfgOf secret tolPpm cfg (subLog n log) (cs n))
    (htoL : ToListenOk log cs) (hn : n ∈ names log)
    (hcs : cs' n = cs n)
    (hrec : ∀ m ≤ log.length, ∀ n', n' ∈ names (log.take m) →
      recordAt cs' (log.take m) n' = recordAt cs (log.take m) n')
    (idx : Nat) (c : Inc M) (hget : (cs' n)[idx]? = some c) (hend : ended c.proto = true)
    (hns : nextStart c.toConn = .listen) :
    let k := ((cs' n).take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0
    let pre := hostPrefixAt n (log ++ [e]) k
    let blocked : Prop := ∃ aw, awaitsAt n pre = some aw ∧ otherListenerAt cs' pre n aw
    match (cs' n)[idx + 1]? with
    | some d => (d.start = .fresh ↔ blocked) ∧ (d.start = .listen ↔ ¬ blocked)
    | none => blocked := by
  rw [hcs] at hget ⊢
  obtain ⟨hk1, hkle⟩ := toListen_k_bounds (subLog n log) (cs n) idx c hrecs.1 hrecs.2.1
    hrecs.2.2.2.2.2.1 hget hend
  have hbe := blocked_snoc_iff log e cs cs' n _ hk1 hkle hrec
  have h0 := htoL n hn idx c hget hend hns
  dsimp only at h0 ⊢
  cases h2 : (cs n)[idx + 1]? with
  | none => rw [h2] at h0; exact hbe.mpr h0
  | some d =>
    rw [h2] at h0
    exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩

/-! ## `hostReads_snoc_fresh_conn`: append `.conn nm x` for fresh `nm ∉ names log` -/

theorem hostReads_snoc_fresh_conn {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (HostEv M)} {cs : Nat → List (Inc M)}
    (hreads : HostReads cfgOf secret tolPpm cfg log cs)
    (nm : Nat) (x : Tagged M) (inc : Inc M)
    (hfresh : nm ∉ names log)
    (hstart : inc.start = .fresh) (hcar : inc.carried = []) (hown : inc.own = [x.ev])
    (hend_ns : ended inc.proto = true → nextStart inc.toConn = .fresh)
    (htag : TagOk inc.pair x)
    (hok : inc.Ok cfgOf secret tolPpm cfg)
    (hev : EvOk (fun n => if n = nm then [inc] else cs n) log (.conn nm x))
    (htime : ∀ a ∈ log, ∀ ta tb, a.time = some ta → x.ev.time = some tb → ta ≤ tb)
    (huniq_tcb : ∀ nm' p, nm' ≠ nm →
      p ∈ (stateOf [inc] 1 (awaitsAt nm (log ++ [.conn nm x]))).tcbs →
      p ∉ (recordAt cs log nm').tcbs)
    (huniq_lis : ∀ nm' aw aw', nm' ≠ nm →
      aw ∈ (stateOf [inc] 1 (awaitsAt nm (log ++ [.conn nm x]))).listening →
      aw' ∈ (recordAt cs log nm').listening → awaitsOverlap aw aw' = false ∧ awaitsOverlap aw' aw = false)
    (hact : ∀ t l b r p, x.ev = .entry (.user t (.openActive l b r)) →
      (x.pair = some p ∨ p = inc.pair) →
      ∀ nm', nm' ≠ nm → p ∉ (recordAt cs log nm').tcbs) :
    HostReads cfgOf secret tolPpm cfg (log ++ [.conn nm x])
      (fun n => if n = nm then [inc] else cs n) := by
  obtain ⟨hrecs, hev_all, hopen_ok, huniq_all, hact_all, hlisU, htoL, hpw⟩ := hreads
  set cs' : Nat → List (Inc M) := fun n => if n = nm then [inc] else cs n
  have hrec_ne : ∀ pre n, n ≠ nm → recordAt cs' pre n = recordAt cs pre n := by
    intro pre n hne; simp [recordAt, cs', hne]
  have hrec_nm_pre : ∀ k, recordAt cs' (log.take k) nm = ⟨[], []⟩ := by
    intro k
    have hnf : nm ∉ names (log.take k) := fun hm => hfresh (mem_names_take hm)
    have hsub : subLog nm (log.take k) = [] := subLog_eq_nil_of_not_mem_names hnf
    have haw : awaitsAt nm (log.take k) = none := by simp [awaitsAt, hsub]
    simp [recordAt, cs', hsub, haw, stateOf_singleton_zero_empty inc hcar]
  have hheld_pre : ∀ k, held cs' (log.take k) = held cs (log.take k) := by
    intro k
    unfold held
    have hcongr : ∀ n ∈ names (log.take k), recordAt cs' (log.take k) n = recordAt cs (log.take k) n := by
      intro n hn
      have hne : n ≠ nm := fun he => hfresh (he ▸ mem_names_take hn)
      exact hrec_ne (log.take k) n hne
    congr 1
    · apply List.flatMap_congr; intro n hn; rw [hcongr n hn]
    · apply List.flatMap_congr; intro n hn; rw [hcongr n hn]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. RecReads for all n ∈ names (log ++ [.conn nm x])
  · intro n hn
    rw [names_append] at hn
    rcases List.mem_append.mp hn with hn_old | hn_new
    · have hne : n ≠ nm := fun he => hfresh (he ▸ hn_old)
      simp only [cs', hne, ↓reduceIte]
      rw [subLog_snoc_ne (Ne.symm hne)]
      exact hrecs n hn_old
    · simp only [names, List.mem_singleton] at hn_new
      subst n
      simp only [cs', ↓reduceIte]
      have hsub : subLog nm (log ++ [.conn nm x]) = [x] := by
        rw [subLog_snoc_eq, subLog_eq_nil_of_not_mem_names hfresh]; rfl
      rw [hsub]
      refine ⟨⟨inc, [], rfl, hstart, hcar⟩, trivial, trivial, trivial, ?_, ?_, ?_, ?_, ?_⟩
      · intro c hc; simp at hc; subst hc; exact fun he => Or.inl (hend_ns he)
      · simp [hown]
      · exact List.pairwise_singleton _ _
      · intro k y hk
        match k with
        | 0 =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
          subst hk
          exact ⟨inc, by simp [incAt, hown], htag⟩
        | _ + 1 => simp at hk
      · intro c hc; simp at hc; subst hc; exact hok
  -- 2. EvOk at every index i
  · intro i e hi
    by_cases hlt : i < log.length
    · rw [List.getElem?_append_left hlt] at hi
      rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
      apply evOk_congr (hheld_pre i).symm
      · intro n hn; exact (hrec_ne (log.take i) n (fun he => hfresh (he ▸ mem_names_take hn))).symm
      · intro n y heq
        subst heq
        have hn_mem : n ∈ names log := mem_names_of_getElem?_conn hi
        exact (hrec_ne (log.take i) n (fun he => hfresh (he ▸ hn_mem))).symm
      · intro n hn
        have hne : n ≠ nm := fun he => hfresh (he ▸ mem_names_take hn)
        simp [tsForNewAt, cs', hne]
      · intro n y heq
        subst heq
        have hn_mem : n ∈ names log := mem_names_of_getElem?_conn hi
        have hne : n ≠ nm := fun he => hfresh (he ▸ hn_mem)
        simp [tsForNewAt, cs', hne]
      · intro n y heq
        subst heq
        have hn_mem : n ∈ names log := mem_names_of_getElem?_conn hi
        have hne : n ≠ nm := fun he => hfresh (he ▸ hn_mem)
        simp [cs', hne]
      · exact hev_all i e hi
    · have heq : i = log.length := by
        have hlen := (List.getElem?_eq_some_iff.mp hi).1
        simp only [List.length_append, List.length_singleton] at hlen; omega
      subst heq
      rw [List.getElem?_append_right (Nat.le_refl _)] at hi
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
      exact hev
  -- 3. IncHostOpenOk
  · refine ⟨?_, ?_⟩
    · intro i n y hi hpass j hji y' hj
      by_cases hilt : i < log.length
      · rw [List.getElem?_append_left hilt] at hi
        rw [List.getElem?_append_left (by omega)] at hj
        exact hopen_ok.1 i n y hi hpass j hji y' hj
      · have heq : i = log.length := by
          have hlen := (List.getElem?_eq_some_iff.mp hi).1
          simp only [List.length_append, List.length_singleton] at hlen; omega
        subst heq
        rw [List.getElem?_append_right (Nat.le_refl _)] at hi
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq,
          HostEv.conn.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        rw [List.getElem?_append_left hji] at hj
        exact hfresh (mem_names_of_getElem?_conn hj)
    · intro i t0 l la hi
      have hilt : i < log.length := by
        by_contra hge
        have hlen := (List.getElem?_eq_some_iff.mp hi).1
        simp only [List.length_append, List.length_singleton] at hlen
        have heq : i = log.length := by omega
        subst heq
        rw [List.getElem?_append_right (Nat.le_refl _)] at hi
        simp at hi
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (Nat.le_of_lt hilt)]
      obtain ⟨n, hn, c, evs, hcur, hend, hns, hnr, hdisj⟩ := hopen_ok.2 i t0 l la hi
      have hne : n ≠ nm := fun he => hfresh (he ▸ mem_names_take hn)
      exact ⟨n, hn, c, evs, by simpa [cs', hne] using hcur, hend, hns, hnr, hdisj⟩
  -- 4. unique_tcb
  · intro i nm₁ nm₂ p hne hp1
    by_cases hle : i ≤ log.length
    · rw [List.take_append_of_le_length hle] at hp1 ⊢
      by_cases h1 : nm₁ = nm
      · subst h1; rw [hrec_nm_pre i] at hp1; cases hp1
      · by_cases h2 : nm₂ = nm
        · subst h2; rw [hrec_nm_pre i]; simp
        · rw [hrec_ne (log.take i) nm₁ h1] at hp1
          rw [hrec_ne (log.take i) nm₂ h2]
          exact huniq_all i nm₁ nm₂ p hne hp1
    · have hge : (log ++ [HostEv.conn nm x]).length ≤ i := by simp; omega
      rw [List.take_of_length_le hge] at hp1 ⊢
      by_cases h1 : nm₁ = nm
      · subst nm₁
        have hne2 : nm₂ ≠ nm := Ne.symm hne
        have hsub1 : subLog nm (log ++ [.conn nm x]) = [x] := by
          rw [subLog_snoc_eq, subLog_eq_nil_of_not_mem_names hfresh]; rfl
        have hr1 : recordAt cs' (log ++ [.conn nm x]) nm =
            stateOf [inc] 1 (awaitsAt nm (log ++ [.conn nm x])) := by
          simp [recordAt, cs', hsub1]
        rw [hr1] at hp1
        have hr2 : recordAt cs' (log ++ [.conn nm x]) nm₂ = recordAt cs log nm₂ := by
          simp [recordAt, cs', hne2, subLog_snoc_ne (Ne.symm hne2), awaitsAt_snoc_ne (Ne.symm hne2)]
        rw [hr2]
        exact huniq_tcb nm₂ p hne2 hp1
      · by_cases h2 : nm₂ = nm
        · subst nm₂
          have hr1 : recordAt cs' (log ++ [.conn nm x]) nm₁ = recordAt cs log nm₁ := by
            simp [recordAt, cs', h1, subLog_snoc_ne (Ne.symm h1), awaitsAt_snoc_ne (Ne.symm h1)]
          rw [hr1] at hp1
          have hsub2 : subLog nm (log ++ [.conn nm x]) = [x] := by
            rw [subLog_snoc_eq, subLog_eq_nil_of_not_mem_names hfresh]; rfl
          have hr2 : recordAt cs' (log ++ [.conn nm x]) nm =
              stateOf [inc] 1 (awaitsAt nm (log ++ [.conn nm x])) := by
            simp [recordAt, cs', hsub2]
          rw [hr2]
          intro hp2
          exact huniq_tcb nm₁ p h1 hp2 hp1
        · have hr1 : recordAt cs' (log ++ [.conn nm x]) nm₁ = recordAt cs log nm₁ := by
            simp [recordAt, cs', h1, subLog_snoc_ne (Ne.symm h1), awaitsAt_snoc_ne (Ne.symm h1)]
          have hr2 : recordAt cs' (log ++ [.conn nm x]) nm₂ = recordAt cs log nm₂ := by
            simp [recordAt, cs', h2, subLog_snoc_ne (Ne.symm h2), awaitsAt_snoc_ne (Ne.symm h2)]
          rw [hr1] at hp1
          rw [hr2]
          have := huniq_all log.length nm₁ nm₂ p hne
          simpa using this (by simpa using hp1)
  -- 5. active open collision freedom
  · intro i n y t0 l b r p hi hy hp nm' hne
    by_cases hlt : i < log.length
    · rw [List.getElem?_append_left hlt] at hi
      rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hp ⊢
      have hn_ne : n ≠ nm := fun he => hfresh (he ▸ mem_names_of_getElem?_conn hi)
      have hp' : y.pair = some p ∨ ∃ c, incAt (cs n) (subLog n (log.take i)).length = some c ∧ c.pair = p := by
        simpa [cs', hn_ne] using hp
      by_cases hnm' : nm' = nm
      · subst hnm'; rw [hrec_nm_pre i]; simp
      · rw [hrec_ne (log.take i) nm' hnm']
        exact hact_all i n y t0 l b r p hi hy hp' nm' hne
    · have heq : i = log.length := by
        have hlen := (List.getElem?_eq_some_iff.mp hi).1
        simp only [List.length_append, List.length_singleton] at hlen; omega
      subst heq
      rw [List.getElem?_append_right (Nat.le_refl _)] at hi
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq,
        HostEv.conn.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at hp ⊢
      rw [hrec_ne log nm' hne]
      have hp' : x.pair = some p ∨ p = inc.pair := by
        rcases hp with hx | ⟨c, hc, hcp⟩
        · exact Or.inl hx
        · have hsub : subLog nm log = [] := subLog_eq_nil_of_not_mem_names hfresh
          simp only [cs', ↓reduceIte, hsub, List.length_nil, incAt, hown, List.length_singleton,
            Nat.zero_lt_one, ↓reduceIte, Option.some.injEq] at hc
          subst hc
          exact Or.inr hcp.symm
      exact hact t0 l b r p hy hp' nm' hne
  refine ⟨?_, ?_, ?_⟩
  -- 6. Listener uniqueness
  · intro i n1 n2 aw1 aw2 hne h1 h2
    by_cases hle : i ≤ log.length
    · rw [List.take_append_of_le_length hle] at h1 h2
      by_cases e1 : n1 = nm
      · subst n1; rw [hrec_nm_pre i] at h1; cases h1
      · by_cases e2 : n2 = nm
        · subst n2; rw [hrec_nm_pre i] at h2; cases h2
        · rw [hrec_ne (log.take i) n1 e1] at h1
          rw [hrec_ne (log.take i) n2 e2] at h2
          exact hlisU i n1 n2 aw1 aw2 hne h1 h2
    · have hge : (log ++ [HostEv.conn nm x]).length ≤ i := by simp; omega
      rw [List.take_of_length_le hge] at h1 h2
      have hsub1 : subLog nm (log ++ [.conn nm x]) = [x] := by
        rw [subLog_snoc_eq, subLog_eq_nil_of_not_mem_names hfresh]; rfl
      have hr_nm : recordAt cs' (log ++ [.conn nm x]) nm =
          stateOf [inc] 1 (awaitsAt nm (log ++ [.conn nm x])) := by
        simp [recordAt, cs', hsub1]
      have hr_o : ∀ n', n' ≠ nm →
          recordAt cs' (log ++ [.conn nm x]) n' = recordAt cs log n' := by
        intro n' hn'
        simp [recordAt, cs', hn', subLog_snoc_ne (Ne.symm hn'), awaitsAt_snoc_ne (Ne.symm hn')]
      by_cases e1 : n1 = nm
      · subst n1
        have e2 : n2 ≠ nm := Ne.symm hne
        rw [hr_nm] at h1; rw [hr_o n2 e2] at h2
        exact (huniq_lis n2 aw1 aw2 e2 h1 h2).1
      · by_cases e2 : n2 = nm
        · subst n2
          rw [hr_o n1 e1] at h1; rw [hr_nm] at h2
          exact (huniq_lis n1 aw2 aw1 e1 h2 h1).2
        · rw [hr_o n1 e1] at h1; rw [hr_o n2 e2] at h2
          have h1' : aw1 ∈ (recordAt cs (log.take log.length) n1).listening := by
            simpa using h1
          have h2' : aw2 ∈ (recordAt cs (log.take log.length) n2).listening := by
            simpa using h2
          exact hlisU log.length n1 n2 aw1 aw2 hne h1' h2'
  -- 7. `ToListenOk`: the fresh record's log has not ended with `toListen`; the
  -- others read the same states on every prefix of `log`.
  · intro n hn idx c hget hend hns
    by_cases heqn : n = nm
    · subst n
      simp only [cs', ↓reduceIte] at hget
      cases idx with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget
        cases ((hend_ns hend).symm.trans hns)
      | succ j => simp at hget
    · have hn_log : n ∈ names log := by
        rw [names_append] at hn
        rcases List.mem_append.mp hn with h | h
        · exact h
        · simp [names] at h; exact absurd h heqn
      exact toListenOk_at_old (.conn nm x) n (hrecs n hn_log) htoL hn_log (by simp [cs', heqn])
        (fun m _ n' hn' => hrec_ne (log.take m) n' (fun he => hfresh (he ▸ mem_names_take hn')))
        idx c hget hend hns
  -- 8. Pairwise timestamps
  · rw [List.pairwise_append]
    refine ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb ta tb hta htb => ?_⟩
    rw [List.mem_singleton] at hb; subst hb
    exact htime a ha ta tb hta htb

/-! ## `hostReads_snoc_existing_conn`: extend current live incarnation of `nm ∈ names log` -/

theorem hostReads_snoc_existing_conn {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (HostEv M)} {cs : Nat → List (Inc M)}
    (hreads : HostReads cfgOf secret tolPpm cfg log cs)
    (nm : Nat) (x : Tagged M) (init : List (Inc M)) (inc : Inc M)
    (hmem : nm ∈ names log)
    (hcs_nm : cs nm = init ++ [inc])
    (hend_ns : ended (({ inc with own := inc.own ++ [x.ev] } : Inc M).proto) = true →
      nextStart ({ inc with own := inc.own ++ [x.ev] } : Inc M).toConn = .fresh)
    (hreop : IncReopens cfgOf secret tolPpm (init ++ [{ inc with own := inc.own ++ [x.ev] }]))
    (htag : TagOk inc.pair x)
    (hok : ({ inc with own := inc.own ++ [x.ev] } : Inc M).Ok cfgOf secret tolPpm cfg)
    (hev : EvOk cs log (.conn nm x))
    (hnot_pass : ∀ t la, x.ev ≠ .entry (.user t (.openPassive la)))
    (htime : ∀ a ∈ log, ∀ ta tb, a.time = some ta → x.ev.time = some tb → ta ≤ tb)
    (huniq_tcb : ∀ nm' p, nm' ≠ nm →
      p ∈ (stateOf (init ++ [{ inc with own := inc.own ++ [x.ev] }])
        ((subLog nm log).length + 1) (awaitsAt nm (log ++ [.conn nm x]))).tcbs →
      p ∉ (recordAt cs log nm').tcbs)
    (hact : ∀ t l b r p, x.ev = .entry (.user t (.openActive l b r)) →
      (x.pair = some p ∨ p = inc.pair) →
      ∀ nm', nm' ≠ nm → p ∉ (recordAt cs log nm').tcbs) :
    HostReads cfgOf secret tolPpm cfg (log ++ [.conn nm x])
      (fun n => if n = nm then init ++ [{ inc with own := inc.own ++ [x.ev] }] else cs n) := by
  obtain ⟨hrecs, hev_all, hopen_ok, huniq_all, hact_all, hlisU, htoL, hpw⟩ := hreads
  set inc' : Inc M := { inc with own := inc.own ++ [x.ev] }
  set cs' : Nat → List (Inc M) := fun n => if n = nm then init ++ [inc'] else cs n
  have hrec_nm := hrecs nm hmem
  rw [hcs_nm] at hrec_nm
  obtain ⟨hfirst, hlink, hplink, _, _, hflat, hpw_sub, htag_sub, hok_sub⟩ := hrec_nm
  have htot : (subLog nm log).length = totalOwn (init ++ [inc]) := by
    have hlen := congrArg List.length hflat
    simpa [totalOwn] using hlen
  have hrec_pre : ∀ k, ∀ n, recordAt cs' (log.take k) n = recordAt cs (log.take k) n := by
    intro k n
    unfold recordAt
    by_cases hn : n = nm
    · subst n
      simp only [cs', ↓reduceIte, hcs_nm]
      have hle : (subLog nm (log.take k)).length ≤ totalOwn (init ++ [inc]) := by
        rw [← htot]; exact subLog_length_take_le nm log k
      exact stateOf_snoc_own_extend_le init inc x.ev hle (awaitsAt nm (log.take k))
    · simp [cs', hn]
  have hts_pre : ∀ k, ∀ n, tsForNewAt cs' (log.take k) n = tsForNewAt cs (log.take k) n := by
    intro k n
    unfold tsForNewAt
    by_cases hn : n = nm
    · subst n
      simp only [cs', ↓reduceIte, hcs_nm]
      have hle : (subLog nm (log.take k)).length ≤ totalOwn (init ++ [inc]) := by
        rw [← htot]; exact subLog_length_take_le nm log k
      exact tsForNew_current_snoc_own_extend_le init inc x.ev hle
    · simp [cs', hn]
  have hcurrent_pre : ∀ k n,
      (current (cs' n) (subLog n (log.take k)).length).map hardIcmpKey =
        (current (cs n) (subLog n (log.take k)).length).map hardIcmpKey := by
    intro k n
    by_cases hn : n = nm
    · subst n
      simp only [cs', ↓reduceIte, hcs_nm]
      generalize hk : (subLog nm (log.take k)).length = j
      have hle : j ≤ totalOwn (init ++ [inc]) := by
        rw [← hk, ← htot]
        exact subLog_length_take_le nm log k
      exact hardIcmpKey_current_snoc_own_extend_le init inc x.ev hle
    · simp [cs', hn]
  have hheld_pre : ∀ k, held cs' (log.take k) = held cs (log.take k) := by
    intro k
    unfold held
    congr 1
    · apply List.flatMap_congr; intro n _; rw [hrec_pre k n]
    · apply List.flatMap_congr; intro n _; rw [hrec_pre k n]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. RecReads
  · intro n hn
    rw [names_append] at hn
    by_cases hne : n = nm
    · subst n
      simp only [cs', ↓reduceIte]
      rw [subLog_snoc_eq]
      refine ⟨?_, ?_, ?_, hreop, ?_, ?_, ?_, ?_, ?_⟩
      · cases init with
        | nil =>
          rcases hfirst with ⟨c, rest, heq, hst, hcr⟩
          simp only [List.nil_append, List.cons.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          exact ⟨inc', [], rfl, hst, hcr⟩
        | cons a ds =>
          rcases hfirst with ⟨c, rest, heq, hst, hcr⟩
          simp only [List.cons_append, List.cons.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          exact ⟨a, ds ++ [inc'], rfl, hst, hcr⟩
      · rw [List.map_append] at hlink ⊢
        simpa [Inc.toConn, inc'] using linked_snoc_own_extend none (init.map Inc.toConn) inc.toConn x.ev hlink
      · exact pairsLinked_snoc_own_extend init inc x.ev hplink
      · intro c hc
        rw [List.getLast?_append_of_ne_nil _ (by simp)] at hc
        simp only [List.getLast?_singleton, Option.some.injEq] at hc
        subst hc
        exact fun he => Or.inl (hend_ns he)
      · simp only [List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton,
          inc', ← List.append_assoc]
        rw [List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton] at hflat
        rw [hflat]
      · simp only [List.map_append, List.map_singleton]
        rw [List.pairwise_append]
        refine ⟨hpw_sub, List.pairwise_singleton _ _, fun a ha b hb ta tb hta htb => ?_⟩
        rw [List.mem_singleton] at hb; subst hb
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
        exact htime (.conn nm y) (mem_conn_of_mem_subLog hy) ta tb hta htb
      · intro k y hk
        by_cases hlt : k < (subLog nm log).length
        · rw [List.getElem?_append_left hlt] at hk
          obtain ⟨c, hc, ht⟩ := htag_sub k y hk
          by_cases hki : k < totalOwn init
          · rw [incAt_append_left init [inc'] hki]
            rw [incAt_append_left init [inc] hki] at hc
            exact ⟨c, hc, ht⟩
          · have hge : totalOwn init ≤ k := by omega
            rw [incAt_append_right init [inc'] hge]
            rw [incAt_append_right init [inc] hge] at hc
            have hlt_own : k - totalOwn init < inc.own.length := by
              rw [htot, totalOwn_append, totalOwn_cons, totalOwn_nil] at hlt; omega
            simp only [incAt, hlt_own, ↓reduceIte, Option.some.injEq] at hc
            subst hc
            have hlt_own' : k - totalOwn init < inc'.own.length := by simp [inc']; omega
            exact ⟨inc', by simp [incAt, hlt_own'], ht⟩
        · have heq : k = (subLog nm log).length := by
            have hlen := (List.getElem?_eq_some_iff.mp hk).1
            simp only [List.length_append, List.length_singleton] at hlen; omega
          subst heq
          rw [List.getElem?_append_right (Nat.le_refl _)] at hk
          simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hk
          subst hk
          have hge : totalOwn init ≤ (subLog nm log).length := by
            rw [htot, totalOwn_append]; omega
          rw [incAt_append_right init [inc'] hge]
          have hsub_eq : (subLog nm log).length - totalOwn init = inc.own.length := by
            rw [htot, totalOwn_append, totalOwn_cons, totalOwn_nil]; omega
          have hlt_own' : (subLog nm log).length - totalOwn init < inc'.own.length := by
            simp [inc', hsub_eq]
          exact ⟨inc', by simp [incAt, hlt_own'], htag⟩
      · intro c hc
        rcases List.mem_append.mp hc with hci | hcl
        · exact hok_sub c (List.mem_append_left _ hci)
        · rw [List.mem_singleton] at hcl; subst hcl; exact hok
    · simp only [cs', hne, ↓reduceIte]
      rw [subLog_snoc_ne (Ne.symm hne)]
      rcases List.mem_append.mp hn with hn_old | hn_new
      · exact hrecs n hn_old
      · simp only [names, List.mem_singleton] at hn_new
        exact False.elim (hne hn_new)
  -- 2. EvOk
  · intro i e hi
    by_cases hlt : i < log.length
    · rw [List.getElem?_append_left hlt] at hi
      rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
      exact evOk_congr (hheld_pre i).symm (fun n _ => (hrec_pre i n).symm)
        (fun n _ _ => (hrec_pre i n).symm) (fun n _ => (hts_pre i n).symm)
        (fun n _ _ => (hts_pre i n).symm) (fun n _ _ => (hcurrent_pre i n).symm)
        (hev_all i e hi)
    · have heq : i = log.length := by
        have hlen := (List.getElem?_eq_some_iff.mp hi).1
        simp only [List.length_append, List.length_singleton] at hlen; omega
      subst heq
      rw [List.getElem?_append_right (Nat.le_refl _)] at hi
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
      exact evOk_congr (by simpa using (hheld_pre log.length).symm)
        (fun n _ => by simpa using (hrec_pre log.length n).symm)
        (fun n _ _ => by simpa using (hrec_pre log.length n).symm)
        (fun n _ => by simpa using (hts_pre log.length n).symm)
        (fun n _ _ => by simpa using (hts_pre log.length n).symm)
        (fun n _ _ => by simpa using (hcurrent_pre log.length n).symm) hev
  -- 3. IncHostOpenOk
  · refine ⟨?_, ?_⟩
    · intro i n y hi hpass j hji y' hj
      by_cases hilt : i < log.length
      · rw [List.getElem?_append_left hilt] at hi
        rw [List.getElem?_append_left (by omega)] at hj
        exact hopen_ok.1 i n y hi hpass j hji y' hj
      · have heq : i = log.length := by
          have hlen := (List.getElem?_eq_some_iff.mp hi).1
          simp only [List.length_append, List.length_singleton] at hlen; omega
        subst heq
        rw [List.getElem?_append_right (Nat.le_refl _)] at hi
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq,
          HostEv.conn.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        rcases hpass with ⟨t0, la, heq⟩
        exact False.elim (hnot_pass t0 la heq)
    · intro i t0 l la hi
      have hilt : i < log.length := by
        by_contra hge
        have hlen := (List.getElem?_eq_some_iff.mp hi).1
        simp only [List.length_append, List.length_singleton] at hlen
        have heq : i = log.length := by omega
        subst heq
        rw [List.getElem?_append_right (Nat.le_refl _)] at hi
        simp at hi
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (Nat.le_of_lt hilt)]
      obtain ⟨n, hn, c, evs, hcur, hend, hns, hnr, hdisj⟩ := hopen_ok.2 i t0 l la hi
      by_cases hne : n = nm
      · subst n
        simp only [cs', ↓reduceIte]
        have hle : (subLog nm (log.take i)).length ≤ totalOwn (init ++ [inc]) := by
          rw [← htot]; exact subLog_length_take_le nm log i
        rw [hcs_nm] at hcur
        have hcur' := current_snoc_own_extend_le init inc x.ev hle
        rw [hcur] at hcur'
        simp only [Option.map_some] at hcur'
        by_cases hlt_init : (subLog nm (log.take i)).length < totalOwn init
        · simp only [hlt_init, ↓reduceIte] at hcur'
          exact ⟨nm, hn, c, evs, by simpa [cs'] using hcur', hend, hns, hnr, hdisj⟩
        · simp only [hlt_init, ↓reduceIte] at hcur'
          have hge_init : totalOwn init ≤ (subLog nm (log.take i)).length := by omega
          rw [current_append_right init [inc] (by simp) hge_init] at hcur
          simp only [current, Option.some.injEq, Prod.mk.injEq] at hcur
          obtain ⟨rfl, rfl⟩ := hcur
          exact ⟨nm, hn, inc', _, by simpa [cs'] using hcur', hend, hns, hnr, hdisj⟩
      · exact ⟨n, hn, c, evs, by simpa [cs', hne] using hcur, hend, hns, hnr, hdisj⟩
  -- 4. unique_tcb
  · intro i nm₁ nm₂ p hne hp1
    by_cases hle : i ≤ log.length
    · rw [List.take_append_of_le_length hle] at hp1 ⊢
      rw [hrec_pre i nm₁] at hp1
      rw [hrec_pre i nm₂]
      exact huniq_all i nm₁ nm₂ p hne hp1
    · have hge : (log ++ [HostEv.conn nm x]).length ≤ i := by simp; omega
      rw [List.take_of_length_le hge] at hp1 ⊢
      by_cases h1 : nm₁ = nm
      · subst nm₁
        have hne2 : nm₂ ≠ nm := Ne.symm hne
        have hr1 : recordAt cs' (log ++ [.conn nm x]) nm =
            stateOf (init ++ [inc']) ((subLog nm log).length + 1) (awaitsAt nm (log ++ [.conn nm x])) := by
          simp [recordAt, cs', subLog_snoc_eq]
        rw [hr1] at hp1
        have hr2 : recordAt cs' (log ++ [.conn nm x]) nm₂ = recordAt cs log nm₂ := by
          simp [recordAt, cs', hne2, subLog_snoc_ne (Ne.symm hne2), awaitsAt_snoc_ne (Ne.symm hne2)]
        rw [hr2]
        exact huniq_tcb nm₂ p hne2 hp1
      · by_cases h2 : nm₂ = nm
        · subst nm₂
          have hr1 : recordAt cs' (log ++ [.conn nm x]) nm₁ = recordAt cs log nm₁ := by
            simp [recordAt, cs', h1, subLog_snoc_ne (Ne.symm h1), awaitsAt_snoc_ne (Ne.symm h1)]
          rw [hr1] at hp1
          have hr2 : recordAt cs' (log ++ [.conn nm x]) nm =
              stateOf (init ++ [inc']) ((subLog nm log).length + 1) (awaitsAt nm (log ++ [.conn nm x])) := by
            simp [recordAt, cs', subLog_snoc_eq]
          rw [hr2]
          intro hp2
          exact huniq_tcb nm₁ p h1 hp2 hp1
        · have hr1 : recordAt cs' (log ++ [.conn nm x]) nm₁ = recordAt cs log nm₁ := by
            simp [recordAt, cs', h1, subLog_snoc_ne (Ne.symm h1), awaitsAt_snoc_ne (Ne.symm h1)]
          have hr2 : recordAt cs' (log ++ [.conn nm x]) nm₂ = recordAt cs log nm₂ := by
            simp [recordAt, cs', h2, subLog_snoc_ne (Ne.symm h2), awaitsAt_snoc_ne (Ne.symm h2)]
          rw [hr1] at hp1
          rw [hr2]
          have := huniq_all log.length nm₁ nm₂ p hne
          simpa using this (by simpa using hp1)
  -- 5. active open collision freedom
  · intro i n y t0 l b r p hi hy hp nm' hne
    by_cases hlt : i < log.length
    · rw [List.getElem?_append_left hlt] at hi
      rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hp ⊢
      rw [hrec_pre i nm']
      have hp' : y.pair = some p ∨ ∃ c, incAt (cs n) (subLog n (log.take i)).length = some c ∧ c.pair = p := by
        rcases hp with hx | ⟨c, hc, hcp⟩
        · exact Or.inl hx
        · right
          by_cases hn : n = nm
          · subst n
            simp only [cs', ↓reduceIte] at hc
            rw [hcs_nm]
            have hle_lt : (subLog nm (log.take i)).length < (subLog nm log).length := by
              have hsp : log = log.take i ++ (log.drop i) := (List.take_append_drop i log).symm
              have hdrop : ∃ rest, log.drop i = .conn nm y :: rest := by
                have hd := List.drop_eq_getElem_cons (l := log) (i := i) (by omega)
                have hget : log[i]'(by omega) = .conn nm y := by
                  rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hi; exact hi
                exact ⟨log.drop (i + 1), by rw [hd, hget]⟩
              obtain ⟨rest, hrest⟩ := hdrop
              conv_rhs => rw [hsp, subLog_append, hrest]
              simp [subLog]
            by_cases hki : (subLog nm (log.take i)).length < totalOwn init
            · rw [incAt_append_left init [inc'] hki] at hc
              rw [incAt_append_left init [inc] hki]
              exact ⟨c, hc, hcp⟩
            · have hge : totalOwn init ≤ (subLog nm (log.take i)).length := by omega
              rw [incAt_append_right init [inc'] hge] at hc
              rw [incAt_append_right init [inc] hge]
              have hlt_own : (subLog nm (log.take i)).length - totalOwn init < inc.own.length := by
                rw [htot, totalOwn_append, totalOwn_cons, totalOwn_nil] at hle_lt; omega
              have hlt_own' : (subLog nm (log.take i)).length - totalOwn init < inc'.own.length := by
                simp [inc']; omega
              simp only [incAt, hlt_own', ↓reduceIte, Option.some.injEq] at hc
              subst hc
              exact ⟨inc, by simp [incAt, hlt_own], hcp⟩
          · simp only [cs', hn, ↓reduceIte] at hc
            exact ⟨c, hc, hcp⟩
      exact hact_all i n y t0 l b r p hi hy hp' nm' hne
    · have heq : i = log.length := by
        have hlen := (List.getElem?_eq_some_iff.mp hi).1
        simp only [List.length_append, List.length_singleton] at hlen; omega
      subst heq
      rw [List.getElem?_append_right (Nat.le_refl _)] at hi
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq,
        HostEv.conn.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at hp ⊢
      have hrec_log : recordAt cs' log nm' = recordAt cs log nm' := by
        simpa using hrec_pre log.length nm'
      rw [hrec_log]
      have hp' : x.pair = some p ∨ p = inc.pair := by
        rcases hp with hx | ⟨c, hc, hcp⟩
        · exact Or.inl hx
        · simp only [cs', ↓reduceIte] at hc
          have hge : totalOwn init ≤ (subLog nm log).length := by rw [htot, totalOwn_append]; omega
          rw [incAt_append_right init [inc'] hge] at hc
          have hsub_eq : (subLog nm log).length - totalOwn init = inc.own.length := by
            rw [htot, totalOwn_append, totalOwn_cons, totalOwn_nil]; omega
          have hlt_own' : (subLog nm log).length - totalOwn init < inc'.own.length := by
            simp [inc', hsub_eq]
          simp only [incAt, hlt_own', ↓reduceIte, Option.some.injEq] at hc
          subst hc
          exact Or.inr hcp.symm
      exact hact t0 l b r p hy hp' nm' hne
  refine ⟨?_, ?_, ?_⟩
  -- 6. Listener uniqueness: the event is no passive OPEN, so `nm` listens on
  -- nothing new after it.
  · intro i n1 n2 aw1 aw2 hne h1 h2
    by_cases hle : i ≤ log.length
    · rw [List.take_append_of_le_length hle, hrec_pre i n1] at h1
      rw [List.take_append_of_le_length hle, hrec_pre i n2] at h2
      exact hlisU i n1 n2 aw1 aw2 hne h1 h2
    · have hge : (log ++ [HostEv.conn nm x]).length ≤ i := by simp; omega
      rw [List.take_of_length_le hge] at h1 h2
      have hlis_end : ∀ n' w, w ∈ (recordAt cs' (log ++ [.conn nm x]) n').listening →
          w ∈ (recordAt cs (log.take log.length) n').listening := by
        intro n' w hw
        rw [List.take_length]
        by_cases hn' : n' = nm
        · subst n'
          have hr1 : recordAt cs' (log ++ [.conn nm x]) nm =
              stateOf (init ++ [inc']) (totalOwn (init ++ [inc]) + 1)
                (awaitsAt nm (log ++ [.conn nm x])) := by
            simp only [recordAt, cs', ↓reduceIte]
            rw [subLog_snoc_eq, List.length_append, List.length_singleton, htot]
          have hr0 : recordAt cs log nm =
              stateOf (init ++ [inc]) (totalOwn (init ++ [inc])) (awaitsAt nm log) := by
            simp only [recordAt]; rw [hcs_nm, htot]
          rw [hr1] at hw; rw [hr0]
          exact listening_snoc_extend_sub init inc x.ev _ _ hnot_pass
            (awaitsAt_snoc_non_open nm log x) w hw
        · have hr : recordAt cs' (log ++ [.conn nm x]) n' = recordAt cs log n' := by
            simp [recordAt, cs', hn', subLog_snoc_ne (Ne.symm hn'), awaitsAt_snoc_ne (Ne.symm hn')]
          rw [hr] at hw; exact hw
      exact hlisU log.length n1 n2 aw1 aw2 hne (hlis_end n1 aw1 h1) (hlis_end n2 aw2 h2)
  -- 7. `ToListenOk`: the extended log has not ended with `toListen`; every
  -- earlier log and every prefix state is as before.
  · intro n hn idx c hget hend hns
    by_cases heqn : n = nm
    · subst n
      simp only [cs', ↓reduceIte] at hget ⊢
      by_cases hidx : idx < init.length
      · have hget_old : (init ++ [inc])[idx]? = some c := by
          rw [List.getElem?_append_left hidx]; rwa [List.getElem?_append_left hidx] at hget
        have htake_eq : (init ++ [inc']).take (idx + 1) = (init ++ [inc]).take (idx + 1) := by
          rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
        obtain ⟨hk1, hkle⟩ := toListen_k_bounds (subLog nm log) (init ++ [inc]) idx c hfirst hlink
          hflat hget_old hend
        have hbe := blocked_snoc_iff log (.conn nm x) cs cs' nm _ hk1 hkle
          (fun m _ n' _ => hrec_pre m n')
        have h0 := htoL nm hmem idx c (by rw [hcs_nm]; exact hget_old) hend hns
        rw [hcs_nm] at h0
        rw [htake_eq]
        dsimp only at h0 ⊢
        by_cases hnext : idx + 1 < init.length
        · rw [List.getElem?_append_left hnext] at h0 ⊢
          cases h2 : init[idx + 1]? with
          | none => rw [h2] at h0; exact hbe.mpr h0
          | some d =>
            rw [h2] at h0
            exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
        · have hidx_eq : idx + 1 = init.length := by omega
          have hg1 : (init ++ [inc'])[idx + 1]? = some inc' := by
            rw [hidx_eq, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
          have hg0 : (init ++ [inc])[idx + 1]? = some inc := by
            rw [hidx_eq, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
          rw [hg0] at h0
          rw [hg1]
          exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
      · have hidx_eq : idx = init.length := by
          have hlt := (List.getElem?_eq_some_iff.mp hget).1
          simp only [List.length_append, List.length_singleton] at hlt; omega
        subst hidx_eq
        rw [List.getElem?_append_right (le_refl _), Nat.sub_self] at hget
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget
        cases ((hend_ns hend).symm.trans hns)
    · have hn_log : n ∈ names log := by
        rw [names_append] at hn
        rcases List.mem_append.mp hn with h | h
        · exact h
        · simp [names] at h; exact absurd h heqn
      exact toListenOk_at_old (.conn nm x) n (hrecs n hn_log) htoL hn_log (by simp [cs', heqn])
        (fun m _ n' _ => hrec_pre m n') idx c hget hend hns
  -- 8. Pairwise timestamps
  · rw [List.pairwise_append]
    refine ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb ta tb hta htb => ?_⟩
    rw [List.mem_singleton] at hb; subst hb
    exact htime a ha ta tb hta htb

/-! ## Involution alpha-renaming of record IDs (`swapId`, `HostEv.swapName`) -/

/-- Involution swapping two record IDs `a` and `b`. -/
def swapId (a b n : Nat) : Nat :=
  if n = a then b else if n = b then a else n

theorem swapId_invol (a b n : Nat) : swapId a b (swapId a b n) = n := by
  unfold swapId
  by_cases ha : n = a
  · subst a; by_cases hbn : b = n <;> simp [hbn]
  · by_cases hb : n = b
    · subst b; simp [ha]
    · simp [ha, hb]

theorem swapId_inj (a b : Nat) {n1 n2 : Nat} (h : swapId a b n1 = swapId a b n2) : n1 = n2 := by
  have := congrArg (swapId a b) h
  simpa [swapId_invol] using this

/-- Apply `swapId a b` to the record ID carried by a `HostEv`. -/
def swapHostEv {M : Type} (a b : Nat) : HostEv M → HostEv M
  | .conn nm x => .conn (swapId a b nm) x
  | .listen t nm arr r => .listen t (swapId a b nm) arr r
  | e => e

theorem swapHostEv_time {M : Type} (a b : Nat) (e : HostEv M) :
    (swapHostEv a b e).time = e.time := by
  cases e <;> rfl

theorem names_map_swapHostEv {M : Type} (a b : Nat) (l : List (HostEv M)) :
    names (l.map (swapHostEv a b)) = (names l).map (swapId a b) := by
  induction l with
  | nil => rfl
  | cons e rest ih =>
    cases e <;> simp [swapHostEv, names, ih]

theorem subLog_map_swapHostEv {M : Type} (a b nm : Nat) (l : List (HostEv M)) :
    subLog nm (l.map (swapHostEv a b)) = subLog (swapId a b nm) l := by
  induction l with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | conn n x =>
      simp only [List.map_cons, swapHostEv, subLog]
      have hiff : swapId a b n = nm ↔ n = swapId a b nm := by
        constructor
        · intro h; rw [← h, swapId_invol]
        · intro h; rw [h, swapId_invol]
      by_cases h : swapId a b n = nm
      · have h' := hiff.mp h; simp [h, h', ih, swapId_invol]
      · have h' : n ≠ swapId a b nm := fun hc => h (hiff.mpr hc)
        simp [h, h', ih]
    | _ => simp [swapHostEv, subLog, ih]

theorem awaitsAt_map_swapHostEv {M : Type} (a b nm : Nat) (l : List (HostEv M)) :
    awaitsAt nm (l.map (swapHostEv a b)) = awaitsAt (swapId a b nm) l := by
  simp [awaitsAt, subLog_map_swapHostEv]

theorem recordAt_map_swapHostEv {M : Type} (a b nm : Nat)
    (cs : Nat → List (Inc M)) (l : List (HostEv M)) :
    recordAt (fun n => cs (swapId a b n)) (l.map (swapHostEv a b)) nm =
      recordAt cs l (swapId a b nm) := by
  simp [recordAt, subLog_map_swapHostEv, awaitsAt_map_swapHostEv]

theorem tsForNewAt_map_swapHostEv {M : Type} (a b nm : Nat)
    (cs : Nat → List (Inc M)) (l : List (HostEv M)) :
    tsForNewAt (fun n => cs (swapId a b n)) (l.map (swapHostEv a b)) nm =
      tsForNewAt cs l (swapId a b nm) := by
  simp [tsForNewAt, subLog_map_swapHostEv]

theorem held_map_swapHostEv {M : Type} (a b : Nat)
    (cs : Nat → List (Inc M)) (l : List (HostEv M)) :
    held (fun n => cs (swapId a b n)) (l.map (swapHostEv a b)) = held cs l := by
  unfold held
  rw [names_map_swapHostEv, List.flatMap_map, List.flatMap_map]
  congr 1
  · apply List.flatMap_congr; intro n _
    simp [recordAt_map_swapHostEv, swapId_invol]
  · apply List.flatMap_congr; intro n _
    simp [recordAt_map_swapHostEv, swapId_invol]

theorem hostPrefixAt_map_swapHostEv {M : Type} (a b nm : Nat) (l : List (HostEv M)) (k : Nat) :
    hostPrefixAt nm (l.map (swapHostEv a b)) k =
      (hostPrefixAt (swapId a b nm) l k).map (swapHostEv a b) := by
  induction l generalizing k with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | conn n x =>
      simp only [List.map_cons, swapHostEv, hostPrefixAt]
      have hiff : swapId a b n = nm ↔ n = swapId a b nm := by
        constructor
        · intro h; rw [← h, swapId_invol]
        · intro h; rw [h, swapId_invol]
      by_cases h : swapId a b n = nm
      · have h' := hiff.mp h
        by_cases hk : k ≤ 1
        · simp [h, h', hk, swapId_invol]
        · simp [h, h', hk, ih, swapHostEv, swapId_invol]
      · have h' : n ≠ swapId a b nm := fun hc => h (hiff.mpr hc)
        simp [h, h', ih, swapHostEv, swapId_invol]
    | _ => simp [swapHostEv, hostPrefixAt, ih]

theorem blocked_map_swap_iff {M : Type} (a b n0 : Nat) (cs : Nat → List (Inc M))
    (pre : List (HostEv M)) :
    ((∃ aw, awaitsAt (swapId a b n0) (pre.map (swapHostEv a b)) = some aw ∧
        otherListenerAt (fun n => cs (swapId a b n)) (pre.map (swapHostEv a b)) (swapId a b n0) aw) ↔
      (∃ aw, awaitsAt n0 pre = some aw ∧ otherListenerAt cs pre n0 aw)) := by
  constructor
  · rintro ⟨aw, haw, nm', hnm', hne, aw', hmem, hov⟩
    rw [awaitsAt_map_swapHostEv, swapId_invol] at haw
    rw [names_map_swapHostEv, List.mem_map] at hnm'
    obtain ⟨m0, hm0, rfl⟩ := hnm'
    rw [recordAt_map_swapHostEv, swapId_invol] at hmem
    exact ⟨aw, haw, m0, hm0, fun h => hne (congrArg (swapId a b) h), aw', hmem, hov⟩
  · rintro ⟨aw, haw, m0, hm0, hne, aw', hmem, hov⟩
    refine ⟨aw, by rw [awaitsAt_map_swapHostEv, swapId_invol]; exact haw, swapId a b m0, ?_,
      fun h => hne (swapId_inj a b h), aw', ?_, hov⟩
    · rw [names_map_swapHostEv]; exact List.mem_map_of_mem hm0
    · rw [recordAt_map_swapHostEv, swapId_invol]; exact hmem

/-- Swapping two record IDs across an entire host log preserves `HostReads` identically. -/
theorem hostReads_map_swapHostEv {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (HostEv M)} {cs : Nat → List (Inc M)} (a b : Nat)
    (hreads : HostReads cfgOf secret tolPpm cfg log cs) :
    HostReads cfgOf secret tolPpm cfg (log.map (swapHostEv a b)) (fun n => cs (swapId a b n)) := by
  obtain ⟨hrecs, hev_all, hopen_ok, huniq_all, hact_all, hlisU, htoL, hpw⟩ := hreads
  set cs' : Nat → List (Inc M) := fun n => cs (swapId a b n)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro nm hnm
    rw [names_map_swapHostEv, List.mem_map] at hnm
    obtain ⟨n0, hn0, rfl⟩ := hnm
    rw [subLog_map_swapHostEv]
    simp only [cs', swapId_invol]
    exact hrecs n0 hn0
  · intro i e hi
    rw [List.getElem?_map] at hi
    cases he0 : log[i]? with
    | none => rw [he0] at hi; cases hi
    | some e0 =>
      rw [he0] at hi
      simp only [Option.map_some, Option.some.injEq] at hi
      subst hi
      have htake : (log.map (swapHostEv a b)).take i = (log.take i).map (swapHostEv a b) := by
        rw [List.map_take]
      rw [htake]
      have hev0 := hev_all i e0 he0
      cases e0 with
      | conn nm x =>
        rcases x with ⟨xp, xo, xev⟩
        dsimp only [swapHostEv]
        unfold EvOk at hev0 ⊢
        dsimp only at hev0 ⊢
        have hheld := held_map_swapHostEv a b cs (log.take i)
        have hrec := recordAt_map_swapHostEv a b (swapId a b nm) cs (log.take i)
        rw [swapId_invol] at hrec
        cases xev with
        | entry ent =>
          cases ent with
          | received r m =>
            cases xp with
            | none => exact hev0
            | some p =>
              obtain ⟨w, hd, hh, hl⟩ := hev0
              refine ⟨w, by rwa [hheld], ?_, hl⟩
              cases w with
              | tcb q => unfold Holds at hh ⊢; rwa [hrec]
              | listen l => unfold Holds at hh ⊢; rwa [hrec]
              | _ => exact hh
          | icmp t ie =>
            obtain ⟨p, h1, h2, hh, h3⟩ := hev0
            exact ⟨p, h1, h2, by unfold Holds at hh ⊢; rwa [hrec], h3⟩
          | wire event =>
            cases event with
            | closed t cause =>
              cases cause with
              | hardIcmp passive =>
                unfold HardIcmpCloseOk at hev0 ⊢
                simpa only [cs', subLog_map_swapHostEv, swapId_invol] using hev0
              | _ => exact hev0
            | _ => exact hev0
          | _ => exact hev0
        | dropped _ _ _ =>
          cases xp with
          | none => exact hev0
          | some p => unfold Holds at hev0 ⊢; rwa [hrec]
        | reset _ _ _ =>
          cases xp with
          | none => exact hev0
          | some p => unfold Holds at hev0 ⊢; rwa [hrec]
      | closed t arr r =>
        dsimp only [swapHostEv]
        unfold EvOk at hev0 ⊢
        rwa [held_map_swapHostEv]
      | listen t nm arr r =>
        dsimp only [swapHostEv]
        unfold EvOk at hev0 ⊢
        obtain ⟨h1, h2, h3, l, hd, hh, hok⟩ := hev0
        have hrec := recordAt_map_swapHostEv a b (swapId a b nm) cs (log.take i)
        rw [swapId_invol] at hrec
        have hts := tsForNewAt_map_swapHostEv a b (swapId a b nm) cs (log.take i)
        rw [swapId_invol] at hts
        exact ⟨h1, h2, h3, l, by rwa [held_map_swapHostEv], by unfold Holds at hh ⊢; rwa [hrec],
          by rw [hts]; exact hok⟩
      | ignored t arr =>
        dsimp only [swapHostEv]
        unfold EvOk at hev0 ⊢
        rwa [held_map_swapHostEv]
      | discarded _ _ _ _ _ => exact hev0
      | refused _ _ _ _ => exact hev0
  · refine ⟨?_, ?_⟩
    · intro i nm x hi hpass j hji x' hj
      rw [List.getElem?_map] at hi hj
      cases he1 : log[i]? with
      | none => rw [he1] at hi; cases hi
      | some e1 =>
        rw [he1] at hi
        cases e1 with
        | conn n1 x1 =>
          simp only [Option.map_some, Option.some.injEq, swapHostEv, HostEv.conn.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          cases he2 : log[j]? with
          | none => rw [he2] at hj; cases hj
          | some e2 =>
            rw [he2] at hj
            cases e2 with
            | conn n2 x2 =>
              simp only [Option.map_some, Option.some.injEq, swapHostEv, HostEv.conn.injEq] at hj
              obtain ⟨hn_eq, rfl⟩ := hj
              have : n2 = n1 := swapId_inj a b hn_eq
              subst n2
              exact hopen_ok.1 i n1 x1 he1 hpass j hji x2 he2
            | _ => simp [swapHostEv] at hj
        | _ => simp [swapHostEv] at hi
    · intro i t0 l la hi
      rw [List.getElem?_map] at hi
      cases he0 : log[i]? with
      | none => rw [he0] at hi; cases hi
      | some e0 =>
        rw [he0] at hi
        cases e0 with
        | refused t1 l1 la1 why1 =>
          simp only [Option.map_some, Option.some.injEq, swapHostEv, HostEv.refused.injEq] at hi
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hi
          rw [← List.map_take]
          obtain ⟨nm, hnm, c, evs, hcur, hend, hns, hnr, hdisj⟩ := hopen_ok.2 i t1 l1 la1 he0
          refine ⟨swapId a b nm, ?_, c, evs, ?_, hend, hns, hnr, ?_⟩
          · rw [names_map_swapHostEv]; exact List.mem_map_of_mem hnm
          · rw [subLog_map_swapHostEv]; simp only [cs', swapId_invol]; exact hcur
          · rcases hdisj with ⟨hph, hlis, aw, haw, hport⟩ | hne
            · left; exact ⟨hph, hlis, aw, by rw [awaitsAt_map_swapHostEv, swapId_invol]; exact haw, hport⟩
            · right; exact hne
        | _ => simp [swapHostEv] at hi
  · intro i nm₁ nm₂ p hne hp1
    rw [← List.map_take, recordAt_map_swapHostEv] at hp1 ⊢
    exact huniq_all i (swapId a b nm₁) (swapId a b nm₂) p (fun hc => hne (swapId_inj a b hc)) hp1
  · intro i nm x t0 l b0 r p hi hx hp nm' hne
    rw [List.getElem?_map] at hi
    cases he0 : log[i]? with
    | none => rw [he0] at hi; cases hi
    | some e0 =>
      rw [he0] at hi
      cases e0 with
      | conn n0 x0 =>
        simp only [Option.map_some, Option.some.injEq, swapHostEv, HostEv.conn.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        rw [← List.map_take, subLog_map_swapHostEv] at hp
        simp only [cs', swapId_invol] at hp
        rw [← List.map_take, recordAt_map_swapHostEv]
        exact hact_all i n0 x0 t0 l b0 r p he0 hx hp (swapId a b nm')
          (fun hc => hne (by rw [← hc, swapId_invol]))
      | _ => simp [swapHostEv] at hi
  refine ⟨?_, ?_, ?_⟩
  · intro i nm₁ nm₂ aw1 aw2 hne h1 h2
    rw [← List.map_take, recordAt_map_swapHostEv] at h1 h2
    exact hlisU i (swapId a b nm₁) (swapId a b nm₂) aw1 aw2 (fun hc => hne (swapId_inj a b hc)) h1 h2
  · intro n hn idx c hget hend hns
    rw [names_map_swapHostEv, List.mem_map] at hn
    obtain ⟨n0, hn0, rfl⟩ := hn
    have hcs0 : cs' (swapId a b n0) = cs n0 := by simp only [cs', swapId_invol]
    rw [hcs0] at hget ⊢
    have h0 := htoL n0 hn0 idx c hget hend hns
    dsimp only at h0 ⊢
    rw [hostPrefixAt_map_swapHostEv, swapId_invol]
    have hbe := blocked_map_swap_iff a b n0 cs
      (hostPrefixAt n0 log (((cs n0).take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0))
    cases h2 : (cs n0)[idx + 1]? with
    | none => rw [h2] at h0; exact hbe.mpr h0
    | some d =>
      rw [h2] at h0
      exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
  · rw [List.pairwise_map]
    refine List.Pairwise.imp (fun {e1 e2} h ta tb hta htb => ?_) hpw
    rw [swapHostEv_time] at hta htb
    exact h ta tb hta htb

/-- Any event in a valid `HostReads` prefix `pre` whose names avoid `{a, b}` is
unchanged by `swapHostEv a b`. -/
theorem map_swapHostEv_eq_of_fresh {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {pre : List (HostEv M)} {cs : Nat → List (Inc M)} (a b : Nat)
    (hreads : HostReads cfgOf secret tolPpm cfg pre cs)
    (ha : a ∉ names pre) (hb : b ∉ names pre) :
    pre.map (swapHostEv a b) = pre := by
  have heq : ∀ (i : Nat) (e : HostEv M), pre[i]? = some e → swapHostEv a b e = e := by
    intro i e hi
    cases e with
    | conn nm x =>
      have hmem := mem_names_of_getElem?_conn hi
      have hna : nm ≠ a := fun h => ha (h ▸ hmem)
      have hnb : nm ≠ b := fun h => hb (h ▸ hmem)
      simp [swapHostEv, swapId, hna, hnb]
    | listen t nm arr r =>
      have hev := hreads.2.1 i (.listen t nm arr r) hi
      obtain ⟨-, -, -, l, -, hhold, -⟩ := hev
      have hmem : nm ∈ names pre := by
        apply mem_names_take (i := i)
        unfold Holds recordAt stateOf at hhold
        cases hc : current (cs nm) (subLog nm (pre.take i)).length with
        | none => rw [hc] at hhold; simp at hhold
        | some p =>
          rcases p with ⟨c, lv⟩
          rw [hc] at hhold; dsimp only at hhold
          split at hhold
          · simp at hhold
          · split at hhold
            · split at hhold
              · cases haw : awaitsAt nm (pre.take i) with
                | none => rw [haw] at hhold; simp at hhold
                | some w => exact mem_names_of_awaitsAt_some haw
              · split at hhold <;> simp at hhold
            · simp at hhold
      have hna : nm ≠ a := fun h => ha (h ▸ hmem)
      have hnb : nm ≠ b := fun h => hb (h ▸ hmem)
      simp [swapHostEv, swapId, hna, hnb]
    | _ => rfl
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map]
  cases hi : pre[i]? with
  | none => rfl
  | some e => simp [heq i e hi]

end TcpLayerTopHandshakeHostLog
