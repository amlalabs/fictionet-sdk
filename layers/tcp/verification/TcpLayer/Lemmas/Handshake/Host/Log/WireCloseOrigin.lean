import RfcFormTcpHost

open TcpProtoSpec TcpProtoSpec.HostForm

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeHostLog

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

theorem rtt_cleared_mem_of_entries {M : Type} {t : Nat}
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

theorem linked_no_rtt_cleared {M : Type} {t : Nat} :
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

theorem hardIcmpCloseOk_congr {M : Type} {cs1 cs2 : Nat → List (Inc M)}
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

end TcpLayerTopHandshakeHostLog
