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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopRecoverable: lists of host events: names, subLog and the close origin -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRecoverable

variable {cookies : Option TcpProtoSpec.Cookie.Tag}

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {Message : Type}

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
theorem wire_close_origin_of_calls {Secret : Type} {cfgOf : Secret → NamedConfig}
    {secret : Secret} {tolerance : Nat} {cfg : EndpointConfig}
    {l : List (CallsEv Message)} {cs : Nat → List (Inc Message)}
    {nm : Nat} {inc : Inc Message} {t : Nat}
    (reads : HostReads cfgOf secret tolerance cfg (toHostLog l) cs cookies)
    (named : nm ∈ names (toHostLog l)) (present : inc ∈ cs nm)
    (wireClose : Entry.wire (.closeRequested t) ∈ entries inc.log) :
    ∃ tag, CallsEv.host (.conn nm tag) ∈ l ∧ tag.ev = .entry (.wire (.closeRequested t)) := by
  obtain ⟨tag, member, shape⟩ :=
    TcpLayerTopHandshakeHostLog.wire_close_origin (reads.1 nm named) present wireClose
  exact ⟨tag, wire_close_mem_of_toHostLog shape l (mem_subLog member), shape⟩

#print axioms wire_close_origin_of_calls

variable {M Bf Rn Rw Ow : Type}

open Aeneas Aeneas.Std fictionet_layer_tcp TcpLayerTopInv in
/-- An ESTABLISHED row's active incarnation has no CLOSE request when the
native call history uses the application entry for CLOSE. -/
theorem established_no_close_requested
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (active : ActiveRowInc deviceMtu mem laws s cs l i row inc) (established : row.state = .Established)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) :
    ∀ t, Event.closeRequested t ∉ inc.proto := by
  obtain ⟨slot, _, last, matched⟩ := active
  have tuple : HasFourTuple row.state := by rw [established]; trivial
  have fin := rows.est_fin_none i row slot established
  apply matched.no_close_requested_of_fin_none tuple fin
  intro t wire
  have record := reads.1 _ matched.in_names
  obtain ⟨tag, member, shape⟩ := TcpLayerTopHandshakeHostLog.wire_close_origin record
    (List.mem_of_getLast? last) wire
  exact rel.only_logged.no_wire_close _ tag t (mem_subLog member) shape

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

/-- The host event appears immediately after the record's prefix. -/
theorem subLog_getElem_of_conn {L : List (HostEv Message)} {i nm : Nat} {x : Tagged Message}
    (atNext : L[i]? = some (.conn nm x)) :
    (subLog nm L)[(subLog nm (L.take i)).length]? = some x := by
  obtain ⟨bound, event⟩ := List.getElem?_eq_some_iff.mp atNext
  have split : L.take i ++ .conn nm x :: L.drop (i + 1) = L := by
    rw [← event, ← List.drop_eq_getElem_cons bound, List.take_append_drop]
  conv_lhs => arg 1; rw [← split, subLog_append]
  simp [subLog]

/-- A record's prefix omits the connection event at its next host index. -/
theorem subLog_take_length_lt_of_conn {L : List (HostEv Message)} {i nm : Nat} {x : Tagged Message}
    (atNext : L[i]? = some (.conn nm x)) :
    (subLog nm (L.take i)).length < (subLog nm L).length :=
  (List.getElem?_eq_some_iff.mp (subLog_getElem_of_conn atNext)).1

/-- A quiet extension keeps both host-supplied readings of the connection. -/
theorem incOk_extendOwn_no_receive {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log suffix : List (HostEv Message)} {cs cs' : Nat → List (Inc Message)}
    {nm : Nat} {pre : List (Inc Message)} {c after : Inc Message} {evs : List (Ev Message)}
    (records : cs nm = pre ++ [c]) (updated : cs' nm = pre ++ [after])
    (reads : RecReads cfgOf secret tolPpm cfg (subLog nm log) (cs nm)
      (hostStaleOffer log cs nm) (hostHandedOff log cs nm))
    (carried : after.carried = c.carried) (agreed : after.agreed = c.agreed)
    (pair : after.pair = c.pair) (start : after.start = c.start) (own : after.own = c.own ++ evs)
    (noReceive : ∀ r m, Entry.received r m ∉ entries evs)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete log)
    (newOffsets : ∀ j donor x t y, log.length ≤ j →
      (log ++ suffix)[j]? = some (.conn donor x) → x.ev = .entry (.wire (.closed t .handOff)) →
      (log ++ suffix)[j + 1]? = some (.conn nm y) →
      pre.foldl (fun n d => n + d.own.length) 0 ≤ (subLog nm ((log ++ suffix).take (j + 1))).length)
    (currentFrame : ∀ i n, (current (cs' n) (subLog n (log.take i)).length).map key =
      (current (cs n) (subLog n (log.take i)).length).map key)
    (before : after.Ok cfgOf secret tolPpm cfg (hostStaleOffer log cs nm c) (hostHandedOff log cs nm c)) :
    after.Ok cfgOf secret tolPpm cfg (hostStaleOffer (log ++ suffix) cs' nm after)
      (hostHandedOff (log ++ suffix) cs' nm after) := by
  have listeningFrame (i n : Nat) :
      (recordAt cs' (log.take i) n).listening = (recordAt cs (log.take i) n).listening :=
    congrArg (·.listening) (stateOf_congr (awaitsAt n (log.take i)) (currentFrame i n))
  have handed := incOk_replace_handedOff_extendLast (suf := suffix)
    (tail' := []) records updated (by simp) reads.ownEvents carried agreed pair own
    reads.incOk before complete newOffsets
    (fun i n _ _ _ _ _ => handoffRead_eq_of_current_key (currentFrame i n))
    (fun i _ n _ => listeningFrame i n)
  obtain ⟨net, networkRead, events, trace⟩ := handed
  have timestamp := timestampOfferOkWith_extendLast_no_recv (suf := suffix)
    records updated reads.ownEvents carried agreed pair start own noReceive
    (fun d member => by
      obtain ⟨_, _, _, oldTrace⟩ := reads.incOk d member
      exact oldTrace.timestampOfferOk)
    (fun i _ n _ => ⟨listeningFrame i n, tsForNewAt_eq_of_current_key (currentFrame i n)⟩)
    trace.timestampOfferOk
  exact ⟨net, networkRead, events, trace.replace_timestampOfferOk timestamp⟩

/-- If an append installs a different ISS in an existing handoff recipient,
the new ISS must clear the original donor's sequence floor. -/
def HandoffIssChange (log : List (HostEv Message)) (cs : Nat → List (Inc Message))
    (nm : Nat) (old extended : Inc Message) : Prop :=
  ∀ i donor x t previous previousLog y,
    log[i]? = some (.conn donor x) → x.ev = .entry (.wire (.closed t .handOff)) →
    current (cs donor) (subLog donor (log.take i)).length = some (previous, previousLog) →
    log[i + 1]? = some (.conn nm y) →
    incAt (cs nm) (subLog nm (log.take (i + 1))).length = some old →
    ∀ iss, (sndState extended.agreed extended.proto).iss = some iss →
      (sndState old.agreed old.proto).iss ≠ some iss →
      ReopenIsnOk previous.agreed (proj (entries previousLog)) iss

theorem HandoffIssChange.of_eq {log : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    {nm : Nat} {old extended : Inc Message}
    (same : (sndState extended.agreed extended.proto).iss = (sndState old.agreed old.proto).iss) :
    HandoffIssChange log cs nm old extended := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ iss after different
  exact (different (same.symm.trans after)).elim

/-- Appending ordinary events preserves each completed handoff. Only a
changed ISS in the last incarnation needs a new floor proof. -/
theorem handOffsOk_append_extend_own {log suffix : List (HostEv Message)}
    {cs cs' : Nat → List (Inc Message)} {nm : Nat} {pre post : List (Inc Message)}
    {old extended : Inc Message}
    (handoffs : HandOffsOk log cs) (complete : TcpLayerTopFrameToListen.HandOffsComplete log)
    (ordinary : ∀ n x t, HostEv.conn n x ∈ suffix → x.ev ≠ .entry (.wire (.closed t .handOff)))
    (oldRecords : cs nm = pre ++ [old]) (newRecords : cs' nm = pre ++ extended :: post)
    (other : ∀ n, n ≠ nm → cs' n = cs n)
    (length : (subLog nm log).length = total pre + old.own.length)
    (grows : old.own.length ≤ extended.own.length)
    (currentFrame : ∀ i n, (current (cs' n) (subLog n (log.take i)).length).map key =
      (current (cs n) (subLog n (log.take i)).length).map key)
    (recordFrame : ∀ i n, recordAt cs' (log.take i) n = recordAt cs (log.take i) n)
    (issChange : HandoffIssChange log cs nm old extended) :
    HandOffsOk (log ++ suffix) cs' := by
  refine TcpLayerTopFrameToListen.handOffsOk_append_non_handoff handoffs
    (fun i n tag t got closes _ => complete i n tag t got closes) ordinary ?_
    (fun i _ => held_eq_of_recordAt (fun n _ => recordFrame i n)) ?_
  · intro i n _ _ previous previousLog _ _ _ before
    exact handoffCurrent_of_current_key (currentFrame i n) before
  · intro i donor x t n y _ _ previous previousLog within atClose closes donorRead atRecipient _ inc read iss hiss
    obtain ⟨_, _, readOld, -, next⟩ := handoffs i donor x t atClose closes
    rw [donorRead] at readOld
    obtain ⟨rfl, rfl⟩ := Option.some.inj readOld
    obtain ⟨recipient, _, _, _, _, oldRecipient, _, _, _, _, oldFloor⟩ := next within
    have sameName := (HostEv.conn.inj (Option.some.inj (oldRecipient.symm.trans atRecipient))).1
    subst recipient
    by_cases changed : n = nm
    · subst n
      let k := (subLog nm (log.take (i + 1))).length
      have bound : k < total pre + old.own.length := by
        rw [← length]
        exact subLog_take_length_lt_of_conn atRecipient
      have before := incAt_snoc_of_lt pre old k bound
      have after := incAt_snoc_of_lt pre extended k (by omega)
      change incAt (cs' nm) k = some inc at read
      have inOldRecord : k < total (pre ++ [extended]) := by
        rw [total_append, total_cons, total_nil, Nat.add_zero]
        omega
      rw [newRecords, show pre ++ extended :: post = (pre ++ [extended]) ++ post by simp,
        incAt_append, ite_eq_left inOldRecord, after] at read
      by_cases earlier : k < total pre
      · rw [ite_eq_left earlier] at read
        exact oldFloor inc (by rw [oldRecords, before, ite_eq_left earlier]; exact read) iss hiss
      · simp only [earlier, ↓reduceIte, Option.some.injEq] at read
        subst inc
        have oldRead : incAt (cs nm) k = some old := by rw [oldRecords, before, ite_eq_right earlier]
        by_cases unchanged : (sndState old.agreed old.proto).iss = some iss
        · exact oldFloor old oldRead iss unchanged
        · exact issChange i donor x t _ _ y atClose closes donorRead atRecipient oldRead iss hiss unchanged
    · rw [other n changed] at read
      exact oldFloor inc read iss hiss

open Aeneas Aeneas.Std fictionet_layer_tcp TcpLayerTopInv in
/-- The prefix keeps each completed donor floor. The suffix supplies only
the floors of the handoffs it creates. -/
theorem handoffIsnFloor_append_cases {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)}
    {suffix : List (HostEv Msg)}
    (floor : HandoffIsnFloor deviceMtu mem laws s cs l)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete (toHostLog l))
    (grown : toHostLog l' = toHostLog l ++ suffix)
    (currentFrame : ∀ i n x t, (toHostLog l)[i]? = some (.conn n x) →
      x.ev = .entry (.wire (.closed t .handOff)) →
      (current (cs' n) (subLog n ((toHostLog l).take i)).length).map key =
      (current (cs n) (subLog n ((toHostLog l).take i)).length).map key)
    (readActive : ∀ j row inc, ActiveRowInc deviceMtu mem laws s' cs' l' j row inc →
      ∀ i donor x t y, (toHostLog l)[i]? = some (.conn donor x) →
        x.ev = .entry (.wire (.closed t .handOff)) →
        (toHostLog l)[i + 1]? = some (.conn (slotRecordId j row) y) →
        incAt (cs' (slotRecordId j row))
          (subLog (slotRecordId j row) ((toHostLog l).take (i + 1))).length = some inc →
        (sndState inc.agreed inc.proto).iss = none →
        ∃ j₀ row₀ inc₀, ActiveRowInc deviceMtu mem laws s cs l j₀ row₀ inc₀ ∧
          slotRecordId j row = slotRecordId j₀ row₀ ∧ row.reopen = row₀.reopen ∧
          ((sndState inc.agreed inc.proto).iss = none →
            (sndState inc₀.agreed inc₀.proto).iss = none) ∧
          incAt (cs (slotRecordId j₀ row₀))
            (subLog (slotRecordId j row) ((toHostLog l).take (i + 1))).length = some inc₀)
    (newFloor : ∀ i, (toHostLog l).length ≤ i → HandoffIsnFloorAt deviceMtu mem laws s' cs' l' i) :
    HandoffIsnFloor deviceMtu mem laws s' cs' l' := by
  intro i
  by_cases before : i < (toHostLog l).length
  · intro donor x t j row inc y active close closed _ paired chosen unsent
    rw [grown, List.getElem?_append_left before] at close
    have nextBefore := complete i donor x t close closed
    rw [grown, List.getElem?_append_left nextBefore] at paired
    rw [grown, List.take_append_of_le_length (Nat.le_of_lt nextBefore)] at chosen
    obtain ⟨j₀, row₀, inc₀, oldActive, nameEq, reopenEq, unsentBefore, oldRead⟩ :=
      readActive j row inc active i donor x t y close closed paired chosen unsent
    have chosenBefore : incAt (cs (slotRecordId j₀ row₀))
        (subLog (slotRecordId j₀ row₀) ((toHostLog l).take (i + 1))).length = some inc₀ := by
      rw [← nameEq] at oldRead ⊢
      exact oldRead
    rw [nameEq] at paired
    obtain ⟨d, log, read, flag, bound⟩ :=
      floor i donor x t j₀ row₀ inc₀ y oldActive close closed nextBefore paired chosenBefore (unsentBefore unsent)
    obtain ⟨d', log', read', _, agreed, entriesEq⟩ :=
      handoffCurrent_of_current_key (currentFrame i donor x t close closed) read
    refine ⟨d', log', ?_, by rwa [reopenEq], by rwa [reopenEq, agreed, entriesEq]⟩
    rw [grown, List.take_append_of_le_length (Nat.le_of_lt before)]
    exact read'
  · exact newFloor i (Nat.le_of_not_lt before)

open Aeneas Aeneas.Std fictionet_layer_tcp TcpLayerTopInv in
/-- Ordinary host events carry the existing floors without introducing a donor. -/
theorem handoffIsnFloor_append {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)}
    {suffix : List (HostEv Msg)}
    (floor : HandoffIsnFloor deviceMtu mem laws s cs l)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete (toHostLog l))
    (grown : toHostLog l' = toHostLog l ++ suffix)
    (ordinary : ∀ n x t, HostEv.conn n x ∈ suffix → x.ev ≠ .entry (.wire (.closed t .handOff)))
    (currentFrame : ∀ i n,
      (current (cs' n) (subLog n ((toHostLog l).take i)).length).map key =
      (current (cs n) (subLog n ((toHostLog l).take i)).length).map key)
    (readActive : ∀ j row inc, ActiveRowInc deviceMtu mem laws s' cs' l' j row inc →
      ∀ k < (subLog (slotRecordId j row) (toHostLog l)).length,
        incAt (cs' (slotRecordId j row)) k = some inc →
        ∃ j₀ row₀ inc₀, ActiveRowInc deviceMtu mem laws s cs l j₀ row₀ inc₀ ∧
          slotRecordId j row = slotRecordId j₀ row₀ ∧ row.reopen = row₀.reopen ∧
          ((sndState inc.agreed inc.proto).iss = none →
            (sndState inc₀.agreed inc₀.proto).iss = none) ∧
          incAt (cs (slotRecordId j₀ row₀)) k = some inc₀) :
    HandoffIsnFloor deviceMtu mem laws s' cs' l' := by
  refine handoffIsnFloor_append_cases floor complete grown (fun i n _ _ _ _ => currentFrame i n)
    (fun j row inc active _ _ _ _ _ _ _ paired chosen _ =>
      readActive j row inc active _ (subLog_take_length_lt_of_conn paired) chosen) ?_
  intro i after donor x t _ _ _ _ _ close closed
  rw [grown, List.getElem?_append_right after] at close
  exact (ordinary donor x t (List.mem_of_getElem? close) closed).elim

/-- An extension keeps the handoff of the last log when both versions
occur only at the final offset of the record. -/
theorem hostHandedOff_append_extend_last {log suffix : List (HostEv Message)}
    {cs cs' : Nat → List (Inc Message)} {nm : Nat} {pre : List (Inc Message)}
    {old extended : Inc Message} {tail : List (Ev Message)}
    (before : cs nm = pre ++ [old]) (after : cs' nm = pre ++ [extended])
    (onlyOld : old ∉ pre) (onlyNew : extended ∉ pre)
    (carried : extended.carried = old.carried) (agreed : extended.agreed = old.agreed)
    (pair : extended.pair = old.pair) (own : extended.own = old.own ++ tail)
    (currentFrame : ∀ i n, (current (cs' n) (subLog n (log.take i)).length).map key =
      (current (cs n) (subLog n (log.take i)).length).map key)
    (recordFrame : ∀ i n, recordAt cs' (log.take i) n = recordAt cs (log.take i) n)
    (handed : hostHandedOff log cs nm old = true) :
    hostHandedOff (log ++ suffix) cs' nm extended = true := by
  have oldOffset := (hostHandedOff_eq_true_iff.mp handed).2
  rw [before, incPriorLens_last_of_not_mem onlyOld] at oldOffset
  apply hostHandedOff_eq_true_iff.mpr
  rw [after, incPriorLens_last_of_not_mem onlyNew]
  refine ⟨by simp, fun prior member => ?_⟩
  obtain rfl := List.mem_singleton.mp member
  exact hostHandedOffAtOffset_last_extend_imp before after carried agreed pair own
    (fun i n _ _ _ _ _ => handoffRead_eq_of_current_key (currentFrame i n))
    (fun i _ n _ => congrArg (·.listening) (recordFrame i n))
    (oldOffset _ List.mem_cons_self)

theorem awaitsAt_snoc (n nm : Nat) (x : Tagged Message) (L : List (HostEv Message))
    (hx : x.ev.isOpen = false) :
    awaitsAt n (L ++ [HostEv.conn nm x]) = awaitsAt n L := by
  unfold awaitsAt
  rw [subLog_append, subLog_conn]
  split
  · simp [List.filterMap_append, hx]
  · simp

end TcpLayerTopRecoverable
