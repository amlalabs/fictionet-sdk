import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.RowDefs.WindowWaitsQuiet
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowDefs.ClosedRow
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Close.Helpers.OnTimeOfCloseAbortStep
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Reads.Entries
import TcpLayer.Lemmas.Timers.Tick.Shared.EvTimeLeOfRecReads
import TcpLayer.Inv.TopInv.OneWay
import TcpLayer.Lemmas.Cookie.Tag

/-! # Phase 4 (`TcpLayerTopTimersTickCloseLog`): what a closing tick logs

A tick that closes a row logs, for the row's record `nm`, a short list `E` of
endpoint log entries, all at the tick's time `t`: the R1 negative advice and
report, the expiry, the deletion, and the close report (`CloseEntry`). This module
turns `E` into call-layer events (`closeEv`): a report is queued for the
application (`CallsEv.queueReport`), negative advice goes to IP
(`CallsEv.negativeAdvice`), every other entry is the record's own host event. The
host reads each as the record's event `tickTag p e`
(`TcpLayerTopTimersTickReads.tickTag`). It proves what
`TcpLayerTopTimersTickFrameLog.rel_of_slot_update_log` (Frame B) asks of those
events (`closeEvs_frame`) and of the queued reports after them (`closeEvs_prs`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickReads (tickTag QuietEntry)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopTimersTickCloseLog

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- An entry a closing tick logs at time `t`: the expiry of a timer, the deletion, a report, or
negative advice. -/
def CloseEntry (t : Nat) (e : Entry Msg) : Prop :=
  e = .timerExpired t ∨ (∃ c, e = .wire (.closed t c)) ∨ (∃ r, e = .report t r) ∨
    e = .negativeAdvice t ∨ e = .orphanTimerExpired t ∨ e = .probeExpired t

/-- The call-layer event for the entry `e` of record `nm` (pair `p`). -/
def closeEv (nm : Nat) (p : Lookup.Pair AddressesRoutes.Address) : Entry Msg → CallsEv Msg
  | .report t r => .queueReport nm t r
  | .negativeAdvice t => .negativeAdvice nm p t
  | e => .host (.conn nm (tickTag p e))

/-- A close-time event is no size refusal. -/
theorem closeEv_sizeQuiet (nm : Nat) (p : Lookup.Pair AddressesRoutes.Address) (e : Entry Msg) :
    (closeEv nm p e).sizeQuiet = true := by
  cases e <;> rfl

/-- Close-time events queue no reset, and open nothing. -/
theorem closeEvs_resets {nm : Nat} {p : Lookup.Pair AddressesRoutes.Address} {es : List (Entry Msg)}
    (quiet : ∀ e ∈ es, answers (closeEv nm p e) = false) : QueuesResets (es.map (closeEv nm p)) :=
  ⟨List.forall_mem_map.mpr fun e _ => by cases e <;> trivial,
    List.all_eq_true.mpr (List.forall_mem_map.mpr fun e member => congrArg Bool.not (quiet e member))⟩

theorem closeEntry_unanswered {nm t : Nat} {p : Lookup.Pair AddressesRoutes.Address} {e : Entry Msg} (close : CloseEntry t e) :
    answers (closeEv nm p e) = false := by
  rcases close with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl | rfl | rfl <;> rfl

theorem toHostLog_closeEvs (nm : Nat) (p : Lookup.Pair AddressesRoutes.Address) :
    ∀ E : List (Entry Msg),
      toHostLog (E.map (closeEv nm p)) = (E.map (tickTag p)).map (HostEv.conn nm)
  | [] => rfl
  | e :: rest => by
    have ih := toHostLog_closeEvs nm p rest
    cases e <;> simp only [List.map_cons, closeEv, toHostLog, ih] <;> rfl

theorem no_handoff_of_close_projection {E : List (Entry Msg)} {t : Nat} {cause : CloseCause}
    (projection : proj E = [.closed t cause]) (ordinary : cause ≠ .handOff) :
    ∀ u, Entry.wire (.closed u .handOff) ∉ E := by
  intro u member
  have projected : Event.closed u .handOff ∈ proj E :=
    List.mem_filterMap.mpr ⟨_, member, rfl⟩
  rw [projection, List.mem_singleton] at projected
  exact ordinary (Event.closed.inj projected).2.symm

theorem closeEvs_no_handoff {nm : Nat} {p : Lookup.Pair AddressesRoutes.Address}
    {E : List (Entry Msg)} (ordinary : ∀ u, Entry.wire (.closed u .handOff) ∉ E) :
    ∀ n tag u, HostEv.conn n tag ∈ toHostLog (E.map (closeEv nm p)) →
      tag.ev ≠ .entry (.wire (.closed u .handOff)) := by
  intro n tag u member closes
  rw [toHostLog_closeEvs] at member
  obtain ⟨x, present, same⟩ := List.mem_map.mp member
  obtain rfl := (HostEv.conn.inj same).2
  obtain ⟨e, included, rfl⟩ := List.mem_map.mp present
  exact ordinary u ((Ev.entry.inj closes) ▸ included)

/-- The events of a closing tick go one way when its entries do. -/
theorem closeEvs_oneWay {before : List Event} {nm : Nat} {p : Lookup.Pair AddressesRoutes.Address} {E : List (Entry Msg)}
    (way : OneWay before (proj E)) : HostOneWay before (toHostLog (E.map (closeEv nm p))) := by
  have entries_ : ∀ es : List (Entry Msg), entries ((es.map (tickTag p)).map Tagged.ev) = es := by
    intro es
    induction es with
    | nil => rfl
    | cons e rest ih => exact congrArg (e :: ·) ih
  unfold HostOneWay
  rw [toHostLog_closeEvs, hostEvents_conns, entries_]
  exact way

theorem closeEvs_only_logged {nm : Nat} {p : Lookup.Pair AddressesRoutes.Address}
    {es : List (Entry Msg)} (own : ∀ e ∈ es, neverLogged e = false) :
    OnlyLogged (toHostLog (es.map (closeEv nm p))) := by
  rw [toHostLog_closeEvs]
  apply OnlyLogged.taggedList
  intro tag member e same
  obtain ⟨entry, present, rfl⟩ := List.mem_map.mp member
  exact Ev.entry.inj same ▸ own entry present

theorem closeEvs_only_logged_of_close {nm t : Nat} {p : Lookup.Pair AddressesRoutes.Address}
    {es : List (Entry Msg)}
    (closes : ∀ e ∈ es, CloseEntry t e) : OnlyLogged (toHostLog (es.map (closeEv nm p))) := by
  apply closeEvs_only_logged
  intro e member
  rcases closes e member with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl | rfl | rfl <;> rfl

/-- The timer's record comes before the event that closes the connection. -/
theorem closeEvs_timer {p : Lookup.Pair AddressesRoutes.Address} {es : List (Entry Msg)} {ev : Event} {t : Nat}
    {going : Prop} (live : going) (closes : ∀ e ∈ es, CloseEntry t e) (one : proj es = [ev]) (last : LastEvent es) :
    TimerFirst going (es.map (tickTag p)) := by
  refine ⟨?_, fun _ => live, fun puts => ?_⟩
  rotate_left
  · obtain ⟨_, member, text⟩ := List.any_eq_true.mp puts
    obtain ⟨e, here, rfl⟩ := List.mem_map.mp member
    rcases closes e here with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl | rfl | rfl <;> cases text
  obtain ⟨before, e, after, rfl, isEvent, ends⟩ := last
  obtain ⟨ev', is_⟩ := Option.isSome_iff_exists.mp isEvent
  have silent : proj before = [] := by
    have length := congrArg List.length one
    simp only [proj, List.filterMap_append, List.filterMap_cons, is_, List.length_append, List.length_cons,
      List.length_nil] at length
    exact List.length_eq_zero_iff.mp (by unfold proj; omega)
  clear one
  clear closes
  induction before with
  | nil =>
    have shown : proj (entries [(tickTag p e).ev]) ≠ [] := by simp [proj, entries, tickTag, is_]
    simp only [List.nil_append, List.map_cons, Uniq.timerFirst, shown, ↓reduceIte, Bool.not_eq_true',
      List.any_eq_false, List.mem_map]
    rintro _ ⟨x, member, rfl⟩
    have := List.all_eq_true.mp ends x member
    unfold entryAfterEnd at this
    split at this <;> first | exact Bool.false_ne_true | cases this
  | cons x rest ih =>
    have both := List.filterMap_eq_nil_iff.mp silent
    have quiet : proj (entries [(tickTag p x).ev]) = [] := by
      simp [proj, entries, tickTag, both x (List.mem_cons_self ..)]
    simp only [List.cons_append, List.map_cons, Uniq.timerFirst, quiet, ↓reduceIte]
    exact ih (List.filterMap_eq_nil_iff.mpr fun y member => both y (List.mem_cons_of_mem _ member))

theorem closeEntry_quiet {t : Nat} {e : Entry Msg} (h : CloseEntry t e)
    (notHard : ∀ t0 passive, e ≠ .wire (.closed t0 (.hardIcmp passive))) : QuietEntry e := by
  rcases h with rfl | ⟨c, rfl⟩ | ⟨r, rfl⟩ | rfl | rfl | rfl <;> try trivial
  cases c <;> try trivial
  exact (notHard _ _ rfl).elim

/-- A close-time entry leaves what waits for the window as it was. -/
theorem closeEntry_waitQuiet {t : Nat} {e : Entry Msg} (h : CloseEntry t e) : WaitQuiet e := by
  rcases h with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl | rfl | rfl <;> trivial

theorem closeEntry_time {t : Nat} {e : Entry Msg} (h : CloseEntry t e) : e.time = t := by
  rcases h with rfl | ⟨c, rfl⟩ | ⟨r, rfl⟩ | rfl | rfl | rfl <;> rfl

/-- What Frame B asks of the events a closing tick logs. -/
theorem closeEvs_frame {nm t : Nat} {p : Lookup.Pair AddressesRoutes.Address}
    {E : List (Entry Msg)} (hE : ∀ e ∈ E, CloseEntry t e) :
    toHostLog (E.map (closeEv nm p)) = (E.map (tickTag p)).map (HostEv.conn nm) ∧
    (∀ x ∈ E.map (tickTag p), x.ev.isOpen = false) ∧
    (∀ x ∈ E.map (tickTag p), x.ev.time = some t) ∧
    (∀ e ∈ E.map (closeEv nm p), e.below = [] ∧ e.above = [] ∧ e.up = [] ∧ e.down = []) ∧
    (∀ e ∈ E.map (closeEv nm p), e.time = some t) ∧
    (∀ st, ∀ e ∈ E.map (closeEv nm p), owedStep st e = some st) := by
  refine ⟨toHostLog_closeEvs nm p E, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    rcases hE e he with rfl | ⟨c, rfl⟩ | ⟨r, rfl⟩ | rfl | rfl | rfl <;> rfl
  · intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    rcases hE e he with rfl | ⟨c, rfl⟩ | ⟨r, rfl⟩ | rfl | rfl | rfl <;> rfl
  · intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    rcases hE e he with rfl | ⟨c, rfl⟩ | ⟨r, rfl⟩ | rfl | rfl | rfl <;>
      exact ⟨rfl, rfl, rfl, rfl⟩
  · intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    rcases hE e he with rfl | ⟨c, rfl⟩ | ⟨r, rfl⟩ | rfl | rfl | rfl <;> rfl
  · intro st x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    rcases hE e he with rfl | ⟨c, rfl⟩ | ⟨r, rfl⟩ | rfl | rfl | rfl <;> rfl

/-- The queued reports after a closing tick: a fresh `.excessiveRetransmission` (when
`fresh`), then the close report `cr`, which coalesces with nothing. -/
theorem closeEvs_prs {Bf Rn : Type} {row0 row1 : conn.Conn Bf Rn} {nm : Nat}
    {l es : List (CallsEv Msg)} {fresh : Bool} {cr : Report}
    (hes : ∀ prs, pendingReportsFrom prs es =
      some (upsertReport (if fresh then upsertReport prs nm .excessiveRetransmission else prs) nm cr))
    (hcr : ∀ r', sameReportSlot r' cr = false)
    (hcr_old : cr ∉ rowPendingReports row0)
    (hcr_r1 : cr ≠ .excessiveRetransmission)
    (hrpr : ∀ r, r ∈ rowPendingReports row1 ↔
      r = cr ∨ r ∈ rowPendingReports row0 ∨ (fresh = true ∧ r = .excessiveRetransmission)) :
    ∀ prs, pendingReports l = some prs → prs.Nodup →
      (∀ r, (nm, r) ∈ prs ↔ r ∈ rowPendingReports row0) →
      ∃ prs', pendingReports (l ++ es) = some prs' ∧ prs'.Nodup ∧
        ∀ n r, (n, r) ∈ prs' ↔
          (((n, r) ∈ prs ∧ n ≠ nm) ∨ (n = nm ∧ r ∈ rowPendingReports row1)) := by
  intro prs hprs hnd hmem
  -- the reports after the optional `.excessiveRetransmission`
  obtain ⟨prs1, hprs1, hnd1, hmem1⟩ : ∃ prs1,
      prs1 = (if fresh then upsertReport prs nm .excessiveRetransmission else prs) ∧ prs1.Nodup ∧
      ∀ q, q ∈ prs1 ↔ (q ∈ prs ∨ (fresh = true ∧ q = (nm, .excessiveRetransmission))) := by
    cases fresh with
    | false => exact ⟨prs, rfl, hnd, fun q => by simp⟩
    | true =>
      obtain ⟨h1, h2⟩ := TcpLayerTopTimersTickShared.upsertReport_r1_spec nm prs hnd
      exact ⟨_, rfl, by simp only [↓reduceIte]; exact h1,
        fun q => by simp only [↓reduceIte]; rw [h2 q]; simp [or_comm]⟩
  have hnot : (nm, cr) ∉ prs1 := by
    intro h
    rcases (hmem1 _).1 h with h | ⟨_, h⟩
    · exact hcr_old ((hmem cr).1 h)
    · exact hcr_r1 (Prod.mk.inj h).2
  refine ⟨prs1 ++ [(nm, cr)], ?_, ?_, ?_⟩
  · unfold pendingReports at hprs ⊢
    rw [pendingReportsFrom_append, hprs, Option.bind_some, hes, ← hprs1,
      TcpLayerTopTimersTickShared.upsertReport_close_eq nm cr prs1 hcr]
  · rw [List.nodup_append]
    exact ⟨hnd1, List.nodup_singleton _, fun a ha b hb heq => by
      rw [List.mem_singleton] at hb; subst hb; subst heq; exact hnot ha⟩
  · intro n r
    rw [List.mem_append, List.mem_singleton, hmem1]
    constructor
    · rintro ((h | ⟨hf, h⟩) | h)
      · by_cases hn : n = nm
        · subst hn
          exact Or.inr ⟨rfl, (hrpr r).2 (Or.inr (Or.inl ((hmem r).1 h)))⟩
        · exact Or.inl ⟨h, hn⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact Or.inr ⟨rfl, (hrpr _).2 (Or.inr (Or.inr ⟨hf, rfl⟩))⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact Or.inr ⟨rfl, (hrpr _).2 (Or.inl rfl)⟩
    · rintro (⟨h, _⟩ | ⟨rfl, h⟩)
      · exact Or.inl (Or.inl h)
      · rcases (hrpr r).1 h with rfl | h | ⟨hf, rfl⟩
        · exact Or.inr rfl
        · exact Or.inl (Or.inl ((hmem r).2 h))
        · exact Or.inl (Or.inr ⟨hf, rfl⟩)

variable {M Bf Rn Rw Ow : Type}

/-- Timing for the exact call events of a closing row, using its selected histories and frame. -/
theorem onTime_of_closeEvs {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {E : List (Entry Msg)} {cause : CloseCause}
    {cs cs' : Nat → List (Inc Msg)} {t : Nat}
    {nmRow : Usize} {r : conn.Conn Bf Rn} {pre : List (Inc Msg)} {inc inc' : Inc Msg}
    (hClk : ClockInv mem laws config key cookieKey deviceMtu s l)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hClk' : ClockInv mem laws config key cookieKey deviceMtu s' (l ++ es))
    (hQ' : HostQueueInv mem laws s' (l ++ es))
    (hR' : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey))
    (hRows' : RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ es))
    (ht : s.clock.val ≤ t) (ht' : s'.clock.val ≤ t)
    (hact0 : ActiveRowInc deviceMtu mem laws s cs l nmRow r inc)
    (hcs_eq : cs (slotRecordId nmRow r) = pre ++ [inc])
    (hcs'_nm : cs' (slotRecordId nmRow r) = pre ++ [inc'])
    (hcs'_ne : ∀ n, n ≠ slotRecordId nmRow r → cs' n = cs n)
    (hnames_sub : ∀ n, n ∈ names (toHostLog (l ++ es)) → n ∈ names (toHostLog l))
    (hagree_eq : inc'.agreed = inc.agreed)
    (hactBack : ∀ j r' c, ActiveRowInc deviceMtu mem laws s' cs' (l ++ es) j r' c →
      (j = nmRow ∧ c = inc' ∧
        (∃ ext, inc'.proto = inc.proto ++ ext ∧ (∀ e ∈ ext, ∀ rx, e ≠ Event.received rx)) ∧
        slotRecordId j r' = slotRecordId nmRow r) ∨
      (j ≠ nmRow ∧ slotRecordId j r' ≠ slotRecordId nmRow r ∧ ActiveRowInc deviceMtu mem laws s cs l j r' c))
    (hes : es = E.map (closeEv (slotRecordId nmRow r) (endsToPair r.ends)))
    (hE : ∀ e ∈ E, CloseEntry t e)
    (hproj : proj E = [.closed t cause])
    (hproto : inc'.proto = inc.proto ++ proj E) :
    (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At t es ∧
    OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es t t := by
  have hproto' : inc'.proto = inc.proto ++ [.closed t cause] := by rw [hproto, hproj]
  refine ⟨?_, ?_⟩
  · rw [hes]
    exact TcpLayerTopTimersTickShared.at_of_time_list _ (closeEvs_frame hE).2.2.2.2.1
  · apply TcpLayerTopCloseHelpers.onTime_of_close_abort_step hClk hR hRows hClk' hQ' hR' hRows'
      ht ht' hact0 hcs_eq hcs'_nm hcs'_ne hnames_sub hagree_eq hactBack
      (sized := sized_of_quiet (by
        rw [hes]
        intro ev member
        obtain ⟨entry, _, rfl⟩ := List.mem_map.mp member
        cases entry <;> rfl))
      (quiet := by
        rw [hes]
        exact fun e member => CallsEv.callQuiet_of_above_nil ((closeEvs_frame hE).2.2.2.1 e member).2.1)
    · exact Or.inr ⟨[.closed t cause], hproto',
        (by intro e he rx; simp only [List.mem_singleton] at he; subst e; intro h; cases h),
        (by intro e he; simp only [List.mem_singleton] at he; subst e; rfl),
        (by simp), (by rw [hproto']; exact TcpLayerTopHandshakeReclaim.ended_snoc_closed _ _ _)⟩
    · rw [hes]
      intro ev member ti err
      obtain ⟨entry, _, rfl⟩ := List.mem_map.mp member
      cases entry <;> intro equal <;> cases equal

#print axioms onTime_of_closeEvs

end TcpLayerTopTimersTickCloseLog

namespace TcpLayerTopTimersTickCloseRel

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopTimersTickCloseLog (CloseEntry)

/-- The entries a closing tick logs at `t`: the R1 negative advice (`adv`), the R1
report (`fresh`), the expiry (`expired`), the deletion and the close report `r`. -/
def closeEntries (t : Nat) (adv fresh expired : Bool) (cause : CloseCause) (r : Report) :
    List (Entry Msg) :=
  (if adv then [.negativeAdvice t] else []) ++
  (if fresh then [.report t .excessiveRetransmission] else []) ++
  (if expired then [.timerExpired t] else []) ++
  [.wire (.closed t cause), .report t r]

theorem closeEntries_eq (t : Nat) (adv fresh expired : Bool) (cause : CloseCause) (r : Report) :
    closeEntries t adv fresh expired cause r =
      (if adv then [.negativeAdvice t] else []) ++
      (if fresh then [.report t .excessiveRetransmission] else []) ++
      (if expired then [.timerExpired t] else []) ++
      [.wire (.closed t cause), .report t r] := rfl

theorem closeEntries_close (t : Nat) (adv fresh expired : Bool) (cause : CloseCause)
    (r : Report) : ∀ e ∈ closeEntries t adv fresh expired cause r, CloseEntry t e := by
  intro e he
  rw [closeEntries_eq] at he
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ((h | h) | h) | (rfl | rfl)
  · cases adv <;> simp at h; subst h; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · cases fresh <;> simp at h; subst h; exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
  · cases expired <;> simp at h; subst h; exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨_, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))

theorem proj_closeEntries (t : Nat) (adv fresh expired : Bool) (cause : CloseCause)
    (r : Report) : proj (closeEntries t adv fresh expired cause r) = [.closed t cause] := by
  rw [closeEntries_eq]
  cases adv <;> cases fresh <;> cases expired <;> rfl

end TcpLayerTopTimersTickCloseRel
