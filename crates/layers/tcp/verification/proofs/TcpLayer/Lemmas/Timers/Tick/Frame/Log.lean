import TcpLayer.Lemmas.Data.RelOnTime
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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Frame.Host.Rel
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Begun
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.LogParts
import TcpLayer.Lemmas.Timers.Tick.Shared.EvTimeLeOfRecReads
import TcpLayer.Lemmas.Timers.Tick.Slot.Changed
import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Lemmas.Frame.Rows.Parts
import TcpLayer.Lemmas.Cookie.Tag

/-! # Phase 4 (`TcpLayerTopTimersTickFrameLog`): one slot changed, one record's log grown

`rel_of_slot_update_log` (Frame B): the host `s'` differs from `s` in slot `at_`
(`row` becomes `row'`, still live in the same state or closed) and in raised
`reports_owed` / `advice_owed`; the log grows by own events `es` that the host reads
as non-OPEN events of the row's record `nm`. The caller can supply a new owed reset receipt.
`TcpTopRel` carries over once the caller gives the new reading of the record (its
last log `inc'` replacing the old last log), the queued reports after `es`, and the
new row's slot facts (and, when the row closed, the facts of its ended log).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickNow
open TcpLayerTopTimersTickFrame
open TcpLayerTopTimersTickLogParts
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopTimersTickFrameLog

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- Every log of a record but its last has ended. -/
theorem ended_of_dropLast :
    ∀ (b : Option (Conn Msg)) (cs : List (Inc Msg)), Linked b (cs.map Inc.toConn) →
      ∀ c ∈ cs.dropLast, ended c.proto = true
  | _, [], _, c, hc => by simp at hc
  | _, [_], _, c, hc => by simp at hc
  | b, c0 :: c1 :: rest, hl, c, hc => by
    simp only [List.map_cons] at hl
    obtain ⟨hf, hrest⟩ := hl
    rw [List.dropLast_cons_cons] at hc
    rcases List.mem_cons.1 hc with rfl | hc'
    · exact hf.1
    · exact ended_of_dropLast (some c0.toConn) (c1 :: rest) hrest c hc'

theorem names_conns {nm n : Nat} : ∀ {xs : List (Tagged Msg)},
    n ∈ names (xs.map (HostEv.conn nm)) → n = nm
  | [], h => by simp [names] at h
  | x :: xs, h => by
    simp only [List.map_cons, names, List.mem_cons] at h
    rcases h with rfl | h
    · rfl
    · exact names_conns h

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

theorem slotRecordId_eq_iff {i j : Usize} {r r' : conn.Conn Bf Rn}
    (h : slotRecordId i r = slotRecordId j r') : i = j := by
  unfold slotRecordId at h
  have := tcpNameId_inj h
  simp only [fictionet_interface_streams.tcp.TcpName.mk.injEq] at this
  exact this.1

theorem SlotLogObservation.silent {rb : Nat → Usize} {key : Std.Array U8 32#usize}
    {l es : List (CallsEv Msg)} {h : List LayerEv}
    (before : Kept (tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)) tcpReading l h)
    (silent : ∀ e ∈ es, e.below = [] ∧ e.above = [] ∧ e.up = [] ∧ e.down = []) :
    SlotLogObservation rb key cookieKey deviceMtu l es h := by
  refine ⟨TcpLayerTopTimersTickShared.kept_append_silent_list before silent, ?_⟩
  intro e member t feedback eq
  subst e
  cases (silent _ member).1

/-- Update a live slot and extend the selected record with the observed host events. -/
theorem rel_of_slot_update_log {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h h' : List LayerEv} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {es : List (CallsEv Msg)} {xs : List (Tagged Msg)}
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hslot : SlotSome mem s at_ row)
    (hup : SlotUpdate mem s s' at_ row')
    (hro : s.reports_owed = true → s'.reports_owed = true)
    (hao : s.advice_owed = true → s'.advice_owed = true)
    (hgen : row'.generation = row.generation)
    (hends : row'.ends = row.ends)
    (owed : row'.reset = row.reset ∨ HostOwedMatch mem laws s' (l ++ es))
    (hlive : row.state ≠ .Closed)
    (hstate : row'.state = row.state ∨ row'.state = .Closed)
    (hdefer : row'.state ≠ .Closed → (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 →
      row.state ≠ .Closed ∧ (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0)
    (hhost : toHostLog es = xs.map (HostEv.conn (slotRecordId at_ row)))
    (hlogged : OnlyLogged (toHostLog es))
    (hxopen : ∀ x ∈ xs, x.ev.isOpen = false)
    (hxtime : ∀ x ∈ xs, x.ev.time = some s.clock.val)
    (observed : SlotLogObservation config.receive_bytes key cookieKey deviceMtu l es h')
    (htime : ∀ e ∈ es, e.time = some s.clock.val)
    (howed : row'.reset = row.reset → ∀ st, ∀ e ∈ es, owedStep st e = some st)
    (hprs : ∀ prs, pendingReports l = some prs → prs.Nodup →
      (∀ r, (slotRecordId at_ row, r) ∈ prs ↔ r ∈ rowPendingReports row) →
      ∃ prs', pendingReports (l ++ es) = some prs' ∧ prs'.Nodup ∧
        ∀ n r, (n, r) ∈ prs' ↔
          (((n, r) ∈ prs ∧ n ≠ slotRecordId at_ row) ∨
            (n = slotRecordId at_ row ∧ r ∈ rowPendingReports row')))
    (hpend : row'.reports.pending = true ↔ rowPendingReports row' ≠ [])
    {cs : Nat → List (Inc Msg)} {recordsFit : (Nat → List (Inc Msg)) → Prop}
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l)
    (hdue : DueInv deviceMtu mem laws s cs l)
    (hnew : SlotInv laws (config.places (slotRecordId at_ row)) key cookieKey deviceMtu cs l s.clock s.reports_owed s.advice_owed at_ row →
      ∃ cs' inc',
        HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
          (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) ∧
        (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
        (∃ init inc, cs (slotRecordId at_ row) = init ++ [inc] ∧
          cs' (slotRecordId at_ row) = init ++ [inc'] ∧
          inc'.start = inc.start ∧ inc'.pair = inc.pair ∧
          inc'.carried = inc.carried ∧ inc'.agreed = inc.agreed) ∧
        (∀ y m, (inc'.start = .reopened ∧
          inc'.carried.getLast? = some (.entry (.received y m))) →
          y.d.queued = [] ∧ y.seg.header.flags.fin = false) ∧
        (TcpProtoSpec.nextStart inc'.toConn = .listen →
          TcpProtoSpec.proj (TcpProtoSpec.entries
            (TcpProtoSpec.startPrefix inc'.agreed inc'.log)) = []) ∧
        (TcpProtoSpec.crossingSyns inc'.proto = false →
          ∀ s1 ∈ TcpProtoSpec.ourSyns inc'.proto, ∀ s2 ∈ TcpProtoSpec.ourSyns inc'.proto,
            s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
        SlotInv laws (config.places (slotRecordId at_ row)) key cookieKey deviceMtu cs' (l ++ es) s'.clock s'.reports_owed s'.advice_owed at_ row' ∧
        (row'.state = .Closed →
          (ended inc'.proto = true →
            (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable (l ++ es)
              ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest (l ++ es)) →
            AckDeadlinesOkCalls (l ++ es) (slotRecordId at_ row) inc'.agreed inc'.proto ∧
              FinishedAckOkCalls (l ++ es) (slotRecordId at_ row) inc'.agreed inc'.proto) →
          ClosedIncOk config key cookieKey deviceMtu (l ++ es) (slotRecordId at_ row) inc') ∧
        (row'.state ≠ .Closed →
          RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId at_ row) row' inc') ∧
        recordsFit cs')
    (stillReopen : row'.state ≠ .Closed → row'.reopen = row.reopen)
    (ordinary : ∀ n tag t, HostEv.conn n tag ∈ toHostLog es →
      tag.ev ≠ .entry (.wire (.closed t .handOff)))
    (hdtw : ∀ da, TcpLayerTopInv.TimersPast da row → row'.state ≠ .Closed →
      (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 → da.val ≤ s.clock.val →
      TcpLayerTopInv.TimersPast da row' := by dtw_step)
    (quiet : ∀ e ∈ es, e.sizeQuiet = true := by size_quiet)
    (callQuiet : ∀ e ∈ es, e.callQuiet = true := by call_quiet)
    (way : ∀ {p : List Event}, HostOneWay p (toHostLog es) := by exact Or.inl rfl)
    (resets : QueuesResets es := by exact .of_none rfl)
    (timer : TimerFirst (HasFourTuple row.state) xs := by exact TimerFirst.none rfl)
    (hplaces : TcpLayerTopStart.placesOf laws row' = TcpLayerTopStart.placesOf laws row := by first | rfl | assumption) :
    TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) h' ∧
      ∃ cs',
        HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
          (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) ∧
        RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ es) ∧
        NotBeforeInv deviceMtu mem laws s' cs' (l ++ es) ∧
        DueInv deviceMtu mem laws s' cs' (l ++ es) ∧
        (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧ recordsFit cs' := by
  have clock := hRel.clock_inv
  have queue := hRel.host_queue
  have old := slotInv_of_invs clock queue hRows hnb hdue hslot
  obtain ⟨cs', inc', reads', others, ⟨init, inc, was, last, start, pair, carried, agreed⟩, noSyn, clean, scaled, slot,
    ended, matched, fits⟩ := hnew old
  have step : TcpLayerTopFrameHost.SlotStep deviceMtu mem laws s s' cs cs' l es s'.clock.val at_ row row' init inc inc' :=
    { slot := hslot, at_row := hup.at_row, count := hup.count, other := hup.other
      generation_eq := hgen, host_generation := hup.generation
      cs_nm := was, cs'_nm := last, cs'_other := others
      start_eq := start, pair_eq := pair, carried_eq := carried
      match0 := rmi_last_of_slot old hlive (by rw [was, List.getLast?_concat])
      quiet := by
        intro e member
        rw [hhost] at member
        obtain ⟨tag, found, rfl⟩ := List.mem_map.mp member
        exact ⟨tag, rfl, hxopen tag found, hup.clock ▸ hxtime tag found⟩
      clk_le := hup.clock ▸ le_rfl, reports_owed := hro }
  have same : slotRecordId at_ row' = slotRecordId at_ row := TcpLayerTopFrameHost.recordId_eq step
  have update : SlotUpdate mem { s with clock := s'.clock } s' at_ row' := { hup with clock := rfl }
  have clock' : ClockInv mem laws config key cookieKey deviceMtu s' (l ++ es) :=
    TcpLayerTopFrameHostRel.clock_after step update clock (hup.clock ▸ clock.clock_lt_far) (.inl hup.clock)
      (hup.clock ▸ htime) resets slot.row_now_le slot.row_ecn_hold_clock slot.row_fresh_isn
  have queue' : HostQueueInv mem laws s' (l ++ es) :=
    TcpLayerTopFrameHostRel.queue_after step update queue hlive (owed.imp_left fun kept => ⟨kept, howed kept⟩)
      (fun open_ bit => have ⟨_, put⟩ := hdefer open_ bit
        ⟨put, fun past => hdtw _ past open_ bit (queue.put_off_le clock hslot hlive put)⟩)
      hprs hpend slot.reports_owed_sound hao slot.advice_owed_sound
  have changed : TcpLayerTopFrameHostRows.ChangedRows mem laws config key cookieKey deviceMtu s' cs' (l ++ es)
      at_ row' inc' :=
    { same ▸ slot.toRowClauses with
      reopen_no_syn_data := noSyn
      listen_start_clean := clean
      all_syns_ws := scaled
      slot_wf := by simpa only [same] using slot.slot_wf
      closed_inc_ended := by
        rw [same]
        intro unowned
        by_cases closed : row'.state = .Closed
        · exact ended closed (TcpLayerTopDataRelOnTime.closed_inc_ended_timed_of_rowsInv clock' reads'
            (TcpLayerTopFrameHost.every_record step _ hRows.reopen_no_syn_data noSyn)
            (TcpLayerTopFrameHost.every_record step _ hRows.listen_start_clean clean)
            ((TcpLayerTopFrameHost.names_after step _).mpr step.match0.in_names) (by simp [last]))
        · exact (unowned ⟨at_, row', TcpLayerTopFrameHost.slot_at step, closed, same, matched closed⟩).elim
      reopen_saved_sync := fun active => slot.reopen_saved_sync inc' active.2 }
  have pairs : TcpLayerTopFrameHost.ChangedPairs mem s' at_ row' := by
    rcases hstate with same | closed
    · exact TcpLayerTopFrameHost.changedPairs_of_same step hRows hends same
    · exact ⟨fun _ _ _ _ four _ => by rw [closed] at four; exact four.elim⟩
  have rows' : RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ es) :=
    TcpLayerTopFrameHostRows.rowsInv_after step hR hRows reads' clock' changed pairs hlive stillReopen ordinary way agreed
      (·.append (quiet_keeps_none quiet))
  obtain ⟨rel', floors', due'⟩ := TcpLayerTopFrameHostRel.rel_after step hRel reads' hRows hnb hdue clock' queue' observed
    hlogged (hRel.opened.record hhost hxopen timer
      (TcpLayerTopRowsInvPlusPrepare.begun_of_slot hR hRows hRel.opened hslot))
    quiet callQuiet rows' (slot.changedNotBefore inc') fun _ => slot.changedDue inc'
  exact ⟨rel', cs', reads', rows', floors', due', others, fits⟩

#print axioms rel_of_slot_update_log

end

end TcpLayerTopTimersTickFrameLog
