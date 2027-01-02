import TcpLayer.Top.Assembly.Discharges.TimerRowUnsent.PlainStep
import TcpLayer.Top.Assembly.Discharges.TimerRowUnsent.PutOff
import TcpLayer.Top.Assembly.Discharges.TimerRowUnsent.LostStep
import TcpLayer.Top.Assembly.Discharges.TimerRowUnsent.Native
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.Sent
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Step.Lowered
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Kept.Run
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Kept.LowersPath
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Kept.PathCong
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Timer.SmallLimit
import TcpLayer.Effect.Tcp.LayerThenGrows
import TcpLayer.Effect.Tcp.TooLargeChosen
import TcpLayer.Lemmas.Flight.GrownCalls
import TcpLayer.Lemmas.Timers.RowUnsent.LossesDue
import TcpLayer.Lemmas.Timers.RowUnsent.ResolutionReport
import TcpLayer.Lemmas.Timers.RowUnsent.Told

/-! # `Layer.unsent` on a chosen row keeps `TcpTopInvPlus`

IP refused the SEND of the segment `prepare` chose from row `at_`. A segment
with no route or a source IP may not use is put off (`put_off_step`). Every
other refusal but a size refusal is taken as a lost segment (`unsent_chosen`).
An IPv6 resolution refusal also marks the selected row's soft error and
queues its report if enabled. A size refusal goes to `too_large_chosen`, which runs
`limit_segment` on the row first:

* a limit that leaves no room for a segment changes nothing, and the refusal
  is taken as a lost segment;
* a limit that lowers the send MSS clears the chosen segment
  (`size_refusal_send_lowered_step`, logged `pathLimited … false`);
* a limit that keeps the send MSS writes the path MSS alone and the refusal is
  taken as a lost segment: logged as a plain `unsentSeg` when the limit lowers
  no path limit of the log, and as `pathLimited … true` when it does
  (`lost_unsent_step`, `sizeCallsLost`).

A wait that the refusal ends is told in the log by the segment (`SegmentTold`). The growth of the row's
table after it keeps all of this (`grow_sent_keeps_plus`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Inc.appendOwn)
open TcpLayerTopRowsInvPlus (SegmentKept TcpTopInvPlus)
open TcpLayerTopRowsInvPlusPrepare (TimerRowUnsentPlus)
open TcpLayerTopTimersRowEmit (prepare_row_origin_spec)
open TcpLayerTopRowPath (RowPathCong cfgPath rowIpVersion rowOptions)
open TcpLayerTopTimersRowUnsentCond (LossesDue SegmentTold SentIn)
open TcpLayerScoreboard (ok_inj ok_of_spec)
open TcpLayerFlight (grow_sent_keeps_plus)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopAssemblyDischarges

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- A refusal that puts nothing off keeps `TcpTopInvPlus`, a wait that it ends is told, and the loss was due. -/
private theorem lost_told {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading))
    (at_ : Usize) (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s')) (selected : s'.prepared = .Row at_)
    (H' : TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ es) h) (f : Nr)
    (waits : ¬ TcpEffect.PutsOff s' f) :
    ∃ s'' es', TcpEffect.Tcp.refusedChosen mem s' now f = ok s'' ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu s'' (l ++ es ++ es')
        (h ++ [.down (.request hd.requested), .unsent f]) ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock (l ++ es) now) es' ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) (l ++ es) es'
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock (l ++ es) now)
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock (l ++ es) now) ∧
      SegmentTold mem at_ s' s'' es' ∧ LossesDue es' ∧
      SegmentKept mem s' config key cookieKey deviceMtu (l ++ es) es' := by
  have rel := H.toRel
  have due : f ≠ .NoRoute ∧ f ≠ .Arguments :=
    ⟨fun is => waits ⟨⟨at_, selected⟩, .inr is⟩, fun is => waits ⟨⟨at_, selected⟩, .inl is⟩⟩
  have rel' := H'.toRel
  obtain ⟨row, hslot, ready0, _, _, _, heff_eq, hrow_now0, _⟩ :=
    prepare_row_origin_spec now hd at_ rel prep selected rel'
  have ⟨cnt, hcnt, hat_lt, hr_at⟩ := hslot
  have clockAt : Machines.callTime now ≤ s'.clock.val := by
    have v := congrArg UScalar.val heff_eq
    rw [TcpLayerStepClock.effNow_val] at v
    omega
  obtain ⟨cs, hR, hRowsP, hNB, hDue⟩ := H'.witness
  have hRows := hRowsP.1
  have four : HasFourTuple row.state := ready0.live
  obtain ⟨inc, hlast, hrm0, _⟩ := ((hRows.slot_wf at_ row hslot).connected four).matched
  obtain ⟨init, hcs_nm⟩ := List.getLast?_eq_some_iff.mp hlast
  -- the turn after the chosen row
  have fits : at_.val + (1#usize).val ≤ UScalar.max .Usize := by
    have hc := cnt.hBounds
    rw [UScalar.max_def]
    have h1 : (1#usize).val = 1 := rfl
    rw [h1]; omega
  obtain ⟨next, hnext, _⟩ := ok_of_spec (UScalar.add_spec (x := at_) (y := 1#usize) fits)
  have turnBound : ∀ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows = ok n →
      (if next < cnt then next else 0#usize) = 0#usize ∨ (if next < cnt then next else 0#usize).val < n.val := by
    intro n hn
    rw [hcnt] at hn
    obtain rfl := ok_inj hn
    split
    · exact .inr ‹_›
    · exact .inl rfl
  -- a row table that reads as the prepare's, but for the chosen row with its
  -- path MSS set to `pm`: the table `unsent_chosen` writes back, and its run
  have table : ∀ (pm : U64) (t_ref : Rw),
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t_ref =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows →
      (∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t_ref j =
        if j = at_ then ok (some (TcpLayerSentFrame.setPath pm row))
        else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j) →
      ∃ back : Option (conn.Conn Bf Rn) → Rw,
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut t_ref at_ =
          ok (some (TcpLayerSentFrame.setPath pm row), back) ∧
        (∀ x, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count (back (some x)) =
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows) ∧
        (∀ x j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some x)) j =
          if j = at_ then ok (some x)
          else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j) := by
    intro pm t_ref tCount tRow
    obtain ⟨o, back, hread, hmut⟩ := laws.rows.1 t_ref at_
    rw [tRow at_, ite_eq_left rfl] at hread
    obtain rfl := (ok_inj hread).symm
    refine ⟨back, hmut, fun x => (laws.rows.2.1 t_ref at_ _ back hmut x).1.trans tCount, ?_⟩
    intro x j
    rw [(laws.rows.2.1 t_ref at_ _ back hmut x).2 j]
    by_cases hj : j = at_
    · simp [hj]
    · simp [hj, tRow j]
  -- `unsent_chosen` on that table
  have viaTable : ∀ (pm : U64) (t_ref : Rw),
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t_ref =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows →
      (∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t_ref j =
        if j = at_ then ok (some (TcpLayerSentFrame.setPath pm row))
        else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j) →
      TcpEffect.Tcp.refusedChosen mem s' now f = Tcp.unsent_chosen mem { s' with rows := t_ref } now →
      (∀ (r : conn.Conn Bf Rn) (inc2 : Inc Msg),
        RowPathCong deviceMtu r inc2 → HasFourTuple r.state →
        r.ends = row.ends → r.agreed = row.agreed → r.congestion.mss = row.congestion.mss →
        r.send_cold.path_mss = row.send_cold.path_mss →
        (∀ (rb : Usize) (key : Std.Array U8 32#usize) (v : IpVersion),
          cfgPath deviceMtu rb key v inc2.proto = cfgPath deviceMtu rb key v inc.proto) →
        RowPathCong deviceMtu (TcpLayerSentFrame.setPath pm r) inc2) →
      (∀ (cs₀ : Nat → List (Inc Msg)) (tx : Tx) (more : SendMore),
        HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
          (toHostLog (l ++ es)) cs₀ (tcpCookieTags cookieKey) →
        sizeRefusalOk (tcpNamedConfigOf config.receive_bytes deviceMtu key) cs₀ (toHostLog (l ++ es))
          (.unsentSeg (slotRecordId at_ row) inc.pair tx more (tcpRefusalOf f) true)) →
      ∃ s'' es', TcpEffect.Tcp.refusedChosen mem s' now f = ok s'' ∧
        TcpTopInvPlus mem laws config key cookieKey deviceMtu s'' (l ++ es ++ es')
          (h ++ [.down (.request hd.requested), .unsent f]) ∧
        (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At
          ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock (l ++ es) now) es' ∧
        OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) (l ++ es) es'
          ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock (l ++ es) now)
          ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock (l ++ es) now) ∧
        SegmentTold mem at_ s' s'' es' ∧ LossesDue es' ∧
      SegmentKept mem s' config key cookieKey deviceMtu (l ++ es) es' := by
    intro pm t_ref tCount tRow heq pathSet sized
    obtain ⟨back, hmut, backCount, backRow⟩ := table pm t_ref tCount tRow
    obtain ⟨after, hsent, _, es', hPlus, hAt, hOn, told, lost, skips⟩ :=
      plain_unsent_step now hd at_ H prep selected H' f due row hslot back backCount backRow _
        turnBound cs hR hRowsP hNB hDue init inc hcs_nm pm pathSet sized
    refine ⟨_, es', ?_, hPlus, hAt, hOn, ⟨row, hslot, .inr told⟩, lost, skips⟩
    rw [heq]
    exact unsent_chosen_row mem (s := { s' with rows := t_ref }) selected clockAt hmut hrow_now0
      (TcpLayerSentFrame.sent_ok_path pm hsent) ((backCount _).trans hcnt) hnext
  -- A size refusal goes to `too_large_chosen`.
  by_cases big : ∃ limit, f = .TooLarge limit ∧ ¬ limit.val - 20 < 28
  · obtain ⟨limit, rfl, big⟩ := big
    obtain ⟨w, hrun⟩ := TcpLayerSizeRefusal.limit_segment_ok
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row limit 0#u16 0#u16
    by_cases lowered : w.incarnation.agreed.send_mss < row.incarnation.agreed.send_mss
    · -- the limit lowers the send MSS: the chosen segment is cleared
      obtain ⟨s'', es', run, hPlus, hAt, hOn, waits, lost, skips⟩ :=
        TcpLayerSizeRefusal.size_refusal_send_lowered_step now hd at_ H prep selected H'
          limit row w hslot hrun lowered
      exact ⟨s'', es', run, hPlus, hAt, hOn, ⟨row, hslot, .inl waits⟩, lost, skips⟩
    -- the limit keeps the send MSS: it writes the path MSS alone
    have pathCong0 : RowPathCong deviceMtu row inc := hRowsP.path hslot hlast
    have atLeast : 28 ≤ limit.val - 20 := by omega
    have optsVal : (TcpLayerSizeRefusal.segmentOptions row).val = rowOptions row := by
      rw [TcpLayerSizeRefusal.segmentOptions_val]
      unfold rowOptions
      cases row.agreed.stamps <;> rfl
    have sendFits : row.agreed.send_mss.val + rowOptions row ≤ limit.val - 20 := by
      rcases (TcpLayerSizeRefusal.limit_segment_effect mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row limit 0#u16 0#u16 w hrun).write with
        ⟨_, small⟩ | ⟨_, write⟩
      · exact absurd small big
      · have smss := write.send_mss_val
        have notLower : ¬ w.agreed.send_mss.val < row.agreed.send_mss.val := lowered
        unfold rowOptions
        cases hs : row.agreed.stamps <;> rw [hs] at smss <;> simp only at smss ⊢ <;> omega
    have congFits : row.congestion.mss.val + (TcpLayerSizeRefusal.segmentOptions row).val ≤
        limit.val - 20 := by
      rw [pathCong0.cong_eq four, optsVal]; exact sendFits
    obtain ⟨pm, pmVal, keptRun⟩ := TcpLayerSizeRefusal.limit_segment_kept
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row limit 0#u16 0#u16 atLeast (by rw [optsVal]; exact sendFits) congFits
    obtain rfl : w = TcpLayerSentFrame.setPath pm row := ok_inj (hrun.symm.trans keptRun)
    -- the table `unsent_chosen` then reads
    obtain ⟨o₀, back₀, hread₀, hmut₀⟩ := laws.rows.1 s'.rows at_
    rw [hr_at] at hread₀
    obtain rfl := (ok_inj hread₀).symm
    obtain ⟨tCount, tRow⟩ := laws.rows.2.1 s'.rows at_ row back₀ hmut₀
      (TcpLayerSentFrame.setPath pm row)
    have heq : TcpEffect.Tcp.refusedChosen mem s' now (.TooLarge limit) =
        Tcp.unsent_chosen mem { s' with rows := back₀ (some (TcpLayerSentFrame.setPath pm row)) }
          now := by
      show Tcp.too_large_chosen mem s' now (.Segment limit) = _
      rw [TcpEffect.Tcp.too_large_chosen_eq]
      change (match s'.prepared with | _ => _) = _
      rw [selected]
      simp only [hmut₀, bind_ok, uncurry_apply_pair, keptRun, lowered, ↓reduceIte]
    -- whether the limit lowers the log's path limit, under every reading
    have named := hrm0.in_names
    have lowersRead : ∀ cs₀, HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0
        tcpEndpointConfig (toHostLog (l ++ es)) cs₀ (tcpCookieTags cookieKey) →
        lowersPath (tcpNamedConfigOf config.receive_bytes deviceMtu key) cs₀ (toHostLog (l ++ es))
          (slotRecordId at_ row) inc.pair limit.val =
          decide (fixedHeaderLen + leastDeviceMss ≤ limit.val ∧
            limit.val < cfgPath deviceMtu (config.receive_bytes (slotRecordId at_ row)) key (pairVersion inc.pair) inc.proto) :=
      fun cs₀ hr₀ => TcpLayerSizeRefusal.lowersPath_last config.receive_bytes key hR hr₀ named
        hcs_nm (hRows.reopen_no_syn_data _ named) (hRows.listen_start_clean _ named)
        (H'.opened.first _) hrm0.not_ended
        (TcpLayerSizeRefusal.opened_of_matched hR hlast hrm0 four) limit.val
    have versionRead : pairVersion inc.pair = rowIpVersion row := by
      rw [← hrm0.pair_eq four]
      unfold endsToPair pairVersion rowIpVersion
      cases row.ends.network <;> rfl
    by_cases lowersLimit : limit.val < cfgPath deviceMtu (config.receive_bytes (slotRecordId at_ row)) key (rowIpVersion row) inc.proto
    · -- the limit lowers the path limit: logged `pathLimited … true`
      obtain ⟨back, hmut, backCount, backRow⟩ := table pm _ tCount tRow
      have lowersAll : ∀ (rb : Usize) (key' : Std.Array U8 32#usize),
          fixedHeaderLen + leastDeviceMss ≤ limit.val ∧
            limit.val < cfgPath deviceMtu rb key' (rowIpVersion row) inc.proto := by
        intro rb key'
        rw [TcpLayerSizeRefusal.cfgPath_indep rb (config.receive_bytes (slotRecordId at_ row)) key' key]
        refine ⟨?_, lowersLimit⟩
        unfold fixedHeaderLen leastDeviceMss
        omega
      obtain ⟨after, hsent, es', hPlus, hAt, hOn, told, lost, skips⟩ :=
        lost_unsent_step now hd at_ H prep selected H' limit row hslot back backCount backRow _
          turnBound cs hR hRowsP hNB hDue init inc hcs_nm pm pmVal atLeast sendFits lowersAll
          (fun cs₀ hr₀ => by
            rw [lowersRead cs₀ hr₀, versionRead]
            exact decide_eq_true (lowersAll (config.receive_bytes (slotRecordId at_ row)) key))
      refine ⟨_, es', ?_, hPlus, hAt, hOn, ⟨row, hslot, .inr told⟩, lost, skips⟩
      exact heq.trans (unsent_chosen_row mem
        (s := { s' with rows := back₀ (some (TcpLayerSentFrame.setPath pm row)) })
        selected clockAt hmut hrow_now0 (TcpLayerSentFrame.sent_ok_path pm hsent)
        ((backCount _).trans hcnt) hnext)
    · -- the limit lowers no path limit: a plain `unsentSeg … (.tooLarge limit)`
      exact viaTable pm _ tCount tRow heq
        (fun r inc2 hpath hfour hends hagreed _ hpm hpl =>
          TcpLayerSizeRefusal.setPath_pathCong_kept atLeast limit.hBounds pmVal sendFits
            (fun rb key' => by
              rw [TcpLayerSizeRefusal.cfgPath_indep rb (config.receive_bytes (slotRecordId at_ row)) key' key]
              omega)
            hpath hfour hends hagreed hpm hpl)
        (fun cs₀ tx more hr₀ => by
          refine ⟨rfl, ?_⟩
          show lowersPath (tcpNamedConfigOf config.receive_bytes deviceMtu key) cs₀ (toHostLog (l ++ es))
            (slotRecordId at_ row) inc.pair limit.val = false
          rw [lowersRead cs₀ hr₀, versionRead]
          exact decide_eq_false (fun lowers => lowersLimit lowers.2))
  -- A terminal IPv6 refusal marks the chosen row before the lost send.
  -- The remaining refusals use the ordinary lost-send path.
  have smallLimit : ∀ limit, f = .TooLarge limit → limit.val - 20 < 28 := by
    intro limit hf
    by_contra hc
    exact big ⟨limit, hf, hc⟩
  by_cases unreachable : f = .AddressUnreachable6
  · subst f
    let reason := match row.settings.reports with
      | .Off => IpRefusal.refused .addressUnreachable6
      | .On => IpRefusal.addressUnreachableReport
    have reasonRead : reason.below (Message := Msg) =
        (tcpRefusalOf .AddressUnreachable6).below := by
      cases enabled : row.settings.reports <;>
        simp only [reason, enabled, IpRefusal.below, tcpRefusalOf, tcpIpRefusalOf]
    obtain ⟨old, back, read, edit⟩ := laws.rows.1 s'.rows at_
    obtain rfl := ok_inj (read.symm.trans hr_at)
    have writes := laws.rows.2.1 s'.rows at_ row back edit
    let turn := if next < cnt then next else 0#usize
    have chosen := TcpLayerTopTimersRowEmit.ChosenRow.of_prepare now hd at_ rel prep selected rel' row hslot
    obtain ⟨after, tx, more, sent, txTime, down, plain⟩ :=
      plain_unsent_core hd at_ H' .AddressUnreachable6 reason row chosen back
        (fun r => (writes r).1) (fun r => (writes r).2) turn turnBound cs hR hRowsP hNB hDue
        init inc hcs_nm
    let id := slotRecordId at_ row
    let ev : CallsEv Msg := .unsentSeg id inc.pair tx more reason true
    let inc' := Inc.appendOwn inc [.entry (.sent tx more)]
    let cs' := TcpLayerTopTimersTickReads.csAppend cs id init inc [.entry (.sent tx more)]
    let plainRow := TcpLayerTopTimersBurst.unsentAfterSent
      (TcpLayerTopTimersBurst.planOccupies s'.built.plan) after
    let ordinary : Tcp M Bf Rn Rw Ow :=
      { s' with rows := back (some plainRow), reply_last := false, turn := turn, prepared := .Nothing }
    let marked := TcpEffect.failedResolutionRow plainRow
    have oldReports : plainRow.reports = row.reports := plain.core.reports_eq
    have oldSettings : plainRow.settings = row.settings := plain.core.settings_eq
    have reportRead : marked.reports = (TcpEffect.failedResolutionRow row).reports := by
      simp only [marked, TcpEffect.failedResolutionRow, oldReports, oldSettings]
    obtain ⟨out, run, outFields, outCount, outRows⟩ := refused_unreachable_run mem laws.rows
      selected clockAt hr_at hrow_now0 hcnt hnext sent plain.core.reports_eq
      (congrArg conn.Settings.reports plain.core.settings_eq)
    let actual : Tcp M Bf Rn Rw Ow := { ordinary with
      rows := out.rows
      reports_owed := ordinary.reports_owed || marked.reports.pending }
    have actualEq : out = actual := by simpa only [actual, ordinary, reportRead] using outFields
    have oldSlot : SlotSome mem ordinary at_ plainRow := TcpLayerTopFrameHost.slot_at plain.step
    have newRowRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
        actual.rows at_ = ok (some marked) := (outRows at_).trans (ite_eq_left rfl)
    have newSlot : SlotSome mem actual at_ marked := ⟨cnt, outCount, hat_lt, newRowRead⟩
    have countSame : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count actual.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count ordinary.rows :=
      outCount.trans (((writes plainRow).1.trans hcnt).symm)
    have otherRow : ∀ j, j ≠ at_ →
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row actual.rows j =
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row ordinary.rows j := by
      intro j different
      exact ((outRows j).trans (ite_eq_right different)).trans
        (((writes plainRow).2 j).trans (ite_eq_right different)).symm
    have otherSlot : ∀ j r, j ≠ at_ → (SlotSome mem actual j r ↔ SlotSome mem ordinary j r) := by
      intro j r different
      unfold SlotSome
      rw [countSame, otherRow j different]
    have idAfter : slotRecordId at_ plainRow = id := TcpLayerTopFrameHost.recordId_eq plain.step
    have oldQueue : HostQueueInv mem laws ordinary ((l ++ es) ++
        [.unsentSeg (slotRecordId at_ plainRow) inc.pair tx more (.refused .addressUnreachable6) true]) := by
      rw [idAfter]
      exact plain.queue
    have queue := TcpLayerTopTimersRowUnsentCond.resolution_reports_queue inc.pair tx more
      oldQueue oldSlot newSlot otherSlot rfl
    have queue' : HostQueueInv mem laws actual ((l ++ es) ++ [ev]) := by
      change HostQueueInv mem laws actual ((l ++ es) ++ [.unsentSeg
        (slotRecordId at_ plainRow) inc.pair tx more (match plainRow.settings.reports with
          | .Off => .refused .addressUnreachable6
          | .On => .addressUnreachableReport) true]) at queue
      rw [idAfter, oldSettings] at queue
      exact queue
    let fields : TcpLayerSentFrame.SendFields := {
      waitToken := some 0#u128
      softError := some fictionet_interface_datagrams.IcmpMessage.ADDRESS_UNREACHABLE6
      reports := some marked.reports
      markChanged := true }
    have markedEq : fields.row plainRow = marked := rfl
    have formReport : (fields.row plainRow).reports = { plainRow.reports with
        pending := (fields.row plainRow).reports.pending, icmp := (fields.row plainRow).reports.icmp } := by
      change marked.reports = { plainRow.reports with
        pending := marked.reports.pending, icmp := marked.reports.icmp }
      cases enabled : plainRow.settings.reports <;>
        simp only [marked, TcpEffect.failedResolutionRow, enabled]
    have selectedAfter : cs' (slotRecordId at_ plainRow) = init ++ [inc'] := by
      rw [TcpLayerTopFrameHost.recordId_eq plain.step]
      exact plain.step.cs'_nm
    have fourAfter : HasFourTuple plainRow.state := plain.core.hasFourTuple_iff.mpr four
    have last : (cs' (slotRecordId at_ plainRow)).getLast? = some inc' := by rw [selectedAfter]; simp
    have path := ((plain.records.records at_ plainRow oldSlot).last inc' last).2.2.1
    have pathAfter : RowPathCong deviceMtu (fields.row plainRow) inc' := by
      cases path
      constructor <;> assumption
    obtain ⟨rows', records', notBefore', due', clock', _⟩ :=
      TcpLayerSizeRefusal.sendFields_frame_with_queue (s := ordinary) (t2 := actual.rows)
        fields actual.reports_owed (fun owed => by simp [actual, owed]) formReport oldSlot
        (by rw [markedEq]; exact newRowRead) countSame otherRow selectedAfter fourAfter pathAfter
        plain.reads plain.rows plain.records plain.notBefore plain.due plain.clock queue'
    have step : TcpLayerTopFrameHost.SlotStep deviceMtu mem laws s' actual cs cs' (l ++ es)
        [ev] s'.clock.val at_ row marked init inc inc' :=
      { plain.step with
        at_row := newRowRead
        count := countSame.trans plain.step.count
        other := fun j different => (otherRow j different).trans (plain.step.other j different)
        reports_owed := fun owed => by simp [actual, ordinary, owed] }
    have matchAfter := TcpLayerSizeRefusal.RowMatchesInc.sendFields plain.matched fields
    have owns : ActiveRowOwns deviceMtu mem laws actual ((l ++ es) ++ [ev]) id inc' :=
      ⟨at_, marked, newSlot, plain.live', TcpLayerTopFrameHost.recordId_eq step, matchAfter⟩
    have callClock : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock
        (l ++ es) now = s'.clock.val := by
      rw [← TcpLayerTopTimersReset.effNow_eq_clock now rel'.clock_inv, heff_eq]
    obtain ⟨kept, logged, first, atTime, onTime⟩ :=
      plain_out_calls now hd .AddressUnreachable6 reason reasonRead H' rfl hR hRows step
        plain.reads rows' clock' queue' plain.live rfl plain.proto owns txTime (le_refl _) down
        (fun _ _ => sizeRefusalOk_of_quiet (by
          cases enabled : row.settings.reports <;> simp [reason, enabled, CallsEv.sizeQuiet]))
        callClock
    refine ⟨actual, [ev], run.trans (congrArg ok actualEq), ?_, atTime, onTime, ⟨row, hslot, .inr .unsentSeg⟩,
      fun _ here => by
        obtain rfl := List.mem_singleton.mp here
        exact ⟨by simp only [reason]; split <;> simp, fun _ is => (by simp only [reason] at is; split at is <;> cases is), plain.plain⟩,
      .of_slot step hR plain.reads rows' plain.skips, fun _ => .of_noSyn, fun _ _ => .of_noSyn⟩
    have related : TcpTopInvPlus mem laws config key cookieKey deviceMtu actual ((l ++ es) ++ [ev])
        (h ++ [.down (.request hd.requested), .unsent .AddressUnreachable6]) :=
      ⟨kept, clock', queue', ⟨cs', plain.reads, ⟨rows', records'⟩, notBefore', due'⟩,
        logged, first⟩
    exact related
  obtain ⟨t_ref, tCount, tRow, heq⟩ : ∃ t : Rw,
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows ∧
      (∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t j =
        if j = at_ then ok (some (TcpLayerSentFrame.setPath row.send_cold.path_mss row))
        else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j) ∧
      TcpEffect.Tcp.refusedChosen mem s' now f = Tcp.unsent_chosen mem { s' with rows := t } now := by
    cases f with
    | TooLarge limit =>
      obtain ⟨o₀, back₀, hread₀, hmut₀⟩ := laws.rows.1 s'.rows at_
      rw [hr_at] at hread₀
      obtain rfl := (ok_inj hread₀).symm
      obtain ⟨tc, tr⟩ := laws.rows.2.1 s'.rows at_ row back₀ hmut₀ row
      refine ⟨back₀ (some row), tc, tr, ?_⟩
      show Tcp.too_large_chosen mem s' now (.Segment limit) = _
      rw [TcpEffect.Tcp.too_large_chosen_eq]
      change (match s'.prepared with | _ => _) = _
      rw [selected]
      simp only [hmut₀, bind_ok, uncurry_apply_pair,
        TcpLayerSizeRefusal.limit_segment_small _ _ _ _ row limit 0#u16 0#u16 (smallLimit limit rfl),
        lt_self_iff_false, ↓reduceIte]
    | AddressUnreachable6 => exact absurd rfl unreachable
    | Arguments => exact absurd ⟨⟨at_, selected⟩, .inl rfl⟩ waits
    | NoRoute => exact absurd ⟨⟨at_, selected⟩, .inr rfl⟩ waits
    | LocalNetwork =>
      refine ⟨s'.rows, rfl, fun j => ?_, rfl⟩
      by_cases hj : j = at_
      · subst hj; rw [ite_eq_left rfl]; exact hr_at
      · rw [ite_eq_right hj]
  exact viaTable row.send_cold.path_mss t_ref tCount tRow heq
    (fun r inc2 hpath _ _ _ _ hpm _ => by rw [← hpm]; exact hpath)
    (fun cs₀ tx more _ => by
      cases f with
      | TooLarge limit =>
        exact ⟨rfl, TcpLayerSizeRefusal.lowersPath_small _ cs₀ _ _ _ limit.val (smallLimit limit rfl)⟩
      | _ => trivial)

/-- A refusal of the segment of `Prepared.Row at_` keeps `TcpTopInvPlus`, a wait that it ends is told, and what it loses was
due. -/
theorem timer_row_refused_told {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading))
    (at_ : Usize) (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s')) (selected : s'.prepared = .Row at_)
    (H' : TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ es) h) (f : Nr) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ s'' es', TcpEffect.Tcp.refusedChosen mem s' now f = ok s'' ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu s'' (l ++ es ++ es')
        (h ++ [.down (.request hd.requested), .unsent f]) ∧
      r.At (r.clock (l ++ es) now) es' ∧
      OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now) ∧
      SegmentTold mem at_ s' s'' es' ∧ LossesDue es' ∧
      SegmentKept mem s' config key cookieKey deviceMtu (l ++ es) es' := by
  by_cases waits : TcpEffect.PutsOff s' f
  · obtain ⟨_, slot, -⟩ := prepare_row_origin_spec now hd at_ H.toRel prep selected H'.toRel
    exact put_off_step now hd at_ H prep selected H' waits slot
  exact lost_told now hd at_ H prep selected H' f waits

/-- `Layer.unsent` on `Prepared.Row at_` keeps `TcpTopInvPlus`, a wait that it ends is told, and what it loses was
due. -/
theorem timer_row_unsent_told {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading))
    (at_ : Usize) (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s')) (selected : s'.prepared = .Row at_)
    (H' : TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ es) h) (f : Nr) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ s'' es', (tcpTakes mem).LayerInst.unsent s' now f = ok s'' ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu s'' (l ++ es ++ es')
        (h ++ [.down (.request hd.requested), .unsent f]) ∧
      r.At (r.clock (l ++ es) now) es' ∧
      OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now) ∧
      SegmentTold mem at_ s' s'' es' ∧ LossesDue es' ∧
      SegmentKept mem s' config key cookieKey deviceMtu (l ++ es) es' := by
  intro r
  obtain ⟨_, es', refuse, kept, atTime, onTime, told, rest⟩ := timer_row_refused_told now hd at_ H prep selected H' f
  obtain ⟨after, grow, grown, kept⟩ := grow_sent_keeps_plus kept s'.prepared
  exact ⟨after, es', TcpEffect.Tcp.layer_unsent_ok.mpr ⟨_, refuse, grow⟩, kept, atTime, onTime, told.grown grown, rest⟩

/-- Direct `TcpTopInvPlus` discharge of `Layer.unsent` on `Prepared.Row at_`. -/
theorem timer_row_unsent_plus_of_minimal :
    TimerRowUnsentPlus mem laws config key cookieKey deviceMtu := by
  intro s s' l es h now hd at_ m r H prep selected H' f
  obtain ⟨s'', es', run, kept, atTime, onTime, -⟩ := timer_row_unsent_told now hd at_ H prep selected H' f
  exact ⟨s'', es', run, kept, atTime, onTime⟩

end TcpLayerTopAssemblyDischarges

#print axioms TcpLayerTopAssemblyDischarges.timer_row_unsent_plus_of_minimal
