import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Listen.Base
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Ack
import TcpLayer.Lemmas.Handshake.SynRecv.Close.ArrivePassiveResetReportRel
import TcpLayer.Lemmas.Handshake.SynRecv.Close.PassiveResetReportStepRel
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Arrive
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.ListenRowMatch
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.Slot.HostReadsPassiveResetListen
import TcpLayer.Lemmas.Handshake.SynRecv.Front
import TcpLayer.Lemmas.Handshake.SynRecv.Settle
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Frame

/-! # A passive SYN-RECEIVED row back to LISTEN: the arrival's obligation

RFC 9293 §3.10.7.4, second and fourth checks: a passively opened
SYN-RECEIVED row that takes an <RST> at RCV.NXT, or a SYN at or past it,
returns to LISTEN (`arrive.Conn.listen_again`; through `reset` for the <RST>,
which refreshes the cold mask and preserves the queued SEND report). The host then settles the return
(`Tcp.settle_listen`): with no other row listening on an overlapping bound of
the port the row stays in LISTEN; with one it is closed in place.

`arm_toListen_passive` proves `ArriveObl` for such an arrival from the front
(`SynRecvFront`), the classifier's `toListenPassive` outcome on the row after
its clock step (its decision `x` with `RecvOk`, and the row `c'`), and the
reset ring's answer that the row would not owe a reset when the ring is full
(`hwr`). The host steps are `arrive_toListen_listen_step_rel` and
`arrive_toListen_close_step_rel`.

* `passive_row_form_with_reports`: the classifier's row for either check
  is `listenRow` with the selected report snapshot and a sound cold mask
  whose `COLD_DEFERRED` bit is clear.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSynRecvFront TcpLayerTopHandshakeSynRecvArmListenBase
open TcpLayerTopHandshakeSynRecvEndNextListen (listenRow)
open TcpLayerTopHandshakeSynRecvClose (closeListenRow)
open TcpLayerTopTimersTickFrame (SlotUpdate)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvArmListen

open TcpLayerArrive (ok_inj)

private theorem passive_reset_reports_eq {B E : Type} (row : conn.Conn B E)
    (m : U8) (rs : conn.ReopenState) :
    (TcpLayerTopHandshakeSynRecvClassifyEnv.passiveResetRow row m rs).reports =
      if 0 < row.send_buffer.len.val then { row.reports with
        abandoned := core.num.U64.saturating_add row.reports.abandoned
          (UScalar.cast .U64 row.send_buffer.len), pending := true } else row.reports := by
  have sameGuard : (UScalar.cast .U64 row.send_buffer.len > 0#u64) ↔
      0 < row.send_buffer.len.val := by
    change 0 < (UScalar.cast .U64 row.send_buffer.len).val ↔ _
    rw [TcpLayerScoreboard.cast_usize_u64]
  unfold TcpLayerTopHandshakeSynRecvClassifyEnv.passiveResetRow
  dsimp only
  by_cases positive : 0 < row.send_buffer.len.val
  · simp only [sameGuard.mpr positive, positive, ↓reduceIte]
    rfl
  · simp only [show ¬ (UScalar.cast .U64 row.send_buffer.len > 0#u64) from
      fun h => positive (sameGuard.mp h), positive, ↓reduceIte]
    rfl

/-- Normalize the classifier's two LISTEN outcomes while preserving the exact
reports of the selected branch. -/
theorem passive_row_form_with_reports {Bf Rn : Type} {c c' : conn.Conn Bf Rn} {rst : Bool}
    (hcold : ColdMaskSound c)
    (hrow : ∃ rs' : conn.ReopenState,
      rs'.from_tw = false ∧ rs'.saved = none ∧
      (rst = false → c' = listenRow c rs') ∧
      (rst = true →
        ∃ m : U8, c' = TcpLayerTopHandshakeSynRecvClassifyEnv.passiveResetRow c m rs' ∧
          (m.val &&& conn.COLD_DEFERRED.val) = 0 ∧ ColdMaskSound c')) :
    ∃ (rs' : conn.ReopenState) (cm : U8) (ch : Bool) (reports : conn.Reports),
      c' = { listenRow c rs' with incarnation.cold_mask := cm, changed := ch, reports := reports } ∧
      rs'.from_tw = false ∧ rs'.saved = none ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = 0 ∧ ColdMaskSound c' ∧
      reports = if rst then (TcpLayerTopHandshakeSynRecvClassifyEnv.passiveResetRow c cm rs').reports
        else c.reports := by
  obtain ⟨rs', hfrom, hsaved, hsyn, hreset⟩ := hrow
  cases hrst : rst with
  | false =>
    obtain rfl := hsyn hrst
    exact ⟨rs', (listenRow c rs').cold_mask, (listenRow c rs').changed, c.reports,
      rfl, hfrom, hsaved,
      TcpLayerTopHandshakeSynRecvEndNextListenSlot.listenRow_deferred c rs',
      TcpLayerTopHandshakeSynRecvEndNextListenSlot.listenRow_cold c rs' hfrom hcold, rfl⟩
  | true =>
    obtain ⟨cm, rfl, hmask, hsound⟩ := hreset hrst
    refine ⟨rs', cm, true, (TcpLayerTopHandshakeSynRecvClassifyEnv.passiveResetRow c cm rs').reports,
      ?_, hfrom, hsaved, hmask, hsound, rfl⟩
    unfold TcpLayerTopHandshakeSynRecvClassifyEnv.passiveResetRow
    dsimp only
    split <;> rfl

variable {M Bf Rn Rw Ow : Type}

/-- A passive SYN-RECEIVED row's `toListen` arrival meets the arrival's
obligation: the row returns to LISTEN, or is closed when another row listens
on an overlapping bound of its port. The step names its witness (`RecordsStep`). -/
theorem arm_toListen_passive_records {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    (F : SynRecvFront mem laws config key s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (hrel : TcpTopRel mem laws config key s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (sendMax : row.send.max.val ≤ row.send.iss.val + 1)
    (hop : row.opened = conn.Opened.Passive)
    (htw : row.reopen.from_tw = false)
    {init : List (Inc Msg)} {inc : Inc Msg}
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    -- The layer's record of the arrival.
    (hbelow_eq : tcpReading.below (downs h) (.record b) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hretRoute : segIn.facts.returnRoute.isSome → segIn.ip.ipOptions.any ipOptionUnderstood)
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now b = ok (.Done, s'))
    -- The reset ring: when it is full, the row would owe no reset.
    (hwr : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok false)
    -- The row's step and the classifier's `toListenPassive` outcome on it.
    {c' : conn.Conn Bf Rn}
    (hopen : arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ends ce eff =
        ok (.None, c'))
    {x : Rx} (hx_arr : x.arrival = (arrOf srcA dstA segIn seg).arrival)
    (hx_bytes : x.bytes = segIn.bytes) (hx_t : x.t = eff.val) (hx_act : x.d.action = .toListen)
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig
      inc.agreed (entries inc.log) x)
    (hrecv : ∀ net, network inc.pair = some net →
      RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x)
    (hrow : ∃ rs' : conn.ReopenState,
      rs'.from_tw = false ∧ rs'.saved = none ∧
      (seg.header.flags.rst = false → c' = listenRow { row with now := eff } rs') ∧
      (seg.header.flags.rst = true →
        ∃ m : U8, c' = TcpLayerTopHandshakeSynRecvClassifyEnv.passiveResetRow
          { row with now := eff } m rs' ∧
          (m.val &&& conn.COLD_DEFERRED.val) = 0 ∧ ColdMaskSound c')) :
    let r := tcpHostForm config.receive_bytes key
    ∃ final es, (tcpTakes mem).arrive s now b = ok (.Done, final) ∧
      TcpTopRel mem laws config key final (l ++ es) (h ++ [.below b]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
      TcpLayerTopRowsInvPlus.RecordsStep mem laws config key s cs final (l ++ es) := by
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  obtain ⟨hb, hfits, hret, hdisp, hxt⟩ := arm_inputs F hR hRows hft hm hbelow_eq hloc_eq hretRoute
    hx_arr hx_bytes hx_t
  obtain ⟨rs', cm, ch, reports, rfl, hrs1, hrs2, hcm, hcold, hreport⟩ :=
    passive_row_form_with_reports (c := { row with now := eff })
      (hRows.cold_mask_sound at_ row hslot) hrow
  let restored : conn.Conn Bf Rn :=
    { listenRow { row with now := eff } rs' with
      incarnation.cold_mask := cm, changed := ch, reports := reports }
  have rst : x.seg.header.flags.rst = seg.header.flags.rst :=
    congrArg (fun a : Arrival => a.segment.header.flags.rst) hx_arr
  rw [← rst] at hreport
  rw [passive_reset_reports_eq] at hreport
  obtain ⟨present, ecr, hmarks⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists sg
  have hspec := (F.take_spec hsr false present ecr hmarks hwr).2 (fun h0 => by cases h0.2)
  have hrm : TcpLayerTopHandshakeSynRecvTake.ResetMarks mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      restored 0#u8 none :=
    ⟨fun _ => ⟨rfl, rfl⟩, fun h0 => (h0.2 rfl).elim⟩
  have hn : row.now.val ≤ eff.val :=
    Nat.le_trans (hrel.clock_inv.row_now_le at_ row hslot) (by rw [F.eff_eq]; exact Nat.le_max_right _ _)
  have hclk2 : s2.clock.val = max (callTime now) s.clock.val := by rw [F.clock2]; exact F.eff_eq
  have hrep : (row.reports.pending || s2.reports_owed) = s.reports_owed :=
    reports_back hrel.host_queue hslot _ F.reports_owed
  let abandoned := core.num.U64.saturating_add row.reports.abandoned
    (UScalar.cast .U64 row.send_buffer.len)
  let newReports := { row.reports with abandoned := abandoned, pending := true }
  by_cases reportsNew : x.seg.header.flags.rst = true ∧ 0 < row.send_buffer.len.val
  · have reportsEq : reports = newReports := by
      simpa only [reportsNew.1, reportsNew.2, ↓reduceIte] using hreport
    obtain ⟨_, resetSelected, _, _⟩ := (hrow.choose_spec).2.2.2 (rst ▸ reportsNew.1)
    have changed : ch = true := by
      have eq := congrArg conn.Conn.changed (rfl.symm.trans resetSelected)
      unfold TcpLayerTopHandshakeSynRecvClassifyEnv.passiveResetRow at eq
      simpa only using eq
    have listenerEq : restored = { listenRow { row with now := eff, reports := newReports } rs' with
        incarnation.cold_mask := cm, changed := true } := by
      simp only [restored, reportsEq, changed]
      rfl
    obtain ⟨endOk, ⟨_, _, _, endPending⟩, endSyns⟩ :=
      TcpLayerTopHandshakeSynRecvEndNextArrive.endNext_inc1 hR hRows hrel.clock_inv
        hslot hsr (Or.inl hop) hcs_nm hm hx_act hxt hfits hret hchallenge hrecv
    have finish (final : Tcp M Bf Rn Rw Ow) (after : conn.Conn Bf Rn)
        (clock : final.clock = eff)
        (reportFlag : final.reports_owed = (after.reports.pending || s.reports_owed))
        (adviceFlag : final.advice_owed = s.advice_owed)
        (update : SlotUpdate mem { s with clock := final.clock } final at_ after)
        (disposition :
          after = restored ∧ ¬ TcpLayerTopHandshakeSynRecvSettle.ListenConflict mem s at_ row.ends.local_port row.bound ∨
          after = closeListenRow restored ∧
            TcpLayerTopHandshakeSynRecvSettle.ListenConflict mem s at_ row.ends.local_port row.bound) :
        let form := tcpHostForm config.receive_bytes key
        let es := [TcpLayerTopHandshakeSynRecvEndNextDefs.endEv (slotRecordId at_ row) inc.pair x segIn.ip,
          .queueReport (slotRecordId at_ row) x.t (.abandoned abandoned.val)]
        TcpTopRel mem laws config key final (l ++ es) (h ++ [.below b]) ∧
          form.At (form.clock l now) es ∧ OnTime form l es (form.clock l now) (form.clock l now) ∧
          TcpLayerTopRowsInvPlus.RecordsStep mem laws config key s cs final (l ++ es) := by
      apply TcpLayerTopHandshakeSynRecvClose.arrive_passive_reset_report_rel hrel hR hRows hNB hDue
        hslot hcs_nm hm hsr hop htw hx_act reportsNew.1 sendMax reportsNew.2
        (by rw [clock, F.eff_eq]) hxt reportFlag adviceFlag update hb hfits hdisp
        endOk endPending endSyns rs' cm ⟨hrs1, hrs2⟩ hcm
      · rw [clock, ← listenerEq]
        exact hcold
      · rw [clock, ← listenerEq]
        exact disposition
    by_cases conflict : TcpLayerTopHandshakeSynRecvSettle.ListenConflict mem s at_ row.ends.local_port row.bound
    · have close := TcpLayerTopCloseSpec.close_row_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst restored
      obtain ⟨back, write, settle⟩ := TcpLayerTopHandshakeSynRecvSettle.settle_listen_close_spec laws
        { s2 with rows := back2 (some restored) } at_ restored (closeListenRow restored)
        (slotSome_back F hslot _ _ rfl) ((listenConflict_back_iff F _ _ rfl _ _).mpr conflict) close
      obtain ⟨count, slotRead⟩ := laws.rows.2.1 _ at_ _ back write (closeListenRow restored)
      have take := (hspec .None _ 0#u8 none _ hopen hrm ⟨fun _ => ⟨true, settle⟩,
        fun impossible => (impossible ⟨hsr, rfl⟩).elim⟩).1 rfl
      refine ⟨_, _, htake_arr _ _ take, finish _ (closeListenRow restored) F.clock2
        (by change (restored.reports.pending || s2.reports_owed) = _; rw [F.reports_owed])
        F.advice_owed ?_ (Or.inr ⟨rfl, conflict⟩)⟩
      exact ⟨rfl, F.owed, F.owed_start, F.owed_len, F.key_eq, F.generation, F.turn, F.deferred_mask, F.deferred_at,
        count.trans (F.back_count _),
        fun j other => (slotRead j).trans (by simp only [other, ↓reduceIte]; exact F.back_other _ j other),
        (slotRead at_).trans (by split <;> rename_i selected <;> first | rfl | exact absurd rfl selected)⟩
    · have settle := TcpLayerTopHandshakeSynRecvSettle.settle_listen_keep_spec laws
        { s2 with rows := back2 (some restored) } at_ _ (slotSome_back F hslot _ _ rfl)
        (fun hc => conflict ((listenConflict_back_iff F _ _ rfl _ _).mp hc))
      have take := (hspec .None _ 0#u8 none _ hopen hrm ⟨fun _ => ⟨false, settle⟩,
        fun impossible => (impossible ⟨hsr, rfl⟩).elim⟩).1 rfl
      refine ⟨_, _, htake_arr _ _ take, finish _ restored F.clock2
        (by change (restored.reports.pending || s2.reports_owed) = _; rw [F.reports_owed])
        F.advice_owed ?_ (Or.inl ⟨rfl, conflict⟩)⟩
      exact ⟨rfl, F.owed, F.owed_start, F.owed_len, F.key_eq, F.generation, F.turn, F.deferred_mask, F.deferred_at,
        F.back_count _, F.back_other _, F.back_at _⟩
  have reportsEq : reports = row.reports := by
    cases bit : x.seg.header.flags.rst with
    | false => simpa only [bit, Bool.false_eq_true, ↓reduceIte] using hreport
    | true =>
        have empty : ¬ 0 < row.send_buffer.len.val := fun h => reportsNew ⟨bit, h⟩
        simpa only [bit, empty, ↓reduceIte] using hreport
  clear hreport
  subst reports
  by_cases hconf : TcpLayerTopHandshakeSynRecvSettle.ListenConflict mem s at_ row.ends.local_port row.bound
  · -- Another row listens on an overlapping bound: the LISTEN row is closed in place.
    have hcl := TcpLayerTopCloseSpec.close_row_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      restored
    obtain ⟨back3, hmut3, hsettle⟩ := TcpLayerTopHandshakeSynRecvSettle.settle_listen_close_spec laws
      { s2 with rows := back2 (some restored) }
      at_ _ (TcpLayerTopHandshakeSynRecvClose.closeListenRow
        restored)
      (slotSome_back F hslot _ _ rfl) ((listenConflict_back_iff F _ _ rfl _ _).mpr hconf) hcl
    obtain ⟨hcnt3, hrow3⟩ := laws.rows.2.1 _ at_ _ back3 hmut3
      (TcpLayerTopHandshakeSynRecvClose.closeListenRow
        restored)
    have htk := (hspec .None _ 0#u8 none _ hopen hrm ⟨fun _ => ⟨true, hsettle⟩,
      fun hn0 => (hn0 ⟨hsr, rfl⟩).elim⟩).1 rfl
    refine ⟨_, [TcpLayerTopHandshakeSynRecvEndNextDefs.endEv (slotRecordId at_ row) inc.pair x segIn.ip],
      htake_arr _ _ htk, ?_⟩
    exact TcpLayerTopHandshakeSynRecvClose.arrive_toListen_close_step_rel_cm (hs'_gen := F.generation) rs' hrel hR hRows hNB hDue
      hslot hsr hop htw hcs_nm hm hx_act hxt hb hfits hret hdisp hchallenge hrecv hclk2 F.owed F.owed_start
      F.owed_len F.key_eq F.turn hrep F.advice_owed F.deferred_mask F.deferred_at
      (hcnt3.trans (F.back_count _))
      (fun j hj => (hrow3 j).trans (by simp only [hj, ↓reduceIte]; exact F.back_other _ j hj))
      ((hrow3 at_).trans (by split <;> rename_i hc <;> first | rfl | exact absurd rfl hc))
      eff (Nat.le_of_eq (congrArg UScalar.val F.clock2).symm) cm ch hcold hconf hcl
  · -- No conflicting listener: the row stays in LISTEN.
    have hkeep := TcpLayerTopHandshakeSynRecvSettle.settle_listen_keep_spec laws
      { s2 with rows := back2 (some restored) }
      at_ _ (slotSome_back F hslot _ _ rfl)
      (fun hc => hconf ((listenConflict_back_iff F _ _ rfl _ _).mp hc))
    have htk := (hspec .None _ 0#u8 none _ hopen hrm ⟨fun _ => ⟨false, hkeep⟩,
      fun hn0 => (hn0 ⟨hsr, rfl⟩).elim⟩).1 rfl
    refine ⟨_, [TcpLayerTopHandshakeSynRecvEndNextDefs.endEv (slotRecordId at_ row) inc.pair x segIn.ip],
      htake_arr _ _ htk, ?_⟩
    exact TcpLayerTopHandshakeSynRecvEndNextCases.arrive_toListen_listen_step_rel_cm (hs'_gen := F.generation) rs' hrel hR hRows hNB
      hDue hslot hsr hop htw hcs_nm hm hx_act hxt hb hfits hret hdisp hchallenge hrecv hclk2 F.owed F.owed_start
      F.owed_len F.key_eq F.turn hrep F.advice_owed F.deferred_mask F.deferred_at (F.back_count _)
      (F.back_other _) eff hn (Nat.le_of_eq (congrArg UScalar.val F.clock2).symm) cm ch hcm hcold (F.back_at _) ⟨hrs1, hrs2⟩
      (TcpLayerTopHandshakeSynRecvSettle.no_conflict_both s at_ row hconf)

/-- `arm_toListen_passive_records` without the records step. -/
theorem arm_toListen_passive_taken {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    (F : SynRecvFront mem laws config key s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (hrel : TcpTopRel mem laws config key s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (sendMax : row.send.max.val ≤ row.send.iss.val + 1)
    (hop : row.opened = conn.Opened.Passive)
    (htw : row.reopen.from_tw = false)
    {init : List (Inc Msg)} {inc : Inc Msg}
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    -- The layer's record of the arrival.
    (hbelow_eq : tcpReading.below (downs h) (.record b) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hretRoute : segIn.facts.returnRoute.isSome → segIn.ip.ipOptions.any ipOptionUnderstood)
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now b = ok (.Done, s'))
    -- The reset ring: when it is full, the row would owe no reset.
    (hwr : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok false)
    -- The row's step and the classifier's `toListenPassive` outcome on it.
    {c' : conn.Conn Bf Rn}
    (hopen : arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ends ce eff =
        ok (.None, c'))
    {x : Rx} (hx_arr : x.arrival = (arrOf srcA dstA segIn seg).arrival)
    (hx_bytes : x.bytes = segIn.bytes) (hx_t : x.t = eff.val) (hx_act : x.d.action = .toListen)
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig
      inc.agreed (entries inc.log) x)
    (hrecv : ∀ net, network inc.pair = some net →
      RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x)
    (hrow : ∃ rs' : conn.ReopenState,
      rs'.from_tw = false ∧ rs'.saved = none ∧
      (seg.header.flags.rst = false → c' = listenRow { row with now := eff } rs') ∧
      (seg.header.flags.rst = true →
        ∃ m : U8, c' = TcpLayerTopHandshakeSynRecvClassifyEnv.passiveResetRow
          { row with now := eff } m rs' ∧
          (m.val &&& conn.COLD_DEFERRED.val) = 0 ∧ ColdMaskSound c')) :
    let r := tcpHostForm config.receive_bytes key
    ∃ final es, (tcpTakes mem).arrive s now b = ok (.Done, final) ∧
      TcpTopRel mem laws config key final (l ++ es) (h ++ [.below b]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  intro r
  obtain ⟨final, es, run, rel, atClock, onTime, -⟩ :=
    arm_toListen_passive_records F hrel hR hRows hNB hDue hslot hsr sendMax hop htw hcs_nm hm
      hbelow_eq hloc_eq hretRoute htake_arr hwr hopen hx_arr hx_bytes hx_t hx_act hchallenge hrecv hrow
  exact ⟨final, es, run, rel, atClock, onTime⟩

/-- The passive return to LISTEN or close discharges the taken arrival
obligation. -/
theorem arm_toListen_passive {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    (F : SynRecvFront mem laws config key s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (hrel : TcpTopRel mem laws config key s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (sendMax : row.send.max.val ≤ row.send.iss.val + 1)
    (hop : row.opened = conn.Opened.Passive)
    (htw : row.reopen.from_tw = false)
    {init : List (Inc Msg)} {inc : Inc Msg}
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    -- The layer's record of the arrival.
    (hbelow_eq : tcpReading.below (downs h) (.record b) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hretRoute : segIn.facts.returnRoute.isSome → segIn.ip.ipOptions.any ipOptionUnderstood)
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now b = ok (.Done, s'))
    -- The reset ring: when it is full, the row would owe no reset.
    (hwr : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok false)
    -- The row's step and the classifier's `toListenPassive` outcome on it.
    {c' : conn.Conn Bf Rn}
    (hopen : arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ends ce eff =
        ok (.None, c'))
    {x : Rx} (hx_arr : x.arrival = (arrOf srcA dstA segIn seg).arrival)
    (hx_bytes : x.bytes = segIn.bytes) (hx_t : x.t = eff.val) (hx_act : x.d.action = .toListen)
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig
      inc.agreed (entries inc.log) x)
    (hrecv : ∀ net, network inc.pair = some net →
      RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x)
    (hrow : ∃ rs' : conn.ReopenState,
      rs'.from_tw = false ∧ rs'.saved = none ∧
      (seg.header.flags.rst = false → c' = listenRow { row with now := eff } rs') ∧
      (seg.header.flags.rst = true →
        ∃ m : U8, c' = TcpLayerTopHandshakeSynRecvClassifyEnv.passiveResetRow
          { row with now := eff } m rs' ∧
          (m.val &&& conn.COLD_DEFERRED.val) = 0 ∧ ColdMaskSound c')) :
    ArriveObl mem laws config key s l h now b := by
  obtain ⟨final, es, run, rel, atClock, onTime⟩ :=
    arm_toListen_passive_taken F hrel hR hRows hNB hDue hslot hsr sendMax hop htw hcs_nm hm
      hbelow_eq hloc_eq hretRoute htake_arr hwr hopen hx_arr hx_bytes hx_t hx_act hchallenge hrecv hrow
  exact ⟨.Done, final, run, trivial,
    Or.inl ⟨es, rel, atClock, onTime, (fun h0 => by cases h0), (fun _ h0 => by cases h0)⟩⟩

#print axioms arm_toListen_passive_records
#print axioms arm_toListen_passive_taken
#print axioms arm_toListen_passive

end TcpLayerTopHandshakeSynRecvArmListen
