import TcpLayer.Top.Join.WaitersHeld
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
import TcpLayer.Lemmas.Flow.FlowsObs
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
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Timers.Waited

/-! # A passive SYN-RECEIVED row back to LISTEN: the arrival's obligation

RFC 9293 §3.10.7.4, second and fourth checks: a passively opened
SYN-RECEIVED row that takes an <RST> at RCV.NXT, or a SYN at or past it,
returns to LISTEN (`arrive.Conn.listen_again`; through `reset` for the <RST>,
which refreshes the cold mask and preserves the queued SEND report). The row
stays in LISTEN beside any other listener on the port.

`arm_toListen_passive` proves `ArriveObl` for such an arrival from the front
(`SynRecvFront`), the classifier's `toListenPassive` outcome on the row after
its clock step (its decision `x` with `RecvOk`, and the row `c'`), and the
reset ring's answer that the row would not owe a reset when the ring is full
(`hwr`). The host step is `arrive_toListen_listen_step_rel`.

* `passive_row_form_with_reports`: the classifier's row for either check
  is `listenRow` with the selected report snapshot and a sound cold mask
  whose `COLD_DEFERRED` bit is clear.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopJoin
open TcpLayerTopHandshakeSynRecvFront TcpLayerTopHandshakeSynRecvArmListenBase
open TcpLayerTopHandshakeSynRecvEndNextListen (listenRow)
open TcpLayerTopTimersTickFrame (SlotUpdate)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvArmListen

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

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
reports of the passive return to LISTEN. -/
theorem passive_row_form_with_reports {Bf Rn : Type} {c c' : conn.Conn Bf Rn} {rst : Bool}
    (hcold : ColdMaskSound c)
    (hrow : ∃ rs' : conn.ReopenState,
      rs'.from_tw = false ∧ rs'.prev_max = seq.CYCLE ∧
      (rst = false → c' = TcpLayerTopHandshakeSynRecvClassifyEnv.passiveListenRow c rs') ∧
      (rst = true →
        ∃ m : U8, c' = TcpLayerTopHandshakeSynRecvClassifyEnv.passiveResetRow c m rs' ∧
          (m.val &&& conn.COLD_DEFERRED.val) = 0 ∧ ColdMaskSound c')) :
    ∃ (rs' : conn.ReopenState) (cm : U8) (ch : Bool) (reports : conn.Reports),
      c' = { listenRow c rs' with incarnation.cold_mask := cm, changed := ch, reports := reports } ∧
      rs'.from_tw = false ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = 0 ∧ ColdMaskSound c' ∧
      reports = (TcpLayerTopHandshakeSynRecvClassifyEnv.passiveResetRow c cm rs').reports := by
  obtain ⟨rs', hfrom, _, hsyn, hreset⟩ := hrow
  cases hrst : rst with
  | false =>
    obtain rfl := hsyn hrst
    refine ⟨rs', (listenRow c rs').cold_mask, (listenRow c rs').changed,
      (TcpLayerTopHandshakeSynRecvClassifyEnv.passiveListenRow c rs').reports,
      rfl, hfrom,
      TcpLayerTopHandshakeSynRecvEndNextListenSlot.listenRow_deferred c rs',
      ?_, ?_⟩
    · have sound := TcpLayerTopHandshakeSynRecvEndNextListenSlot.listenRow_cold c rs' hfrom hcold
      exact sound
    · unfold TcpLayerTopHandshakeSynRecvClassifyEnv.passiveListenRow
        TcpLayerTopHandshakeSynRecvClassifyEnv.passiveResetRow
        TcpLayerPassiveBackToListen.abandonedReports
      dsimp only
      split <;> rfl
  | true =>
    obtain ⟨cm, rfl, hmask, hsound⟩ := hreset hrst
    refine ⟨rs', cm, true, (TcpLayerTopHandshakeSynRecvClassifyEnv.passiveResetRow c cm rs').reports,
      ?_, hfrom, hmask, hsound, rfl⟩
    unfold TcpLayerTopHandshakeSynRecvClassifyEnv.passiveResetRow
    dsimp only
    split <;> rfl

variable {M Bf Rn Rw Ow : Type}

/-- A passive SYN-RECEIVED row's `toListen` arrival meets the arrival's
obligation: the row returns to LISTEN. The step names its witness (`RecordsStep`). -/
theorem arm_toListen_passive_records {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    (F : SynRecvFront mem laws config key cookieKey deviceMtu s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (sendMax : row.send.max.val ≤ row.send.iss.val + 1)
    (hop : row.opened = conn.Opened.Passive)
    {init : List (Inc Msg)} {inc : Inc Msg}
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    -- The layer's record of the arrival.
    (hbelow_eq : tcpReading.below (downs h) (.record b) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hretRoute : segIn.facts.returnRoute.isSome → segIn.ip.ipOptions.any ipOptionUnderstood)
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      Tcp.arrive_ready mem s now b = ok (.Done, s'))
    -- The reset ring: when it is full, the row would owe no reset.
    (hwr : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok false)
    -- The row's step and the classifier's `toListenPassive` outcome on it.
    {c' : conn.Conn Bf Rn}
    (hopen : arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ce (TcpEffect.rowSynOffer row sg) =
        ok (.None, c'))
    {x : Rx} (hx_arr : x.arrival = (arrOf srcA dstA segIn seg).arrival)
    (hx_bytes : x.bytes = segIn.bytes) (hx_t : x.t = eff.val) (hx_act : x.d.action = .toListen)
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key) tcpEndpointConfig
      inc.agreed (entries inc.log) x)
    (hrecv : ∀ net, network inc.pair = some net →
      RecvOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key) inc.agreed inc.proto x)
    (hrow : ∃ rs' : conn.ReopenState,
      rs'.from_tw = false ∧ rs'.prev_max = seq.CYCLE ∧
      (seg.header.flags.rst = false →
        c' = TcpLayerTopHandshakeSynRecvClassifyEnv.passiveListenRow { row with now := eff } rs') ∧
      (seg.header.flags.rst = true →
        ∃ m : U8, c' = TcpLayerTopHandshakeSynRecvClassifyEnv.passiveResetRow
          { row with now := eff } m rs' ∧
          (m.val &&& conn.COLD_DEFERRED.val) = 0 ∧ ColdMaskSound c')) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ final es, Tcp.arrive_ready mem s now b = ok (.Done, final) ∧
      TcpTopRel mem laws config key cookieKey deviceMtu final (l ++ es) (h ++ [.below b]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
      TcpLayerTopRowsInvPlus.RecordsStep mem laws config key cookieKey deviceMtu s cs final (l ++ es) ∧
      ClearsWaits mem s final es := by
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  obtain ⟨hb, hfits, hret, hdisp, hxt⟩ := arm_inputs F hR hRows hft hm hbelow_eq hloc_eq hretRoute
    hx_arr hx_bytes hx_t
  obtain ⟨rs', cm, ch, reports, rfl, clean, hcm, hcold, hreport⟩ :=
    passive_row_form_with_reports (c := { row with now := eff })
      (hRows.cold_mask_sound at_ row hslot) hrow
  let listeningRow : conn.Conn Bf Rn :=
    { listenRow { row with now := eff } rs' with
      incarnation.cold_mask := cm, changed := ch, reports := reports }
  let endEvent := TcpLayerTopHandshakeSynRecvEndNextDefs.endEv (slotRecordId at_ row) inc.pair x segIn.ip
  have cleared {final : Tcp M Bf Rn Rw Ow} {selected : conn.Conn Bf Rn} {es : List (CallsEv Msg)}
      (obs : TcpLayerTopDataGeneralDefs.TcpObsEq mem { final with flows := s2.flows }
        { s2 with rows := back2 (some selected)
                  reports_owed := selected.reports.pending || s2.reports_owed })
      (member : endEvent ∈ es) : ClearsWaits mem s final es := by
    obtain ⟨count, counted, inside, read⟩ := hslot
    have last : SlotSome mem final at_ selected :=
      ⟨count, (obs.2.1.trans (F.back_count _)).trans counted, inside,
        (obs.2.2 at_).trans (F.back_at _)⟩
    refine .of_slot ⟨count, counted, inside, read⟩ last (fun j other => (obs.2.2 j).trans (F.back_other _ j other)) ?_
    intro id _ _
    rw [id]
    exact ⟨⟨some inc.pair, none, .entry (.received x segIn.ip)⟩, member, .reset hx_act⟩
  rw [passive_reset_reports_eq] at hreport
  obtain ⟨present, ecr, hmarks⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists sg
  have hspec := (F.take_spec hsr false present ecr hmarks hwr).2 (fun h0 => by cases h0.2)
  have hrm : TcpLayerTopHandshakeSynRecvTake.ResetMarks mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      listeningRow 0#u8 none :=
    ⟨fun _ => ⟨rfl, rfl⟩, fun h0 => (h0.2 rfl).elim⟩
  have waits := (congrArg TcpEffect.thenWaits hopen).trans ((TcpEffect.thenWaits_ok _ _).trans
    (congrArg (fun r => ok (arrive.Reply.None, r)) (waitedRow_syn (row := listeningRow)
      ((hRows.syn_una_iss_sync at_ row hslot hft).1 (Or.inr hsr)))))
  have hn : row.now.val ≤ eff.val :=
    Nat.le_trans (hrel.clock_inv.row_now_le at_ row hslot) (by rw [F.eff_eq]; exact Nat.le_max_right _ _)
  have hclk2 : s2.clock.val = max (callTime now) s.clock.val := by rw [F.clock2]; exact F.eff_eq
  have hrep : (row.reports.pending || s2.reports_owed) = s.reports_owed :=
    reports_back hrel.host_queue hslot _ F.reports_owed
  let abandoned := core.num.U64.saturating_add row.reports.abandoned
    (UScalar.cast .U64 row.send_buffer.len)
  let newReports := { row.reports with abandoned := abandoned, pending := true }
  by_cases reportsNew : 0 < row.send_buffer.len.val
  · have reportsEq : reports = newReports := by
      simpa only [reportsNew, ↓reduceIte] using hreport
    have listenerEq : listeningRow = { listenRow { row with now := eff, reports := newReports } rs' with
        incarnation.cold_mask := cm, changed := ch } := by
      simp only [listeningRow, reportsEq]
      rfl
    obtain ⟨endOk, endPending, endSyns⟩ :=
      TcpLayerTopHandshakeSynRecvEndNextArrive.endNext_inc1 hR hRows hrel.clock_inv
        hslot hsr hcs_nm hm hx_act hxt hfits hret hchallenge hrecv
    have finish (final : Tcp M Bf Rn Rw Ow) (after : conn.Conn Bf Rn)
        (clock : final.clock = eff)
        (reportFlag : final.reports_owed = (after.reports.pending || s.reports_owed))
        (adviceFlag : final.advice_owed = s.advice_owed)
        (update : SlotUpdate mem { s with clock := final.clock } final at_ after)
        (disposition : after = listeningRow) :
        let form := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
        let es := [TcpLayerTopHandshakeSynRecvEndNextDefs.endEv (slotRecordId at_ row) inc.pair x segIn.ip,
          .queueReport (slotRecordId at_ row) x.t (.abandoned abandoned.val)]
        TcpTopRel mem laws config key cookieKey deviceMtu final (l ++ es) (h ++ [.below b]) ∧
          form.At (form.clock l now) es ∧ OnTime form l es (form.clock l now) (form.clock l now) ∧
          TcpLayerTopRowsInvPlus.RecordsStep mem laws config key cookieKey deviceMtu s cs final (l ++ es) := by
      apply TcpLayerTopHandshakeSynRecvClose.arrive_passive_reset_report_rel hrel hR hRows hNB hDue
        hslot hcs_nm hm hsr hop hx_act sendMax reportsNew
        (by rw [clock, F.eff_eq]) hxt reportFlag adviceFlag update hb hfits hdisp
        endOk endPending endSyns rs' cm ch clean hcm
      · rw [clock, ← listenerEq]
        exact hcold
      · rw [clock, ← listenerEq]
        exact disposition
    obtain ⟨sfT, take, hobsT⟩ := (hspec .None _ 0#u8 none waits hrm).1 rfl
    have landed := TcpLayerFlow.relStep_of_flowsObs hobsT <| finish _ listeningRow F.clock2
      (by change (listeningRow.reports.pending || s2.reports_owed) = _; rw [F.reports_owed]) F.advice_owed
      { clock := rfl, owed := F.owed, owed_start := F.owed_start, owed_len := F.owed_len,
        key_eq := F.key_eq, generation := F.generation, cookies := F.cookies2, cookie_ack_mtu := F.cookie_ack_mtu2,
        device_mtu := F.device_mtu2, turn := F.turn, deferred_mask := F.deferred_mask, deferred_at := F.deferred_at,
        count := F.back_count _, other := F.back_other _, at_row := F.back_at _ } rfl
    exact ⟨_, _, htake_arr _ _ take, landed.1, landed.2.1, landed.2.2.1, landed.2.2.2,
      cleared hobsT (by change endEvent ∈ endEvent :: _; exact List.mem_cons_self)⟩
  have reportsEq : reports = row.reports := by
    simpa only [reportsNew, ↓reduceIte] using hreport
  clear hreport
  subst reports
  obtain ⟨sfT, htk, hobsT⟩ := (hspec .None _ 0#u8 none waits hrm).1 rfl
  have landed := TcpLayerFlow.relStep_of_flowsObs hobsT <|
    TcpLayerTopHandshakeSynRecvEndNextCases.arrive_toListen_listen_step_rel_cm (hs'_gen := F.generation) (hs'_ck := F.cookies2) (hs'_am := F.cookie_ack_mtu2) (hs'_dev := F.device_mtu2) rs' hrel hR hRows hNB
    hDue hslot hsr hop hcs_nm hm hx_act hxt hb hfits hret hdisp hchallenge hrecv hclk2 F.owed F.owed_start
    F.owed_len F.key_eq F.turn hrep F.advice_owed F.deferred_mask F.deferred_at (F.back_count _)
    (F.back_other _) eff hn (Nat.le_of_eq (congrArg UScalar.val F.clock2).symm) cm ch hcm hcold (F.back_at _)
      clean
  exact ⟨_, [endEvent], htake_arr _ _ htk, landed.1, landed.2.1, landed.2.2.1, landed.2.2.2,
    cleared hobsT (by simp)⟩

/-- `arm_toListen_passive_records` without the records step. -/
theorem arm_toListen_passive_taken {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    (F : SynRecvFront mem laws config key cookieKey deviceMtu s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (sendMax : row.send.max.val ≤ row.send.iss.val + 1)
    (hop : row.opened = conn.Opened.Passive)
    {init : List (Inc Msg)} {inc : Inc Msg}
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    -- The layer's record of the arrival.
    (hbelow_eq : tcpReading.below (downs h) (.record b) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hretRoute : segIn.facts.returnRoute.isSome → segIn.ip.ipOptions.any ipOptionUnderstood)
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      Tcp.arrive_ready mem s now b = ok (.Done, s'))
    -- The reset ring: when it is full, the row would owe no reset.
    (hwr : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok false)
    -- The row's step and the classifier's `toListenPassive` outcome on it.
    {c' : conn.Conn Bf Rn}
    (hopen : arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ce (TcpEffect.rowSynOffer row sg) =
        ok (.None, c'))
    {x : Rx} (hx_arr : x.arrival = (arrOf srcA dstA segIn seg).arrival)
    (hx_bytes : x.bytes = segIn.bytes) (hx_t : x.t = eff.val) (hx_act : x.d.action = .toListen)
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key) tcpEndpointConfig
      inc.agreed (entries inc.log) x)
    (hrecv : ∀ net, network inc.pair = some net →
      RecvOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key) inc.agreed inc.proto x)
    (hrow : ∃ rs' : conn.ReopenState,
      rs'.from_tw = false ∧ rs'.prev_max = seq.CYCLE ∧
      (seg.header.flags.rst = false →
        c' = TcpLayerTopHandshakeSynRecvClassifyEnv.passiveListenRow { row with now := eff } rs') ∧
      (seg.header.flags.rst = true →
        ∃ m : U8, c' = TcpLayerTopHandshakeSynRecvClassifyEnv.passiveResetRow
          { row with now := eff } m rs' ∧
          (m.val &&& conn.COLD_DEFERRED.val) = 0 ∧ ColdMaskSound c')) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ final es, Tcp.arrive_ready mem s now b = ok (.Done, final) ∧
      TcpTopRel mem laws config key cookieKey deviceMtu final (l ++ es) (h ++ [.below b]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  intro r
  obtain ⟨final, es, run, rel, atClock, onTime, _, _⟩ :=
    arm_toListen_passive_records F hrel hR hRows hNB hDue hslot hsr sendMax hop hcs_nm hm
      hbelow_eq hloc_eq hretRoute htake_arr hwr hopen hx_arr hx_bytes hx_t hx_act hchallenge hrecv hrow
  exact ⟨final, es, run, rel, atClock, onTime⟩

/-- The passive return to LISTEN discharges the taken arrival obligation. -/
theorem arm_toListen_passive {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    (F : SynRecvFront mem laws config key cookieKey deviceMtu s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (sendMax : row.send.max.val ≤ row.send.iss.val + 1)
    (hop : row.opened = conn.Opened.Passive)
    {init : List (Inc Msg)} {inc : Inc Msg}
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    -- The layer's record of the arrival.
    (hbelow_eq : tcpReading.below (downs h) (.record b) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hretRoute : segIn.facts.returnRoute.isSome → segIn.ip.ipOptions.any ipOptionUnderstood)
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      Tcp.arrive_ready mem s now b = ok (.Done, s'))
    -- The reset ring: when it is full, the row would owe no reset.
    (hwr : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok false)
    -- The row's step and the classifier's `toListenPassive` outcome on it.
    {c' : conn.Conn Bf Rn}
    (hopen : arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ce (TcpEffect.rowSynOffer row sg) =
        ok (.None, c'))
    {x : Rx} (hx_arr : x.arrival = (arrOf srcA dstA segIn seg).arrival)
    (hx_bytes : x.bytes = segIn.bytes) (hx_t : x.t = eff.val) (hx_act : x.d.action = .toListen)
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key) tcpEndpointConfig
      inc.agreed (entries inc.log) x)
    (hrecv : ∀ net, network inc.pair = some net →
      RecvOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key) inc.agreed inc.proto x)
    (hrow : ∃ rs' : conn.ReopenState,
      rs'.from_tw = false ∧ rs'.prev_max = seq.CYCLE ∧
      (seg.header.flags.rst = false →
        c' = TcpLayerTopHandshakeSynRecvClassifyEnv.passiveListenRow { row with now := eff } rs') ∧
      (seg.header.flags.rst = true →
        ∃ m : U8, c' = TcpLayerTopHandshakeSynRecvClassifyEnv.passiveResetRow
          { row with now := eff } m rs' ∧
          (m.val &&& conn.COLD_DEFERRED.val) = 0 ∧ ColdMaskSound c')) :
    ArriveObl mem laws config key cookieKey deviceMtu s l h now b := by
  obtain ⟨final, es, run, rel, atClock, onTime⟩ :=
    arm_toListen_passive_taken F hrel hR hRows hNB hDue hslot hsr sendMax hop hcs_nm hm
      hbelow_eq hloc_eq hretRoute htake_arr hwr hopen hx_arr hx_bytes hx_t hx_act hchallenge hrecv hrow
  exact ⟨.Done, final, run, trivial,
    Or.inl ⟨es, rel, atClock, onTime, (fun h0 => by cases h0), (fun _ h0 => by cases h0)⟩⟩

#print axioms arm_toListen_passive_records
#print axioms arm_toListen_passive_taken
#print axioms arm_toListen_passive

end TcpLayerTopHandshakeSynRecvArmListen
