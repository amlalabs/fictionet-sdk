import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.StageDetail
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Timing.CloseGoTimingFields
import TcpLayer.Lemmas.Close.Arrive.Fin.AckRfc
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinCloseWaitDupOutsideEcn
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.SlotRows
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.RfcCore.NonProcess
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Adv.React.ProcOutOfAdv
import TcpLayer.Lemmas.Data.General.Go.Adv.Row.AckAllowanceSyncReact
import TcpLayer.Lemmas.Data.General.Go.Adv.Rtt
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Burst.Obs.Rto
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopCloseArrivePeerFinResidual: the non-advancing ACK bundle: AdvReactionOk, RTO, Karn and urgent fields -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (IdleClauses)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry CwndOnly cwndOnly_proj proto_procInc burstEntry_of_react)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact
  (AdvReactionOk CrossingAckCompatible burstEs advRest go_slice_trace_open_compatible)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf)
open TcpLayerTopDataGeneralGoReactInputs (no_further_reactions)
open TcpLayerTopDataArriveQuietInputs (open_go_ack_lift)
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock sackUsed)
open TcpLayerTopCloseArriveClosingGo (runSack runSackLen)
open TcpLayerTopCloseArriveClosingGoFields (go_snd_sync_open una_lt_max_of_earliest)
open TcpLayerTopCloseArriveClosingGoTailAny (pre_text_shape_any)
open TcpLayerTopDataGeneralGo (aogw_go_tail_shape)
open TcpLayerTopCloseArrivePeerFin (PeerFinGoStep open_data_state_ne open_data_state6
  open_data_has_four_tuple open_data_ack_go_fields)
open TcpLayerTopCloseArrivePeerFinInputs
open TcpLayerTopCloseArriveFinLog (FinInOrder)
open TcpLayerTopCloseArriveFinStep
  (StateSyncAt RcvFinAt TwExactAt TwEntered FinTaken
   finWait1_fin_closing finWait1_fin_timeWait activeClose_of_closeRequested)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowsInvPlus (RowRecords TcpTopInvPlus)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArrivePeerFinResidual

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section PerSlice

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Unconditional `AdvReactionOk` on any non-advancing open-data peer-`<FIN>` arrival**
(`ack.val ≤ c.send.una.val`, with `optRtt = none`, `optUrg = none`, `optCong = none`,
`emitCwndRed = false`): because `acksNew = false`, no newly-acknowledged send exists and
`repairs = false`, discharging all 7 conjuncts of `AdvReactionOk` unconditionally. -/
theorem peerFin_nonAdv_advReactionOk {l : List (CallsEv Msg)} {nm : Nat}
    {c c2 : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ack : U64} {ceHon : Bool}
    {q : List UInt32}
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hft : HasFourTuple c.state) (hiss_max : c.send.iss.val < c.send.max.val)
    (hseg : SegRel sg arv.segment) (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hnadv : ¬ c.send.una.val < ack.val) :
    let x := openRx c c.now.val bts arv .process ceHon q none
    AdvReactionOk (tcpLocalConfigOf config.receive_bytes deviceMtu key) net inc.agreed (entries inc.log)
      x m none none none false (inc.own.any Ev.isRebuilt) := by
  intro x
  have hss0 := hmatch0.snd_sync hft hiss_max
  have hiss_some : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [hss0.1]; rfl
  have hnew_f : acksNew inc.agreed inc.proto x = false := by
    rw [peerFin_go_acks_new (mem := mem) (laws := laws) env hiss_some hseg hack hgo hlift]
    exact decide_eq_false hnadv
  have huna_same : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      (sndState inc.agreed inc.proto).una := by
    have hlt_f : lt32 (sndState inc.agreed inc.proto).una
        (sndState inc.agreed (inc.proto ++ [.received x])).una = false := hnew_f
    have h1 := (TcpLayerTopCloseArriveFinAckRfc.una_snoc_process inc.agreed inc.proto x rfl hack
      hiss_some).1
    rw [h1] at hlt_f ⊢
    cases hc : (lt32 (sndState inc.agreed inc.proto).una x.seg.header.ack &&
        le32 x.seg.header.ack (sndState inc.agreed inc.proto).nxt) with
    | false => rfl
    | true =>
      simp only [hc, ↓reduceIte] at hlt_f
      have hlt_t := (Bool.and_eq_true_iff.mp hc).1
      rw [hlt_t] at hlt_f; cases hlt_f
  have hno_newly_acked : ∀ y, outstanding (sndState inc.agreed inc.proto) y = true →
      lt32 y (sndState inc.agreed (inc.proto ++ [.received x])).una = true → False := by
    intro y hout hlt
    rw [huna_same] at hlt
    unfold outstanding at hout
    have h2 := (Bool.and_eq_true_iff.mp hout).2
    rw [TcpLayerAcceptable.inRange32_eq, decide_eq_true_eq] at h2
    rw [TcpLayerArrive.lt32_nat, decide_eq_true_eq] at hlt
    have hsub := UInt32.toNat_sub y (sndState inc.agreed inc.proto).una
    have hy_lt := y.toNat_lt
    have hu_lt := (sndState inc.agreed inc.proto).una.toNat_lt
    have hfl : ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat < 2147483648 := by
      rw [hss0.2.1, hss0.2.2.1, UInt32.toNat_sub]
      simp only [TcpLayerArrive.ofNat32, Nat.reducePow]
      have := env.una_le_max; have := env.flight_le
      omega
    omega
  refine ⟨?_, ?_, (fun _ h => by cases h), (fun _ h => by cases h), (fun h => by cases h), ?_, ?_⟩
  · intro _ _ _ hi _ _ ⟨y, _, hout, hlt⟩; exact False.elim (hno_newly_acked y (by have h := hout _ hi (Nat.le_refl _); rwa [List.take_of_length_le (Nat.le_refl _)] at h) hlt)
  · intro _ _ _ _ _ _ _ _ _ _ hi _ _ ⟨y, _, hout, hlt⟩; exact False.elim (hno_newly_acked y (by have h := hout _ hi (Nat.le_refl _); rwa [List.take_of_length_le (Nat.le_refl _)] at h) hlt)
  · intro hrep
    exfalso
    unfold repairs at hrep
    cases hle : (lossEpisode inc.agreed (entries inc.log)).1 with
    | none => simp [hle] at hrep
    | some e =>
      simp only [hle, show proj (entries inc.log) = inc.proto from rfl] at hrep
      have h2 := (Bool.and_eq_true_iff.mp hrep).2
      rw [hnew_f] at h2
      cases h2
  · intro _ _ _ _ _ _ _ _ ⟨y, _, hout, hlt⟩; exact False.elim (hno_newly_acked y hout hlt)

/-- `peerFin_nonAdv_advReactionOk` with any urgent report in the burst: the clauses on the
congestion record and the window reduction read none of it. -/
theorem peerFin_nonAdv_advReactionOk_urg {l : List (CallsEv Msg)} {nm : Nat}
    {c c2 : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ack : U64} {ceHon : Bool}
    {q : List UInt32}
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hft : HasFourTuple c.state) (hiss_max : c.send.iss.val < c.send.max.val)
    (hseg : SegRel sg arv.segment) (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hnadv : ¬ c.send.una.val < ack.val)
    (u : Option Nat) :
    AdvReactionOk (tcpLocalConfigOf config.receive_bytes deviceMtu key) net inc.agreed (entries inc.log)
      (openRx c c.now.val bts arv .process ceHon q none) m none u none false (inc.own.any Ev.isRebuilt) := by
  have h0 : AdvReactionOk (tcpLocalConfigOf config.receive_bytes deviceMtu key) net inc.agreed
      (entries inc.log) (openRx c c.now.val bts arv .process ceHon q none) m none none none false (inc.own.any Ev.isRebuilt) :=
    peerFin_nonAdv_advReactionOk hmatch0 env hft hiss_max hseg hack hgo hlift hnadv
  obtain ⟨h1, h2, h3, -, -, h6, h7⟩ := h0
  refine ⟨h1, h2, h3, ?_, ?_, h6, h7⟩
  · intro _ hc
    cases hc
  · intro he
    cases he

/-- The ACK check on a non-advancing open-data arrival that carries a `<FIN>` or text (no
duplicate ACK) keeps the RTT state, the urgent pointer state and the Karn marker of the row
(`arrive_ack_with_sync_total_detail_spec`; on FIN-WAIT-1 the stage detail, our FIN not acknowledged
by an ACK of nothing new). -/
theorem peerFin_nonAdv_c2_kept {c c2 : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState}
    {arv : Arrival} {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sackLen : U8} {ack : U64}
    (hst : IsOpenDataState c.state)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hseg : SegRel sg arv.segment)
    (hfin : arv.segment.header.flags.fin = true ∨ sg.text ≠ 0#usize)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hnadv : ¬ c.send.una.val < ack.val) :
    c2.rtt = c.rtt ∧ c2.send_cold.urgent = c.send_cold.urgent ∧
      c2.send_cold.urgent_active = c.send_cold.urgent_active ∧ c2.karn = c.karn := by
  have hfl : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack', step', c2', hstep', hlift', hout, hin2, -, -, -, -, -, hsame_tot, hdup_tot, -, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.flight.planning env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hfl
  rw [hgo] at hstep'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  rw [hlift] at hlift'; obtain rfl := TcpLayerArrive.ok_inj hlift'
  have hrangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out hout (by intro h; cases h)
  have hskip : ((sg.flags &&& arrive.FIN) != 0#u8) = true ∨ sg.text ≠ 0#usize := by
    rcases hfin with hfin | htext
    · have h1 := TcpLayerArrive.has_fin sg.flags
      rw [TcpLayerHas.has_eq] at h1
      exact Or.inl ((TcpLayerArrive.ok_inj h1).trans (by rw [← hseg.flags]; exact hfin))
    · exact Or.inr htext
  by_cases hfw1 : c.state = .FinWait1
  · obtain ⟨step3, c3, r, hrun3, -, -, -, -, -, -, -, -, -, -, r_same, r_dup, -, -, -, r_after⟩ :=
      TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_stage_detail_spec _ _ _ _
        (bufLaw laws) (runsLaw laws) c sg sack sackLen ack hlift hrangeInside env.state env.cold
        env.send_buf env.flight.planning env.sacked env.iss_lo
        (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
        (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hfl
    rw [hgo] at hrun3; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun3)
    have hcr : c2.rtt = r.rtt ∧ c2.send_cold.urgent = r.send_cold.urgent ∧
        c2.send_cold.urgent_active = r.send_cold.urgent_active ∧ c2.karn = r.karn := by
      refine bool_cases (b := match c.send.fin with
        | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
        | _ => false) (fun h => by rw [(r_after.1 h).2]; exact ⟨rfl, rfl, rfl, rfl⟩) (fun h => ?_)
      obtain ⟨-, hfw_off, hfw_on⟩ := r_after.2.1 h hfw1
      have armed (src : conn.Conn Bf Rn)
          (fields : src.rtt = r.rtt ∧ src.send_cold.urgent = r.send_cold.urgent ∧
            src.send_cold.urgent_active = r.send_cold.urgent_active ∧ src.karn = r.karn) :
          let after := TcpEffect.armedFinWait2 src
          after.rtt = r.rtt ∧ after.send_cold.urgent = r.send_cold.urgent ∧
            after.send_cold.urgent_active = r.send_cold.urgent_active ∧ after.karn = r.karn := by
        obtain ⟨_, _, shape⟩ := TcpEffect.armedFinWait2_row_shape src
        dsimp only
        rw [shape]
        exact fields
      cases hid : r.idle with
      | Off =>
        rw [hfw_off hid]
        exact armed _ ⟨rfl, rfl, rfl, rfl⟩
      | On =>
        obtain ⟨_, _, e, _, _⟩ := hfw_on hid
        rw [e]
        exact armed _ ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨_, before, -, -, -, -, -, hbkarn, -, -, -, hdup⟩ := r_dup hnadv
    obtain ⟨hkseq, hksent, hkact, -⟩ := hdup
    have hnodup : (((((ack = before.send.una) && (sg.text = 0#usize)) &&
        (¬ ((sg.flags &&& arrive.FIN) != 0#u8))) && (before.send.max > before.send.una)) &&
        (before.send.una > before.send.iss)) ≠ true := by
      rcases hskip with hskip | hskip <;> simp [hskip]
    have hka : r.karn.active = before.karn.active := hkact (Or.inl hnodup)
    have hrk : r.karn = before.karn := by
      cases hrk0 : r.karn; cases hbk0 : before.karn
      rw [hrk0, hbk0] at hkseq hksent hka; simp only at hkseq hksent hka; congr
    exact ⟨hcr.1.trans (r_same hnadv).1, hcr.2.1.trans (r_same hnadv).2.2.1.1,
      hcr.2.2.1.trans (r_same hnadv).2.2.1.2, hcr.2.2.2.trans (hrk.trans hbkarn)⟩
  · have hns2 : c.state ≠ .Closing := by
      rcases (open_data_state6 hst) with h0 | h0 | h0 | h0 | h0 | h0 <;>
        try (rw [h0]; intro e; cases e)
      all_goals simp [IsOpenDataState, h0] at hst
    have hns3 : c.state ≠ .LastAck := by
      rcases (open_data_state6 hst) with h0 | h0 | h0 | h0 | h0 | h0 <;>
        try (rw [h0]; intro e; cases e)
      all_goals simp [IsOpenDataState, h0] at hst
    obtain ⟨hrtt2, -, hurgs2, -⟩ := hsame_tot hfw1 hns2 hns3 hrangeInside hnadv
    obtain ⟨_, before, -, -, -, -, -, hbkarn, -, -, -, hdup⟩ := hdup_tot hfw1 hns2 hns3 hrangeInside hnadv
    obtain ⟨hkseq, hksent, hkact, -⟩ := hdup
    have hnodup : (((((ack = before.send.una) && (sg.text = 0#usize)) &&
        (¬ ((sg.flags &&& arrive.FIN) != 0#u8))) && (before.send.max > before.send.una)) &&
        (before.send.una > before.send.iss)) ≠ true := by
      rcases hskip with hskip | hskip <;> simp [hskip]
    have hka : c2.karn.active = before.karn.active := hkact (Or.inl hnodup)
    have hrk : c2.karn = before.karn := by
      cases hrk0 : c2.karn; cases hbk0 : before.karn
      rw [hrk0, hbk0] at hkseq hksent hka; simp only at hkseq hksent hka; congr
    exact ⟨hrtt2, hurgs2.1, hurgs2.2, hrk.trans hbkarn⟩

#print axioms peerFin_nonAdv_c2_kept

/-- **Unconditional `rto_sync`, `last_send_rto`, `karn_sync`, and `urgent_sync`** on any
non-advancing open-data peer-`<FIN>` arrival (`ack.val ≤ c.send.una.val`, `c'.rtt = c.rtt`,
`c'.karn = c.karn`, `c'.send_cold.urgent/urgent_active` kept, `optRtt = none`, and `es`
contains no `.rtt`/`.rttCleared`/`.timerExpired` entries). -/
theorem peerFin_nonAdv_rto_last_karn_urgent_gen {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l l' : List (CallsEv Msg)} {nm' : Nat} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState} {bts : Bytes} {arv : Arrival} {m : RecvMore}
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ack : U64} {es : List (Entry Msg)} {ceHon : Bool}
    (_hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (_hslot : SlotSome mem s at_ c)
    (hst : IsOpenDataState c.state)
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hseg : SegRel sg arv.segment) (hack : arv.segment.header.flags.ack = true)
    (hfin : arv.segment.header.flags.fin = true ∨ sg.text ≠ 0#usize)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (htk : FinTailKeep c2 c')
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hnadv : ¬ c.send.una.val < ack.val)
    (hiss_max : c.send.iss.val < c.send.max.val)
    (hestC : (established inc.agreed inc.proto = true ∧ established inc.agreed
        (inc.proto ++ [.received (openRx c c.now.val bts arv .process ceHon [] none)]) = true) ∨
      (sndState inc.agreed
        (inc.proto ++ [.received (openRx c c.now.val bts arv .process ceHon [] none)])).synAcked = false)
    (hes : ∀ e ∈ es, ReactEntry e) (hnortt : ∀ e ∈ es, e.isRtt = false)
    (old : TcpLayerTopRowRecovery.RtoEst c inc) :
    let x := openRx c c.now.val bts arv .process ceHon [] none
    let inc' := procInc inc (Entry.received x m :: es)
    Fld.rto_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c' inc' ∧
    Fld.last_send_rto.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c' inc' ∧
    Fld.karn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c' inc' ∧
    Fld.urgent_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c' inc' ∧
    TcpLayerTopRowRecovery.RtoEst c' inc' := by
  intro x inc'
  have hft : HasFourTuple c.state := open_data_has_four_tuple hst
  have hfl : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack', step', c2', hstep', hlift', hout, hin2, -, -, -, -, -, -, -, -, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.flight.planning env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hfl
  rw [hgo] at hstep'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  rw [hlift] at hlift'; obtain rfl := TcpLayerArrive.ok_inj hlift'
  have hrangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out hout (by intro h; cases h)
  have inRangeFacts := hin2 hrangeInside
  have hiss2 := inRangeFacts.iss_kept
  have huna2 := inRangeFacts.una_after
  have hmax2 := inRangeFacts.max_kept
  have hagr2 := inRangeFacts.agreed_kept
  have hidle2 := inRangeFacts.idle_kept
  have hnonadv_c2 := peerFin_nonAdv_c2_kept (mem := mem) (laws := laws) hst env hseg hfin hgo hlift hnadv
  have hrtt' : c'.rtt = c.rtt := by rw [htk.rtt]; exact hnonadv_c2.1
  have hurgs' : c'.send_cold.urgent = c.send_cold.urgent ∧
      c'.send_cold.urgent_active = c.send_cold.urgent_active := by
    rw [htk.send_cold]; exact ⟨hnonadv_c2.2.1, hnonadv_c2.2.2.1⟩
  have hiss' : c'.send.iss = c.send.iss := by rw [htk.send, hiss2]
  have huna' : c'.send.una = c.send.una := by rw [htk.send, huna2]; simp [hnadv]
  have hmax' : c'.send.max = c.send.max := by rw [htk.send, hmax2]
  have hagr' : c'.agreed = c.agreed := htk.agreed.trans hagr2
  have hkarn' : c'.karn = c.karn := by rw [htk.karn]; exact hnonadv_c2.2.2.2
  have hlog : entries inc'.log = (entries inc.log ++ [Entry.received x m]) ++ es := by
    rw [procInc_entries]; simp
  have hproto : inc'.proto = inc.proto ++ [.received x] ++ proj es := proto_procInc inc x m es
  have hws := cwndOnly_proj hes
  have hsynI : (sndState inc.agreed inc'.proto).synAcked =
      (sndState inc.agreed (inc.proto ++ [.received x])).synAcked := by
    rw [hproto, TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ hws]
  have hrto_eq : rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log) =
      rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log) := by
    change rtoAfter tcpEndpointConfig.rto inc.agreed _ = _
    rw [hlog]
    rcases hestC with ⟨hestL, hestAfter⟩ | hsynF
    swap
    · -- our SYN unacknowledged after the receive: the unestablished log keeps the RTO state
      -- (`rtoAfter_append_unest`; RFC 6298 section 5.7 fires only on establishment)
      have e1 : (entries inc.log ++ [Entry.received x m]) ++ es =
          entries inc.log ++ (Entry.received x m :: es) := by simp
      rw [e1]
      refine TcpLayerTopCloseArriveClosingGoTiming.rtoAfter_append_unest _ _ _ _ (fun e he => ?_) ?_
      · rcases List.mem_cons.mp he with h | h
        · rw [h]; trivial
        · rcases hes e h with ⟨t', r', rfl⟩ | ⟨t', n, rfl⟩ | ⟨t', cv, rfl⟩ | ⟨t', rfl⟩ | ⟨t', y, rfl⟩
          · cases hnortt _ h
          all_goals trivial
      · have e2 : proj (entries inc.log ++ (Entry.received x m :: es)) = inc'.proto := by
          rw [← e1, ← hlog]; rfl
        rw [e2, hsynI]; exact hsynF
    have hrec_rto : rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log ++ [Entry.received x m]) =
        rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log) :=
      TcpLayerTopDataProcBurstObs.rtoAfter_snoc_unchanged_est tcpEndpointConfig.rto inc.agreed
        (entries inc.log) (.received x m) hestL trivial
    have hest_rec : established inc.agreed (proj (entries inc.log ++ [Entry.received x m])) = true := by
      rw [TcpLayerTopDataRfcRx.proj_snoc_received]; exact hestAfter
    rw [TcpLayerTopDataGeneralGoAdvRtt.rtoAfter_append_react tcpEndpointConfig.rto inc.agreed
      (entries inc.log ++ [Entry.received x m]) es hest_rec hes hnortt, hrec_rto]
  have hss0 := hmatch0.snd_sync hft hiss_max
  have hiss_some : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [hss0.1]; rfl
  have hnew_f : acksNew inc.agreed inc.proto x = false := by
    rw [peerFin_go_acks_new (mem := mem) (laws := laws) env hiss_some hseg hack hgo hlift]
    exact decide_eq_false hnadv
  have huna_same : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      (sndState inc.agreed inc.proto).una := by
    have hlt_f : lt32 (sndState inc.agreed inc.proto).una
        (sndState inc.agreed (inc.proto ++ [.received x])).una = false := hnew_f
    have h1 := (TcpLayerTopCloseArriveFinAckRfc.una_snoc_process inc.agreed inc.proto x rfl hack
      hiss_some).1
    rw [h1] at hlt_f ⊢
    cases hc : (lt32 (sndState inc.agreed inc.proto).una x.seg.header.ack &&
        le32 x.seg.header.ack (sndState inc.agreed inc.proto).nxt) with
    | false => rfl
    | true =>
      simp only [hc, ↓reduceIte] at hlt_f
      have hlt_t := (Bool.and_eq_true_iff.mp hc).1
      rw [hlt_t] at hlt_f; cases hlt_f
  have hnxt_same : (sndState inc.agreed (inc.proto ++ [.received x])).nxt =
      (sndState inc.agreed inc.proto).nxt :=
    (TcpLayerTopCloseArriveFinAckRfc.una_snoc_process inc.agreed inc.proto x rfl hack hiss_some).2.2
  have hiss_same : (sndState inc.agreed (inc.proto ++ [.received x])).iss =
      (sndState inc.agreed inc.proto).iss :=
    (TcpLayerTopCloseArriveFinAckRfc.una_snoc_process inc.agreed inc.proto x rfl hack hiss_some).2.1
  have hout_eq : ∀ y, outstanding (sndState inc.agreed inc'.proto) y =
      outstanding (sndState inc.agreed inc.proto) y := by
    intro y
    rw [hproto, TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ hws]
    unfold outstanding; rw [hiss_same, huna_same, hnxt_same]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- `rto_sync`
    intro _
    have kept : rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc'.log) =
        rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log) := hrto_eq
    rw [hrtt']
    change (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc'.log)).rto ≤ _ ∧
      _ = (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc'.log)).shortSyn ∧
      _ ≤ TcpLayerRtoWhole.wholeRto tcpEndpointConfig.rto inc.agreed (entries inc'.log)
    rw [hlog, List.append_assoc] at kept ⊢
    exact TcpLayerRtoWhole.stored_kept kept (List.forall_mem_cons.mpr ⟨rfl, hnortt⟩) (hmatch0.rto_sync hft)
  · -- `last_send_rto`: vacuous while our SYN is unacknowledged (the log is not established)
    rcases hestC with ⟨hestL, hestAfter⟩ | hsynF
    swap
    · intro _ hestI
      exfalso
      unfold established at hestI
      rw [Bool.and_eq_true] at hestI
      have h1 := hestI.2
      change (sndState inc.agreed inc'.proto).synAcked = true at h1
      rw [hsynI, hsynF] at h1
      cases h1
    have h0 := TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_last_send_rto (deviceMtu := deviceMtu)
      (lwB := bufLaw laws) (lwE := runsLaw laws) (l' := l') (nm' := nm')
      (optRtt := none) (es2 := es) (x := x) (m := m) (t := x.t) (row := c') hestL hestAfter hes
      hnortt (hmatch0.last_send_rto hft hestL)
      (fun z hz => by
        have : outstanding (sndState inc.agreed inc'.proto) z = true := by
          simpa [inc', TcpLayerTopDataProcBurst.optEntry] using hz
        rw [hout_eq] at this; exact this)
    simpa [inc', TcpLayerTopDataProcBurst.optEntry] using h0
  · -- `karn_sync`
    intro _
    obtain ⟨hk1, hk2⟩ := hmatch0.karn_sync hft
    rw [hkarn', huna', hmax', hagr']
    have hlen_old : (entries inc.log).length ≤ (entries inc'.log).length := by rw [hlog]; simp
    have hget_old : ∀ i, i < (entries inc.log).length →
        (entries inc'.log)[i]? = (entries inc.log)[i]? := by
      intro i hi; rw [hlog, List.append_assoc, List.getElem?_append_left hi]
    have htake_old : ∀ i, i ≤ (entries inc.log).length →
        (entries inc'.log).take i = (entries inc.log).take i := by
      intro i hi; rw [hlog, List.append_assoc, List.take_append_of_le_length hi]
    have hno_sent : ∀ i, (entries inc.log).length ≤ i → i < (entries inc'.log).length →
        ∀ s0 n0, (entries inc'.log)[i]? ≠ some (.sent s0 n0) := by
      intro i hge hlt s0 n0 heq
      rw [hlog, List.append_assoc, List.getElem?_append_right hge] at heq
      cases hi0 : i - (entries inc.log).length with
      | zero => rw [hi0] at heq; simp at heq
      | succ j =>
        rw [hi0] at heq
        change es[j]? = some (.sent s0 n0) at heq
        have hmem := List.mem_of_getElem? heq
        rcases hes _ hmem with ⟨_, _, h0⟩ | ⟨_, _, h0⟩ | ⟨_, _, h0⟩ | ⟨_, h0⟩ | ⟨_, _, h0⟩ <;> cases h0
    refine ⟨fun hact => ?_, fun hoff hinact i s0 n0 hilt hget hck hss hso y hlo hhi hocc => ?_⟩
    · obtain ⟨h1, h2, i, s0, n0, hi, hget, ht, hss, hso, hocc⟩ := hk1 hact
      refine ⟨h1, h2, i, s0, n0, Nat.lt_of_lt_of_le hi hlen_old, by rw [hget_old i hi]; exact hget,
        ht, by rw [htake_old i (Nat.le_of_lt hi)]; exact hss, ?_, hocc⟩
      intro j hj hne z m0 hgetj
      by_cases hlt0 : j < (entries inc.log).length
      · rw [hget_old j hlt0] at hgetj
        intro hssj y hy houts
        exact hso j hlt0 hne z m0 hgetj
          (by rw [← htake_old j (Nat.le_of_lt hlt0)]; exact hssj) y hy
          (fun l hl1 hl2 => by
            have hl_le : l ≤ (entries inc.log).length := by omega
            rw [← htake_old l hl_le]; exact houts l hl1 hl2)
      · exact False.elim (hno_sent j (by omega) hj z m0 hgetj)
    · have hi : i < (entries inc.log).length := by
        by_contra hge; exact hno_sent i (by omega) hilt s0 n0 hget
      rw [hget_old i hi] at hget
      rw [htake_old i (Nat.le_of_lt hi)] at hss
      have hso0 : sentOnce inc.agreed (entries inc.log) i s0 := by
        intro j hj hne z m0 hgetj hssj y hy houts
        exact hso j (Nat.lt_of_lt_of_le hj hlen_old) hne z m0
          (by rw [hget_old j hj]; exact hgetj)
          (by rw [htake_old j (Nat.le_of_lt hj)]; exact hssj) y hy
          (fun l hl1 hl2 => by
            have hl_le : l ≤ (entries inc.log).length := by omega
            rw [htake_old l hl_le]; exact houts l hl1 hl2)
      rcases hk2 hoff hinact i s0 n0 hi hget (karnCookie_prefix hck) hss hso0 y hlo hhi hocc with
        ⟨k, tk, rk, hik, hklt, hkget⟩ | ⟨k, ek, hik, hklt, hkget, hkind⟩
      · exact Or.inl ⟨k, tk, rk, hik, Nat.lt_of_lt_of_le hklt hlen_old, by rw [hget_old k hklt]; exact hkget⟩
      · refine Or.inr ⟨k, ek, hik, Nat.lt_of_lt_of_le hklt hlen_old, by rw [hget_old k hklt]; exact hkget, ?_⟩
        cases ek with
        | lossDetected _ _ | timerExpired _ => exact hkind
        | sent z _ =>
          rw [htake_old k (Nat.le_of_lt hklt)]; exact hkind
        | _ => exact hkind
  · -- `urgent_sync`
    intro _
    have hurgE : urgentEndOffset (entries inc'.log) = urgentEndOffset (entries inc.log) := by
      rw [hlog, TcpLayerTopDataGeneralGoAdvRow.urgentEndOffset_react _ es hes,
        TcpLayerTopDataArriveRfcCore.urgentEndOffset_snoc_rx]
    have hcw_off : ackedStreamOffset inc.agreed (inc.proto ++ [.received x] ++ proj es) =
        ackedStreamOffset inc.agreed (inc.proto ++ [.received x]) :=
      TcpLayerTopDataGeneralGoAdvRow.cwnd_list (fun p => ackedStreamOffset inc.agreed p)
        (fun p t => TcpLayerTopCloseArriveOpenFinRfc.ackedStreamOffset_snoc_cwndReduced inc.agreed p t)
        _ _ hws
    have hrx_off : ackedStreamOffset inc.agreed (inc.proto ++ [.received x]) =
        ackedStreamOffset inc.agreed inc.proto := by
      have h := TcpLayerTopCloseArriveOpenFinRfc.ackedStreamOffset_snoc_received inc.agreed inc.proto x
      have hlt_f : lt32 (sndState inc.agreed inc.proto).una
          (sndState inc.agreed (inc.proto ++ [.received x])).una = false := hnew_f
      simp only [hlt_f, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h
      exact h
    have hold := hmatch0.urgent_sync hft
    change match urgentEndOffset (entries inc'.log) with | none => _ | some _ => _
    cases hurg0 : urgentEndOffset (entries inc.log) with
    | none => simpa [hurgE, hurg0, hurgs'.2] using hold
    | some u =>
      simp only [hurg0] at hold
      have hagr_inc' : inc'.agreed = inc.agreed := rfl
      simp only [hurgE, hurg0, hurgs'.1, hurgs'.2, hiss', hagr_inc', hproto, hcw_off, hrx_off]
      exact hold
  · -- the RTO estimate: no sample, the old row's estimate (`RowRecovery.rto_est_sync`)
    intro _; rw [hrto_eq, hrtt']; exact old hft

/-- `peerFin_nonAdv_rto_last_karn_urgent_gen` on a log established before and after the receive. -/
theorem peerFin_nonAdv_rto_last_karn_urgent {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l l' : List (CallsEv Msg)} {nm' : Nat} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState} {bts : Bytes} {arv : Arrival} {m : RecvMore}
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ack : U64} {es : List (Entry Msg)} {ceHon : Bool}
    (_hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (_hslot : SlotSome mem s at_ c)
    (hst : IsOpenDataState c.state)
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hseg : SegRel sg arv.segment) (hack : arv.segment.header.flags.ack = true)
    (hfin : arv.segment.header.flags.fin = true ∨ sg.text ≠ 0#usize)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (htk : FinTailKeep c2 c')
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hnadv : ¬ c.send.una.val < ack.val)
    (hiss_max : c.send.iss.val < c.send.max.val)
    (hestL : established inc.agreed inc.proto = true)
    (hestAfter : established inc.agreed
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process ceHon [] none)]) = true)
    (hes : ∀ e ∈ es, ReactEntry e) (hnortt : ∀ e ∈ es, e.isRtt = false)
    (old : TcpLayerTopRowRecovery.RtoEst c inc) :
    let x := openRx c c.now.val bts arv .process ceHon [] none
    let inc' := procInc inc (Entry.received x m :: es)
    Fld.rto_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c' inc' ∧
    Fld.last_send_rto.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c' inc' ∧
    Fld.karn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c' inc' ∧
    Fld.urgent_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c' inc' ∧
    TcpLayerTopRowRecovery.RtoEst c' inc' := by
  intro x inc'
  exact peerFin_nonAdv_rto_last_karn_urgent_gen _hRows _hslot hst hmatch0 env hseg hack hfin hgo htk hlift
    hnadv hiss_max (Or.inl ⟨hestL, hestAfter⟩) hes hnortt old

/-- SND.UNA of the spec after a non-advancing peer arrival (SEG.ACK ≤ SND.UNA) is the one before
(`peerFin_go_acks_new`: the ACK acknowledges nothing new; `una_snoc_process`). -/
theorem peerFin_nonAdv_una_kept {l : List (CallsEv Msg)} {nm : Nat} {c c2 : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ack : U64}
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm c inc) (hft : HasFourTuple c.state)
    (hiss_max : c.send.iss.val < c.send.max.val)
    (hseg : SegRel sg arv.segment) (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hnadv : ¬ c.send.una.val < ack.val)
    (ceHon : Bool) (q : List UInt32) (samp : Option UInt32) :
    (sndState inc.agreed
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process ceHon q samp)])).una =
      (sndState inc.agreed inc.proto).una := by
  have hiss_some : (sndState inc.agreed inc.proto).iss.isSome = true := by
    rw [(hm.snd_sync hft hiss_max).1]; rfl
  have hnew_f : acksNew inc.agreed inc.proto (openRx c c.now.val bts arv .process ceHon q samp) =
      false := by
    rw [peerFin_go_acks_new (mem := mem) (laws := laws) env hiss_some hseg hack hgo hlift]
    exact decide_eq_false hnadv
  have hlt_f : lt32 (sndState inc.agreed inc.proto).una
      (sndState inc.agreed (inc.proto ++
        [.received (openRx c c.now.val bts arv .process ceHon q samp)])).una = false := hnew_f
  have h1 := (TcpLayerTopCloseArriveFinAckRfc.una_snoc_process inc.agreed inc.proto
    (openRx c c.now.val bts arv .process ceHon q samp) rfl hack hiss_some).1
  rw [h1] at hlt_f ⊢
  cases hc : (lt32 (sndState inc.agreed inc.proto).una
      (openRx c c.now.val bts arv .process ceHon q samp).seg.header.ack &&
      le32 (openRx c c.now.val bts arv .process ceHon q samp).seg.header.ack
        (sndState inc.agreed inc.proto).nxt) with
  | false => rfl
  | true =>
    simp only [hc, ↓reduceIte] at hlt_f
    have hlt_t := (Bool.and_eq_true_iff.mp hc).1
    rw [hlt_t] at hlt_f; cases hlt_f

#print axioms peerFin_nonAdv_una_kept

end PerSlice

#print axioms peerFin_nonAdv_advReactionOk

#print axioms peerFin_nonAdv_advReactionOk_urg

#print axioms peerFin_nonAdv_rto_last_karn_urgent

end TcpLayerTopCloseArrivePeerFinResidual
