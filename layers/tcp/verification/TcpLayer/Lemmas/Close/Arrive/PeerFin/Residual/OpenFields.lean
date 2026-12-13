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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Rest.CloseGoProcRowOk
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinCloseWaitDupOutsideEcn
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Env.Trace
import TcpLayer.Lemmas.Data.General.Go.Ack.Buf
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Adv.Row.AckAllowanceSyncReact
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.Proc.Burst.Obs.CwndReduced.AckAllowanceAndKeepAlivesSnocCwndReduced
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Data.Send.SendDataIwKept
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopCloseArrivePeerFinResidual: the PeerFinOpenFields bundle, sent_before and the send buffer -/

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
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowsInvPlus (RowRecords deviceMtu TcpTopInvPlus)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArrivePeerFinResidual

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section Infrastructure

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- The small open subset of `RowMatchesInc` fields remaining after the unified open-data
peer-`<FIN>` `ProcRowOk` assembler (`peerFin_procRowOk_of_open`). Every other field of
`ProcRowOk` (all 34 outer fields + 49/59 `RowMatchesInc` fields, including `no_pending_obl`
and `ts_sync`) is discharged once and for all. -/
structure PeerFinOpenFields (deviceMtu : Aeneas.Std.U32) {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (l : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop where
  cong_sync : Fld.cong_sync.holds deviceMtu lwB lwE l nm row inc
  ecn_sync : Fld.ecn_sync.holds deviceMtu lwB lwE l nm row inc
  owed_sync : Fld.owed_sync.holds deviceMtu lwB lwE l nm row inc
  urgent_sync : Fld.urgent_sync.holds deviceMtu lwB lwE l nm row inc
  alive_sync : Fld.alive_sync.holds deviceMtu lwB lwE l nm row inc
  retrans_sync : Fld.retrans_sync.holds deviceMtu lwB lwE l nm row inc
  rto_sync : Fld.rto_sync.holds deviceMtu lwB lwE l nm row inc
  retrans_timer_ge_lastSend : Fld.retrans_timer_ge_lastSend.holds deviceMtu lwB lwE l nm row inc
  last_send_rto : Fld.last_send_rto.holds deviceMtu lwB lwE l nm row inc
  karn_sync : Fld.karn_sync.holds deviceMtu lwB lwE l nm row inc

private theorem peerFin_sent_before_go {l l' : List (CallsEv Msg)} {nm nm' : Nat}
    {net : Network} {c c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState}
    {ack : U64} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (htr : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0 tcpEndpointConfig
      inc.agreed (entries inc.log) inc.start.isReopened staleOffer handedOff cookie)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm c inc)
    (hft : HasFourTuple c.state) (hiss_max : c.send.iss.val < c.send.max.val)
    (hsmb : c.send.max.val ≤ textStart c + c.send_buffer.len.val +
      (match c.send.fin with | .Sent at' => if c.send.una.val ≤ at'.val then 1 else 0 | _ => 0))
    (hfinpos : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' →
      (c.send.una.val ≤ at'.val → at'.val = textStart c + c.send_buffer.len.val) ∧
      (at'.val < c.send.una.val → c.send_buffer.len.val = 0))
    (hak : ack.val ≤ c.send.max.val)
    (hiss' : c'.send.iss = c.send.iss) (hmax' : c'.send.max = c.send.max)
    (huna' : c'.send.una.val = if c.send.una.val < ack.val then ack.val else c.send.una.val)
    (hlen' : c'.send_buffer.len.val =
      if c.send.una.val < ack.val then
        c.send_buffer.len.val -
          min (min ack.val (TcpLayerTopDataGeneralGoAckBuf.finAt c) - textStart c)
            c.send_buffer.len.val
      else c.send_buffer.len.val)
    (hes : ∀ e ∈ es, ReactEntry e)
    (hsnd : Fld.snd_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (Entry.received x m :: es))) :
    Fld.sent_before.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (Entry.received x m :: es)) := by
  have hmax_far : c.send.max.val < seq.FAR.val :=
    Nat.lt_of_lt_of_le env.max_lim (by rewrite [seq.LIMIT_eq, seq.FAR_eq]; decide)
  have hi1 := congrArg UScalar.val hiss'
  have hm1 := congrArg UScalar.val hmax'
  have hfl := env.flight_le
  have hiu := env.iss_le_una
  have hum := env.una_le_max
  have hend := TcpLayerTopCloseArriveClosingGoRest.close_buf_end huna' hlen' hi1 hiu hak
    hmax_far hsmb hfinpos
  have hstart : textStart c ≤ textStart c' := by
    unfold textStart; rw [huna', hi1]; split <;> omega
  have hua : c.send.una.val ≤ c'.send.una.val ∧ c'.send.una.val ≤ c.send.max.val := by
    rw [huna']; split <;> omega
  have hissS := (hmatch0.snd_sync hft hiss_max).1
  rcases TcpLayerTopDataSend.seqState_ackedStreamOffset (entries inc.log)
      htr.1 htr.events_ok with
    ⟨missing, -, -⟩ | ⟨s0, U, -, stream, -⟩
  · change (sndState inc.agreed inc.proto).iss = none at missing
    rw [missing] at hissS; cases hissS
  dsimp only [Fld.holds]
  intro hft' y hlo hhi
  have hiss_max' : c'.send.iss.val < c'.send.max.val := by rw [hiss', hmax']; exact hiss_max
  obtain ⟨-, sUna, -⟩ := hsnd hft' hiss_max'
  rw [TcpLayerTopDataGeneralGoAdvRow.sndState_react inc x m es hes] at sUna
  have hp1 : (procInc inc [Entry.received x m]).proto = inc.proto ++ [.received x] := by
    rw [proto_procInc inc x m []]; exact List.append_nil _
  have hafter : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      UInt32.ofNat c'.send.una.val := by
    rw [← hp1]; exact sUna
  have hws0 := cwndOnly_proj hes
  have hcw : sentBefore inc.agreed (inc.proto ++ [.received x] ++ proj es) (UInt32.ofNat y) =
      sentBefore inc.agreed (inc.proto ++ [.received x]) (UInt32.ofNat y) :=
    TcpLayerTopDataGeneralGoAdvRow.cwnd_list (fun p => sentBefore inc.agreed p (UInt32.ofNat y))
      (fun p t => (TcpLayerTopDataProcBurstObs.cwndReduced_proto_obs inc.agreed p t).sent_before (UInt32.ofNat y)) _ _ hws0
  have hts' : c'.send.una.val ≤ textStart c' := by unfold textStart; omega
  have hhi2 := Nat.lt_of_lt_of_le hhi (Nat.min_le_right _ _)
  have hhi1 := Nat.lt_of_lt_of_le hhi (Nat.min_le_left _ _)
  rw [show (procInc inc (Entry.received x m :: es)).agreed = inc.agreed from rfl, proto_procInc,
    hcw, TcpLayerTopDataProcSnd.sentBefore_snoc_process_open_new_range inc.agreed inc.proto x
      _ s0 _ U stream c.send.una.val c'.send.una.val env.snd_una hafter hua.1 (by omega) y
      (by omega) hhi2, hmax']
  by_cases old : y < c.send.una.val + 2147483648
  · have hend' : y < textStart c + c.send_buffer.len.val := by
      rcases hend with h | h <;> omega
    exact hmatch0.sent_before hft y (by omega) (Nat.lt_min.mpr ⟨hend', old⟩)
  · rw [TcpLayerTopDataProcSnd.sentBefore_false_beyond_half (p := inc.proto) (y := y) stream
      env.snd_una (by omega) (by omega), decide_eq_false (by omega)]

/-- Shared `written_eq`, `send_buf_bytes`, and `sent_before` across any open-data peer-`<FIN>`
transition with `FinTailKeep c2 c'`. -/
theorem peerFin_send_buf_and_sent_before {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l l' : List (CallsEv Msg)} {nm' : Nat} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hslot : SlotSome mem s at_ c)
    (hst : IsOpenDataState c.state)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (htk : FinTailKeep c2 c') (hfin' : c'.send.fin = c.send.fin)
    (hes : ∀ e ∈ es, ReactEntry e)
    (hsnd : Fld.snd_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (Entry.received x m :: es))) :
    let inc' := procInc inc (Entry.received x m :: es)
    Fld.written_eq.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c' inc' ∧
    Fld.send_buf_bytes.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c' inc' ∧
    Fld.sent_before.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c' inc' ∧
    c'.congestion.repair = c.congestion.repair := by
  intro inc'
  have hft : HasFourTuple c.state := open_data_has_four_tuple hst
  have hst6 := open_data_state6 hst
  have hlast : (cs (slotRecordId at_ c)).getLast? = some inc := by rw [hcs_nm]; simp
  have hsmb := hRows.send_max_le_buf at_ c hslot hft
  have hfinpos := ((hRows.slot_wf at_ c hslot).connected hft).fin_sent
  have hiss_max := TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot hRows hR hslot hst6 hlast hmatch0
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', -, hout, hin2, -, -, -, -, hwinp, -, -, _, _, hrepair⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.flight.planning env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  have hrangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out hout (by intro h; cases h)
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val :=
    hrangeInside.window_range
  have inRangeFacts := hin2 hrangeInside
  have h2iss := inRangeFacts.iss_kept
  have h2una := inRangeFacts.una_after
  have h2max := inRangeFacts.max_kept
  obtain ⟨-, -, hadvbuf, hnoadv⟩ := hwinp hrangeInside
  have hiss' : c'.send.iss = c.send.iss := by rw [htk.send]; exact h2iss
  have hmax' : c'.send.max = c.send.max := by rw [htk.send]; exact h2max
  have huna' : c'.send.una.val = if c.send.una.val < ack.val then ack.val else c.send.una.val := by
    rw [htk.send, h2una]; split <;> rfl
  have hlen' : c'.send_buffer.len.val =
      if c.send.una.val < ack.val then
        c.send_buffer.len.val -
          min (min ack.val (TcpLayerTopDataGeneralGoAckBuf.finAt c) - textStart c)
            c.send_buffer.len.val
      else c.send_buffer.len.val := by
    rw [htk.send_buffer]
    by_cases hadv : c.send.una.val < ack.val
    · have h := (hadvbuf hadv).1; simp only [hadv, ↓reduceIte]
      cases hf : c.send.fin <;>
        simp only [TcpLayerTopDataGeneralGoAckBuf.finAt, textStart, hf] at h ⊢ <;> omega
    · simp only [hadv, ↓reduceIte]; rw [hnoadv hadv]
  have hbytes : ∀ k, k < c'.send_buffer.len.val →
      ringByteAt (bufLaw laws) c'.send_buffer k =
        ringByteAt (bufLaw laws) c.send_buffer
          (k + if c.send.una.val < ack.val then
            min (min ack.val (TcpLayerTopDataGeneralGoAckBuf.finAt c) - textStart c)
              c.send_buffer.len.val else 0) := by
    rw [htk.send_buffer]; intro j hj
    by_cases hadv : c.send.una.val < ack.val
    · obtain ⟨hl, hb⟩ := hadvbuf hadv; rw [hb j hj]; simp only [hadv, ↓reduceIte]; congr 1
      cases hf : c.send.fin <;>
        simp only [TcpLayerTopDataGeneralGoAckBuf.finAt, textStart, hf] at hl ⊢ <;> omega
    · simp only [hadv, ↓reduceIte, Nat.add_zero]; rw [hnoadv hadv]
  have hmax_far : c.send.max.val < seq.FAR.val :=
    Nat.lt_of_lt_of_le env.max_lim (by rewrite [seq.LIMIT_eq, seq.FAR_eq]; decide)
  obtain ⟨_, _, _, htr⟩ := (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc
    (List.mem_of_getLast? hlast)
  exact ⟨TcpLayerTopDataGeneralGoAckBuf.written_eq_go hmatch0.butKarn hft hes hiss_max env.iss_le_una
      env.una_le_max hmax_far hsmb hfinpos hrange.2 hiss' hmax' huna' hlen',
    TcpLayerTopDataGeneralGoAckBuf.send_buf_bytes_go hmatch0.butKarn hft hes hiss_max env.iss_le_una
      env.una_le_max hmax_far hsmb hfinpos hrange.2 hiss' hfin' huna' hlen' hbytes,
    peerFin_sent_before_go htr env hmatch0 hft hiss_max hsmb hfinpos hrange.2 hiss' hmax'
      huna' hlen' hes hsnd, by rw [htk.congestion]; exact hrepair⟩

end Infrastructure

#print axioms peerFin_send_buf_and_sent_before

end TcpLayerTopCloseArrivePeerFinResidual
