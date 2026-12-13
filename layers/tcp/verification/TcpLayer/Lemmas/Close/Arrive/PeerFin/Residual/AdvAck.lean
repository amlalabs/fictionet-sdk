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
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.StageDetail
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCubicSync
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Entry.AdvCongSyncSliceEntry
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Entry.SameAckEntryFacts
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopCloseArrivePeerFinResidual: advancing ACK stage facts: sequence ranges, ACK stage, entry epoch -/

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
open TcpLayerTopCloseArriveClosingGoTailAny (pre_text_shape_any)
open TcpLayerTopDataGeneralGo (aogw_go_tail_shape)
open TcpLayerTopCloseArrivePeerFin (PeerFinGoStep open_data_state_ne open_data_state6
  open_data_has_four_tuple open_data_ack_go_fields)
open TcpLayerTopCloseArriveFinLog (FinInOrder)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowsInvPlus (RowRecords deviceMtu TcpTopInvPlus)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArrivePeerFinResidual

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section PerSlice

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

theorem inRange32_shrinks_of_adv {u a m : Nat} (z : UInt32)
    (hadv : u < a) (hle : a ≤ m) (hfl : m - u ≤ 1073741826)
    (hin : TcpProtoSpec.inRange32 (UInt32.ofNat a) (UInt32.ofNat m - UInt32.ofNat a).toNat z = true) :
    TcpProtoSpec.inRange32 (UInt32.ofNat u) (UInt32.ofNat m - UInt32.ofNat u).toNat z = true := by
  rw [TcpLayerAcceptable.inRange32_eq, decide_eq_true_eq] at hin ⊢
  let a32 := UInt32.ofNat a
  let u32 := UInt32.ofNat u
  have hadd_eq : ((z - a32).toNat + (a32 - u32).toNat) % 2 ^ 32 = (z - u32).toNat := by
    rw [UInt32.toNat_sub, UInt32.toNat_sub, UInt32.toNat_sub, Nat.mod_add_mod, Nat.add_mod_mod]
    have ha : a32.toNat < 2 ^ 32 := a32.toNat_lt
    have hu : u32.toNat < 2 ^ 32 := u32.toNat_lt
    exact (congrArg (· % 2 ^ 32) (by omega)).trans (Nat.add_mod_right _ (2 ^ 32))
  have hda : (a32 - u32).toNat = a - u :=
    TcpLayerTopDataProcPos.ofNat32_sub_toNat (le_of_lt hadv) (by omega)
  have hdm : (UInt32.ofNat m - a32).toNat = m - a :=
    TcpLayerTopDataProcPos.ofNat32_sub_toNat hle (by omega)
  have hdu : (UInt32.ofNat m - u32).toNat = m - u :=
    TcpLayerTopDataProcPos.ofNat32_sub_toNat (le_trans (le_of_lt hadv) hle) (by omega)
  have hz_a : (z - a32).toNat = (z.toNat + 4294967296 - a32.toNat) % 4294967296 := by
    have := a32.toNat_lt; rw [UInt32.toNat_sub]; change _ % 4294967296 = _; congr 1; omega
  have hz_u : (z - u32).toNat = (z.toNat + 4294967296 - u32.toNat) % 4294967296 := by
    have := u32.toNat_lt; rw [UInt32.toNat_sub]; change _ % 4294967296 = _; congr 1; omega
  rw [← hz_a, hdm] at hin
  rw [← hz_u, ← hadd_eq, hda, hdu, Nat.mod_eq_of_lt (by omega)]
  omega

theorem inRange32_of_lt_of_le {u a m : Nat}
    (hadv : u < a) (hlt : a < m) (hfl : m - u ≤ 1073741826) :
    TcpProtoSpec.inRange32 (UInt32.ofNat u) (UInt32.ofNat m - UInt32.ofNat u).toNat (UInt32.ofNat a) = true := by
  rw [TcpLayerAcceptable.inRange32_eq, decide_eq_true_eq]
  have h1 : (UInt32.ofNat a - UInt32.ofNat u).toNat = a - u :=
    TcpLayerTopDataProcPos.ofNat32_sub_toNat (le_of_lt hadv) (by omega)
  have h2 : (UInt32.ofNat m - UInt32.ofNat u).toNat = m - u :=
    TcpLayerTopDataProcPos.ofNat32_sub_toNat (by omega) (by omega)
  have hz : (UInt32.ofNat a - UInt32.ofNat u).toNat =
      ((UInt32.ofNat a).toNat + 4294967296 - (UInt32.ofNat u).toNat) % 4294967296 := by
    have := (UInt32.ofNat u).toNat_lt; rw [UInt32.toNat_sub]; change _ % 4294967296 = _; congr 1; omega
  rw [← hz, h1, h2]; omega

theorem peerFin_est_adv_ack_stage {c c2 : conn.Conn Bf Rn}
    {agreed : Agreed} {proto : List Event} {rs0 : ReceiveState}
    {sg : arrive.Seg} {sack : Std.Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sackLen : U8} {ack : U64}
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c agreed proto rs0)
    (hnacked : (match c.send.fin with
      | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
      | _ => false) = false ∨ c.state = .FinWait1)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hadv : c.send.una.val < ack.val) (hack_le : ack.val ≤ c.send.max.val)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2)) :
    c2.send.una = ack ∧ c2.send_cold.urgent = c.send_cold.urgent ∧
    (c2.timers.retransmit = seq.FAR ∨
      (core.num.U64.saturating_add c.now (TcpEffect.rtoMs c2)).val ≤
        c2.timers.retransmit.val ∨
      ack = c.send.max) ∧
    (ack.val < c.send.max.val →
      c2.retrans.una_since = c.now ∧ c2.retrans.r1_advised = false ∧
      (c.idle = .On → c2.outstanding_since = c.now)) ∧
    c2.send_cold.urgent_active =
      (if c.send_cold.urgent_active && (ack >= c.send_cold.urgent) then false
       else c.send_cold.urgent_active) ∧
    (c2.send.window = 0#u64 → c2.retrans.probe_since = seq.FAR) ∧
    (c.send.iss.val < c.send.una.val →
      TcpLayerTopCloseArriveAckSyncSpec.AckAdvancingKarn c c2 ack ∧
      TcpLayerTopCloseArriveAckSpec.AckRttObservation mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg.stamps ack c2.rtt env.rtt_valid) := by
  have hfl : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  have hrange : TcpEffect.AckInside c ack := TcpEffect.AckInside.of_una_le hadv.le hack_le
  obtain ⟨step3, c3, r, hrun3, -, -, -, -, -, -, -, -, -, -, -, -, r_obs, -, r_adv, r_after⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_stage_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen ack hlift hrange env.state env.cold
      env.send_buf env.flight.planning env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hfl
  rw [hgo] at hrun3; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun3)
  -- `after_ack` keeps the stage row, or (FIN-WAIT-1, our FIN acknowledged) moves it to
  -- FIN-WAIT-2 rewriting only the state, the change flag and the idle deadlines.
  have hc2r : c2.timers.retransmit = r.timers.retransmit ∧ c2.retrans = r.retrans ∧
      c2.outstanding_since = r.outstanding_since ∧ c2.send_cold = r.send_cold ∧
      c2.send = r.send ∧ c2.karn = r.karn ∧ c2.rtt = r.rtt := by
    rcases hnacked with hn | hfw1
    · rw [(r_after.1 hn).2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    cases hfa : (match c.send.fin with
        | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
        | _ => false)
    · rw [(r_after.1 hfa).2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨-, hoff, hon⟩ := r_after.2.1 hfa hfw1
      cases hidle : r.idle with
      | Off => rw [hoff hidle]; unfold TcpEffect.armedFinWait2; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | On =>
        obtain ⟨idl, w, heq, -, -⟩ := hon hidle
        rw [heq]; unfold TcpEffect.armedFinWait2; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hk_rt, hk_retrans, hk_os, hk_cold, hk_send, hk_karn, hk_rtt⟩ := hc2r
  have hk_conn : TcpEffect.rtoMs c2 = TcpEffect.rtoMs r := by
    simp only [TcpEffect.rtoMs, conn.Conn.rtt] at hk_rtt ⊢; rw [hk_rtt]
  obtain ⟨⟨_, _, _, r_rt, r_lt, r_uact⟩, -, -, r_probe⟩ := r_adv hadv
  obtain ⟨ack', step', c2', hstep', hlift', hout, hin2'⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.flight.planning env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hfl
  rw [hgo] at hstep'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  rw [hlift] at hlift'; obtain rfl := TcpLayerArrive.ok_inj hlift'
  have hrangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out hout (by intro h; cases h)
  have inRangeFacts := hin2' hrangeInside
  have huna2 := inRangeFacts.una_after
  have hurg2 := inRangeFacts.urgent_send_kept
  refine ⟨by rw [huna2]; simp [hadv], hurg2, ?_, ?_, by rw [hk_cold]; exact r_uact,
    by rw [hk_send, hk_retrans]; exact r_probe, fun hsa => ?_⟩
  · rw [hk_rt, hk_conn]
    rcases r_rt with h1 | h2 | ⟨hfull, -, -, -⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr hfull)
  · intro hlt; obtain ⟨h1, h2, h3⟩ := r_lt hlt; rw [hk_retrans, hk_os]
    exact ⟨congrArg Prod.fst h1, h2, h3⟩
  · unfold TcpLayerTopCloseArriveAckSyncSpec.AckAdvancingKarn
    rw [hk_karn, hk_rtt]
    exact r_obs hsa hadv

/-- **No CUBIC epoch after an advancing SACK entry on a peer-`<FIN>` arrival** past our SYN
(`adv_entry_epoch_off`, the row's own `cubic_sync`): so the pinned burst records one congestion
state wherever `cubic_sync` reads it. -/
theorem peerFin_adv_entry_epoch {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs0 : ReceiveState} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ack : U64}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hopen : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hiu : c.send.iss.val < c.send.una.val)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (hent : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack) :
    c2.cc.cubic.epoch_active = false := by
  have hft : HasFourTuple c.state := (by rcases hopen with h | h | h | h | h | h <;> rw [h] <;> trivial)
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have hnsr : c.state ≠ .SynReceived := (by rcases hopen with h | h | h | h | h | h <;> rw [h] <;> intro h' <;> cases h')
  have hntw : c.state ≠ .TimeWait := (by rcases hopen with h | h | h | h | h | h <;> rw [h] <;> intro h' <;> cases h')
  have hestL : established inc.agreed inc.proto = true := by
    have hss := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
    unfold established; rw [env.peer_syn, hss.2.2.2.1, decide_eq_true hiu]; rfl
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack', step, actual, selected, liftAck, outside, inside, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.flight.planning env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  rw [hlift] at liftAck
  obtain rfl := TcpLayerArrive.ok_inj liftAck
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val :=
    (TcpEffect.AckInside.of_out outside (by intro h; cases h)).window_range
  have hsaved : c.congestion.recovery = .Fast → c.send_cold.loss_flight.val ≤ 1073741821 :=
    TcpLayerTopDataArriveQuietInputs.est_adv_saved_loss_flight hR hcs_nm hmatch0 hft hestL
  exact TcpLayerTopDataGeneralGoAdvCongCc.adv_entry_epoch_off
    (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
    (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.sacked hlim env.cong
    hnsr hntw hiu env.next_lim env.send_shift hgo hlift hadv hrange.2 env.cold
    (fun hF => by
      have hLv : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
      have := env.max_lim; have := hsaved hF; have := hrange.2
      have : max c.send_cold.loss_flight.val 1 ≤ 1073741821 := by omega
      omega)
    (fun e => ⟨(hmatch0.cubic_sync hft hntw e).2.1, (hmatch0.cubic_sync hft hntw e).2.2.1⟩) hent

#print axioms peerFin_adv_entry_epoch

end PerSlice

end TcpLayerTopCloseArrivePeerFinResidual
