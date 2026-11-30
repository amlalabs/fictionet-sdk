import TcpLayerTopCloseArrivePeerFinInputs
import TcpLayerTopCloseArriveLastSend
import TcpLayerTopCloseArriveClosingGoRest
import TcpLayerTopCloseArriveClosingGoReplies
import TcpLayerTopCloseArriveClosingGoTimers
import TcpLayerTopDataGeneralGoProcAlive
import TcpLayerTopDataGeneralGoAdvRtt
import TcpLayerTopDataGeneralGoAdvRow
import TcpLayerTopDataGeneralGoSameAck
import TcpLayerTopDataGeneralGoSameAckFieldsWalk
import TcpLayerTopDataGeneralGoSameAckFieldsCut
import TcpLayerTopDataGeneralGoAdvEcn
import TcpLayerTopDataGeneralGoAdvTailFields
import TcpLayerTopDataArriveQuietResidual
import TcpLayerTopDataGeneralGoProcAnswer
import TcpLayerTopHandshakeSynRecvGoCong
import TcpLayerTopOpenGoTail
import TcpLayerTopDataGeneralGoSameAckEntry
import TcpLayerTopCloseArrivePeerFinQueue
import TcpLayerTopDataGeneralGoAdvSackStep

/-! # TcpLayerTopCloseArrivePeerFinResidual: the 13 ACK-stage slot_wf clauses, the send window, send_max_le_buf and fin_wf -/

open Aeneas Aeneas.Std Result

open fictionet_layer_tcp

open Machines Machines.Calls

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopPhases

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

open TcpLayerTopCloseArriveClosingGoFields (go_snd_sync_open gen_mono_proc una_lt_max_of_earliest)

open TcpLayerTopCloseArriveClosingGoTailAny (pre_text_shape_any)

open TcpLayerTopDataGeneralGo (aogw_go_tail_shape)

open TcpLayerTopCloseArrivePeerFin
  (PeerFinGoStep PeerFinGoInputs open_data_state_ne open_data_state6 open_data_has_four_tuple
   open_data_ack_go_fields)

open TcpLayerTopCloseArrivePeerFinInputs

open TcpLayerTopCloseArriveFinLog (FinInOrder)

open TcpLayerTopCloseArriveFinStep
  (StateSyncAt RcvFinAt TwExactAt TwEntered FinTaken
   finWait1_fin_closing finWait1_fin_timeWait activeClose_of_closeRequested)

open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)

open TcpLayerTopRowReads (RowReads)

open TcpLayerTopRowsInvPlus (RowRecords TcpTopInvPlus)

set_option autoImplicit false

namespace TcpLayerTopCloseArrivePeerFinResidual

/-! ## Section 2: Unified open-data peer-`<FIN>` `ProcRowOk` & `RowMatchesInc` infrastructure -/

section Infrastructure

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

theorem bool_cases {b : Bool} {P : Prop} (h0 : b = false → P) (h1 : b = true → P) : P := by
  cases b
  · exact h0 rfl
  · exact h1 rfl

/-- All 13 ACK-stage `slot_wf` conjuncts, send window bound, and send-sequence bounds
for any open-data peer-`<FIN>` row whose receive tail satisfies `FinTailKeep c2 c'`. -/
theorem peerFin_slot_rows {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState}
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hst : IsOpenDataState c.state)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (htk : FinTailKeep c2 c') (had_eq : c'.ack_delay_ms = c2.ack_delay_ms)
    (hch_eq : c'.challenge = c2.challenge)
    (hsum_eq : c'.tx_base_sum = c2.tx_base_sum) (hlen_eq : c'.tx_max_len = c2.tx_max_len) :
    RingWf (bufLaw laws) c'.send_buffer ∧
    config.send_bytes.val ≤ ((bufLaw laws).view c'.send_buffer.storage).length ∧
    config.runs.val ≤ ((runsLaw laws).view c'.sacked.rows).length ∧
    c'.ack_delay_ms.val ≤ 200 ∧
    c'.challenge.count.val ≤ c'.settings.challenge_limit.val ∧
    c'.send.iss = c.send.iss ∧
    c'.send.max = c.send.max ∧
    c.send.una.val ≤ c'.send.una.val ∧
    c'.send.una.val ≤ c'.send.next.val ∧
    c'.send.next.val ≤ c'.send.max.val ∧
    c'.send.window.val ≤ 1073741824 ∧
    c'.send.max_window.val ≤ 1073725440 ∧
    (RttProofs.config c'.rtt_config).Valid ∧
    (RttProofs.tcp c'.rtt).Bounded ∧
    TxChecksumAndMtuOk c' ∧
    CongestionWf c'.congestion c'.cc.cubic ∧
    TcpLayerSackInv.SackBoardInv (runsLaw laws) c' ∧
    c'.agreed = c.agreed ∧
    c'.ends = c.ends ∧
    c'.has_rx_ack_window = true ∧
    c'.last_rx_ack_window = sg.window ∧
    c'.settings = c.settings := by
  have hft : HasFourTuple c.state := open_data_has_four_tuple hst
  obtain ⟨-, -, -, w_sc, -, w_kc, -, -, w_ad, w_ch, -, -, -, -, -, w_four⟩ :=
    hRows.slot_wf at_ c hslot
  obtain ⟨-, -, o_un, o_nm, -, -, o_wn, -, -, -, -, -, -, -, -, -, o_rv, -, -, -, -, -, -, -, o_tx,
    -, -, -, -, -, -, -, -⟩ := w_four hft
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', -, hout, hin2, -, -, -, -, hwinp, -, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn; cases (hout (by omega)).1
  obtain ⟨-, -, a_cong, a_rb, a_rcfg, a_ring, a_slen, a_sack, a_klen, a_iss, a_una, a_max, a_next,
    a_mw, -, -, a_ends, a_agr, a_sum, a_len, -, -, -, -, -, a_ad, -, -, -, -, -, -, -, -, -, -, -,
    -, -, a_ch, -, -, -, a_settings, -, -, -, -, -, -, -, -, -, -, -, a_has, a_last, -⟩ :=
    hin2 hrange
  obtain ⟨hw1, hw2, -, -⟩ := hwinp hrange
  have hw_lt : sg.window.val < 65536 := by have := sg.window.hBounds; simpa using this
  have hp : 2 ^ c.agreed.send_shift.val ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) env.send_shift
  have hprod : sg.window.val * 2 ^ c.agreed.send_shift.val ≤ 1073725440 :=
    calc sg.window.val * 2 ^ c.agreed.send_shift.val ≤ 65535 * 2 ^ 14 :=
          Nat.mul_le_mul (by omega) hp
      _ = 1073725440 := by norm_num
  have hwin_le : c'.send.window.val ≤ 1073741824 := by
    rw [htk.send]
    by_cases hle : c.send.una.val ≤ ack.val
    · obtain ⟨pos, -, hT, hF⟩ := hw1 hle
      by_cases hs : c.send.una = c.send.iss ∧ c.send.una.val < ack.val
      · rw [(hT (Or.inl hs)).1]; omega
      · cases hcb : (TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
            (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
             TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) with
        | true => rw [(hT (Or.inr hcb)).1]; omega
        | false => rw [(hF hs hcb).1]; split_ifs <;> omega
    · rw [(hw2 (by omega)).1]; exact o_wn
  refine ⟨by rw [htk.send_buffer]; exact a_ring,
    by rw [htk.send_buffer, a_slen]; exact w_sc,
    by rw [htk.sacked, a_klen]; exact w_kc,
    by rw [had_eq, a_ad]; exact w_ad,
    by rw [hch_eq, htk.settings, a_ch, a_settings]; exact w_ch,
    by rw [htk.send]; exact a_iss,
    by rw [htk.send]; exact a_max,
    by rw [htk.send, a_una]; split <;> omega,
    ?_, ?_, hwin_le,
    by rw [htk.send, a_mw]; exact max_le env.max_window_le hprod,
    by rw [htk.rtt_config, a_rcfg]; exact o_rv,
    by rw [htk.rtt]; exact a_rb,
    by unfold TxChecksumAndMtuOk
       rw [htk.ends, hsum_eq, hlen_eq, a_ends, a_sum, a_len]; exact o_tx,
    by rw [htk.congestion, htk.cc]; exact a_cong,
    by show TcpLayerSackInv.RunsInv (runsLaw laws) c'.sacked c'.send.una.val c'.send.max.val
       rw [htk.sacked, htk.send]; exact a_sack,
    htk.agreed.trans a_agr,
    htk.ends.trans a_ends,
    htk.has_rx_ack_window.trans a_has,
    htk.last_rx_ack_window.trans a_last,
    htk.settings.trans a_settings⟩
  · rw [htk.send, a_una, a_next]
    by_cases h1 : c.send.una.val < ack.val
    · simp only [h1, ↓reduceIte]
      by_cases h2 : c.send.next < ack
      · simp only [h2, ↓reduceIte]; exact le_refl _
      · simp only [h2, ↓reduceIte]
        have h3 : ¬ c.send.next.val < ack.val := h2
        omega
    · simp only [h1, ↓reduceIte]; exact o_un
  · rw [htk.send, a_next, a_max]
    by_cases h1 : c.send.una.val < ack.val
    · simp only [h1, ↓reduceIte]
      by_cases h2 : c.send.next < ack
      · simp only [h2, ↓reduceIte]; exact hrange.2
      · simp only [h2, ↓reduceIte]; exact o_nm
    · simp only [h1, ↓reduceIte]; exact o_nm

/-- Discharges `ProcRowOk.send_max_le_buf` and `slot_wf`'s `fin_wf` across any open-data
peer-`<FIN>` transition with `FinTailKeep c2 c'` (for `Established`, `CloseWait`, `FinWait2`,
and `FinWait1`). -/
theorem peerFin_send_max_le_buf_and_fin_wf {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {rs0 : ReceiveState} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hst : IsOpenDataState c.state)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (htk : FinTailKeep c2 c')
    (hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val → at'.val + 1 = c.send.max.val) :
    c'.send.fin = c.send.fin ∧
    (c'.send.max.val ≤ textStart c' + c'.send_buffer.len.val +
      (match c'.send.fin with | .Sent at' => if c'.send.una.val ≤ at'.val then 1 else 0 | _ => 0)) ∧
    (∀ at' : U64, c'.send.fin = conn.Fin.Sent at' →
      (c'.send.una.val ≤ at'.val → at'.val = textStart c' + c'.send_buffer.len.val) ∧
      (at'.val < c'.send.una.val → c'.send_buffer.len.val = 0)) := by
  have hft : HasFourTuple c.state := open_data_has_four_tuple hst
  have hsmb := hRows.send_max_le_buf at_ c hslot hft
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfinpos,
    -, -, -⟩ := (hRows.slot_wf at_ c hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', -, hout, hin2, -, -, -, -, hwinp, -, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn; cases (hout (by omega)).1
  obtain ⟨-, -, -, -, -, -, -, -, -, h2iss, h2una, h2max, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, hfa⟩ := hin2 hrange
  obtain ⟨-, -, hadvbuf, hnoadv⟩ := hwinp hrange
  have hfin2 : c2.send.fin = c.send.fin := by
    refine bool_cases (b := match c.send.fin with
      | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
      | _ => false) (fun h => (hfa.1 h).2.2.2.2.2.1) (fun h => ?_)
    rcases (open_data_state6 hst) with h0 | h0 | h0 | h0 | h0 | h0
    · exact ((hfa.2 h).2.2.2 (by rw [h0]; intro e; cases e) (by rw [h0]; intro e; cases e)
        (by rw [h0]; intro e; cases e)).2.2.2.2.2.1
    · exact ((hfa.2 h).1 h0).2.2.2.2.2.2.1
    · exact ((hfa.2 h).2.2.2 (by rw [h0]; intro e; cases e) (by rw [h0]; intro e; cases e)
        (by rw [h0]; intro e; cases e)).2.2.2.2.2.1
    · exact ((hfa.2 h).2.2.2 (by rw [h0]; intro e; cases e) (by rw [h0]; intro e; cases e)
        (by rw [h0]; intro e; cases e)).2.2.2.2.2.1
    · simp [IsOpenDataState, h0] at hst
    · simp [IsOpenDataState, h0] at hst
  have hfin' : c'.send.fin = c.send.fin := by rw [htk.send]; exact hfin2
  have hiss' : c'.send.iss.val = c.send.iss.val := by rw [htk.send, h2iss]
  have hmax' : c'.send.max.val = c.send.max.val := by rw [htk.send, h2max]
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
    · have h := (hadvbuf hadv).1
      simp only [hadv, ↓reduceIte]
      cases hf : c.send.fin <;>
        simp only [TcpLayerTopDataGeneralGoAckBuf.finAt, textStart, hf] at h ⊢ <;> omega
    · simp only [hadv, ↓reduceIte]; rw [hnoadv hadv]
  have hmax_far : c.send.max.val < seq.FAR.val :=
    Nat.lt_of_lt_of_le env.max_lim (by unfold seq.LIMIT seq.FAR; decide)
  have hilu := env.iss_le_una
  have hulm := env.una_le_max
  have hamax := hrange.2
  refine ⟨hfin', ?_⟩
  unfold textStart at hsmb hfinpos hlen' ⊢
  rw [hfin', huna', hlen', hiss', hmax']
  unfold TcpLayerTopDataGeneralGoAckBuf.finAt
  cases hf : c.send.fin with
  | Sent at' =>
    rw [hf] at hsmb
    obtain ⟨hp1, hp2⟩ := hfinpos at' hf
    dsimp only at hsmb ⊢
    set u := c.send.una.val
    set i := c.send.iss.val
    set m := c.send.max.val
    set a := ack.val
    set b := c.send_buffer.len.val
    set t := at'.val
    by_cases hle : u ≤ t
    · have hp1' := hp1 hle
      have hm1 := hfin_flight at' hf hle
      by_cases hadv : u < a
      · simp only [hadv, ↓reduceIte]
        by_cases hle' : a ≤ t
        · simp only [hle', ↓reduceIte]
          exact ⟨by omega, fun b0 hb0 => by cases hb0; exact ⟨fun _ => by omega, fun h => by omega⟩⟩
        · simp only [hle', ↓reduceIte]
          exact ⟨by omega, fun b0 hb0 => by cases hb0; exact ⟨fun h => by omega, fun _ => by omega⟩⟩
      · simp only [hadv, hle, ↓reduceIte]
        exact ⟨by omega, fun b0 hb0 => by cases hb0; exact ⟨fun _ => by omega, fun h => by omega⟩⟩
    · have hlt : t < u := by omega
      have h0 : b = 0 := hp2 hlt
      simp only [hle, ↓reduceIte, h0, Nat.add_zero] at hsmb
      by_cases hadv : u < a
      · have hnot : ¬ a ≤ t := by omega
        simp only [hadv, hnot, h0, Nat.zero_sub, ↓reduceIte, Nat.add_zero]
        exact ⟨by omega, fun b0 hb0 => by cases hb0; exact ⟨fun h => by omega, fun _ => trivial⟩⟩
      · simp only [hadv, hle, h0, ↓reduceIte, Nat.add_zero]
        exact ⟨by omega, fun b0 hb0 => by cases hb0; exact ⟨fun h => by omega, fun _ => trivial⟩⟩
  | None =>
    rw [hf] at hsmb
    dsimp only at hsmb ⊢
    refine ⟨?_, fun b0 hb0 => by cases hb0⟩
    have hAF : ack.val ≤ seq.FAR.val := by omega
    rw [Nat.min_eq_left hAF]
    set u := c.send.una.val
    set i := c.send.iss.val
    set m := c.send.max.val
    set a := ack.val
    set b := c.send_buffer.len.val
    by_cases h1 : u < a <;> simp only [h1, ↓reduceIte] <;> omega
  | Queued =>
    rw [hf] at hsmb
    dsimp only at hsmb ⊢
    refine ⟨?_, fun b0 hb0 => by cases hb0⟩
    have hAF : ack.val ≤ seq.FAR.val := by omega
    rw [Nat.min_eq_left hAF]
    set u := c.send.una.val
    set i := c.send.iss.val
    set m := c.send.max.val
    set a := ack.val
    set b := c.send_buffer.len.val
    by_cases h1 : u < a <;> simp only [h1, ↓reduceIte] <;> omega

end Infrastructure

#print axioms peerFin_slot_rows

#print axioms peerFin_send_max_le_buf_and_fin_wf

end TcpLayerTopCloseArrivePeerFinResidual
