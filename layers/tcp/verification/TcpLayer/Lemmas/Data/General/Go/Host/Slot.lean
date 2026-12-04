import TcpLayer.Lemmas.Calls
import TcpLayer.Lemmas.Data.General.Go.Recv.Host
import TcpLayer.Lemmas.Data.General.Go.Keep
import TcpLayer.Lemmas.Data.General.Go.Ack.Arm
import TcpLayer.Lemmas.Data.General.Go.Ack.Buf
import TcpLayer.Lemmas.Data.General.Go.Ack.Bounds
import TcpLayer.Lemmas.Data.Send
import TcpLayer.Lemmas.Data.General.RowWith
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.Data.General.Go.Text.Bounds
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Steps
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Spec
import TcpLayer.Lemmas.Data.General.Go.Host.Ack.View
/-! # TcpLayerTopDataGeneralGoHost: the slot's sequence bounds, owed replies and slot_wf on the slice -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoHost
open TcpLayerArrive (ok_inj)

private theorem ack_slot_sequence_bounds {iss una next maximum ack : Nat}
    (issUna : iss ≤ una) (unaNext : una ≤ next) (nextMax : next ≤ maximum)
    (ackMax : ack ≤ maximum) (flightLimit : maximum - una ≤ 1073741826) :
    let newUna := if una < ack then ack else una
    let newNext := if una < ack then (if next < ack then ack else next) else next
    iss ≤ newUna ∧ newUna ≤ newNext ∧ newNext ≤ maximum ∧ maximum - newUna ≤ 1073741826 := by
  dsimp only
  by_cases advances : una < ack
  · simp only [advances, ↓reduceIte]
    split <;> omega
  · simp only [advances, ↓reduceIte]
    exact ⟨issUna, unaNext, nextMax, flightLimit⟩

open TcpLayerTopDataGeneralGo in
/-- The send-side clauses of `RowsInv.slot_wf` for the processed row of the
established receive: the `Go` tail after the ACK check leaves the SACK table, the
send side, the ACK delay, the challenge count, the congestion state, the
ends and the checksum and MTU state as `arrive_ack_with` left them
(`go_slice_ack_view`), and `arrive_ack_with_sync_total_persist_spec` bounds
those from the old row's: the SACK runs lie in [SND.UNA, SND.MAX] on a table
of the same length, the congestion state stays well formed, MAX.SND.WND grows
at most to the segment's scaled window, and SND.WND is that window, the old
one, or the old one less what was acknowledged. -/
private theorem ack_fin_geometry (iss una ack fin len : Nat)
    (old : (una ≤ fin → fin = max una (iss + 1) + len) ∧ (fin < una → len = 0)) :
    let nextUna := if una < ack then ack else una
    let nextLen := if una < ack then len - (min ack fin - max una (iss + 1)) else len
    (nextUna ≤ fin → fin = max nextUna (iss + 1) + nextLen) ∧
      (fin < nextUna → nextLen = 0) := by
  dsimp only
  by_cases advancing : una < ack
  · simp only [advancing, ↓reduceIte]
    by_cases beforeFin : una ≤ fin
    · have position := old.1 beforeFin
      constructor <;> intro boundary <;> omega
    · have empty := old.2 (by omega)
      constructor <;> intro boundary <;> omega
  · simpa only [advancing, ↓reduceIte] using old

/-- The slot invariants fixed by the ACK stage and preserved by the receive tail. -/
abbrev SlotSenderGeometry {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (config : memory.Config) (c' : conn.Conn Bf Rn) : Prop :=
    config.runs.val ≤ ((runsLaw laws).view c'.sacked.rows).length ∧
      TcpLayerSackInv.SackBoardInv (runsLaw laws) c' ∧
      c'.ack_delay_ms.val ≤ 200 ∧
      c'.challenge.count.val ≤ c'.settings.challenge_limit.val ∧
      c'.send.window.val ≤ 1073741824 ∧
      c'.send.max_window.val ≤ 1073725440 ∧
      TxChecksumAndMtuOk c' ∧
      CongestionWf c'.congestion c'.cc.cubic ∧
      RingWf (bufLaw laws) c'.send_buffer ∧
      config.send_bytes.val ≤ ((bufLaw laws).view c'.send_buffer.storage).length ∧
      seq.CYCLE.val ≤ c'.send.iss.val ∧ c'.send.iss.val ≤ c'.send.una.val ∧
      c'.send.una.val ≤ c'.send.next.val ∧ c'.send.next.val ≤ c'.send.max.val ∧
      c'.send.max.val < seq.LIMIT.val ∧ (c'.send.max.val - c'.send.una.val + finRoom c'.send.fin ≤ 1073741826 ∧ sendEnd c' + 3 + isnRoom c' ≤ seq.LIMIT.val) ∧
      (RttProofs.config c'.rtt_config).Valid ∧ (RttProofs.tcp c'.rtt).Bounded ∧
      (∀ at' : U64, c'.send.fin = conn.Fin.Sent at' →
        (c'.send.una.val ≤ at'.val → at'.val = textStart c' + c'.send_buffer.len.val) ∧
        (at'.val < c'.send.una.val → c'.send_buffer.len.val = 0)) ∧
      c'.send.max.val ≤ textStart c' + c'.send_buffer.len.val +
        (match c'.send.fin with | .Sent at' => if c'.send.una.val ≤ at'.val then 1 else 0 | _ => 0)

/-- Read the send-side slot invariants from the selected ACK and its unchanged sender view. -/
theorem go_ack_slot_rest {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs : ReceiveState}
    {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (_hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg)
    (hv : ackView c' = ackView c2) (rowRtt : c'.rtt = c2.rtt)
    (isnView : c'.incarnation.isn = c2.incarnation.isn) :
    SlotSenderGeometry laws config c' ∧ c'.send.iss = c.send.iss ∧ c'.send.fin = c.send.fin := by
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hwf := hRows.slot_wf at_ c hslot
  have issFloor := (hwf.connected hft).iss_min
  have issUna := (hwf.connected hft).iss_le_una
  have unaNext := (hwf.connected hft).una_le_next
  have nextMax := (hwf.connected hft).next_le_max
  have maxLimit := (hwf.connected hft).max_lt_limit
  have flightLimit := (hwf.connected hft).send_room
  have w_wn := (hwf.connected hft).send_window_limit
  have w_mw := (hwf.connected hft).max_window_limit
  have w_ss := (hwf.connected hft).send_shift_le
  have w_txm := (hwf.connected hft).tx_checksum_mtu
  have oldFin := (hwf.connected hft).fin_sent
  simp only [ackView, Prod.mk.injEq] at hv
  obtain ⟨⟨e_sk, e_buffer⟩, e_send, e_ad, ⟨e_ch, e_limit⟩, e_cg, e_cc, e_ends, e_tbs, e_tml,
    rowRttConfig, _, _, _, _, _⟩ := hv
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', hlift, hout, hin2, -, -, -, -, hwin2, -, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws)
      c sg sack sack_len env.state env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn
    have h1 := (hout (by omega)).1
    cases h1
  obtain ⟨-, -, cg2, bounded, rttConfig, ring, sendCapacity, sk2, skl2, iss, una, maxSeq, nextSeq, mw2, -, -, f_ends, -, f_tbs, f_tml, -, -,
    -, -, -, ad2, -, isn2, -, -, -, -, -, -, -, -, -, -, -, ch2, -⟩ := hin2 hrange
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, afterFin⟩ := hin2 hrange
  have finKept : c2.send.fin = c.send.fin := by
    exact (TcpLayerTopDataGeneralGoTakesText.takesText_after_ack (ack := ack) hest
      afterFin).2.2.2.2.2.1
  have finGeometry : ∀ at' : U64, c2.send.fin = conn.Fin.Sent at' →
      (c2.send.una.val ≤ at'.val → at'.val = textStart c2 + c2.send_buffer.len.val) ∧
      (at'.val < c2.send.una.val → c2.send_buffer.len.val = 0) := by
    intro at' sent
    have oldSent := finKept.symm.trans sent
    have old := oldFin at' oldSent
    simp only [textStart] at old
    by_cases advancing : c.send.una.val < ack.val
    · have removed := (hwin2 hrange).2.2.1 advancing
      simp only [oldSent] at removed
      rw [una, removed.1]
      unfold textStart
      rw [iss, una]
      simpa only [advancing, ↓reduceIte] using
        ack_fin_geometry c.send.iss.val c.send.una.val ack.val at'.val c.send_buffer.len.val old
    · have buffer := (hwin2 hrange).2.2.2 advancing
      rw [una, buffer]
      unfold textStart
      rw [iss, una]
      simpa only [advancing, ↓reduceIte] using old
  have hsegw : sg.window.val * 2 ^ c.agreed.send_shift.val ≤ 1073725440 := by
    have hw_lt : sg.window.val < 65536 := by
      have hb := sg.window.hBounds; simp [UScalarTy.numBits] at hb; omega
    have hp : 2 ^ c.agreed.send_shift.val ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) w_ss
    calc sg.window.val * 2 ^ c.agreed.send_shift.val ≤ 65535 * 2 ^ 14 :=
          Nat.mul_le_mul (by omega) hp
      _ = 1073725440 := by decide
  have r_wn : c'.send.window.val ≤ 1073741824 := by
    rw [e_send]
    obtain ⟨hw1, hw2, -, -⟩ := hwin2 hrange
    by_cases hua : c.send.una.val ≤ ack.val
    · obtain ⟨pos, -, ht, hf⟩ := hw1 hua
      by_cases hs : c.send.una = c.send.iss ∧ c.send.una.val < ack.val
      · rw [(ht (Or.inl hs)).1]; omega
      by_cases hb : (TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
          (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
           TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) = true
      · rw [(ht (Or.inr hb)).1]; omega
      · rw [(hf hs (Bool.eq_false_iff.mpr hb)).1]
        split <;> omega
    · rw [(hw2 (by omega)).1]; exact w_wn
  have r_mw : c'.send.max_window.val ≤ 1073725440 := by
    rw [e_send, mw2]; exact Nat.max_le.mpr ⟨w_mw, hsegw⟩
  have r_sk : config.runs.val ≤ ((runsLaw laws).view c'.sacked.rows).length := by
    rw [e_sk, skl2]; exact hwf.sacked_rows
  have r_sb : TcpLayerSackInv.SackBoardInv (runsLaw laws) c' := by
    show TcpLayerSackInv.RunsInv (runsLaw laws) c'.sacked (c'.send.una.val + 1) c'.send.max.val
    rw [e_sk, e_send]; exact sk2
  have r_ad : c'.ack_delay_ms.val ≤ 200 := by rw [e_ad, ad2]; exact hwf.ack_delay_le
  have r_ch : c'.challenge.count.val ≤ c'.settings.challenge_limit.val := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, settings, -⟩ := hin2 hrange
    rw [e_ch, e_limit, ch2, settings]
    exact hwf.challenge_le
  have r_tx : TxChecksumAndMtuOk c' := by
    unfold TxChecksumAndMtuOk at w_txm ⊢
    rw [e_ends, e_tbs, e_tml, f_ends, f_tbs, f_tml]; exact w_txm
  have r_cg : CongestionWf c'.congestion c'.cc.cubic := by rw [e_cg, e_cc]; exact cg2
  have coordinates : c2.send.iss.val ≤ c2.send.una.val ∧ c2.send.una.val ≤ c2.send.next.val ∧
      c2.send.next.val ≤ c2.send.max.val ∧ c2.send.max.val - c2.send.una.val ≤ 1073741826 := by
    rw [iss, una, nextSeq, maxSeq]
    have compare : c.send.next < ack ↔ c.send.next.val < ack.val := Iff.rfl
    simpa only [apply_ite, compare] using
      ack_slot_sequence_bounds issUna unaNext nextMax hrange.2 (span_of_room flightLimit)
  -- SND.UNA only rises and the FIN is kept: the octet kept for an unsent FIN stays.
  have roomSpan : c2.send.max.val - c2.send.una.val + finRoom c2.send.fin ≤ 1073741826 := by
    have before : c.send.max.val - c.send.una.val + finRoom c.send.fin ≤ 1073741826 := flightLimit.1
    have hu : c.send.una.val ≤ c2.send.una.val := by
      rw [una]
      split
      · rename_i hlt; exact Nat.le_of_lt hlt
      · exact Nat.le_refl _
    rw [finKept, maxSeq]
    exact room_span_mono hu before
  have sendSpace : c2.send.max.val ≤ textStart c2 + c2.send_buffer.len.val +
      (match c2.send.fin with | .Sent at' => if c2.send.una.val ≤ at'.val then 1 else 0 | _ => 0) := by
    have original := hRows.send_max_le_buf at_ c hslot hft
    have farAck : ack.val ≤ seq.FAR.val := by
      have farLimit : seq.LIMIT.val ≤ seq.FAR.val := by unfold seq.LIMIT seq.FAR; decide
      omega
    cases sent : c.send.fin with
    | None | Queued =>
      simp only [sent] at original
      simp only [finKept, sent]
      by_cases advancing : c.send.una.val < ack.val
      · have removed := (hwin2 hrange).2.2.1 advancing
        simp only [sent, Nat.min_eq_left farAck] at removed
        unfold textStart at original ⊢
        rw [iss, una, maxSeq, removed.1]
        simp only [advancing, ↓reduceIte]
        omega
      · have buffer := (hwin2 hrange).2.2.2 advancing
        unfold textStart at original ⊢
        rw [iss, una, maxSeq, buffer]
        simpa only [advancing, ↓reduceIte] using original
    | Sent fin =>
      have before := oldFin fin sent
      have afterFin := finGeometry fin (finKept.trans sent)
      simp only [sent] at original
      simp only [finKept, sent]
      unfold textStart at original before afterFin ⊢
      rw [maxSeq, iss]
      have grows : c.send.una.val ≤ c2.send.una.val := by rw [una]; split <;> omega
      by_cases oldOutstanding : c.send.una.val ≤ fin.val
      · have position := before.1 oldOutstanding
        simp only [oldOutstanding, ↓reduceIte] at original
        by_cases outstanding : c2.send.una.val ≤ fin.val
        · have position' := afterFin.1 outstanding
          simp only [outstanding, ↓reduceIte]
          rw [iss] at position'
          omega
        · have past : fin.val < c2.send.una.val := by omega
          have empty := afterFin.2 past
          have bound : c2.send.una.val ≤ c.send.max.val := by rw [una]; split <;> omega
          simp only [outstanding, ↓reduceIte]
          omega
      · have empty := before.2 (by omega)
        simp only [oldOutstanding, ↓reduceIte] at original
        omega
  -- The ACK only raises SND.UNA and drops acknowledged octets: the send space's end does not grow.
  have ceil : sendEnd c' + 3 + isnRoom c' ≤ seq.LIMIT.val := by
    have hle : sendEnd c2 ≤ sendEnd c :=
      TcpLayerTopDataGeneralGoAckBounds.sendEnd_ack_le (A := ack.val) issUna maxLimit (hRows.send_max_le_buf at_ c hslot hft) oldFin
        hrange.2 iss finKept (by rw [una]; split <;> rfl)
        (by
          split
          · rename_i hadv
            rw [((hwin2 hrange).2.2.1 hadv).1]
            unfold TcpLayerTopDataGeneralGoAckBuf.finAt textStart
            cases c.send.fin <;> dsimp only <;> omega
          · rename_i hadv
            rw [(hwin2 hrange).2.2.2 hadv])
    rw [sendEnd_congr e_send e_buffer, isnRoom_congr (isnView.trans isn2)]
    have := flightLimit.2
    omega
  refine ⟨⟨r_sk, r_sb, r_ad, r_ch, r_wn, r_mw, r_tx, r_cg, ?_⟩,
    by rw [e_send, iss], by rw [e_send, finKept]⟩
  simp only [textStart, e_send, e_buffer, sendCapacity, rowRttConfig, rttConfig, rowRtt]
  exact ⟨ring, hwf.send_storage, (by rw [iss]; exact issFloor), coordinates.1, coordinates.2.1,
    coordinates.2.2.1, (by rw [maxSeq]; exact maxLimit), ⟨roomSpan, ceil⟩, env.rtt_valid, bounded, (by simpa only [textStart] using finGeometry),
    (by simpa only [textStart] using sendSpace)⟩

theorem go_slice_slot_rest {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs : ReceiveState}
    {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) :
    SlotSenderGeometry laws config c' := by
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hwf := hRows.slot_wf at_ c hslot
  have hle := (hwf.connected hft).next_le_edge
  have hedge := (hwf.connected hft).edge_lt_limit
  have hroom := (hwf.connected hft).window_storage
  obtain ⟨view, rtt, -, -, -, -, -, isnView, -⟩ :=
    go_slice_ack_view_with_retransmit (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring hwf.early_runs
      hroom hle (by omega) hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  exact (go_ack_slot_rest hRows hslot env hgo hest hkf1 view rtt isnView).1

#print axioms go_slice_slot_rest

/-- The text stage changes the reports only by the urgent report
(`ArriveTextOpenPost`): the close report stays, with or without URG. -/
theorem reports_close_of_notify {r r' : conn.Reports} {b : Bool} {P : Prop}
    (hon : b = true →
      r' = { r with urgent := true, urgent_remaining := r'.urgent_remaining, pending := true } ∧ P)
    (hoff : b = false → r' = r) : r'.close = r.close := by
  cases b with
  | false => exact congrArg conn.Reports.close (hoff rfl)
  | true => rw [(hon rfl).1]

open TcpLayerTopDataGeneralGo in
open TcpLayerTopDataGeneralGoTextSpec (RcvSyncAt RecvBufAt RecvEarlyAt) in
open TcpLayerSackInv (boardOf) in
open TcpLayerTopDataRunsMem (boardSeqs) in
/-- The actual receive tail preserves readiness or deferral and raises
`owes` for a pending FIN or buffered text beyond the final send cursor.
The final sender coordinates come from the actual ACK result. -/
theorem go_slice_tail_owes_general {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {traceNet : Network}
    {tolPpm : Nat}
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (history : TcpLayerArrive.KeptFin c →
      ValidTraceUntimed cfgOf secret traceNet tolPpm inc.agreed inc.proto)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hce_back : arv.ce = true → rxVerd c arv.segment = .accept → c.agreed.ecn = .On → ce = true)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hdata : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (samp : Option UInt32)
    (hsamp : ∀ q sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2) :
    (RowReadyOrDeferred c → RowReadyOrDeferred c') ∧
    TcpLayerTopDataGeneralGoTakesText.AckMove c.state c'.state ∧ c'.agreed = c.agreed ∧
    c'.reset = c.reset ∧ c'.settings.r2_ms = c.settings.r2_ms ∧
    c'.retrans.r2_syn_ms = c.retrans.r2_syn_ms ∧ c'.send_cold.ts_offset = c.send_cold.ts_offset ∧
    c'.ends = c.ends ∧
    (c'.reports.close = c.reports.close ∧
      (arv.segment.header.flags.urg = false → c'.reports = c.reports)) ∧
    c'.generation = c.generation ∧
    ((bufLaw laws).view c'.recv_buffer.storage).length =
      ((bufLaw laws).view c.recv_buffer.storage).length ∧
    (c'.send.fin ≠ conn.Fin.None → c'.owes = true) ∧
    (c'.send.next.val - c'.send.una.val < c'.send_buffer.len.val → c'.owes = true) ∧
    c'.send.una.val ≤ c'.send.next.val ∧ c'.send.next.val ≤ c'.send.max.val ∧
    c'.has_rx_ack_window = true ∧ c'.last_rx_ack_window = sg.window ∧
    receiveSettings c' = receiveSettings c ∧
    let x := openRx c c.now.val bts arv .process (ce && ecnOn c)
      (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
        (keptPeerFin c').toList) samp
    RcvSyncAt (runsLaw laws) c' inc.agreed (inc.proto ++ [.received x]) ∧
    RecvBufAt (bufLaw laws) c' inc.agreed (inc.proto ++ [.received x])
      (receivedStream (entries inc.log)).length ∧
    RecvEarlyAt (bufLaw laws) (runsLaw laws) c' inc.agreed (inc.proto ++ [.received x]) ∧
    (TcpLayerTopDataGeneralGoTakesText.TextIss c →
      established inc.agreed (inc.proto ++ [.received x]) = true) := by
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  obtain ⟨c5, c6, -, hk, ⟨hhas5, hwindow5, hsettings5⟩, hx, hcl, hncl⟩ :=
    goStep_slice_recv_tail hRows hslot hmatch0 env hrecv hseg
    hdisc hce hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry history hfin hverd hce_back hbytes hdata
    samp hsamp
  have hk' := hk
  obtain ⟨h5recv, -, -, h5st, h5agr, h5gen, h5ends, -, h5rep, -, -, h5owes, h5reset, _, h5r2,
    h5r2s, h5tso, h5buffer, _, _⟩ := hk'
  obtain ⟨-, hrcv, hbuf, hearly, hestL, -, hurgent, htext, hdef6, h6geo, -⟩ := hx
  have h6len := h6geo.receive_capacity
  have h6st : TcpLayerTopDataGeneralGoTakesText.AckMove c.state c6.state := by rw [htext]; exact h5st
  have h6owes : c6.owes = c5.owes := by rw [htext]
  have h6agr : c6.agreed = c5.agreed := by rw [htext]
  have h6reset : c6.reset = c5.reset := by rw [htext]
  have h6settings : c6.settings = c5.settings := by rw [htext]
  have h6retrans : c6.retrans = c5.retrans := by rw [htext]
  have h6tso : c6.send_cold = c5.send_cold := by rw [htext]
  have h6ends : c6.ends = c5.ends := by rw [htext]
  have h6gen : c6.generation = c5.generation := by rw [htext]
  dsimp only [TcpLayerTopDataGeneralGoTextUrg.ArriveTextUrgentPost] at hurgent
  obtain ⟨-, -, -, -, hnotify, hnot⟩ := hurgent
  have h6close : c6.reports.close = c5.reports.close := reports_close_of_notify hnotify hnot
  have h6rep : arv.segment.header.flags.urg = false → c6.reports = c5.reports := fun hurg => by
    have hurg' : (Flags.ofNat sg.flags.val).urg = false := by rw [← hseg.flags]; exact hurg
    exact hnot (by
      rw [TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_urg sg.flags) hurg']
      rfl)
  have hcl6 : c6.state ≠ .Closed := by
    rcases h6st.takesText hest with e | e | e <;> rw [e] <;> intro hh <;> cases hh
  -- The final row: the text stage's row with the ACK owed and `owes` the tail sets; outside the
  -- window both are raised.
  obtain ⟨ao, ow, hc', howesAll⟩ : ∃ ao ow, c' = { c6 with incarnation.ack_owed := ao, owes := ow } ∧
      (ow = true ∨ ∃ u, conn.Conn.unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst c6 = ok u ∧ ow = (c6.owes || tailOwes c6 u)) := by
    cases hin : rxInWin c arv.segment
    · exact ⟨true, true, hncl hin, Or.inl rfl⟩
    · obtain ⟨u, hu, hc'⟩ := (hcl hin).2 hcl6
      exact ⟨c6.ack_owed, c6.owes || tailOwes c6 u, hc', Or.inr ⟨u, hu, rfl⟩⟩
  have hdef : (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (c.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    rw [hc']
    exact hdef6.trans hk.2.2.2.2.2.2.2.2.2.1
  have hsend : c'.send = c6.send := by rw [hc']
  have hbuffer : c'.send_buffer = c6.send_buffer := by rw [hc']
  have howes : c'.owes = ow := by rw [hc']
  have hsettings6 : receiveSettings c6 = receiveSettings c5 := by
    unfold receiveSettings
    rw [htext]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, unaNext, nextMax, -⟩ :=
    go_slice_slot_rest hRows hslot hmatch0 env hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry
      hfin hverd hbytes
  refine ⟨fun hr => ?_, h6st.trans_eq (by rw [hc']), by rw [hc']; exact h6agr.trans h5agr,
    by rw [hc']; exact h6reset.trans h5reset,
    by rw [hc']; show c6.settings.r2_ms = _; rw [h6settings]; exact h5r2,
    by rw [hc']; show c6.retrans.r2_syn_ms = _; rw [h6retrans]; exact h5r2s,
    by rw [hc']; show c6.send_cold.ts_offset = _; rw [h6tso]; exact h5tso,
    by rw [hc']; exact h6ends.trans h5ends,
    ⟨by rw [hc']; exact h6close.trans (congrArg conn.Reports.close h5rep),
      fun hurg => by rw [hc']; exact (h6rep hurg).trans h5rep⟩,
    by rw [hc']; exact h6gen.trans h5gen,
    by rw [hc']; show ((bufLaw laws).view c6.recv_buffer.storage).length = _; rw [h6len, h5buffer],
    fun hf => ?_, fun hlt => ?_, unaNext, nextMax,
    by rw [hc', htext]; exact hhas5, by rw [hc', htext]; exact hwindow5,
    by rw [hc']; exact hsettings6.trans hsettings5, ?_⟩
  · rcases hr with ho | hd
    · left; rw [howes]
      rcases howesAll with h | ⟨u, -, h⟩
      · exact h
      · rw [h, h6owes, h5owes, ho]; rfl
    · right; rw [hdef]; exact hd
  · rw [howes]
    rcases howesAll with h | ⟨u, -, h⟩
    · exact h
    rw [h]; unfold tailOwes
    rw [hsend] at hf
    cases hfc : c6.send.fin with
    | None => exact absurd hfc hf
    | _ => simp
  · rw [howes]
    rcases howesAll with h | ⟨u, hu, h⟩
    · exact h
    obtain ⟨u', hu', huv⟩ := TcpLayerTopDataFast.conn_unsent_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c6
    rw [hu] at hu'; obtain rfl := ok_inj hu'
    rw [h]; unfold tailOwes
    rw [hsend, hbuffer] at hlt
    change c6.incarnation.send.next.val - c6.incarnation.send.una.val < c6.send_buffer.len.val at hlt
    have hpos : u.val > 0 := by rw [huv]; omega
    simp [hpos]
  · rw [hc']
    exact ⟨hrcv, hbuf, hearly, hestL⟩

#print axioms go_slice_tail_owes_general

/-- A row that keeps no FIN keeps none after the receive tail (`go_slice_keeps_no_fin` on the
slot's row): `keptPeerFin` of the processed row is `none`, so the decision's queue holds no FIN. -/
theorem slot_keeps_no_fin {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs : ReceiveState}
    {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce = ok (reply, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state)
    (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hfin0 : arv.segment.header.flags.fin = false)
    (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c) :
    keptPeerFin c' = none := by
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hwf := hRows.slot_wf at_ c hslot
  have hle := (hwf.connected hft).next_le_edge
  have hedge := (hwf.connected hft).edge_lt_limit
  have room := (hwf.connected hft).window_storage
  exact TcpLayerTopDataGeneralGo.go_slice_keeps_no_fin (bufLaw laws) (runsLaw laws) env hmatch0
    hwf.recv_ring hwf.early_runs room hle (by have := hedge; omega) hseg hrst hsyn hack hgo hrun hest
    hkf1 hrfin hfin0 hverd hbytes hnoKept

open TcpLayerTopDataGeneralGo in
open TcpLayerTopDataGeneralGoTextSpec (RcvSyncAt RecvBufAt RecvEarlyAt) in
open TcpLayerSackInv (boardOf) in
open TcpLayerTopDataRunsMem (boardSeqs) in
/-- The same-ACK projection retains the original unchanged sender facts. The
reports keep the close report, and all of them on a segment without URG. -/
theorem go_slice_tail_owes {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {traceNet : Network}
    {tolPpm : Nat}
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (history : TcpLayerArrive.KeptFin c →
      ValidTraceUntimed cfgOf secret traceNet tolPpm inc.agreed inc.proto)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false)
    (hce_back : arv.ce = true → rxVerd c arv.segment = .accept → c.agreed.ecn = .On → ce = true)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hdata : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (samp : Option UInt32)
    (hsamp : ∀ q sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2) :
    (RowReadyOrDeferred c → RowReadyOrDeferred c') ∧
    c'.state = c.state ∧ c'.agreed = c.agreed ∧
    c'.reset = c.reset ∧ c'.settings.r2_ms = c.settings.r2_ms ∧
    c'.retrans.r2_syn_ms = c.retrans.r2_syn_ms ∧ c'.send_cold.ts_offset = c.send_cold.ts_offset ∧
    c'.ends = c.ends ∧
    (c'.reports.close = c.reports.close ∧
      (arv.segment.header.flags.urg = false → c'.reports = c.reports)) ∧
    c'.generation = c.generation ∧
    ((bufLaw laws).view c'.recv_buffer.storage).length =
      ((bufLaw laws).view c.recv_buffer.storage).length ∧
    (c'.send.fin ≠ conn.Fin.None → c'.owes = true) ∧
    (c'.send.next.val - c'.send.una.val < c'.send_buffer.len.val → c'.owes = true) ∧
    c'.send.una.val ≤ c'.send.next.val ∧ c'.send.next.val ≤ c'.send.max.val ∧
    c'.now = c.now ∧ c'.send.fin = c.send.fin ∧
    c'.has_rx_ack_window = true ∧ c'.last_rx_ack_window = sg.window ∧
    c'.send.iss = c.send.iss ∧ c'.send.una = c.send.una ∧
    c'.send.max = c.send.max ∧ c'.send_buffer = c.send_buffer ∧
    c'.rtt = c.rtt ∧
    receiveSettings c' = receiveSettings c ∧
    (c'.send_cold.urgent = c.send_cold.urgent ∧
      c'.send_cold.urgent_active = c.send_cold.urgent_active) ∧
    let x := openRx c c.now.val bts arv .process (ce && ecnOn c)
      (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
        (keptPeerFin c').toList) samp
    RcvSyncAt (runsLaw laws) c' inc.agreed (inc.proto ++ [.received x]) ∧
    RecvBufAt (bufLaw laws) c' inc.agreed (inc.proto ++ [.received x])
      (receivedStream (entries inc.log)).length ∧
    RecvEarlyAt (bufLaw laws) (runsLaw laws) c' inc.agreed (inc.proto ++ [.received x]) ∧
    (TcpLayerTopDataGeneralGoTakesText.TextIss c →
      established inc.agreed (inc.proto ++ [.received x]) = true) := by
  obtain ⟨ready, -, agreed, reset, r2, r2syn, tsOffset, ends, reports, generation,
    capacity, finOwes, textOwes, unaNext, nextMax, hasWindow, window, settings, received⟩ :=
    go_slice_tail_owes_general hRows hslot hmatch0 env hrecv hseg hdisc hce hrst hsyn hack hgo hrun
      hest hkf1 hrfin hgeometry history hfin hverd hce_back hbytes hdata samp hsamp
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hwf := hRows.slot_wf at_ c hslot
  have hle := (hwf.connected hft).next_le_edge
  have hedge := (hwf.connected hft).edge_lt_limit
  have outstanding := (hwf.connected hft).outstanding_since
  have room := (hwf.connected hft).window_storage
  obtain ⟨-, -, una, -, now, state, -, -, -, -, iss, maxSeq, buffer, fin, rtt, -, urgent, -⟩ :=
    go_slice_keep (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring
      hwf.early_runs room hle (by have := hedge; omega) hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry
      hfin hverd hnoadv hbytes hwf.keep_alive_ms_ok
      hwf.user_timeout_ms_ok
      hwf.idle_off_iff outstanding
  exact ⟨ready, state, agreed, reset, r2, r2syn, tsOffset, ends, reports, generation,
    capacity, finOwes, textOwes, unaNext, nextMax, now, fin, hasWindow, window,
    iss, una, maxSeq, buffer, rtt, settings, urgent, received⟩

#print axioms go_slice_tail_owes

open TcpLayerTopDataGeneralGo in
/-- `RowsInv.slot_wf` of the processed row of the same-ACK slice. The
receive side comes from `text_open_bounds` on the `ArriveTextOpenPost` that
`goStep_slice_recv` returns for the text stage (`c5` to `c6`), whose receive
side the `Go` tail keeps (it only raises `owes`), with the ACK, Timestamps
and ECN steps keeping the old row's receive side (`StageKeep`). The
send buffer and sequence bounds and the RTT state come from the actual
ACK result in `go_slice_slot_rest`, including the local FIN relation after
actual send-buffer removal. -/
theorem go_slice_slot_wf {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {traceNet : Network}
    {tolPpm : Nat}
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (history : TcpLayerArrive.KeptFin c →
      ValidTraceUntimed cfgOf secret traceNet tolPpm inc.agreed inc.proto)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hce_back : arv.ce = true → rxVerd c arv.segment = .accept → c.agreed.ecn = .On → ce = true)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hdata : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (samp : Option UInt32)
    (hsamp : ∀ q sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2)
    (l' : List (CallsEv Msg)) (inc' : Inc Msg) :
    c'.recv.fin = false ∧
    (∀ r ∈ TcpLayerSackInv.boardOf ((runsLaw laws).view c'.early.rows) c'.early.len,
      c'.recv.next.val < r.1) ∧
    (RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' →
      RingWf (bufLaw laws) c'.recv_buffer ∧
      RingWf (bufLaw laws) c'.send_buffer ∧
      config.receive_bytes.val ≤ ((bufLaw laws).view c'.recv_buffer.storage).length ∧
      config.send_bytes.val ≤ ((bufLaw laws).view c'.send_buffer.storage).length ∧
      config.runs.val ≤ ((runsLaw laws).view c'.early.rows).length ∧
      config.runs.val ≤ ((runsLaw laws).view c'.sacked.rows).length ∧
      TcpLayerSackInv.SackBoardInv (runsLaw laws) c' ∧
      TcpLayerSackInv.RunsInv (runsLaw laws) c'.early c'.recv.next.val
        (min c'.recv.edge.val
          (c'.recv.next.val +
            (((bufLaw laws).view c'.recv_buffer.storage).length - c'.recv_buffer.len.val))) ∧
      c'.ack_delay_ms.val ≤ 200 ∧
      c'.challenge.count.val ≤ c'.settings.challenge_limit.val ∧
      (c'.state = .Closed →
        c'.owes = (match c'.reset with | conn.Reset.None => false | conn.Reset.Owed .. => true) ∧
        c'.timers.wake = seq.FAR ∧
        (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0) ∧
      (c'.state = .Listen →
        c'.timers.wake = seq.FAR ∧
        RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' ∧
        c'.generation.val > 0) ∧
      (HasFourTuple c'.state →
        seq.CYCLE.val ≤ c'.send.iss.val ∧
        c'.send.iss.val ≤ c'.send.una.val ∧
        c'.send.una.val ≤ c'.send.next.val ∧
        c'.send.next.val ≤ c'.send.max.val ∧
        c'.send.max.val < seq.LIMIT.val ∧
        (c'.send.max.val - c'.send.una.val + finRoom c'.send.fin ≤ 1073741826 ∧ sendEnd c' + 3 + isnRoom c' ≤ seq.LIMIT.val) ∧
        c'.send.window.val ≤ 1073741824 ∧
        c'.send.max_window.val ≤ 1073725440 ∧
        c'.agreed.send_shift.val ≤ 14 ∧
        c'.agreed.receive_shift.val ≤ 14 ∧
        seq.CYCLE.val ≤ c'.recv.irs.val ∧
        c'.recv.irs.val ≤ c'.recv.next.val ∧
        c'.recv.next.val ≤ c'.recv.edge.val ∧
        c'.recv.edge.val - c'.recv.next.val ≤ 1073741824 ∧
        c'.recv.edge.val - c'.recv.next.val ≤ 65535 * 2 ^ c'.agreed.receive_shift.val ∧
        c'.recv.edge.val < seq.LIMIT.val - 1 ∧
        (RttProofs.config c'.rtt_config).Valid ∧
        (RttProofs.tcp c'.rtt).Bounded ∧
        TxChecksumAndMtuOk c' ∧
        CongestionWf c'.congestion c'.cc.cubic ∧
        (∀ at' : U64, c'.send.fin = conn.Fin.Sent at' →
          (c'.send.una.val ≤ at'.val → at'.val = textStart c' + c'.send_buffer.len.val) ∧
          (at'.val < c'.send.una.val → c'.send_buffer.len.val = 0)) ∧
        c'.recv.edge.val - c'.recv.next.val ≤
          ((bufLaw laws).view c'.recv_buffer.storage).length - c'.recv_buffer.len.val ∧
        RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' ∧
          c'.generation.val > 0)) := by
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hwf := hRows.slot_wf at_ c hslot
  have w_rb := hwf.recv_storage
  have w_er := hwf.early_rows
  have w_ss := (hwf.connected hft).send_shift_le
  have w_rs := (hwf.connected hft).receive_shift_le
  have w_cirs := (hwf.connected hft).irs_min
  have w_in := (hwf.connected hft).irs_le_next
  have hle := (hwf.connected hft).next_le_edge
  have w_e30 := (hwf.connected hft).window_limit
  have w_esh := (hwf.connected hft).window_fits_shift
  have hedge := (hwf.connected hft).edge_lt_limit
  have o_os := (hwf.connected hft).outstanding_since
  have w_fin := (hwf.connected hft).fin_sent
  have hroom := (hwf.connected hft).window_storage
  have w_ex := (hwf.connected hft).matched
  obtain ⟨_, -, -, w_gpos⟩ := w_ex
  obtain ⟨c5, c6, -, hk, -, hx, htIn, htOut⟩ := goStep_slice_recv_tail hRows hslot hmatch0 env hrecv hseg
    hdisc hce hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry history hfin hverd hce_back hbytes hdata
    samp hsamp
  obtain ⟨h5recv, -, -, h5st, h5agr, h5gen, -, -, -, -, -, -, -, -, -, -, -,
    stageRing, stageRuns, _⟩ := hk
  obtain ⟨r_sk, r_sb, r_ad, r_ch, r_wn, r_mw, r_tx, r_cg, ring, capacity,
    issFloor, issUna, unaNext, nextMax, maxLimit, flightLimit, rttConfig, rttBound, finGeometry, -⟩ :=
    go_slice_slot_rest hRows hslot hmatch0 env hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd
      hbytes
  obtain ⟨-, -, -, -, -, -, -, htext, -, geo, -⟩ := hx
  obtain ⟨b_nge, b_nle, b_edge, b_irs, b_wf, b_slen, b_elen, b_room, b_runs, b_above⟩ := geo
  have b_fin : c6.recv.fin = c5.recv.fin := by rw [htext]
  have b_agr : c6.agreed = c5.agreed := by rw [htext]
  have b_st : c6.state = c5.state := by rw [htext]
  simp only [stageRing] at b_slen
  simp only [stageRuns] at b_elen
  simp only [h5recv] at b_nge b_edge b_irs
  have h6st : TcpLayerTopDataGeneralGoTakesText.AckMove c.state c6.state := h5st.trans_eq b_st
  obtain ⟨ao, ow, hc'⟩ : ∃ ao ow, c' = { c6 with incarnation.ack_owed := ao, owes := ow } := by
    have hcl6 : c6.state ≠ .Closed := by
      rcases h6st.takesText hest with e | e | e <;> rw [e] <;> intro hh <;> cases hh
    cases hin : rxInWin c arv.segment
    · exact ⟨true, true, htOut hin⟩
    · obtain ⟨u, -, h⟩ := (htIn hin).2 hcl6
      exact ⟨_, _, h⟩
  have finalState : TcpLayerTopDataGeneralGoTakesText.AckMove c.state c'.state := h6st.trans_eq (by rw [hc'])
  have e_recv : c'.recv = c6.recv := by rw [hc']
  have e_buffer : c'.recv_buffer = c6.recv_buffer := by rw [hc']
  have e_early : c'.early = c6.early := by rw [hc']
  have e_agr : c'.agreed = c.agreed := by rw [hc']; exact b_agr.trans h5agr
  have e_gen : c'.generation = c.generation := by
    rw [hc']; show c6.generation = c.generation
    rw [← h5gen, htext]
  have hev : c6.recv.edge.val = c.recv.edge.val := by rw [b_edge]
  refine ⟨by rw [e_recv, b_fin, h5recv]; exact hrfin, ?_, fun hm' => ?_⟩
  · rw [e_recv, e_early]
    exact b_above
  refine ⟨by rw [e_buffer]; exact b_wf, ring,
    by rw [e_buffer, b_slen]; exact w_rb, capacity,
    by rw [e_early, b_elen]; exact w_er, r_sk, r_sb, by rw [e_recv, e_early, e_buffer]; exact b_runs, r_ad, r_ch,
    (fun hh => absurd hh (finalState.takesText hest).ne_closed),
    (fun hh => absurd hh (finalState.takesText hest).ne_listen),
    fun _ => ?_⟩
  refine ⟨issFloor, issUna, unaNext, nextMax, maxLimit, flightLimit, r_wn, r_mw,
    by rw [e_agr]; exact w_ss, by rw [e_agr]; exact w_rs,
    by rw [e_recv, b_irs]; exact w_cirs, by rw [e_recv, b_irs]; omega,
    by rw [e_recv]; exact b_nle, by rw [e_recv]; omega,
    by rw [e_recv, e_agr]; exact Nat.le_trans (by omega) w_esh,
    by rw [e_recv, hev]; exact hedge, rttConfig, rttBound,
    r_tx, r_cg, finGeometry, by rw [e_recv, e_buffer]; exact b_room, hm', by rw [e_gen]; exact w_gpos⟩

#print axioms go_slice_slot_wf

end TcpLayerTopDataGeneralGoHost
