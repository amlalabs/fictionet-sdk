import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.AdvanceUnaColdAckStorage
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveFinSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Helpers
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Hold.Early
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Hold.FinMask
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Take.Text
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Ops
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Steps
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.ListenSynWouldOweResetDecoded
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has

/-! # TcpLayerTopCloseArriveTextSpec: arrive_text on an open row: total spec with timers and frame -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveSyncSpec TcpLayerTopCloseArriveAckSpec
open TcpLayerTopCloseArriveUnaSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
open TcpLayerTopDataRunsMem (inBoard)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTextSpec

section ConnText
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
export TcpLayerTier1 (hold_fin_cases)

theorem arrive_text_open_total_timer_spec (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hno_fin : c.recv.fin = false)
    (hcms : ColdMaskSound c) (hwfB : RingWf lwB c.recv_buffer)
    (hearly : TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hnext_le : c.recv.next.val ≤ c.recv.edge.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val) (hedge_lim : c.recv.edge.val < seq.LIMIT.val)
    (hat_fit : seg.at.val + seg.text.val ≤ bytes.length)
    (hskip_usize : ∀ pos : U64, seq.lift_seq c.recv.next seg.seq = ok pos →
      c.recv.next.val - pos.val < 2 ^ UScalarTy.Usize.numBits)
    (hnk : ¬ TcpLayerArrive.KeptFin c) (htext : seg.text.val < 2 ^ 62) :
    ∃ c' : conn.Conn B E,
      arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok c' ∧
      ColdMaskSound c' ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (match c'.state with | .Closed => 0 | _ => (c.cold_mask.val &&& conn.COLD_DEFERRED.val)) ∧
      RingWf lwB c'.recv_buffer ∧
      (lwB.view c'.recv_buffer.storage).length = (lwB.view c.recv_buffer.storage).length ∧
      (lwB.view c'.send_buffer.storage).length = (lwB.view c.send_buffer.storage).length ∧
      (lwE.view c'.early.rows).length = (lwE.view c.early.rows).length ∧
      (lwE.view c'.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
      -- RCV.NXT stays at most the receive edge, so the closing `reset` never runs
      (c'.recv.next.val < seq.LIMIT.val ∧ c'.recv.edge = c.recv.edge ∧
        c'.recv.next.val ≤ c'.recv.edge.val ∧
        TcpLayerSackInv.RunsInv lwE c'.early c'.recv.next.val
          (min c'.recv.edge.val (c'.recv.next.val + ((lwB.view c'.recv_buffer.storage).length - c'.recv_buffer.len.val)))) ∧
      (c'.timers.persist = c.timers.persist ∨ c'.timers.persist = seq.FAR) ∧
      (c'.timers.persist ≠ seq.FAR → c'.send.next = c.send.next ∧ c'.send.una = c.send.una) ∧
      c'.now = c.now ∧ c'.rtt = c.rtt ∧
      (c'.timers.retransmit = c.timers.retransmit ∨
        (c'.state = .TimeWait ∧ c'.timers.retransmit = seq.FAR) ∨
        (c'.state = .Closed ∧ c'.timers.retransmit = seq.FAR)) := by
  have hc_st : { c with incarnation.state := c.state } = c := by cases c; rfl
  have hst_m : (match c.state with
      | .Closed => ok (conn.State.Closed, false) | .Listen => ok (conn.State.Listen, false)
      | .SynSent => ok (conn.State.SynSent, false) | .SynReceived => ok (conn.State.SynReceived, false)
      | .Established => ok (conn.State.Established, true) | .FinWait1 => ok (conn.State.FinWait1, true)
      | .FinWait2 => ok (conn.State.FinWait2, true) | .CloseWait => ok (conn.State.CloseWait, false)
      | .Closing => ok (conn.State.Closing, false) | .LastAck => ok (conn.State.LastAck, false)
      | .TimeWait => ok (conn.State.TimeWait, false)) = ok (c.state, true) := by
    rcases hstate with h | h | h <;> rw [h]
  have hlim_val : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  have hlim62 : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  obtain ⟨pos, hpos, hposv⟩ := ok_of_spec (lift_seq_spec c.recv.next seg.seq (by omega))
  have hsyn_le : (core.convert.num.FromU64Bool.from ((seg.flags &&& arrive.SYN) != 0#u8)).val ≤ 1 := by
    cases ((seg.flags &&& arrive.SYN) != 0#u8) <;> decide
  have hpos_le : pos.val ≤ c.recv.next.val + 2 ^ 31 := by
    rw [hposv]; unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist; split <;> omega
  obtain ⟨tpos, htpos, htposv⟩ := add_ok pos (core.convert.num.FromU64Bool.from ((seg.flags &&& arrive.SYN) != 0#u8))
    (by rw [u64_max_eq]; omega)
  have hbuf_lt : c.recv_buffer.len.val < 2 ^ 64 - 1 := by
    have h1 := hwfB.2.1; have h2 := hwfB.1
    have hmax_le : Usize.max < 2 ^ 64 := by
      rw [Usize.max_def]; rcases System.Platform.numBits_eq with h | h <;> simp [Usize.numBits, h]
    omega
  -- Step 1: note_urgent
  have hs1 : ∃ s1 : conn.Conn B E,
      (if (((seg.flags &&& arrive.URG) != 0#u8) && true) && (¬ c.recv.fin) then
        arrive.Conn.note_urgent iR iM eR eM c seg c.recv.next
       else ok c) = ok s1 ∧
      s1.state = c.state ∧ ColdMaskSound s1 ∧
      (s1.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      s1.recv.next = c.recv.next ∧ s1.recv.edge = c.recv.edge ∧ s1.recv_buffer = c.recv_buffer ∧
      s1.recv.fin = c.recv.fin ∧ s1.early = c.early ∧
      s1.send = c.send ∧ s1.send_buffer = c.send_buffer ∧
      s1.sacked = c.sacked ∧ s1.timers.persist = c.timers.persist ∧
      s1.timers.retransmit = c.timers.retransmit ∧ s1.now = c.now ∧ s1.rtt = c.rtt ∧
      s1.recv_cold.early_fin = c.recv_cold.early_fin := by
    by_cases hurg : (((seg.flags &&& arrive.URG) != 0#u8) && true) && (¬ c.recv.fin)
    · obtain ⟨cm1, up1, reps1, rc1, hnu, hdef1, hcms1, _, _, _, _, _, _, _, _⟩ :=
        note_urgent_total_spec iR iM eR eM c seg c.recv.next hrx_lim hbuf_lt hcms
      exact ⟨{ c with incarnation.cold_mask := cm1, incarnation.recv := { c.recv with urgent := up1 }, reports := reps1, incarnation.recv_cold := rc1 },
        by simp only [hurg, ↓reduceIte, hnu], rfl, hcms1, hdef1,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        TcpLayerArrive.note_urgent_early_fin iR iM eR eM c _ seg _ hnu⟩
    · exact ⟨c, by simp only [hurg, Bool.false_eq_true, ↓reduceIte], rfl, hcms, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨s1, hs1_ok, h1_st, h1_cms, h1_def, h1_nxt, h1_ed, h1_buf, h1_fin, h1_ear, h1_snd, h1_sbuf, h1_sk, h1_persist, h1_retransmit, h1_now, h1_rtt, h1_ef⟩ := hs1
  have hnk1 : ¬ TcpLayerArrive.KeptFin s1 := by
    unfold TcpLayerArrive.KeptFin at hnk ⊢; rw [h1_ef, h1_ed, h1_nxt]; exact hnk
  -- Step 2: take_text / zero-length check
  have hs2 : ∃ (s2 : conn.Conn B E) (whole : Bool),
      (if true && (seg.text > 0#usize) then do
        let i1 ← conn.Conn.receive_window iR iM eR eM s1
        if i1 > 0#u64 then do
          let (w1, s3) ← arrive.Conn.take_text iR iM eR eM s1 seg bytes tpos
          ok (s3, w1)
        else ok (s1, false)
       else do
        let (b2, b3) ← if tpos = s1.recv.next then ok (s1.ack_owed, true)
          else do
            let b4 ← arrive.has seg.flags arrive.FIN
            let b5 ← if b4 && (tpos > s1.recv.next) then ok true else ok s1.ack_owed
            ok (b5, false)
        ok ({ s1 with incarnation.ack_owed := b2 }, b3)) = ok (s2, whole) ∧
      s2.state = c.state ∧ ColdMaskSound s2 ∧
      (s2.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      RingWf lwB s2.recv_buffer ∧
      (lwB.view s2.recv_buffer.storage).length = (lwB.view c.recv_buffer.storage).length ∧
      s2.recv.edge = c.recv.edge ∧ s2.recv.next.val ≤ s2.recv.edge.val ∧
      s2.recv.fin = false ∧
      (((seg.flags &&& arrive.FIN) != 0#u8 ∧ whole = true ∧ s2.recv.next.val < s2.recv.edge.val) ∨
        TcpLayerSackInv.RunsInv lwE s2.early s2.recv.next.val
          (min s2.recv.edge.val (s2.recv.next.val + ((lwB.view s2.recv_buffer.storage).length - s2.recv_buffer.len.val)))) ∧
      (lwE.view s2.early.rows).length = (lwE.view c.early.rows).length ∧
      s2.send = c.send ∧ s2.send_buffer = c.send_buffer ∧
      s2.sacked = c.sacked ∧ s2.timers.persist = c.timers.persist ∧
      s2.timers.retransmit = c.timers.retransmit ∧ s2.now = c.now ∧ s2.rtt = c.rtt := by
    by_cases htxt : true && (seg.text > 0#usize)
    · obtain ⟨win, hwin, hwinv⟩ := receive_window_total iR iM eR eM s1
      by_cases hwpos : win > 0#u64
      · have hsk_u : s1.recv.next.val - tpos.val < 2 ^ UScalarTy.Usize.numBits := by
          rw [h1_nxt]; have := hskip_usize pos hpos; omega
        obtain ⟨whole, ao, ch, cm2, tm2, nxt2, buf2, unack2, ear2, rc2, htt,
          _, hle2, hcp2, hwf2, _, _, hear2, hcapE2, hdef2, hcms2, retransmit2, _, persist2, _, _, _, _, _⟩ :=
          take_text_total_spec iR iM eR eM lwB lwE s1 seg bytes tpos h1_cms
            (by rw [h1_buf]; exact hwfB) (by rw [h1_ear, h1_nxt, h1_ed, h1_buf]; exact hearly)
            (by rw [h1_nxt, h1_ed]; exact hnext_le) (by rw [h1_ed]; omega) hat_fit hsk_u hnk1
        refine ⟨{ s1 with
            incarnation.ack_owed := ao, changed := ch, incarnation.cold_mask := cm2, incarnation.timers := tm2,
            incarnation.recv := { s1.recv with next := nxt2, unacknowledged := unack2 }, recv_buffer := buf2, early := ear2,
            incarnation.recv_cold := rc2 }, whole,
          by simp only [htxt, ↓reduceIte, hwin, bind_ok, hwpos, htt, uncurry_apply_pair],
          h1_st, hcms2, hdef2.trans h1_def, hwf2, by dsimp only; rw [hcp2, h1_buf], h1_ed,
          by dsimp only; exact hle2, h1_fin.trans hno_fin,
          by dsimp only; exact hear2, by dsimp only; rw [hcapE2, h1_ear], h1_snd, h1_sbuf, h1_sk, persist2.trans h1_persist, retransmit2.trans h1_retransmit, h1_now, h1_rtt⟩
      · refine ⟨s1, false, by simp only [htxt, ↓reduceIte, hwin, bind_ok, hwpos],
          h1_st, h1_cms, h1_def, by rw [h1_buf]; exact hwfB, by rw [h1_buf], h1_ed,
          by rw [h1_nxt, h1_ed]; exact hnext_le, h1_fin.trans hno_fin,
          Or.inr (by rw [h1_ear, h1_nxt, h1_ed, h1_buf]; exact hearly), by rw [h1_ear], h1_snd, h1_sbuf, h1_sk, h1_persist, h1_retransmit, h1_now, h1_rtt⟩
    · by_cases heq : tpos = s1.recv.next
      · refine ⟨{ s1 with incarnation.ack_owed := s1.ack_owed }, true, by simp only [htxt, Bool.false_eq_true, ↓reduceIte, heq, bind_ok, uncurry_apply_pair],
          h1_st, h1_cms, h1_def, by rw [h1_buf]; exact hwfB, by rw [h1_buf], h1_ed,
          by rw [h1_nxt, h1_ed]; exact hnext_le, h1_fin.trans hno_fin,
          Or.inr (by rw [h1_ear, h1_nxt, h1_ed, h1_buf]; exact hearly), by rw [h1_ear], h1_snd, h1_sbuf, h1_sk, h1_persist, h1_retransmit, h1_now, h1_rtt⟩
      · set ao2 := if ((seg.flags &&& arrive.FIN) != 0#u8) && (tpos > s1.recv.next) then true else s1.ack_owed
        have hao2 : (if ((seg.flags &&& arrive.FIN) != 0#u8) && (tpos > s1.recv.next) then ok true else ok s1.ack_owed) = ok ao2 := by
          dsimp only [ao2]; split <;> rfl
        have hcms2 : ColdMaskSound { s1 with incarnation.ack_owed := ao2 } := by constructor <;> [exact h1_cms.1; exact h1_cms.2]
        refine ⟨{ s1 with incarnation.ack_owed := ao2 }, false,
          by simp only [htxt, Bool.false_eq_true, ↓reduceIte, heq, TcpLayerHas.has_eq, bind_ok, hao2, uncurry_apply_pair],
          h1_st, hcms2, h1_def, by rw [h1_buf]; exact hwfB, by rw [h1_buf], h1_ed,
          by rw [h1_nxt, h1_ed]; exact hnext_le, h1_fin.trans hno_fin,
          Or.inr (by rw [h1_ear, h1_nxt, h1_ed, h1_buf]; exact hearly), by rw [h1_ear], h1_snd, h1_sbuf, h1_sk, h1_persist, h1_retransmit, h1_now, h1_rtt⟩
  obtain ⟨s2, whole, hs2_ok, h2_st, h2_cms, h2_def, h2_bwf, h2_bcap, h2_ed, h2_nle, h2_fin, h2_ear_or, h2_ecap, h2_snd, h2_sbuf, h2_sk, h2_persist, h2_retransmit, h2_now, h2_rtt⟩ := hs2
  -- Step 3: arrive_fin if FIN && whole
  have hs3 : ∃ s3 : conn.Conn B E,
      (if ((seg.flags &&& arrive.FIN) != 0#u8) && whole then
        if s2.recv.fin || (s2.recv.next < s2.recv.edge) then arrive.Conn.arrive_fin iR iM eR eM s2
        else ok { s2 with incarnation.ack_owed := true }
       else if ((seg.flags &&& arrive.FIN) != 0#u8) && true then do
         let i2 ← tpos + UScalar.cast .U64 seg.text
         arrive.Conn.hold_fin iR iM eR eM s2 i2
       else ok s2) = ok s3 ∧
      s3.state ≠ .Closed ∧ s3.state ≠ .SynReceived ∧ ColdMaskSound s3 ∧
      (s3.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      RingWf lwB s3.recv_buffer ∧
      (lwB.view s3.recv_buffer.storage).length = (lwB.view c.recv_buffer.storage).length ∧
      (lwB.view s3.send_buffer.storage).length = (lwB.view c.send_buffer.storage).length ∧
      (lwE.view s3.early.rows).length = (lwE.view c.early.rows).length ∧
      (lwE.view s3.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
      s3.recv.edge = c.recv.edge ∧
      s3.recv.next.val ≤ s3.recv.edge.val ∧
      TcpLayerSackInv.RunsInv lwE s3.early s3.recv.next.val
        (min s3.recv.edge.val (s3.recv.next.val + ((lwB.view s3.recv_buffer.storage).length - s3.recv_buffer.len.val))) := by
    have h2_nc : s2.state ≠ .Closed := by rw [h2_st]; rcases hstate with h | h | h <;> (rw [h]; intro hx; cases hx)
    have h2_nsr : s2.state ≠ .SynReceived := by rw [h2_st]; rcases hstate with h | h | h <;> (rw [h]; intro hx; cases hx)
    by_cases hfw : ((seg.flags &&& arrive.FIN) != 0#u8) && whole
    · by_cases hroom : s2.recv.fin || (s2.recv.next < s2.recv.edge)
      · have live : s2.recv.next.val < seq.LIMIT.val :=
          Nat.lt_of_le_of_lt h2_nle (by rw [h2_ed]; exact hedge_lim)
        obtain ⟨s3, haf, hrf_t, hrf_f⟩ := arrive_fin_spec iR iM eR eM s2 live
        cases hrf : s2.recv.fin with
        | true => rw [h2_fin] at hrf; cases hrf
        | false =>
          obtain ⟨next1, hnxt1v, cm3, hdef3, hcms3, hest, hfw1, hfw2, hoth⟩ := hrf_f hrf
          have hroom_lt : s2.recv.next.val < s2.recv.edge.val := by simpa [hrf] using hroom
          change next1.val = s2.recv.next.val + 1 at hnxt1v
          have hnext1_le : next1.val ≤ s2.recv.edge.val := by omega
          have hcms_zero_early : ∀ (x : conn.Conn B E),
              x.early = { s2.early with len := 0#usize, dropped := 0#u64 } →
              (lwE.view x.early.rows).length = (lwE.view c.early.rows).length ∧
              TcpLayerSackInv.RunsInv lwE x.early x.recv.next.val
                (min x.recv.edge.val (x.recv.next.val + ((lwB.view x.recv_buffer.storage).length - x.recv_buffer.len.val))) := by
            intro x hx
            refine ⟨by rw [hx, h2_ecap], ?_⟩
            have h0 : x.early.len.val = 0 := by rw [hx]; rfl
            refine ⟨by rw [h0]; exact Nat.zero_le _, ?_, fun y hy => by simp [TcpLayerSackInv.boardOf, h0] at hy⟩
            simp [TcpLayerSackInv.boardOf, h0]; trivial
          have hcms_state_eq : ∀ (x : conn.Conn B E),
              (x.state = .CloseWait ∨ x.state = .Closing ∨ x.state = .TimeWait) →
              x.tos = s2.tos → x.hop_limit = s2.hop_limit → x.ecn = s2.ecn →
              x.agreed = s2.agreed → x.send_cold = s2.send_cold → x.congestion = s2.congestion →
              x.send = s2.send → x.early = { s2.early with len := 0#usize, dropped := 0#u64 } →
              x.settings.algorithm = s2.settings.algorithm →
              x.sacked = s2.sacked → x.reopen.from_tw = s2.reopen.from_tw →
              x.retrans = s2.retrans → x.recv_cold = s2.recv_cold → x.cold_mask = cm3 →
              ColdMaskSound x := by
            intro x hxst htos hhl hecn hag hsc hcg hsnd hear hcc hsk hftw hret hrc hcm
            constructor
            · intro htx
              rw [hcm]
              exact hcms3.1 (coldTx_mono htx fun clear => clear.frame htos hhl hecn hag (by rw [hsc]) (by rw [hsc])
                (recovery := by rw [hcg]; exact clear.recovery)
                (window := fun shut => by
                  have := clear.window (by rw [← hsnd]; exact shut)
                  rcases hstate with hs | hs | hs <;> simp_all)
                (early := by rw [hear]; rfl) (sacked := by rw [hsk]; exact clear.sacked))
            · intro hrx
              rw [hcm]; apply hcms3.2
              unfold coldRx at hrx ⊢; dsimp only
              rw [hsc, hcg, hsk, hftw, hret, hecn, hag, hcc, hrc] at hrx
              exact hrx
          -- Dispatch on s2.state = Established | FinWait1 | FinWait2:
          rw [hrf] at hroom
          rcases hstate with hst | hst | hst
          · -- Established -> CloseWait
            obtain ⟨h_off, h_on⟩ := hest (h2_st.trans hst)
            have hs3_fields : s3.state = .CloseWait ∧ ColdMaskSound s3 ∧
                (s3.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
                s3.recv = { s2.recv with next := next1, fin := true } ∧
                s3.early = { s2.early with len := 0#usize, dropped := 0#u64 } ∧
                s3.recv_buffer = s2.recv_buffer ∧ s3.send_buffer = s2.send_buffer ∧ s3.sacked = s2.sacked := by
              cases hid : s2.idle with
              | Off =>
                have heq := h_off hid
                refine ⟨by rw [heq], hcms_state_eq s3 (Or.inl (by rw [heq])) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
                    (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
                    (by rw [heq]) (by rw [heq]) (by rw [heq]),
                  by rw [heq]; exact hdef3.trans h2_def, by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq]⟩
              | On =>
                obtain ⟨_, _, heq, _, _⟩ := h_on hid
                refine ⟨by rw [heq], hcms_state_eq s3 (Or.inl (by rw [heq])) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
                    (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
                    (by rw [heq]) (by rw [heq]) (by rw [heq]),
                  by rw [heq]; exact hdef3.trans h2_def, by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq]⟩
            obtain ⟨hst3, hcms3', hdef3', hrcv3, hearly3, hbuf3, hsnd3, hsk3⟩ := hs3_fields
            have hea := hcms_zero_early s3 hearly3
            refine ⟨s3, (by simp only [hfw, hroom, ↓reduceIte]; exact haf), (by rw [hst3]; intro hx; cases hx), (by rw [hst3]; intro hx; cases hx),
              hcms3', hdef3', by rw [hbuf3]; exact h2_bwf, by rw [hbuf3]; exact h2_bcap,
              by rw [hsnd3, h2_sbuf], hea.1, by rw [hsk3, h2_sk], by rw [hrcv3]; exact h2_ed,
              ⟨by rw [hrcv3]; exact hnext1_le, hea.2⟩⟩
          · -- FinWait1 -> Closing | TimeWait
            obtain ⟨h_nq, h_snt⟩ := hfw1 (h2_st.trans hst)
            have hs3_fields : s3.state ≠ .Closed ∧ s3.state ≠ .SynReceived ∧ ColdMaskSound s3 ∧
                (s3.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
                s3.recv = { s2.recv with next := next1, fin := true } ∧
                s3.early = { s2.early with len := 0#usize, dropped := 0#u64 } ∧
                s3.recv_buffer = s2.recv_buffer ∧ s3.send_buffer = s2.send_buffer ∧ s3.sacked = s2.sacked := by
              cases hfin : s2.send.fin with
              | None | Queued =>
                obtain ⟨h_off, h_on⟩ := h_nq (by simp [hfin])
                cases hid : s2.idle with
                | Off =>
                  have heq := h_off hid
                  refine ⟨(by rw [heq]; intro hx; cases hx), (by rw [heq]; intro hx; cases hx),
                    hcms_state_eq s3 (Or.inr (Or.inl (by rw [heq]))) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
                      (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
                      (by rw [heq]) (by rw [heq]) (by rw [heq]),
                    by rw [heq]; exact hdef3.trans h2_def, by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq]⟩
                | On =>
                  obtain ⟨_, _, heq, _, _⟩ := h_on hid
                  refine ⟨(by rw [heq]; intro hx; cases hx), (by rw [heq]; intro hx; cases hx),
                    hcms_state_eq s3 (Or.inr (Or.inl (by rw [heq]))) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
                      (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
                      (by rw [heq]) (by rw [heq]) (by rw [heq]),
                    by rw [heq]; exact hdef3.trans h2_def, by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq]⟩
              | Sent at' =>
                obtain ⟨h_gt, h_ngt⟩ := h_snt at' hfin
                by_cases hgt : s2.send.una.val > at'.val
                · obtain ⟨_, heq, _, _, _, _, _, _⟩ := h_gt hgt
                  refine ⟨(by rw [heq]; intro hx; cases hx), (by rw [heq]; intro hx; cases hx),
                    hcms_state_eq s3 (Or.inr (Or.inr (by rw [heq]))) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
                      (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
                      (by rw [heq]) (by rw [heq]) (by rw [heq]),
                    by rw [heq]; exact hdef3.trans h2_def, by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq]⟩
                · obtain ⟨h_off, h_on⟩ := h_ngt hgt
                  cases hid : s2.idle with
                  | Off =>
                    have heq := h_off hid
                    refine ⟨(by rw [heq]; intro hx; cases hx), (by rw [heq]; intro hx; cases hx),
                      hcms_state_eq s3 (Or.inr (Or.inl (by rw [heq]))) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
                        (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
                        (by rw [heq]) (by rw [heq]) (by rw [heq]),
                      by rw [heq]; exact hdef3.trans h2_def, by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq]⟩
                  | On =>
                    obtain ⟨_, _, heq, _, _⟩ := h_on hid
                    refine ⟨(by rw [heq]; intro hx; cases hx), (by rw [heq]; intro hx; cases hx),
                      hcms_state_eq s3 (Or.inr (Or.inl (by rw [heq]))) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
                        (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
                        (by rw [heq]) (by rw [heq]) (by rw [heq]),
                      by rw [heq]; exact hdef3.trans h2_def, by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq]⟩
            obtain ⟨hnc3, hnsr3, hcms3', hdef3', hrcv3, hearly3, hbuf3, hsnd3, hsk3⟩ := hs3_fields
            have hea := hcms_zero_early s3 hearly3
            refine ⟨s3, (by simp only [hfw, hroom, ↓reduceIte]; exact haf), hnc3, hnsr3,
              hcms3', hdef3', by rw [hbuf3]; exact h2_bwf, by rw [hbuf3]; exact h2_bcap,
              by rw [hsnd3, h2_sbuf], hea.1, by rw [hsk3, h2_sk], by rw [hrcv3]; exact h2_ed,
              ⟨by rw [hrcv3]; exact hnext1_le, hea.2⟩⟩
          · -- FinWait2 -> TimeWait
            obtain ⟨_, heq, _, _, _, _, _, _⟩ := hfw2 (h2_st.trans hst)
            have hea := hcms_zero_early s3 (by rw [heq])
            refine ⟨s3, (by simp only [hfw, hroom, ↓reduceIte]; exact haf), (by rw [heq]; intro hx; cases hx), (by rw [heq]; intro hx; cases hx),
              hcms_state_eq s3 (Or.inr (Or.inr (by rw [heq]))) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
                (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
                (by rw [heq]) (by rw [heq]) (by rw [heq]),
              by rw [heq]; exact hdef3.trans h2_def, by rw [heq]; exact h2_bwf, by rw [heq]; exact h2_bcap,
              by rw [heq, h2_sbuf], hea.1, by rw [heq, h2_sk], by rw [heq]; exact h2_ed,
              ⟨by rw [heq]; exact hnext1_le, hea.2⟩⟩
      · have hnr : ¬ (s2.recv.next.val < s2.recv.edge.val) := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hroom; exact hroom.2
        have hear2 : TcpLayerSackInv.RunsInv lwE s2.early s2.recv.next.val
            (min s2.recv.edge.val (s2.recv.next.val + ((lwB.view s2.recv_buffer.storage).length - s2.recv_buffer.len.val))) := by
          rcases h2_ear_or with ⟨_, _, hlt⟩ | hinv
          · exact absurd hlt hnr
          · exact hinv
        have hcms3 : ColdMaskSound { s2 with incarnation.ack_owed := true } := by constructor <;> [exact h2_cms.1; exact h2_cms.2]
        refine ⟨{ s2 with incarnation.ack_owed := true }, by simp only [hfw, hroom, Bool.false_eq_true, ↓reduceIte], h2_nc, h2_nsr, hcms3, h2_def,
          h2_bwf, h2_bcap, by rw [h2_sbuf], h2_ecap, by rw [h2_sk], h2_ed, ⟨h2_nle, hear2⟩⟩
    · have hear2 : TcpLayerSackInv.RunsInv lwE s2.early s2.recv.next.val
          (min s2.recv.edge.val (s2.recv.next.val + ((lwB.view s2.recv_buffer.storage).length - s2.recv_buffer.len.val))) := by
        rcases h2_ear_or with ⟨h1, h2, _⟩ | hinv
        · exfalso; apply hfw; simp only [Bool.and_eq_true, h1, h2, and_self]
        · exact hinv
      by_cases hhf : ((seg.flags &&& arrive.FIN) != 0#u8) = true
      · obtain ⟨i2, hi2, -⟩ := add_ok tpos (UScalar.cast .U64 seg.text) (by
          have : (UScalar.cast .U64 seg.text).val = seg.text.val := cast_u64_usize seg.text
          rw [u64_max_eq, this]; omega)
        obtain ⟨s3, hs3, hcases3⟩ := TcpLayerTier1.hold_fin_exact iR iM lwE s2 i2 hear2.len_le
        have hwh : whole = false := by
          cases hw : whole
          · rfl
          · exfalso; apply hfw; rw [hhf, hw]; rfl
        have hrun : (do
            let at_ ← tpos + UScalar.cast .U64 seg.text
            arrive.Conn.hold_fin iR iM eR eM s2 at_) = ok s3 := by
          rw [hi2, bind_ok, hs3]
        obtain ⟨hcms3, hdef3⟩ := hold_fin_mask iR iM eR eM s2 s3 i2 hs3
        replace hcms3 := hcms3 h2_cms
        have old := TcpLayerSackInv.runsInv_to_sliceRunsOk hear2
        rcases hcases3 with ⟨e, -⟩ |
          ⟨-, -, -, index, run, hidx, hget, hend, -, ⟨hstart, tbl, n, hn, hview, e⟩ | ⟨-, _, -, e⟩⟩
        · refine ⟨s3, by simp only [hwh, hhf, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hrun],
            by rw [e]; exact h2_nc, by rw [e]; exact h2_nsr, by rw [e]; exact h2_cms, by rw [e]; exact h2_def,
            by rw [e]; exact h2_bwf, by rw [e]; exact h2_bcap, by rw [e, h2_sbuf], by rw [e]; exact h2_ecap,
            by rw [e, h2_sk], by rw [e]; exact h2_ed, by rw [e]; exact ⟨h2_nle, hear2⟩⟩
        · refine ⟨s3, by simp only [hwh, hhf, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hrun],
            by rw [e]; exact h2_nc, by rw [e]; exact h2_nsr, hcms3, hdef3.trans h2_def,
            by rw [e]; exact h2_bwf, by rw [e]; exact h2_bcap, by rw [e, h2_sbuf],
            by rw [e]; show (lwE.view tbl).val.length = _; rw [hview, List.length_set]; exact h2_ecap,
            by rw [e, h2_sk], by rw [e]; exact h2_ed, ?_⟩
          rw [e]
          refine ⟨h2_nle, TcpLayerSackInv.sliceRunsOk_to_runsInv ?_⟩
          show TcpLayerSackInv.SliceRunsOk (lwE.view tbl).val n.val _ _
          rw [hview, hn]
          exact TcpLayerTopDataRunsMem.sliceRunsOk_cut old index.val run i2 hidx hget hstart hend
        · refine ⟨s3, by simp only [hwh, hhf, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hrun],
            by rw [e]; exact h2_nc, by rw [e]; exact h2_nsr, hcms3, hdef3.trans h2_def,
            by rw [e]; exact h2_bwf, by rw [e]; exact h2_bcap, by rw [e, h2_sbuf], by rw [e]; exact h2_ecap,
            by rw [e, h2_sk], by rw [e]; exact h2_ed, ?_⟩
          rw [e]
          refine ⟨h2_nle, TcpLayerSackInv.sliceRunsOk_to_runsInv ?_⟩
          exact ⟨hidx.le.trans old.le_len,
            fun i hi => old.bounds i (by have hi' : i < index.val := hi; omega),
            fun i hi => old.apart i (by have hi' : i + 1 < index.val := hi; omega)⟩
      · have hhf' : ((seg.flags &&& arrive.FIN) != 0#u8) = false := Bool.eq_false_iff.mpr hhf
        refine ⟨s2, by simp only [hhf', Bool.and_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte], h2_nc, h2_nsr, h2_cms, h2_def,
          h2_bwf, h2_bcap, by rw [h2_sbuf], h2_ecap, by rw [h2_sk], h2_ed, ⟨h2_nle, hear2⟩⟩
  obtain ⟨s3, hs3_ok, h3_nc, -, h3_cms, h3_def, h3_bwf, h3_bcap, h3_sbcap, h3_ecap, h3_skcap, h3_ed, hnle, hear3⟩ := hs3
  have h3_frame : s3.send = c.send ∧
      (s3.timers.persist = c.timers.persist ∨ s3.timers.persist = seq.FAR) ∧
      s3.now = c.now ∧ s3.rtt = c.rtt ∧
      (s3.timers.retransmit = c.timers.retransmit ∨
        s3.state = .TimeWait ∧ s3.timers.retransmit = seq.FAR) := by
    by_cases fin : ((seg.flags &&& arrive.FIN) != 0#u8) && whole
    · by_cases room : s2.recv.fin || (s2.recv.next < s2.recv.edge)
      · have called : arrive.Conn.arrive_fin iR iM eR eM s2 = ok s3 := by
          simpa only [fin, room, ↓reduceIte] using hs3_ok
        obtain ⟨sender, timer, clock, rtt, retransmit⟩ := arrive_fin_open_timer_frame iR iM eR eM s2 s3
          (by rw [h2_st]; exact hstate) h2_fin (by rw [h2_ed] at h2_nle; omega) called
        refine ⟨sender.trans h2_snd, ?_, clock.trans h2_now, rtt.trans h2_rtt, ?_⟩
        · rcases timer with same | clear
          · exact Or.inl (same.trans h2_persist)
          · exact Or.inr clear
        · exact retransmit.imp_left (fun same => same.trans h2_retransmit)
      · have same : { s2 with incarnation.ack_owed := true } = s3 := by
          simpa only [fin, room, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] using hs3_ok
        rw [← same]
        exact ⟨h2_snd, Or.inl h2_persist, h2_now, h2_rtt, Or.inl h2_retransmit⟩
    · by_cases hhf : ((seg.flags &&& arrive.FIN) != 0#u8) = true
      · obtain ⟨i2, hi2, -⟩ := add_ok tpos (UScalar.cast .U64 seg.text) (by
          have : (UScalar.cast .U64 seg.text).val = seg.text.val := cast_u64_usize seg.text
          rw [u64_max_eq, this]; omega)
        have hwh : whole = false := by
          cases hw : whole
          · rfl
          · exfalso; apply fin; rw [hhf, hw]; rfl
        have called : arrive.Conn.hold_fin iR iM eR eM s2 i2 = ok s3 := by
          simpa only [hwh, hhf, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hi2, bind_ok] using hs3_ok
        obtain ⟨_, _, _, _, e⟩ := TcpLayerTier1.hold_fin_frame iR iM eR eM s2 s3 i2 called
        rw [e]
        exact ⟨h2_snd, Or.inl h2_persist, h2_now, h2_rtt, Or.inl h2_retransmit⟩
      · have hhf' : ((seg.flags &&& arrive.FIN) != 0#u8) = false := Bool.eq_false_iff.mpr hhf
        have same : s2 = s3 := by
          simpa only [hhf', Bool.and_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] using hs3_ok
        rw [← same]
        exact ⟨h2_snd, Or.inl h2_persist, h2_now, h2_rtt, Or.inl h2_retransmit⟩
  obtain ⟨h3_sender, h3_persist, h3_now, h3_rtt, h3_retransmit⟩ := h3_frame
  have hrun_pre : arrive.Conn.arrive_text iR iM eR eM c seg bytes =
      (if s3.recv.next >= seq.LIMIT then arrive.Conn.reset iR iM eR eM s3 else ok s3) := by
    unfold arrive.Conn.arrive_text
    refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok (c.state, true))).trans ?_
    · exact hst_m
    simp only [bind_ok, uncurry_apply_pair, hpos, TcpLayerHas.has_eq, lift, htpos, hc_st]
    refine (congrArg (fun x => Std.bind x _) hs1_ok).trans ?_
    rw [bind_ok]
    simp only [ite_true]
    refine (congrArg (fun x => Std.bind x _) (by simpa only [TcpLayerHas.has_eq, bind_ok] using hs2_ok)).trans ?_
    simp only [bind_ok, uncurry_apply_pair, TcpLayerHas.has_eq]
    refine (congrArg (fun x => Std.bind x _) hs3_ok).trans ?_
    rw [bind_ok]
  by_cases hge : s3.recv.next >= seq.LIMIT
  · -- RCV.NXT is at most the receive edge, which is below `seq.LIMIT`: the closing
    -- `reset` does not run.
    exfalso
    have hge' : seq.LIMIT.val ≤ s3.recv.next.val := hge
    have e' : s3.recv.edge.val = c.recv.edge.val := congrArg UScalar.val h3_ed
    omega
  · have hlt : s3.recv.next.val < seq.LIMIT.val := by have : ¬ (seq.LIMIT.val ≤ s3.recv.next.val) := hge; omega
    refine ⟨s3, by rw [hrun_pre]; simp only [hge, ↓reduceIte], h3_cms,
      by cases hst : s3.state with | Closed => exact absurd hst h3_nc | _ => exact h3_def,
      h3_bwf, h3_bcap, h3_sbcap, h3_ecap, h3_skcap, ⟨hlt, h3_ed, hnle, hear3⟩,
      h3_persist, (fun _ => by rw [h3_sender]; exact ⟨rfl, rfl⟩),
      h3_now, h3_rtt, h3_retransmit.imp_right Or.inl⟩

theorem arrive_text_open_total_frame_spec (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hno_fin : c.recv.fin = false)
    (hcms : ColdMaskSound c) (hwfB : RingWf lwB c.recv_buffer)
    (hearly : TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hnext_le : c.recv.next.val ≤ c.recv.edge.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val) (hedge_lim : c.recv.edge.val < seq.LIMIT.val)
    (hat_fit : seg.at.val + seg.text.val ≤ bytes.length)
    (hskip_usize : ∀ pos : U64, seq.lift_seq c.recv.next seg.seq = ok pos →
      c.recv.next.val - pos.val < 2 ^ UScalarTy.Usize.numBits)
    (hnk : ¬ TcpLayerArrive.KeptFin c) (htext : seg.text.val < 2 ^ 62) :
    ∃ c' : conn.Conn B E,
      arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok c' ∧
      ColdMaskSound c' ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (match c'.state with | .Closed => 0 | _ => (c.cold_mask.val &&& conn.COLD_DEFERRED.val)) ∧
      RingWf lwB c'.recv_buffer ∧
      (lwB.view c'.recv_buffer.storage).length = (lwB.view c.recv_buffer.storage).length ∧
      (lwB.view c'.send_buffer.storage).length = (lwB.view c.send_buffer.storage).length ∧
      (lwE.view c'.early.rows).length = (lwE.view c.early.rows).length ∧
      (lwE.view c'.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
      (c'.state ≠ .Closed →
        c'.recv.next.val < seq.LIMIT.val ∧ c'.recv.edge = c.recv.edge ∧
        c'.recv.next.val ≤ c'.recv.edge.val ∧
        TcpLayerSackInv.RunsInv lwE c'.early c'.recv.next.val
          (min c'.recv.edge.val (c'.recv.next.val + ((lwB.view c'.recv_buffer.storage).length - c'.recv_buffer.len.val)))) ∧
      (c'.timers.persist = c.timers.persist ∨ c'.timers.persist = seq.FAR) ∧
      (c'.timers.persist ≠ seq.FAR → c'.send.next = c.send.next ∧ c'.send.una = c.send.una) := by
  obtain ⟨final, run, sound, deferred, ring, receiveSize, sendSize, earlySize, sackSize,
    bounds, persist, sender, _⟩ :=
    arrive_text_open_total_timer_spec iR iM eR eM lwB lwE c seg bytes hstate hno_fin
      hcms hwfB hearly hnext_le hrx_lim hedge_lim hat_fit hskip_usize hnk htext
  exact ⟨final, run, sound, deferred, ring, receiveSize, sendSize, earlySize, sackSize,
    fun _ => bounds, persist, sender⟩

/-- The original open receive contract with its existing caller interface. -/
theorem arrive_text_open_total_spec (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hno_fin : c.recv.fin = false)
    (hcms : ColdMaskSound c) (hwfB : RingWf lwB c.recv_buffer)
    (hearly : TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hnext_le : c.recv.next.val ≤ c.recv.edge.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val) (hedge_lim : c.recv.edge.val < seq.LIMIT.val)
    (hat_fit : seg.at.val + seg.text.val ≤ bytes.length)
    (hskip_usize : ∀ pos : U64, seq.lift_seq c.recv.next seg.seq = ok pos →
      c.recv.next.val - pos.val < 2 ^ UScalarTy.Usize.numBits)
    (hnk : ¬ TcpLayerArrive.KeptFin c) (htext : seg.text.val < 2 ^ 62) :
    ∃ c' : conn.Conn B E,
      arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok c' ∧
      ColdMaskSound c' ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (match c'.state with | .Closed => 0 | _ => (c.cold_mask.val &&& conn.COLD_DEFERRED.val)) ∧
      RingWf lwB c'.recv_buffer ∧
      (lwB.view c'.recv_buffer.storage).length = (lwB.view c.recv_buffer.storage).length ∧
      (lwB.view c'.send_buffer.storage).length = (lwB.view c.send_buffer.storage).length ∧
      (lwE.view c'.early.rows).length = (lwE.view c.early.rows).length ∧
      (lwE.view c'.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
      (c'.state ≠ .Closed →
        c'.recv.next.val < seq.LIMIT.val ∧ c'.recv.edge = c.recv.edge ∧
        c'.recv.next.val ≤ c'.recv.edge.val ∧
        TcpLayerSackInv.RunsInv lwE c'.early c'.recv.next.val
          (min c'.recv.edge.val (c'.recv.next.val + ((lwB.view c'.recv_buffer.storage).length - c'.recv_buffer.len.val)))) := by
  obtain ⟨final, run, sound, deferred, ring, receiveSize, sendSize, earlySize, sackSize, bounds, _, _⟩ :=
    arrive_text_open_total_frame_spec iR iM eR eM lwB lwE c seg bytes hstate hno_fin
      hcms hwfB hearly hnext_le hrx_lim hedge_lim hat_fit hskip_usize hnk htext
  exact ⟨final, run, sound, deferred, ring, receiveSize, sendSize, earlySize, sackSize, bounds⟩

end ConnText

#print axioms arrive_text_open_total_timer_spec

#print axioms arrive_text_open_total_frame_spec

#print axioms arrive_text_open_total_spec

end TcpLayerTopCloseArriveTextSpec
