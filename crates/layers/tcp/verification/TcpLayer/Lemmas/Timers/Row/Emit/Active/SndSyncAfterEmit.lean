import Endpoints
import TcpProtoSpec.Replies
import TcpProtoSpec.Progress
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Row.Emit.Active.OurSynsWsAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Active.SentBeforeSnocSentIff
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Send.Rfc
import TcpLayer.Effect.Arrive.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame
open TcpLayerTopTimersRowEmit
open TcpLayerTopTimersEmitRow
open TcpLayerTopTimersEmitSent
open TcpLayerTopTimersBurstSent
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitActive

section CoreActiveFields

/-- **`RowMatchesInc.snd_sync` discharge** across `Layer.emit`:
handles both subsequent sends (`row.send.iss.val < row.send.max.val`, unconditional) and the
first SYN / SYN-ACK (`row.send.max.val = row.send.iss.val`, requiring native `max_window` = the peer SYN window, or 0 with none
which `start_sending` and `accept_syn` both establish). -/
theorem snd_sync_after_emit {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn}
    {inc : Inc Msg} {pl : output.Plan} {tx : Tx} {more : SendMore} {end1 : U64}
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hcore : SentCorePreserved row row')
    (hcur : SentCursor row pl row' end1)
    (hno_rst : tx.seg.header.flags.rst = false)
    (hseq : tx.seg.header.seq = UInt32.ofNat pl.seq.val)
    (hdlen : tx.seg.data.length = pl.text.val)
    (hsyn : tx.seg.header.flags.syn = pl.flags.val.testBit 1)
    (hfin : tx.seg.header.flags.fin = pl.flags.val.testBit 0)
    (hiss_le : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val)
    (_huna_next : row.incarnation.send.una.val ≤ row.incarnation.send.next.val)
    (huna_le : row.incarnation.send.una.val ≤ row.incarnation.send.max.val)
    (hmax_span : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826)
    (hseq_ge : row.incarnation.send.una.val ≤ pl.seq.val ∨
      pl.seq.val + 1 = row.incarnation.send.una.val)
    (hseq_le : pl.seq.val ≤ row.incarnation.send.max.val)
    (hmax_bound : row.incarnation.send.max.val < end1.val →
      end1.val - row.incarnation.send.una.val ≤ 1073741826)
    (hfirst_syn : row.incarnation.send.max.val = row.incarnation.send.iss.val →
      row.incarnation.send.iss.val < row'.incarnation.send.max.val →
      tx.seg.isSyn = true ∧ pl.seq = row.incarnation.send.iss ∧
      row.incarnation.send.max_window.val = (peerSyn inc.proto).elim 0 (fun r => peerWindow r.seg 0) ∧
      (sndState inc.agreed inc.proto).maxWnd = 0 ∧ (sndState inc.agreed inc.proto).wnd = none ∧
      WndUnsetSync row.send.wl1 row.recv.irs row.send.wl2 row.send.iss
        (peerSyn inc.proto) (sndState inc.agreed inc.proto).wnd) :
    let inc2 := Inc.appendOwn inc [.entry (.sent tx more)]
    HasFourTuple row'.state → row'.send.iss.val < row'.send.max.val →
      let st := sndState inc2.agreed inc2.proto
      st.iss = some (UInt32.ofNat row'.send.iss.val) ∧
      st.una = UInt32.ofNat row'.send.una.val ∧
      st.nxt = UInt32.ofNat row'.send.max.val ∧
      st.synAcked = decide (row'.send.iss.val < row'.send.una.val) ∧
      st.maxWnd = row'.send.max_window.val ∧
      (row'.state ≠ .TimeWait →
        ∀ wl1 wl2 wnd, st.wnd = some (wl1, wl2, wnd) →
          wl1 = UInt32.ofNat row'.send.wl1.val ∧
          wl2 = UInt32.ofNat row'.send.wl2.val ∧
          st.effWnd = row'.send.window.val) ∧
      (row'.state ≠ .TimeWait → WndUnsetSync row'.send.wl1 row'.recv.irs row'.send.wl2 row'.send.iss
        (peerSyn inc2.proto) st.wnd) := by
  intro inc2 _ hlt'
  have hproto2 : inc2.proto = inc.proto ++ [.sent tx] := by rw [appendOwn_proto]; rfl
  have hag2 : inc2.agreed = inc.agreed := rfl
  -- The wnd-none conjunct: a sent segment keeps the log's window and the peer's SYN, and
  -- emitting keeps SND.WL1, SND.WL2, IRS and ISS (`SentCorePreserved`).
  have h7 : row'.state ≠ .TimeWait →
      WndUnsetSync row'.send.wl1 row'.recv.irs row'.send.wl2 row'.send.iss
        (peerSyn inc2.proto) (sndState inc2.agreed inc2.proto).wnd := by
    intro hntw ps hps hw
    have hwk : (sndStep inc.agreed (sndState inc.agreed inc.proto) (inc.proto, .sent tx)).wnd =
        (sndState inc.agreed inc.proto).wnd := by
      unfold sndStep; dsimp only
      split <;> (try split) <;> (try split) <;> rfl
    rw [hproto2, hag2, TcpLayerTopTimersSendRfc.sndState_snoc_sent, hwk] at hw
    rw [hproto2, TcpLayerTopInv.peerSyn_snoc_nonRx_keep _ _ (fun _ h => by cases h)] at hps
    have htw0 : row.state ≠ .TimeWait := by
      intro h
      apply hntw
      have h' : row.incarnation.state = .TimeWait := h
      rcases hcore.state_step with e | ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨e1, _⟩
      · exact e.trans h'
      · rw [h'] at e1; cases e1
      · rw [h'] at e1; cases e1
      · rw [h'] at e1; cases e1
    show row'.incarnation.send.wl1 = row'.incarnation.recv.irs ∧
      UInt32.ofNat row'.incarnation.send.wl2.val =
        initialWl2 ps (UInt32.ofNat row'.incarnation.send.iss.val) ∧
      ps.seg.header.seq = UInt32.ofNat row'.incarnation.recv.irs.val
    rw [hcore.send_wl1_eq, hcore.send_wl2_eq, hcore.recv_irs_eq, hcore.send_iss_eq]
    by_cases hlt0 : row.incarnation.send.iss.val < row.incarnation.send.max.val
    · exact (hrm0.snd_sync hft hlt0).2.2.2.2.2.2 htw0 ps hps hw
    · have hmi : row.incarnation.send.max.val = row.incarnation.send.iss.val := by omega
      exact (hfirst_syn hmi (by rw [← hcore.send_iss_eq]; exact hlt')).2.2.2.2.2 ps hps hw
  suffices H : let st := sndState inc2.agreed inc2.proto
      st.iss = some (UInt32.ofNat row'.send.iss.val) ∧
      st.una = UInt32.ofNat row'.send.una.val ∧
      st.nxt = UInt32.ofNat row'.send.max.val ∧
      st.synAcked = decide (row'.send.iss.val < row'.send.una.val) ∧
      st.maxWnd = row'.send.max_window.val ∧
      (row'.state ≠ .TimeWait →
        ∀ wl1 wl2 wnd, st.wnd = some (wl1, wl2, wnd) →
          wl1 = UInt32.ofNat row'.send.wl1.val ∧
          wl2 = UInt32.ofNat row'.send.wl2.val ∧
          st.effWnd = row'.send.window.val) by
    exact ⟨H.1, H.2.1, H.2.2.1, H.2.2.2.1, H.2.2.2.2.1, H.2.2.2.2.2, h7⟩
  dsimp only [conn.Conn.send] at hlt' ⊢
  rw [hproto2, hag2, TcpLayerTopTimersSendRfc.sndState_snoc_sent]
  have htw_iff : row'.state = .TimeWait ↔ row.state = .TimeWait := by
    constructor
    · intro h
      have h' : row'.incarnation.state = .TimeWait := h
      rcases hcore.state_step with e | ⟨_, e2⟩ | ⟨_, e2⟩ | ⟨_, e2⟩
      · exact e.symm.trans h'
      · rw [e2] at h'; cases h'
      · rw [e2] at h'; cases h'
      · rw [e2] at h'; cases h'
    · intro h
      have h' : row.incarnation.state = .TimeWait := h
      rcases hcore.state_step with e | ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨e1, _⟩
      · exact e.trans h'
      · rw [h'] at e1; cases e1
      · rw [h'] at e1; cases e1
      · rw [h'] at e1; cases e1
  have hsyn_b : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = pl.flags.val.testBit 1 :=
    synMask_testBit pl.flags
  have hfin_b : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = pl.flags.val.testBit 0 := by
    have h1 : ((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN).val =
        if pl.flags.val.testBit 0 then 1 else 0 := by
      rw [UScalar.val_and, UScalar.val_and, UScalar.val_or]
      have hs : (arrive.SYN : U8).val = 2 := arrive.SYN_val
      have hf : (arrive.FIN : U8).val = 1 := arrive.FIN_val
      rw [hs, hf]
      have : pl.flags.val &&& 3 &&& 1 = pl.flags.val &&& 1 := by
        apply Nat.eq_of_testBit_eq; intro k
        simp only [Nat.testBit_and]
        have h1b : (1 : Nat).testBit k = decide (k = 0) := by
          cases k with
          | zero => rfl
          | succ k =>
            have hlt : 1 < 2 ^ (k + 1) := by
              have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k + 1 by omega)
              omega
            rw [Nat.testBit_lt_two_pow hlt]; simp
        have h30 : (3 : Nat).testBit 0 = true := rfl
        rw [h1b]; cases h : decide (k = 0) with
        | false => simp [h]
        | true => have hk : k = 0 := of_decide_eq_true h; subst hk; simp [h30]
      rw [show (2 : Nat) ||| 1 = 3 from rfl, this]
      have h1p : (1 : Nat) = 2 ^ 0 := rfl
      rw [h1p, Nat.and_two_pow]; cases pl.flags.val.testBit 0 <;> simp
    cases hb : pl.flags.val.testBit 0 with
    | true => rw [hb] at h1; simp only [↓reduceIte] at h1; apply bne_iff_ne.mpr; intro hc; rw [hc] at h1; cases h1
    | false => rw [hb] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1; apply bne_eq_false_iff_eq.mpr; exact UScalar.eq_of_val_eq h1
  have hseglen : tx.seg.segLen =
      pl.text.val +
      (if ((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8 then 1 else 0) +
      (if ((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8 then 1 else 0) := by
    unfold Segment.segLen
    rw [hdlen, hsyn, hfin, hsyn_b, hfin_b]
  have hend_u32 : tx.seg.header.seq + UInt32.ofNat tx.seg.segLen = UInt32.ofNat end1.val := by
    rw [hseq, hseglen, hcur.end_val]
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_ofNat', UInt32.toNat_ofNat', ← Nat.add_mod]
    congr 1; omega
  by_cases hlt0 : row.incarnation.send.iss.val < row.incarnation.send.max.val
  · obtain ⟨hiss0, huna0, hnxt0, hsa0, hmw0, hwnd0, -⟩ := hrm0.snd_sync hft hlt0
    dsimp only [conn.Conn.send] at hiss0 huna0 hnxt0
    unfold sndStep; dsimp only
    rw [hno_rst, Bool.false_or]
    by_cases hka : keepAliveForm (sndState inc.agreed inc.proto) tx.seg = true
    · simp only [hka, ↓reduceIte]
      -- Keep-alive probe: `!syn`, `!fin`, `data.length ≤ 1`, `seq == nxt - 1`, `una == nxt`, so `end1 ≤ max`!
      unfold keepAliveForm at hka
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hka
      have hns : pl.flags.val.testBit 1 = false := hsyn.symm.trans hka.1.1.1.1.1.2
      have hnf : pl.flags.val.testBit 0 = false := hfin.symm.trans hka.1.1.1.1.2
      have hdl1 : pl.text.val ≤ 1 := by rw [← hdlen]; exact hka.2
      have hseq_eq : UInt32.ofNat pl.seq.val = UInt32.ofNat row.incarnation.send.max.val - 1 := by
        rw [← hseq, hka.1.2, hnxt0]
      have hpl_lt : pl.seq.val + 1 = row.incarnation.send.max.val := by
        have h1 : pl.seq.val ≠ row.incarnation.send.max.val := by
          intro heq
          rw [heq] at hseq_eq
          have ht := congrArg UInt32.toNat hseq_eq
          rw [UInt32.toNat_sub, UInt32.toNat_ofNat'] at ht
          have h1n : (1 : UInt32).toNat = 1 := rfl
          rw [h1n] at ht; omega
        have h2 : row.incarnation.send.max.val = row.incarnation.send.una.val := by
          have hu := hka.1.1.1.1.1.1.1.2
          rw [huna0, hnxt0] at hu
          have ht := congrArg UInt32.toNat hu
          rw [UInt32.toNat_ofNat', UInt32.toNat_ofNat'] at ht
          omega
        rcases hseq_ge with hg | hg <;> omega
      have hend_le : end1.val ≤ row.incarnation.send.max.val := by
        rw [hcur.end_val, hsyn_b, hfin_b, hns, hnf]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        omega
      have hmax_eq : row'.incarnation.send.max.val = row.incarnation.send.max.val := by
        rw [hcur.max_val]; omega
      rw [hcore.send_iss_eq, hcore.send_una_eq, hmax_eq, hcore.send_max_window_eq,
        hcore.send_wl1_eq, hcore.send_wl2_eq, hcore.send_window_eq]
      exact ⟨hiss0, huna0, hnxt0, hsa0, hmw0, fun hntw => hwnd0 (fun h => hntw (htw_iff.mpr h))⟩
    · have hkf : keepAliveForm (sndState inc.agreed inc.proto) tx.seg = false := Bool.eq_false_iff.mpr hka
      simp only [hkf, Bool.false_eq_true, ↓reduceIte, hiss0, hend_u32, hnxt0]
      have hnxt_eq : (if lt32 (UInt32.ofNat row.incarnation.send.max.val) (UInt32.ofNat end1.val) then
          UInt32.ofNat end1.val else UInt32.ofNat row.incarnation.send.max.val) =
          UInt32.ofNat row'.incarnation.send.max.val := by
        rw [hcur.max_val]
        by_cases hgrow : row.incarnation.send.max.val < end1.val
        · have hdiff : end1.val - row.incarnation.send.max.val < 2147483648 := by
            have := hmax_bound hgrow; omega
          rw [lt32_of_nat_lt hgrow hdiff, ite_eq_left rfl, max_eq_left (Nat.le_of_lt hgrow)]
        · have hle : end1.val ≤ row.incarnation.send.max.val := by omega
          have hdiff : row.incarnation.send.max.val - end1.val < 2147483648 := by
            have he_ge : pl.seq.val ≤ end1.val := by rw [hcur.end_val]; omega
            have h1 : row.incarnation.send.una.val - 1 ≤ pl.seq.val := by
              rcases hseq_ge with h | h <;> omega
            omega
          rw [lt32_false_of_nat_le hle hdiff]; simp [max_eq_right hle]
      rw [hcore.send_iss_eq, hcore.send_una_eq, hcore.send_max_window_eq,
        hcore.send_wl1_eq, hcore.send_wl2_eq, hcore.send_window_eq]
      exact ⟨rfl, huna0, hnxt_eq, hsa0, hmw0, fun hntw => hwnd0 (fun h => hntw (htw_iff.mpr h))⟩
  · -- First SYN / SYN-ACK (`row.send.max.val = row.send.iss.val`, `row'.send.max.val > row'.send.iss.val`)
    have hmi : row.incarnation.send.max.val = row.incarnation.send.iss.val := by omega
    have hlt'_row : row.incarnation.send.iss.val < row'.incarnation.send.max.val := by
      rw [← hcore.send_iss_eq]; exact hlt'
    obtain ⟨hsyn_t, hseq_iss, hmw_zero, hmw_st0, hwnd_none, -⟩ := hfirst_syn hmi hlt'_row
    have hns := hrm0.unsent_syn_no_syns hft hmi
    have hiss_none : (sndState inc.agreed inc.proto).iss = none ∧
        (sndState inc.agreed inc.proto).synAcked = false := by
      have hgen : ∀ (p : List Event), ourSyns p = [] →
          (sndState inc.agreed p).iss = none ∧ (sndState inc.agreed p).synAcked = false := by
        intro p hp
        induction p using List.reverseRecOn with
        | nil => exact ⟨rfl, rfl⟩
        | append_singleton init e ih =>
          have hinit : ourSyns init = [] := by
            cases e with
            | sent t =>
              rw [TcpLayerTopTimersSendRfc.ourSyns_snoc_sent] at hp
              cases hs : t.seg.isSyn <;> simp [hs] at hp; exact hp
            | _ =>
              simp only [ourSyns, txs, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
                Event.tx?, List.append_nil] at hp
              exact hp
          obtain ⟨hi, hsa⟩ := ih hinit
          unfold sndState; rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
          change (sndStep inc.agreed (sndState inc.agreed init) (init, e)).iss = none ∧
            (sndStep inc.agreed (sndState inc.agreed init) (init, e)).synAcked = false
          cases e with
          | sent t =>
            have hns_t : t.seg.isSyn = false := by
              rw [TcpLayerTopTimersSendRfc.ourSyns_snoc_sent] at hp
              cases hs : t.seg.isSyn <;> simp [hs] at hp; rfl
            unfold sndStep; dsimp only; split
            · exact ⟨hi, hsa⟩
            · simp [hi, hns_t, hsa]
          | received r => unfold sndStep; dsimp only; simp [hi, hsa]
          | _ => exact ⟨hi, hsa⟩
      exact hgen inc.proto hns.1
    have hkf : keepAliveForm (sndState inc.agreed inc.proto) tx.seg = false := by
      unfold keepAliveForm; simp [hiss_none.2]
    unfold sndStep; dsimp only
    simp only [hno_rst, hkf, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hiss_none.1, hsyn_t]
    have huna_iss : row.incarnation.send.una.val = row.incarnation.send.iss.val := by omega
    have hmax_end : row'.incarnation.send.max.val = end1.val := by
      rw [hcur.max_val]; rw [hcur.max_val] at hlt'_row; omega
    rw [hcore.send_iss_eq, hcore.send_una_eq, hcore.send_max_window_eq, hend_u32, hseq, hseq_iss, hmax_end]
    -- (a''): our first SYN takes the peer SYN's window (0 with none) into MAX.SND.WND; the native
    -- row already holds it (accept_syn)
    refine ⟨rfl, congrArg UInt32.ofNat huna_iss.symm, rfl, ?_,
      by rw [hmw_st0, Nat.zero_max]; exact hmw_zero.symm, fun _ _ _ _ h => by rw [hwnd_none] at h; cases h⟩
    rw [huna_iss]; simp [hiss_none.2]

end CoreActiveFields

section SeqStreamAndTsActiveFields

/-- **`RowMatchesInc.sent_before` discharge** across `Layer.emit`. -/
theorem sent_before_after_emit {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn}
    {inc : Inc Msg} {pl : output.Plan} {tx : Tx} {more : SendMore} {end1 : U64}
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hcore : SentCorePreserved row row')
    (hcur : SentCursor row pl row' end1)
    (hno_rst : tx.seg.header.flags.rst = false)
    (hseq : tx.seg.header.seq = UInt32.ofNat pl.seq.val)
    (hdlen : tx.seg.data.length = pl.text.val)
    (hsyn_no_text : tx.seg.header.flags.syn = true → pl.text = 0#u64)
    (hfin_no_text_or_syn : tx.seg.header.flags.syn = false →
      (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = false)
    (hsyn_seq : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true →
      pl.seq = row.send.iss)
    (hfin_end : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true →
      textStart row + row.send_buffer.len.val ≤ pl.seq.val + pl.text.val)
    (hfin_all_sent : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true →
      pl.text.val = 0 → textStart row + row.send_buffer.len.val ≤ row.send.max.val)
    (htext_ge_ts : 0 < pl.text.val → textStart row ≤ pl.seq.val)
    (htext_le_max : 0 < pl.text.val → pl.seq.val ≤ row.send.max.val)
    (hzero_seq_le_max : pl.text.val = 0 →
      (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = false →
      (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false →
      pl.seq.val ≤ row.send.max.val)
    (hmax_span : row'.send.max.val - row.send.una.val < 2147483648)
    (hts_ge_una : row.send.una.val ≤ textStart row) :
    let inc2 := Inc.appendOwn inc [.entry (.sent tx more)]
    HasFourTuple row'.state →
      ∀ y : Nat, textStart row' ≤ y →
        y < min (textStart row' + row'.send_buffer.len.val) (row'.send.una.val + 2147483648) →
        sentBefore inc2.agreed inc2.proto (UInt32.ofNat y) = decide (y < row'.send.max.val) := by
  intro inc2 _ y hy_ge hy_lt
  have hproto2 : inc2.proto = inc.proto ++ [.sent tx] := by rw [appendOwn_proto]; rfl
  have hag2 : inc2.agreed = inc.agreed := rfl
  have hts_eq : textStart row' = textStart row := by
    unfold textStart
    show max row'.incarnation.send.una.val (row'.incarnation.send.iss.val + 1) = _
    rw [hcore.send_una_eq, hcore.send_iss_eq]
  have huna_eq : row'.send.una = row.send.una := hcore.send_una_eq
  have hsb_eq : row'.send_buffer = row.send_buffer := hcore.send_buffer_eq
  rw [hts_eq] at hy_ge hy_lt
  rw [hsb_eq, huna_eq] at hy_lt
  rw [hproto2, hag2]
  have hold := hrm0.sent_before hft y hy_ge hy_lt
  by_cases ht0 : pl.text.val = 0
  · have hd0 : tx.seg.data.length = 0 := hdlen.trans ht0
    have hsb_eq' : sentBefore inc.agreed (inc.proto ++ [.sent tx]) (UInt32.ofNat y) =
        sentBefore inc.agreed inc.proto (UInt32.ofNat y) := by
      by_cases hka : keepAliveForm (sndState inc.agreed inc.proto) tx.seg = true
      · unfold sentBefore sentOctets
        rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
        simp [hka]
      · rw [sentBefore_snoc_sent_iff _ _ _ _ hno_rst (Bool.eq_false_iff.mpr hka), hd0]; simp
    rw [hsb_eq', hold]
    -- With `pl.text = 0`, `end1` can only exceed `row.send.max` by SYN (at `iss < textStart ≤ y`) or FIN (at `≥ textStart + len > y`)!
    have hlt_iff : y < row'.send.max.val ↔ y < row.send.max.val := by
      show y < row'.incarnation.send.max.val ↔ y < row.incarnation.send.max.val
      rw [hcur.max_val, hcur.end_val, ht0]
      dsimp only [conn.Conn.send] at hfin_all_sent hsyn_seq hts_ge_una hzero_seq_le_max hy_ge hy_lt ⊢
      by_cases hfin_b : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
      · have hall := hfin_all_sent hfin_b ht0
        rw [hfin_b]; simp only [↓reduceIte]; omega
      · by_cases hsyn_b : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true
        · have hf : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false :=
            Bool.eq_false_iff.mpr hfin_b
          have hs := congrArg UScalar.val (hsyn_seq hsyn_b)
          have hts_ge : row.incarnation.send.iss.val + 1 ≤ textStart row := by
            unfold textStart; dsimp only [conn.Conn.send]; omega
          rw [hs]; simp only [hf, hsyn_b, Bool.false_eq_true, ↓reduceIte]; omega
        · have hf : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false :=
            Bool.eq_false_iff.mpr hfin_b
          have hs : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = false :=
            Bool.eq_false_iff.mpr hsyn_b
          have hle_m := hzero_seq_le_max ht0 hs hf
          simp only [hf, hs, Bool.false_eq_true, ↓reduceIte]; omega
    simp [hlt_iff]
  · have htpos : 0 < pl.text.val := Nat.pos_of_ne_zero ht0
    have hnsyn : tx.seg.header.flags.syn = false := by
      by_contra hs; have := hsyn_no_text (Bool.eq_true_of_not_eq_false hs)
      rw [this] at ht0; exact ht0 rfl
    have hka_f : keepAliveForm (sndState inc.agreed inc.proto) tx.seg = false :=
      keepAliveForm_false_of_pos_text hft hrm0 hseq (htext_ge_ts htpos) (htext_le_max htpos)
        (by
          have hle_m : row.send.max.val ≤ row'.send.max.val := by
            show row.incarnation.send.max.val ≤ row'.incarnation.send.max.val
            rw [hcur.max_val]; omega
          omega)
    rw [sentBefore_snoc_sent_iff _ _ _ _ hno_rst hka_f, hold]
    have hfds : tx.seg.firstDataSeq = UInt32.ofNat pl.seq.val := by
      unfold Segment.firstDataSeq; rw [hseq, hnsyn]; simp
    have hany_iff : (List.range tx.seg.data.length).any
        (fun i => tx.seg.firstDataSeq + UInt32.ofNat i == UInt32.ofNat y) =
        decide (pl.seq.val ≤ y ∧ y < pl.seq.val + pl.text.val) := by
      rw [hfds, hdlen]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
      have hts_ge := htext_ge_ts htpos
      have hle_max := htext_le_max htpos
      constructor
      · rintro ⟨i, hi, heq⟩
        have hadd : UInt32.ofNat pl.seq.val + UInt32.ofNat i = UInt32.ofNat (pl.seq.val + i) := by
          apply UInt32.toNat_inj.mp
          rw [UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_ofNat', UInt32.toNat_ofNat']
          exact (Nat.add_mod _ _ _).symm
        rw [hadd] at heq
        have hmax_le : pl.seq.val + pl.text.val ≤ row'.send.max.val := by
          show pl.seq.val + pl.text.val ≤ row'.incarnation.send.max.val
          rw [hcur.max_val, hcur.end_val]; omega
        have hdiff : (if pl.seq.val + i ≤ y then y - (pl.seq.val + i) else pl.seq.val + i - y) < 4294967296 := by
          split_ifs <;> omega
        rw [ofNat32_eq_iff_of_lt hdiff, decide_eq_true_eq] at heq
        omega
      · rintro ⟨h1, h2⟩
        refine ⟨y - pl.seq.val, by omega, ?_⟩
        have hadd : UInt32.ofNat pl.seq.val + UInt32.ofNat (y - pl.seq.val) = UInt32.ofNat y := by
          apply UInt32.toNat_inj.mp
          rw [UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_ofNat', UInt32.toNat_ofNat']
          rw [← Nat.add_mod, show pl.seq.val + (y - pl.seq.val) = y by omega]
        rw [hadd]; simp
    rw [hany_iff]
    have hlt_iff : (y < row.send.max.val ∨ (pl.seq.val ≤ y ∧ y < pl.seq.val + pl.text.val)) ↔
        y < row'.send.max.val := by
      have hsyn_b := hfin_no_text_or_syn hnsyn
      have hle_max := htext_le_max htpos
      dsimp only [conn.Conn.send] at hle_max ⊢
      show _ ↔ y < row'.incarnation.send.max.val
      rw [hcur.max_val, hcur.end_val, hsyn_b]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      by_cases hfin_b : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
      · have hge := hfin_end hfin_b; rw [hfin_b]; simp only [↓reduceIte]; omega
      · have hf : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false :=
          Bool.eq_false_iff.mpr hfin_b
        rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega
    by_cases h1 : y < row.send.max.val <;>
      by_cases h2 : pl.seq.val ≤ y ∧ y < pl.seq.val + pl.text.val <;>
      simp [h1, h2] at hlt_iff ⊢ <;> simp [hlt_iff]

end SeqStreamAndTsActiveFields

#print axioms snd_sync_after_emit
#print axioms sent_before_after_emit
end TcpLayerTopTimersRowEmitActive
