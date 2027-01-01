import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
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
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Row.EmitRecords.Ctx.EmitRecCtx
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.KarnOnce.NotSentOnceOfOutstanding
import TcpLayer.Lemmas.Row.Recovery.KarnOnce.OutstandingWitness
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Recovery.RtoSyncReceived
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.Facts
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Walk.Prefix
import TcpLayer.Lemmas.Timers.Row.Emit.Active.SentBeforeSnocSentIff
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowMatchesIncAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Karn
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.PlanFlags.PlanAckFlagFacts
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.RtoFields
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.SentPostSpec.SentPostSpec
import TcpLayer.Lemmas.Timers.Send.Rfc
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopRowEmitRecordsRecoveryC: `rto_sync`, `rto_est_sync` and `last_send_sync` across a row emit

`Conn::sent` (`output.rs`) changes neither `recover` nor the RTT estimator, and writes the
clock to `last_send` exactly when the segment carries text
(`TcpLayerTopTimersBurstSent.sent_last_send`). The log gains one `.sent` entry,
which moves neither the post-RTO RecoveryPoint nor the RTO state, and is the log's last
segment with text exactly when it carries text. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Inc.appendOwn appendOwn_log appendOwn_entries appendOwn_proto)
open TcpLayerTopRowRecovery (RowRecovery RtoEst LastSendLe lastTextSendAt KarnUnsampled)
open TcpLayerScoreboard (ok_inj bind_ok_inv)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowEmitRecords

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! ## Spec: a `.sent` entry -/

/-- The log's last segment with text after a `.sent` entry. -/
theorem lastTextSendAt_snoc_sent (tr : List (Entry Msg)) (x : Tx) (m : SendMore) :
    lastTextSendAt (tr ++ [.sent x m]) =
      if x.seg.data.isEmpty then lastTextSendAt tr else some x.t := by
  unfold lastTextSendAt
  rw [TcpLayerTopRowRecovery.proj_snoc_sent, TcpLayerTopTimersSendRfc.txs_snoc_sent,
    List.filter_append]
  cases h : x.seg.data.isEmpty <;> simp [h]

/-- A log in which we sent no SYN has no post-RTO RecoveryPoint: at every timer expiry no
ISS is known, so nothing is outstanding. -/
theorem rtoRecoveryPoint_none_of_ourSyns_nil (a : Agreed) (tr : List (Entry Msg))
    (h : ourSyns (proj tr) = []) : rtoRecoveryPoint a tr = none := by
  induction tr using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs e ih =>
    have hp : proj (xs ++ [e]) = proj xs ++ proj [e] := by
      unfold proj; exact List.filterMap_append ..
    have hxs : ourSyns (proj xs) = [] := by
      rw [hp] at h
      unfold ourSyns txs at h ⊢
      rw [List.filterMap_append, List.map_append, List.filter_append] at h
      exact (List.append_eq_nil_iff.mp h).1
    have hstep := ih hxs
    have hiss := TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil a (proj xs) hxs
    unfold rtoRecoveryPoint at hstep ⊢
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil, hstep]
    cases e <;> simp [earliestOutstanding, hiss]


/-! ## The clauses across the emit -/

section EmitC

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {tx : Tx} {more : SendMore} {end1 : U64}

private theorem emit_entries (inc : Inc Msg) (tx : Tx) (more : SendMore) :
    entries (Inc.appendOwn inc [.entry (.sent tx more)]).log =
      entries inc.log ++ [.sent tx more] := by
  rw [appendOwn_entries]; rfl

theorem emit_rto_est_sync (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    RtoEst row' (Inc.appendOwn inc [.entry (.sent tx more)]) :=
  TcpLayerTopRowRecovery.rtoEst_of_same h.rto_est_sync (fun _ => C.hfour) C.hcore.rtt_eq
    (by
      rw [emit_entries]
      exact congrArg RtoState.estimate
        (TcpLayerTopTimersRowEmitResidual.rtoAfter_snoc_sent _ inc.agreed _ tx more))

theorem emit_rto_sync (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    HasFourTuple row'.state → row'.send.iss.val < row'.send.max.val →
      ∀ rp, rtoRecoveryPoint (Inc.appendOwn inc [.entry (.sent tx more)]).agreed
          (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log) = some rp →
        rp = UInt32.ofNat (row'.congestion.recover.val + 1) ∧
        row'.send.una.val ≤ row'.congestion.recover.val ∧
        row'.congestion.recover.val + 1 ≤ row'.send.max.val := by
  have hmax : row.send.max.val ≤ row'.send.max.val := by
    have := C.hcur.max_val
    change row.incarnation.send.max.val ≤ row'.incarnation.send.max.val
    omega
  have hrec : row'.congestion.recover = row.congestion.recover := by
    change row'.incarnation.congestion.recover = row.incarnation.congestion.recover
    rw [C.hpost.congestion_eq]
  have pre : row.send.iss.val < row.send.max.val ∨
      rtoRecoveryPoint inc.agreed (entries inc.log) = none := by
    by_cases hlt : row.send.iss.val < row.send.max.val
    · exact Or.inl hlt
    · right
      have hiu : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val := C.ready.iss_una
      have hum : row.incarnation.send.una.val ≤ row.incarnation.send.max.val := C.ready.una_max
      have hmi : row.send.max.val = row.send.iss.val := by
        change row.incarnation.send.max.val = row.incarnation.send.iss.val
        change ¬ row.incarnation.send.iss.val < row.incarnation.send.max.val at hlt
        omega
      obtain ⟨hnil, _⟩ := C.hrm0.unsent_syn_no_syns C.hfour hmi
      exact rtoRecoveryPoint_none_of_ourSyns_nil _ _ hnil
  exact TcpLayerTopRowRecovery.rto_sync_sent (es := []) h (fun _ => C.hfour) C.hcur.una hmax hrec
    pre rfl (emit_entries inc tx more) (fun e he => by cases he)

theorem emit_last_send_sync (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    LastSendLe row' (Inc.appendOwn inc [.entry (.sent tx more)]) := by
  intro _ t0 ht
  have hls := TcpLayerTopTimersBurstSent.sent_last_send _ _ _ _ s'.clock row row' s'.built C.hsent
  rw [emit_entries, lastTextSendAt_snoc_sent] at ht
  have hseg : tx.seg = seg := by rw [C.htx]
  have ht' : tx.t = s'.clock.val := by rw [C.htx]
  have hlen := C.hdlen
  split at ht
  · rename_i hempty
    have hz : ¬ s'.built.plan.text > 0#u64 := by
      rw [hseg] at hempty
      have : seg.data.length = 0 := by simpa using hempty
      intro hgt
      have : 0 < s'.built.plan.text.val := by scalar_tac
      omega
    simp only [hz, ↓reduceIte] at hls
    change t0 ≤ row'.incarnation.last_send.val
    rw [hls]
    exact h.last_send_sync C.hfour t0 ht
  · rename_i hne
    have hpos : s'.built.plan.text > 0#u64 := by
      rw [hseg] at hne
      have : seg.data.length ≠ 0 := by simpa using hne
      have : 0 < s'.built.plan.text.val := by omega
      scalar_tac
    simp only [hpos, ↓reduceIte] at hls
    change t0 ≤ row'.incarnation.last_send.val
    rw [hls]
    simp only [Option.some.injEq] at ht
    omega

/-! ## The Karn clause across the emit -/

/-- **`RowRecovery.karn_unsampled` across the emit.** A send that occupies sequence space with
Timestamps off either retransmits below SND.MAX (the native marker clears; the send is no
once-sent sample: `TcpLayerTopRowRecoveryKarnOnce.not_sentOnce_of_outstanding`), or sends new
data from SND.MAX (the marker starts on it when idle, else is kept, and the send occupies only
new positions); any other send keeps the marker. -/
theorem emit_karn_unsampled (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    KarnUnsampled row' (Inc.appendOwn inc [.entry (.sent tx more)]) := by
  obtain ⟨e1, he1, hk⟩ := sent_karn_result _ _ _ _ s'.clock row row' s'.built C.hsent
  have hev := C.hcur.end_val
  have he : e1 = end1 := UScalar.eq_of_val_eq (by rw [he1, hev])
  subst he
  have hsyn_b := TcpLayerTopTimersRowEmitActive.synMask_testBit s'.built.plan.flags
  have hfin_b := finMask_testBit' s'.built.plan.flags
  rw [hsyn_b, hfin_b] at hev
  have htxseg : tx.seg = seg := by rw [C.htx]
  have hseglen : seg.segLen = e1.val - s'.built.plan.seq.val := by
    unfold Segment.segLen
    rw [C.hdlen, C.hsyn, C.hfin, hev]
    split_ifs <;> omega
  have hLe : seg.segLen ≤ 65537 := TcpLayerTopRowRecoveryKarnOnce.segLen_le_of_encodes C.hencs
  have hwf := (C.hRowsP.1.slot_wf at_ row C.hslot).connected C.hfour
  have hissUna : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val := hwf.iss_le_una
  have hunaNext : row.incarnation.send.una.val ≤ row.incarnation.send.next.val := hwf.una_le_next
  have hflight : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826 :=
    (span_of_room hwf.send_room)
  have hunaMax : row.incarnation.send.una.val ≤ row.incarnation.send.max.val := C.ready.una_max
  have hseqMax : s'.built.plan.seq.val ≤ row.incarnation.send.max.val :=
    C.ready.plan_facts.seq_le_max
  have hstampsEq : row'.agreed.stamps = row.agreed.stamps := by
    change row'.incarnation.agreed.stamps = row.incarnation.agreed.stamps
    rw [C.hcore.agreed_eq]
  have hseqv : seg.header.seq = UInt32.ofNat s'.built.plan.seq.val := C.hseq
  refine TcpLayerTopRowRecovery.karnUnsampled_sent (seq := s'.built.plan.seq.val)
    h.karn_unsampled (fun _ => C.hfour) hstampsEq C.hcur.una rfl
    (by rw [appendOwn_entries]; rfl) ?_ ?_
  · intro hoff
    change row'.incarnation.agreed.stamps = .Off at hoff
    rw [C.hcore.agreed_eq] at hoff
    by_cases hocc : e1 ≠ s'.built.plan.seq
    · rw [ite_eq_left hocc] at hk
      have hgt : s'.built.plan.seq.val < e1.val := by
        have hne : e1.val ≠ s'.built.plan.seq.val := fun e => hocc (UScalar.eq_of_val_eq e)
        omega
      have hpos : 0 < seg.segLen := by omega
      -- an occupying plan starts at or after SND.UNA
      have hunaSeq : row.incarnation.send.una.val ≤ s'.built.plan.seq.val := by
        by_cases ht : 0 < s'.built.plan.text.val
        · exact (C.hspan ht).1
        · cases hb0 : s'.built.plan.flags.val.testBit 0
          · cases hb1 : s'.built.plan.flags.val.testBit 1
            · exfalso
              rw [hb0, hb1] at hev
              simp only [Bool.false_eq_true, ↓reduceIte] at hev
              omega
            · obtain ⟨hsi, -, -⟩ := C.hplan.1.syn_at_iss hb1
              have hsv : s'.built.plan.seq.val = row.incarnation.send.iss.val := by rw [hsi]
              rcases C.hplan.1.syn_only_at_unacked hb1 with hss | hni
              · have := (C.hRowsP.1.syn_una_iss_sync at_ row C.hslot C.hfour).1 (Or.inl hss)
                have hv : row.incarnation.send.una.val = row.incarnation.send.iss.val :=
                  congrArg UScalar.val this
                omega
              · have hv := congrArg UScalar.val hni
                omega
          · exact (C.hfinOk hb0).2.2.1
      by_cases hlt : s'.built.plan.seq.val < row.incarnation.send.max.val
      · rw [ite_eq_left hlt] at hk
        left
        -- the send retransmits SND.UNA's flight at its start
        have hissMax : row.send.iss.val < row.send.max.val := by
          change row.incarnation.send.iss.val < row.incarnation.send.max.val; omega
        obtain ⟨hsi, hsu, hsn, -⟩ := C.hrm0.snd_sync C.hfour hissMax
        have hout : outstanding (sndState inc.agreed (proj (entries inc.log)))
            (UInt32.ofNat s'.built.plan.seq.val) = true := by
          change outstanding (sndState inc.agreed inc.proto) _ = true
          rw [TcpLayerTopRowRecoveryKarnOnce.outstanding_iff, hsi, hsu, hsn]
          refine ⟨rfl, ?_⟩
          rw [ofNat_sub_val _ _ hunaSeq (by omega), ofNat_sub_val _ _ hunaMax (by omega)]
          omega
        have hocc' : occupies tx.seg (UInt32.ofNat s'.built.plan.seq.val) = true := by
          rw [htxseg, TcpLayerTopRowRecoveryKarnOnce.occupies_iff, hseqv]
          simp only [UInt32.sub_self, UInt32.toNat_zero]
          exact hpos
        have hrst : seg.header.flags.rst = false := by
          have hbuf : ∃ st, mem.coreconvertAsRefSelf_BufferSliceU8Inst.as_ref
              row.send_buffer.storage = ok st :=
            ⟨_, (bufLaw laws).as_ref row.send_buffer.storage⟩
          exact (TcpLayerTopTimersRowEmitInputs.emit_ports_from_pair
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            row s'.built hd.len out out' seg inc.pair C.ready C.hspan hbuf
            (C.hrm0.pair_eq C.hfour) C.hwr C.hencs).2.2.1.trans C.hplan.1.no_rst
        have hka : keepAliveForm (sndState inc.agreed (proj (entries inc.log))) tx.seg = false := by
          change keepAliveForm (sndState inc.agreed inc.proto) tx.seg = false
          have hne : (sndState inc.agreed inc.proto).una ≠ (sndState inc.agreed inc.proto).nxt := by
            rw [hsu, hsn]
            exact ofNat_ne_of_lt _ _
              (by change row.incarnation.send.una.val < row.incarnation.send.max.val; omega)
              (by change row.incarnation.send.max.val - row.incarnation.send.una.val < 4294967296
                  omega)
          simp [keepAliveForm, hne]
        have hstream : streamSend inc.agreed (proj (entries inc.log)) tx.seg = true := by
          unfold streamSend
          rw [htxseg] at hka ⊢
          rw [hrst, hka]
          rfl
        obtain ⟨net0, -, -, het0⟩ :=
          (C.hR.1 (slotRecordId at_ row) C.hrm0.in_names).2.2.2.2.2.2.2.2 inc
            (by rw [C.hcs_nm]; simp)
        have hshape : ShapeOk (entries inc.log) := het0.1
        have hvalid := het0.2.2.2.2.1
        obtain ⟨_, _, _, _, _, _, _, _, _, _, hevok⟩ := hvalid
        refine ⟨hlt, ⟨UInt32.ofNat s'.built.plan.seq.val, ?_⟩, ?_⟩
        · unfold retransmits
          rw [hstream, hocc', hout]
          rfl
        · exact TcpLayerTopRowRecoveryKarnOnce.not_sentOnce_of_outstanding inc.agreed _ _
            (entries inc.log) tx more _ hshape hevok hout hocc'
      · rw [ite_eq_right hlt] at hk
        have hseqEq : s'.built.plan.seq.val = row.incarnation.send.max.val := by omega
        by_cases ha : row.incarnation.karn.active = false
        · rw [ite_eq_left ha] at hk
          right; right
          refine ⟨ha, by change row'.incarnation.karn.active = true; rw [hk], ?_⟩
          change occupies tx.seg (UInt32.ofNat (row'.incarnation.karn.seq.val - 1)) = true
          rw [hk, htxseg, TcpLayerTopRowRecoveryKarnOnce.occupies_iff, hseqv]
          dsimp only
          rw [ofNat_sub_val _ _ (by omega) (by omega)]
          omega
        · rw [ite_eq_right ha] at hk
          right; left
          refine ⟨hk, fun _ => by simpa using ha, fun y hy1 hy2 hyocc => ?_⟩
          by_contra hlow
          change ¬ row.incarnation.send.max.val ≤ y at hlow
          rw [htxseg, TcpLayerTopRowRecoveryKarnOnce.occupies_iff, hseqv] at hyocc
          change row'.incarnation.send.una.val ≤ y at hy1
          rw [C.hcur.una] at hy1
          have := ofNat_sub_far s'.built.plan.seq.val y (by omega) (by omega)
          omega
    · rw [ite_eq_right hocc] at hk
      have heq : e1 = s'.built.plan.seq := by
        by_contra hne; exact hocc hne
      have hz : seg.segLen = 0 := by rw [hseglen, heq]; simp
      right; left
      refine ⟨hk, fun hp => by rw [htxseg, hz] at hp; omega, fun y _ _ hy => ?_⟩
      exfalso
      rw [htxseg, TcpLayerTopRowRecoveryKarnOnce.occupies_iff, hz] at hy
      omega
  · intro act
    exact ((C.hrm0.karn_sync C.hfour).1 act).2.1

end EmitC

#print axioms lastTextSendAt_snoc_sent
#print axioms rtoRecoveryPoint_none_of_ourSyns_nil
#print axioms emit_rto_est_sync
#print axioms emit_rto_sync
#print axioms emit_last_send_sync
#print axioms sent_karn_result
#print axioms emit_karn_unsampled

end TcpLayerTopRowEmitRecords
