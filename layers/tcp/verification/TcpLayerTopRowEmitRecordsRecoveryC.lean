import TcpLayerTopRowEmitRecordsRecoveryB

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
open TcpLayerTopRowRecovery (RowRecovery RtoEst LastSendLe lastTextSendAt)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowEmitRecords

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

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {tx : Tx} {more : SendMore} {end1 : U64}

private theorem emit_entries (inc : Inc Msg) (tx : Tx) (more : SendMore) :
    entries (Inc.appendOwn inc [.entry (.sent tx more)]).log =
      entries inc.log ++ [.sent tx more] := by
  rw [appendOwn_entries]; rfl

theorem emit_rto_est_sync (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    RtoEst row' (Inc.appendOwn inc [.entry (.sent tx more)]) :=
  TcpLayerTopRowRecovery.rtoEst_of_same h.rto_est_sync (fun _ => C.hfour) C.hcore.rtt_eq
    (by
      rw [emit_entries]
      exact congrArg RtoState.estimate
        (TcpLayerTopTimersRowEmitResidual.rtoAfter_snoc_sent _ inc.agreed _ tx more))

theorem emit_rto_sync (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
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

theorem emit_last_send_sync (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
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

end EmitC

#print axioms lastTextSendAt_snoc_sent
#print axioms rtoRecoveryPoint_none_of_ourSyns_nil
#print axioms emit_rto_est_sync
#print axioms emit_rto_sync
#print axioms emit_last_send_sync

end TcpLayerTopRowEmitRecords
