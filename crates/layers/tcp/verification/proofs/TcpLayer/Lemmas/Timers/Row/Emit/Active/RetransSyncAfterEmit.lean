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
import TcpLayer.Lemmas.Handshake.SynRecv.ReceiveCursor
import TcpLayer.Lemmas.Row.SynUnacked.MemAppendSynced
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Row.Recovery.R1.Sent
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Row.Emit.Active.OurSynsWsAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Active.SentBeforeSnocSentIff
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Send.Rfc

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame
open TcpLayerTopTimersRowEmit
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitActive

section CoreActiveFields

/-- **100% unconditional `RowMatchesInc.crossing_offers` discharge** across `Layer.emit`
(monotonicity of `List.any` on `ourSyns` + `peerSyns` / `established` preservation). -/
theorem crossing_offers_after_emit {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn}
    {inc : Inc Msg} {tx : Tx} {more : SendMore}
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hcore : SentCorePreserved row row')
    (hsyn_not_initial_if_cs : crossingSyns (inc.proto ++ [.sent tx]) = true →
      crossingSyns inc.proto = true) :
    let inc2 := Inc.appendOwn inc [.entry (.sent tx more)]
    HasFourTuple row'.state → established inc2.agreed inc2.proto = false →
      crossingSyns inc2.proto = true → crossingOptionsSettled inc2.proto = false →
      (ourSyns inc2.proto).any (fun s => !s.wsValues.isEmpty) = true ∧
      (row'.agreed.stamps = .On →
        (peerSyns inc2.proto).any (fun s => !s.tsValues.isEmpty) = true ∧
        (ourSyns inc2.proto).any (fun s => !s.tsValues.isEmpty) = true) := by
  intro inc2 _ hest' hcs' hcos'
  have hproto2 : inc2.proto = inc.proto ++ [.sent tx] := by rw [appendOwn_proto]; rfl
  have hag2 : inc2.agreed = inc.agreed := rfl
  rw [hproto2] at hest' hcs' hcos' ⊢
  rw [hag2] at hest'
  have hest0 : established inc.agreed inc.proto = false := by
    rw [TcpLayerTopTimersSendRfc.established_snoc_sent] at hest'; exact hest'
  have hcs0 : crossingSyns inc.proto = true := hsyn_not_initial_if_cs hcs'
  have hca_eq : crossingAckSeen (inc.proto ++ [.sent tx]) = crossingAckSeen inc.proto := by
    have hour_init : (ourSyns inc.proto).any (fun s => s.isInitialSyn) = true := by
      unfold crossingSyns at hcs0
      exact (Bool.and_eq_true _ _ |>.mp hcs0).1
    have htx_init : (txs inc.proto).any (fun t => t.seg.isInitialSyn) = true := by
      obtain ⟨s, hs, hsi⟩ := List.any_eq_true.mp hour_init
      unfold ourSyns at hs
      obtain ⟨hs_map, _⟩ := List.mem_filter.mp hs
      obtain ⟨t, ht, hseg⟩ := List.mem_map.mp hs_map
      refine List.any_eq_true.mpr ⟨t, ht, by rw [hseg]; exact hsi⟩
    apply TcpProtoSpec.Progress.crossingAckSeen_snoc_of _ _ _
      (TcpProtoSpec.Progress.ourSynAcked_snoc_sent _ _)
    rw [TcpLayerTopTimersSendRfc.txs_snoc_sent, List.any_append, htx_init]
    rfl
  have hcos0 : crossingOptionsSettled inc.proto = false := by
    unfold crossingOptionsSettled at hcos' ⊢
    rw [hca_eq, TcpLayerTopTimersSendRfc.ourSyns_snoc_sent, TcpLayerTopTimersSendRfc.peerSyns_snoc_sent,
      List.any_append] at hcos'
    cases h1 : crossingAckSeen inc.proto <;>
      cases h2 : (ourSyns inc.proto).any (fun s => s.isSynAck) <;>
      cases h3 : (peerSyns inc.proto).any (fun s => s.isSynAck) <;>
      simp [h1, h2, h3] at hcos' ⊢
  obtain ⟨hws0, hts0⟩ := hrm0.crossing_offers hft hest0 hcs0 hcos0
  rw [TcpLayerTopTimersSendRfc.ourSyns_snoc_sent, TcpLayerTopTimersSendRfc.peerSyns_snoc_sent]
  refine ⟨by rw [List.any_append, hws0]; rfl, fun hst => ?_⟩
  have hst0 : row.agreed.stamps = .On := by
    change row'.incarnation.agreed.stamps = .On at hst; rw [hcore.agreed_eq] at hst; exact hst
  obtain ⟨hp, ho⟩ := hts0 hst0
  exact ⟨hp, by rw [List.any_append, ho]; rfl⟩

end CoreActiveFields

section SeqStreamAndTsActiveFields

/-- Exact `newOctets` count for a stream segment over a row satisfying `RowMatchesInc.sent_before`. -/
theorem newOctets_of_sentBefore {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn}
    {inc : Inc Msg} {pl : output.Plan} {tx : Tx}
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hno_rst : tx.seg.header.flags.rst = false)
    (hseq : tx.seg.header.seq = UInt32.ofNat pl.seq.val)
    (hdlen : tx.seg.data.length = pl.text.val)
    (hsyn_no_text : tx.seg.header.flags.syn = true → pl.text = 0#u64)
    (htext_ge_ts : 0 < pl.text.val → textStart row ≤ pl.seq.val)
    (htext_le_max : 0 < pl.text.val → pl.seq.val ≤ row.send.max.val)
    (htext_in_buf : 0 < pl.text.val → pl.seq.val + pl.text.val ≤ textStart row + row.send_buffer.len.val)
    (htext_span : 0 < pl.text.val → pl.seq.val + pl.text.val ≤ row.send.una.val + 2147483648)
    (hmax_span0 : row.send.max.val - row.send.una.val < 2147483648) :
    newOctets inc.agreed inc.proto tx.seg =
      pl.seq.val + pl.text.val - max row.send.max.val pl.seq.val := by
  by_cases ht0 : pl.text.val = 0
  · have hd0 : tx.seg.data.length = 0 := hdlen.trans ht0
    unfold newOctets; rw [hd0]; split <;> simp <;> omega
  · have htpos : 0 < pl.text.val := Nat.pos_of_ne_zero ht0
    have hnsyn : tx.seg.header.flags.syn = false := by
      by_contra hs; have := hsyn_no_text (Bool.eq_true_of_not_eq_false hs)
      rw [this] at ht0; exact ht0 rfl
    have hka_f : keepAliveForm (sndState inc.agreed inc.proto) tx.seg = false :=
      keepAliveForm_false_of_pos_text hft hrm0 hseq (htext_ge_ts htpos) (htext_le_max htpos) hmax_span0
    have hstream : streamSend inc.agreed inc.proto tx.seg = true := by
      unfold streamSend; rw [hno_rst, hka_f]; rfl
    unfold newOctets
    simp only [hstream, ↓reduceIte, hdlen]
    have hfds : tx.seg.firstDataSeq = UInt32.ofNat pl.seq.val := by
      unfold Segment.firstDataSeq; rw [hseq, hnsyn]; simp
    have hfilt : (List.range pl.text.val).filter
        (fun i => !sentBefore inc.agreed inc.proto (tx.seg.firstDataSeq + UInt32.ofNat i)) =
        (List.range pl.text.val).filter (fun i => decide (row.send.max.val ≤ pl.seq.val + i)) := by
      apply List.filter_congr
      intro i hi
      have hi_lt : i < pl.text.val := List.mem_range.mp hi
      have hadd : tx.seg.firstDataSeq + UInt32.ofNat i = UInt32.ofNat (pl.seq.val + i) := by
        rw [hfds]; apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_ofNat', UInt32.toNat_ofNat']
        exact (Nat.add_mod _ _ _).symm
      rw [hadd, hrm0.sent_before hft (pl.seq.val + i)
        (by have := htext_ge_ts htpos; omega)
        (by have := htext_in_buf htpos; have := htext_span htpos; omega)]
      by_cases hlt : pl.seq.val + i < row.send.max.val
      · simp [hlt]
      · have hge : row.send.max.val ≤ pl.seq.val + i := by omega
        simp [hlt, hge]
    rw [hfilt]
    have hcnt : ∀ (n a m : Nat),
        ((List.range n).filter (fun i => decide (m ≤ a + i))).length = a + n - max m a := by
      intro n a m
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.filter_append, List.length_append, ih, List.filter_cons, List.filter_nil]
        by_cases h : m ≤ a + n
        · simp [h]; omega
        · simp [h]; omega
    exact hcnt pl.text.val pl.seq.val row.send.max.val

end SeqStreamAndTsActiveFields

section AliveKarnRetransEcnActiveFields

/-- **`RowMatchesInc.alive_sync` discharge** across `Layer.emit`. The segment `Goes` as a keep-alive exactly
when the log counts it as one: then the row counts it and its two clocks start, else they stay. The
answer to a probe of a closed window ends with the next probe the log counts. -/
theorem alive_sync_after_emit {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn}
    {inc : Inc Msg} {tx : Tx} {more : SendMore} {Goes : Prop}
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hcore : SentCorePreserved row row')
    (ht_now : tx.t = row.now.val)
    (counts : (keepAliveForm (sndState inc.agreed (proj (entries inc.log))) tx.seg &&
      !isWindowProbe inc.agreed (entries inc.log) tx.seg) = true ↔ Goes)
    (went : Goes → row'.probes_unanswered.val ≤ row.probes_unanswered.val + 1 ∧
      row'.keep_alive_from = row.now ∧ row'.last_keep_alive = row.now)
    (kept : ¬ Goes → row'.probes_unanswered = row.probes_unanswered ∧
      row'.keep_alive_from = row.keep_alive_from ∧ row'.last_keep_alive = row.last_keep_alive)
    (from_le : row.keep_alive_from.val ≤ row.now.val)
    (probe : row.state ≠ .TimeWait →
      (isEffProbe inc.agreed inc.proto tx.seg = true → row'.probe_answered = conn.Answered.No) ∧
      (isEffProbe inc.agreed inc.proto tx.seg = false → row'.probe_answered = row.probe_answered))
    (una_le : row.send.una.val ≤ row.send.max.val) (max_le : row.send.max.val ≤ row'.send.max.val) :
    let inc2 := Inc.appendOwn inc [.entry (.sent tx more)]
    HasFourTuple row'.state →
      row'.probes_unanswered.val ≤ keepAlivesUnanswered inc2.agreed (entries inc2.log) ∧
      (row'.idle = conn.Idle.On →
        (∀ r ∈ (rxs inc2.proto).filter (fun r => r.d.action == .process), r.t ≤ row'.last_heard.val) ∧
        (∀ r ∈ (rxs inc2.proto).filter (fun r => r.d.action == .process), r.t ≤ row'.keep_alive_from.val) ∧
        (∀ t0, lastKeepAliveTime inc2.agreed (entries inc2.log) = some t0 →
          t0 ≤ row'.keep_alive_from.val)) ∧
      (row'.state ≠ .TimeWait →
        ((row'.send.window = 0#u64 ∧ row'.probe_answered = conn.Answered.Yes) ↔
          probesAnswered inc2.agreed inc2.proto = true)) ∧
      (row'.state ≠ .TimeWait →
        ∀ t0, lastKeepAliveTime inc2.agreed (entries inc2.log) = some t0 → row'.last_keep_alive.val = t0) ∧
      KeepAliveRests row'.state row'.send.una row'.send.max row'.idle row'.keep_alive_from
        row'.last_keep_alive inc2.agreed (entries inc2.log) := by
  intro inc2 _
  obtain ⟨count0, on0, answered0, last0, rests0⟩ := hrm0.alive_sync hft
  have proto2 : inc2.proto = inc.proto ++ [.sent tx] := by rw [appendOwn_proto]; rfl
  have log2 : entries inc2.log = entries inc.log ++ [.sent tx more] := by rw [appendOwn_entries]; rfl
  have agreed2 : inc2.agreed = inc.agreed := rfl
  have idle_eq : row'.idle = row.idle := hcore.idle_eq
  have heard_eq : row'.last_heard = row.last_heard := hcore.last_heard_eq
  have live (now_ : row'.state ≠ .TimeWait) : row.state ≠ .TimeWait :=
    fun waiting => now_ (hcore.closing_state.2.mpr waiting)
  have later : row.keep_alive_from.val ≤ row'.keep_alive_from.val := by
    by_cases goes : Goes
    · rw [(went goes).2.1]; exact from_le
    · rw [(kept goes).2.1]
  have rested (eligible : TcpEffect.KeepAliveEligible row'.state) (empty : row'.send.max = row'.send.una) := by
    have before : TcpEffect.KeepAliveEligible row.state := by
      change TcpEffect.KeepAliveEligible row'.incarnation.state at eligible
      rcases hcore.state_step with same | ⟨_, next⟩ | ⟨_, next⟩ | ⟨_, next⟩
      · rwa [same] at eligible
      all_goals
        rw [next] at eligible
        rcases eligible with h | h | h <;> cases h
    have una : row'.send.una = row.send.una := hcore.send_una_eq
    have := congrArg UScalar.val empty
    rw [una] at this
    exact rests0 before (UScalar.eq_of_val_eq (by omega))
  rw [proto2, agreed2, log2, keepAlivesUnanswered_snoc_sent, lastKeepAliveTime_snoc_sent,
    TcpLayerTopTimersSendRfc.rxs_snoc_sent, heard_eq, idle_eq]
  refine ⟨?_, fun on => ⟨(on0 on).1, fun r hr => ((on0 on).2.1 r hr).trans later, fun t0 last => ?_⟩, fun now_ => ?_,
    fun now_ t0 last => ?_, fun eligible empty => ?_⟩
  · by_cases goes : Goes
    · rw [ite_eq_left (counts.mpr goes)]
      exact (went goes).1.trans (Nat.add_le_add_right count0 1)
    · rw [ite_eq_right (mt counts.mp goes), (kept goes).1]
      exact count0
  · by_cases goes : Goes
    · rw [ite_eq_left (counts.mpr goes), ht_now] at last
      rw [(went goes).2.1, Option.some.inj last]
    · rw [ite_eq_right (mt counts.mp goes)] at last
      exact ((on0 on).2.2 t0 last).trans later
  · have window : row'.send.window = row.send.window := hcore.send_window_eq
    rw [probesAnswered_snoc_sent _ _ _ (adoptedZero_snoc_sent _ _ _), window]
    cases asks : isEffProbe inc.agreed inc.proto tx.seg with
    | true => simp [(probe (live now_)).1 asks]
    | false =>
      rw [(probe (live now_)).2 asks]
      simpa using answered0 (live now_)
  · by_cases goes : Goes
    · rw [ite_eq_left (counts.mpr goes), ht_now] at last
      rw [(went goes).2.2, Option.some.inj last]
    · rw [ite_eq_right (mt counts.mp goes)] at last
      rw [(kept goes).2.2]
      exact last0 (live now_) t0 last
  · obtain ⟨forgotten, moved⟩ := rested eligible empty
    rw [lastKeepAliveTime_snoc_sent]
    by_cases goes : Goes
    · rw [ite_eq_left (counts.mpr goes), (went goes).2.1]
      exact ⟨nofun, fun _ => ⟨.sent tx more, List.mem_append_right _ List.mem_cons_self, trivial, ht_now.ge⟩⟩
    · rw [ite_eq_right (mt counts.mp goes), (kept goes).2.1, (kept goes).2.2]
      exact ⟨forgotten, fun on => (moved on).append _⟩

/-- **`RowMatchesInc.retrans_sync` discharge** across `Layer.emit` (all 3 conjuncts:
`stalledSince`, `rtoProbeSince`, and `r1_advised`).
A first send of a segment the layer below deferred keeps its probe clock. -/
theorem retrans_sync_after_emit {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn}
    {inc : Inc Msg} {tx : Tx} {more : SendMore}
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hcore : SentCorePreserved row row')
    (ht_now : tx.t = row.now.val)
    (huna_lt_step : row.send.una.val < row.send.max.val →
      row'.retrans.una_since = row.retrans.una_since)
    (hfresh_stall : row.send.max.val = row.send.una.val → row.send.una.val < row'.send.max.val →
      stalledSince inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) = none ∧
      streamSend inc.agreed inc.proto tx.seg = true ∧
      occupies tx.seg (UInt32.ofNat row.send.una.val) = true ∧
      row'.retrans.una_since = row.now)
    (hprobe_step : row'.send.una.val < row'.send.max.val → row.send.window = 0#u64 →
      ((zeroWindowRegime inc.agreed inc.proto && !tx.seg.header.flags.syn &&
        streamSend inc.agreed inc.proto tx.seg && occupies tx.seg (UInt32.ofNat row.send.una.val)) = true →
        (row.retrans.probe_since = seq.FAR → row'.retrans.probe_since = row.now ∧ row.now ≠ seq.FAR) ∧
        (row.retrans.probe_since ≠ seq.FAR → row'.retrans.probe_since = row.retrans.probe_since)) ∧
      ((zeroWindowRegime inc.agreed inc.proto && !tx.seg.header.flags.syn &&
        streamSend inc.agreed inc.proto tx.seg && occupies tx.seg (UInt32.ofNat row.send.una.val)) = false →
        row'.retrans.probe_since = row.retrans.probe_since) ∧
      (row.send.max.val = row.send.una.val →
        rtoProbeSince inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) =
          (if row.retrans.probe_since = seq.FAR then none else some row.retrans.probe_since.val)))
    (hr1_eq : row'.retrans.r1_advised = row.retrans.r1_advised)
    (hr1_fresh_false : row.send.max.val = row.send.una.val → row.retrans.r1_advised = false)
    (huna_le_max : row.send.una.val ≤ row.send.max.val)
    (hiss_lt_if_max : row.send.una.val < row.send.max.val → row.send.iss.val < row.send.max.val)
    (hout_snoc : row.send.una.val < row.send.max.val →
      outstanding (sndState inc.agreed (inc.proto ++ [.sent tx])) (UInt32.ofNat row.send.una.val) = true) :
    let inc2 := Inc.appendOwn inc [.entry (.sent tx more)]
    HasFourTuple row'.state → row'.send.una.val < row'.send.max.val →
      stalledSince inc2.agreed (entries inc2.log) (UInt32.ofNat row'.send.una.val) =
        some row'.retrans.una_since.val ∧
      (row'.send.window = 0#u64 →
        rtoProbeSince inc2.agreed (entries inc2.log) (UInt32.ofNat row'.send.una.val) =
          (if row'.retrans.probe_since = seq.FAR then none else some row'.retrans.probe_since.val)) ∧
      (row'.retrans.r1_advised = true →
        reportsOn tcpEndpointConfig (entries inc2.log) = true →
        ∃ k t, sameR1Stall inc2.agreed (entries inc2.log) (UInt32.ofNat row'.send.una.val) k
          (entries inc2.log).length ∧
          reached inc2.agreed ((entries inc2.log).take k) (UInt32.ofNat row'.send.una.val) t
            (thresholds tcpEndpointConfig inc2.agreed ((entries inc2.log).take k)
              (UInt32.ofNat row'.send.una.val)).1 = true ∧
          (entries inc2.log)[k]? = some (.report t .excessiveRetransmission)) := by
  intro inc2 _ hlt'
  have hent2 : entries inc2.log = entries inc.log ++ [.sent tx more] := by
    rw [appendOwn_entries]; rfl
  have hag2 : inc2.agreed = inc.agreed := rfl
  have huna' : row'.send.una = row.send.una := hcore.send_una_eq
  have hwin' : row'.send.window = row.send.window := hcore.send_window_eq
  rw [hent2, hag2, huna', hwin']
  have probeAfter : isWindowProbe inc.agreed (entries inc.log) tx.seg = false → row.send.window = 0#u64 →
      rtoProbeSince inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) =
        (if row.retrans.probe_since = seq.FAR then none else some row.retrans.probe_since.val) →
      rtoProbeSince inc.agreed (entries inc.log ++ [.sent tx more]) (UInt32.ofNat row.send.una.val) =
        (if row'.retrans.probe_since = seq.FAR then none else some row'.retrans.probe_since.val) := by
    intro plain hw0 hpr0'
    obtain ⟨hpt, hpf, _⟩ := hprobe_step hlt' hw0
    simp only [rtoProbeSince] at hpr0' ⊢
    rw [deferredRtoOrigin_snoc_plain _ _ _ _ plain]
    generalize (((deferredRtoOrigin inc.agreed (entries inc.log)).filter
      (fun o => o.seq == UInt32.ofNat row.send.una.val)).bind (·.probe)) = D at hpr0' ⊢
    cases D with
    | some p =>
      simp only [Option.some_or] at hpr0' ⊢
      have hfar : row.retrans.probe_since ≠ seq.FAR := by
        intro h; rw [h] at hpr0'; simp at hpr0'
      have hsame : row'.retrans.probe_since = row.retrans.probe_since := by
        cases hc : (zeroWindowRegime inc.agreed inc.proto && !tx.seg.header.flags.syn &&
            streamSend inc.agreed inc.proto tx.seg && occupies tx.seg (UInt32.ofNat row.send.una.val)) with
        | true => exact (hpt hc).2 hfar
        | false => exact hpf hc
      rw [hsame]; exact hpr0'
    | none =>
      simp only [Option.none_or] at hpr0' ⊢
      rw [probeTransmissions_snoc_sent, show proj (entries inc.log) = inc.proto from rfl]
      cases hc : (zeroWindowRegime inc.agreed inc.proto && !tx.seg.header.flags.syn &&
          streamSend inc.agreed inc.proto tx.seg && occupies tx.seg (UInt32.ofNat row.send.una.val)) with
      | true =>
        simp only [↓reduceIte, hpr0']
        by_cases hfar : row.retrans.probe_since = seq.FAR
        · obtain ⟨hnow_ps, hne_far⟩ := (hpt hc).1 hfar
          simp [hfar, hnow_ps, hne_far, ht_now]
        · have hsame_ps := (hpt hc).2 hfar
          simp [hfar, hsame_ps]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hpr0', hpf hc]
  by_cases hlt0 : row.send.una.val < row.send.max.val
  · obtain ⟨hs0, hpr0, hr10⟩ := hrm0.retrans_sync hft hlt0
    have hus_eq := huna_lt_step hlt0
    refine ⟨?_, ?_, ?_⟩
    · rw [stalledSince_snoc_sent, show proj (entries inc.log) = inc.proto from rfl, hs0, hus_eq]
      split <;> rfl
    · intro hw0
      refine probeAfter (isWindowProbe_false_of_outstanding (m := more)
        (y := UInt32.ofNat row.send.una.val) ?_) hw0 (hpr0 hw0)
      rw [TcpLayerTopRowRecovery.proj_snoc_sent]
      exact hout_snoc hlt0
    · intro hr1 hrep
      rw [hr1_eq] at hr1
      have hrep0 : reportsOn tcpEndpointConfig (entries inc.log) = true := by
        unfold reportsOn settingsNow at hrep ⊢
        rw [Settings.read_append, Settings.read_of_noSettings _ _ (by simp [Entry.setting])] at hrep
        exact hrep
      obtain ⟨k, t, hss, hreach, hget⟩ := hr10 hr1 hrep0
      have hkL : k < (entries inc.log).length := (List.getElem?_eq_some_iff.mp hget).1
      have hsnd0 := hrm0.snd_sync hft (hiss_lt_if_max hlt0)
      have hproto_eq : proj (entries inc.log ++ [Entry.sent tx more]) = inc.proto ++ [.sent tx] := by
        simp [proj, List.filterMap_append, Entry.event?]; rfl
      have huna_end : (sndState inc.agreed (inc.proto ++ [.sent tx])).una =
          UInt32.ofNat row.send.una.val := by
        rw [sndState_una_snoc_sent_of_not_first_syn _ _ _ (Or.inl (by rw [hsnd0.1]; rfl))]
        exact hsnd0.2.1
      have hpos' : earliestRtoPosition inc.agreed (entries inc.log ++ [Entry.sent tx more]) =
          some (UInt32.ofNat row.send.una.val) := by
        have o := hout_snoc hlt0
        unfold earliestRtoPosition
        rw [hproto_eq]
        unfold outstanding at o
        simp only [Bool.and_eq_true] at o
        have hne : (sndState inc.agreed (inc.proto ++ [.sent tx])).una ≠
            (sndState inc.agreed (inc.proto ++ [.sent tx])).nxt := by
          intro e
          have r := o.2
          rw [← e, UInt32.sub_self] at r
          simp [TcpProtoSpec.Before.inRange32, inRange32] at r
        rw [huna_end] at hne
        simp [earliestOutstanding, o.1, hne, huna_end]
      have flightExt : ∀ k, sameStall inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) k
          (entries inc.log).length →
          sameStall inc.agreed (entries inc.log ++ [Entry.sent tx more])
            (UInt32.ofNat row.send.una.val) k (entries inc.log ++ [Entry.sent tx more]).length := by
        intro k hss
        unfold sameStall at hss ⊢
        have hkL : k < (entries inc.log).length := hss.1
        have huna_end_eq : (sndState inc.agreed (proj (entries inc.log ++ [Entry.sent tx more]))).una =
            (sndState inc.agreed (proj (entries inc.log))).una := by
          have hproto_eq : proj (entries inc.log ++ [Entry.sent tx more]) = inc.proto ++ [.sent tx] := by
            simp [proj, List.filterMap_append, Entry.event?]; rfl
          rw [hproto_eq, show proj (entries inc.log) = inc.proto from rfl]
          have hsnd0 := hrm0.snd_sync hft (hiss_lt_if_max hlt0)
          exact sndState_una_snoc_sent_of_not_first_syn _ _ _ (Or.inl (by rw [hsnd0.1]; rfl))
        have htake_end : (entries inc.log ++ [Entry.sent tx more]).take (entries inc.log ++ [Entry.sent tx more]).length =
            entries inc.log ++ [Entry.sent tx more] := List.take_length
        refine ⟨by simp; omega, fun j hj1 hj2 => ?_, fun j r m hj1 hj2 hgj ha hp => ?_⟩
        · rw [htake_end, huna_end_eq]
          by_cases hjL : j ≤ (entries inc.log).length
          · rw [List.take_append_of_le_length hjL]
            have h1 := hss.2.1 j hj1 hjL
            rw [List.take_length] at h1
            exact h1
          · have hj_eq : j = (entries inc.log).length + 1 := by simp at hj2; omega
            subst hj_eq
            have hlen_eq : (entries inc.log ++ [Entry.sent tx more]).length = (entries inc.log).length + 1 := by simp
            rw [← hlen_eq, List.take_length]
            have hproto_eq : proj (entries inc.log ++ [Entry.sent tx more]) = inc.proto ++ [.sent tx] := by
              simp [proj, List.filterMap_append, Entry.event?]; rfl
            exact ⟨by rw [hproto_eq]; exact hout_snoc hlt0, huna_end_eq⟩
        · by_cases hjL : j < (entries inc.log).length
          · rw [List.getElem?_append_left hjL] at hgj
            rw [List.take_append_of_le_length (Nat.le_of_lt hjL), List.take_append_of_le_length (by omega)]
            exact hss.2.2 j r m hj1 hjL hgj ha hp
          · exfalso
            have hj_eq : j = (entries inc.log).length := by simp at hj2; omega
            subst hj_eq
            simp at hgj
      refine ⟨k, t, ?_, by rw [List.take_append_of_le_length (Nat.le_of_lt hkL)]; exact hreach,
        by rw [List.getElem?_append_left hkL]; exact hget⟩
      exact TcpLayerTopRowRecovery.sameR1Stall_snoc_sent flightExt hpos' k hss
  · -- Fresh stall: `row.send.max.val = row.send.una.val` and `row.send.una.val < row'.send.max.val`.
    have hmu : row.send.max.val = row.send.una.val := by omega
    have hlt'_row : row.send.una.val < row'.send.max.val := by rw [← huna']; exact hlt'
    obtain ⟨hnone, hss_tx, hocc_tx, hus'⟩ := hfresh_stall hmu hlt'_row
    refine ⟨?_, ?_, ?_⟩
    · rw [stalledSince_snoc_sent, show proj (entries inc.log) = inc.proto from rfl]
      simp only [hss_tx, hocc_tx, Bool.and_true, ↓reduceIte, hnone, Option.none_or, hus', ht_now]
    · intro hw0
      exact probeAfter (isWindowProbe_false_of_streamSend hss_tx) hw0 ((hprobe_step hlt' hw0).2.2 hmu)
    · intro hr1; rw [hr1_eq, hr1_fresh_false hmu] at hr1; cases hr1

/-- **`RowMatchesInc.retrans_timer_ge_lastSend` discharge** across `Layer.emit`:
- when `tx` does NOT occupy `SND.UNA` (or is not a stream send), `lastSend` is unchanged and the
  retransmit timer is non-decreasing;
- when `tx` DOES occupy `SND.UNA` and arms/rearms `timers.retransmit := sat_add now rto_ms`,
  `t0 + r0 = now + rtoAfter.rto ≤ now + row.rtt.rto ≤ row'.timers.retransmit` (outside saturation). -/
theorem retrans_timer_ge_lastSend_after_emit {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn}
    {inc : Inc Msg} {tx : Tx} {more : SendMore}
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hcore : SentCorePreserved row row')
    (ht_now : tx.t = row.now.val)
    (htimer_occ : streamSend inc.agreed inc.proto tx.seg = true →
      occupies tx.seg (UInt32.ofNat row.send.una.val) = true →
      row'.timers.retransmit ≠ seq.FAR →
      (row.now.val : Rat) + (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto ≤
        (row'.timers.retransmit.val : Rat))
    (htimer_keep : (streamSend inc.agreed inc.proto tx.seg &&
        occupies tx.seg (UInt32.ofNat row.send.una.val)) = false →
      row.send.una.val < row.send.max.val →
      row'.timers.retransmit ≠ seq.FAR →
      row.timers.retransmit ≠ seq.FAR ∧ row.timers.retransmit.val ≤ row'.timers.retransmit.val)
    (hfresh_occ : row.send.una.val = row.send.max.val → row.send.una.val < row'.send.max.val →
      streamSend inc.agreed inc.proto tx.seg = true ∧
      occupies tx.seg (UInt32.ofNat row.send.una.val) = true)
    (huna_le_max : row.send.una.val ≤ row.send.max.val) :
    let inc2 := Inc.appendOwn inc [.entry (.sent tx more)]
    HasFourTuple row'.state →
      row'.timers.retransmit ≠ seq.FAR →
      row'.send.una.val < row'.send.max.val →
      ∀ t0 r0,
        lastSend tcpEndpointConfig.rto inc2.agreed (entries inc2.log)
          (UInt32.ofNat row'.send.una.val) = some (t0, r0) →
        (t0 : Rat) + r0 ≤ (row'.timers.retransmit.val : Rat) := by
  intro inc2 _ hne_far hlt' t0 r0 hls
  have hent2 : entries inc2.log = entries inc.log ++ [.sent tx more] := by
    rw [appendOwn_entries]; rfl
  have hag2 : inc2.agreed = inc.agreed := rfl
  have huna' : row'.send.una = row.send.una := hcore.send_una_eq
  rw [hent2, hag2, huna', lastSend_snoc_sent, show proj (entries inc.log) = inc.proto from rfl] at hls
  cases hc : (streamSend inc.agreed inc.proto tx.seg && occupies tx.seg (UInt32.ofNat row.send.una.val)) with
  | true =>
    simp only [hc, ↓reduceIte] at hls
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hls)
    obtain ⟨hss, hocc⟩ := Bool.and_eq_true _ _ |>.mp hc
    rw [ht_now]
    exact htimer_occ hss hocc hne_far
  | false =>
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at hls
    have hlt0 : row.send.una.val < row.send.max.val := by
      by_contra hge
      have heq : row.send.una.val = row.send.max.val := by omega
      obtain ⟨hss, hocc⟩ := hfresh_occ heq (by rw [← huna']; exact hlt')
      rw [hss, hocc] at hc; cases hc
    obtain ⟨hne0, hle⟩ := htimer_keep hc hlt0 hne_far
    have hprev := hrm0.retrans_timer_ge_lastSend hft hne0 hlt0 t0 r0 hls
    have hle_rat : (row.timers.retransmit.val : Rat) ≤ (row'.timers.retransmit.val : Rat) := by
      exact_mod_cast hle
    exact le_trans hprev hle_rat

end AliveKarnRetransEcnActiveFields

section OwedCongSendRulesAndRowReads

/-! ## Section 6: `owed_sync` (+ Witness), `cong_sync`, Wire `SendRules`, & `RowReads` -/

/-- After a committed send at RCV.NXT the only possible remaining reply is
a pending SYN,ACK. A standalone ACK keeps its native retransmission cursor. -/
theorem owed_sync_after_emit {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn}
    {inc : Inc Msg} {tx : Tx} {more : SendMore} {net : Network} {cfg : LocalConfig}
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hno_rst : tx.seg.header.flags.rst = false)
    (valid : ∀ pe ∈ withPrefix (inc.proto ++ [.sent tx]), EventOk net cfg inc.agreed pe)
    (history : row.state ≠ .TimeWait → TcpLayerTopRowSynUnacked.SynAckHeadLog inc.agreed inc.proto)
    (lower : row.send.iss.val ≤ row.send.una.val) (middle : row.send.una.val ≤ row.send.next.val)
    (upper : row.send.next.val ≤ row.send.max.val)
    (keepCursor : row.send.next = row.send.iss → tx.seg.header.flags.syn = false →
      row'.send.next = row'.send.iss)
    (wireAck : tx.seg.header.flags.ack = true →
      tx.seg.header.ack = UInt32.ofNat row.recv.next.val) :
    let inc2 := Inc.appendOwn inc [.entry (.sent tx more)]
    HasFourTuple row'.state →
      ∀ r ∈ owedReplies inc2.agreed inc2.proto,
        (∃ n, r = .ack n ∧ row'.ack_owed = true ∧ le32 n (UInt32.ofNat row'.recv.next.val) = true ∧
          (UInt32.ofNat row'.recv.next.val - n).toNat + (row'.recv.edge.val - row'.recv.next.val) <
            2147483648) ∨
        (r = .ackData ∧ row'.ack_owed = true ∧ row'.send.next = row'.send.max ∧
          row'.send.una = row'.send.max ∧ row'.incarnation.resend = conn.Resend.No ∧
          row'.send.iss.val < row'.send.una.val) ∨
        (r = .synAck ∧ row'.send.next = row'.send.iss) := by
  intro inc2 _ r remaining
  have proto : inc2.proto = inc.proto ++ [.sent tx] := by rw [appendOwn_proto]; rfl
  change r ∈ owedReplies inc.agreed inc2.proto at remaining
  rw [proto] at remaining
  obtain ⟨events, sent⟩ := SendStream.allOk_snoc valid
  have covers (n : UInt32) (old : .ack n ∈ owedReplies inc.agreed inc.proto)
      (ack : tx.seg.header.flags.ack = true) : le32 n tx.seg.header.ack = true := by
    obtain ⟨k, same, _, bound, _⟩ | ⟨impossible, _⟩ | ⟨impossible, _⟩ :=
      hrm0.owed_sync hft (.ack n) old
    · cases same
      rwa [wireAck ack]
    · cases impossible
    · cases impossible
  have handshake (form : retryAckForm inc.agreed inc.proto tx.seg
      (owedReplies inc.agreed inc.proto) = true) : phase inc.agreed inc.proto = .synReceived := by
    cases queue : owedReplies inc.agreed inc.proto with
    | nil => rw [queue] at form; cases form
    | cons head rest =>
      rw [queue] at form
      obtain ⟨rfl, _, prior, _, received, _⟩ := Replies.retryAckForm_cons.mp form
      have present := TcpLayerTopCloseArriveTwSpec.receiveState_isSome_iff_peerSyn_of_valid
        (cfgOf := fun _ : Unit => cfg) (secret := ()) events
      have peer : (peerSyn inc.proto).isSome = true := by
        rw [← present]
        cases observed : receiveState inc.agreed inc.proto with
        | none => rw [observed] at received; cases received
        | some q => rfl
      exact TcpLayerTopRowSynUnacked.pending_retry_phase hrm0 hft (queue ▸ List.mem_cons_self)
        prior peer history lower middle upper
  obtain ⟨rfl, noSyn⟩ := TcpLayerTopHandshakeSynRecv.reply_left_after_send events sent.sent_rules
    hno_rst hrm0.no_owed_rst covers handshake remaining
  exact .inr (.inr ⟨rfl, keepCursor (TcpLayerTopRowSynUnacked.owed_synAck_cursor hrm0 hft
    (TcpLayerTopRowSynUnacked.mem_snoc_sent remaining)) noSyn⟩)

end OwedCongSendRulesAndRowReads

#print axioms crossing_offers_after_emit
#print axioms newOctets_of_sentBefore
#print axioms alive_sync_after_emit
#print axioms retrans_sync_after_emit
#print axioms retrans_timer_ge_lastSend_after_emit
#print axioms owed_sync_after_emit
end TcpLayerTopTimersRowEmitActive
