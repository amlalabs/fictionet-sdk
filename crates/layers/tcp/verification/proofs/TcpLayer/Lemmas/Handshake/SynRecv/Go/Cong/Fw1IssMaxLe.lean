import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceHoldSource
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveFinSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvAvoidQuiet
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Recovery.AdvPrevLossFull
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Handshake.SynSent.Est.Fields.SynAckRxUrgentFloor
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.RtoSyncReceived
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Frame.ButKarn

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvGoCong

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopFrame (Fld rowMatchesInc_field)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoAdvCong (headEs Quiet3 headEs_quiet3)

variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-! # The congestion state of the processed SYN-RECEIVED row (`TcpLayerTopHandshakeSynRecvGoCong`)

RFC 9293 section 3.10.7.4, fifth check, SYN-RECEIVED STATE: "If SND.UNA <
SEG.ACK =< SND.NXT, then enter ESTABLISHED state and continue processing".
RFC 5681 section 3.1: the connection starts with no duplicate ACK counted and
outside recovery; RFC 6675 section 5.1: a post-RTO RecoveryPoint clears once
SND.UNA reaches it.

In SYN-RECEIVED nothing but our SYN,ACK has been sent (SND.MAX <= ISS + 1,
`RowReads.synrecv_max`), so the ACK that establishes the connection covers
everything sent: SND.UNA = SND.MAX = ISS + 1 after it. What `cong_sync` needs
of the row and log before that ACK:

* no `lossDetected` entry on the log (`noLoss`,
  `TcpLayerTopDataGeneralGoReactInputs.noLoss_before_establishment`: the first
  loss would need a congestion record on the unestablished log);
* the row's `TcpLayerTopRowReads.SynRecvCong` (`RowReads.syn_recv_fresh`): the
  congestion SMSS is the effective send MSS (`mss_eq`), no fast recovery
  (`not_fast`) and no previous loss window (`prev_loss_zero`).

The post-RTO RecoveryPoint (an RTO of our SYN or SYN,ACK) is `recover` + 1
(`RowRecovery.rto_sync`): the ACK reaches it, or SND.UNA stays below it and the
ACK stage keeps `recover`.

What the ACK stage leaves of the congestion state is named in
`SynRecvGoCongNative`: SMSS and the previous loss window kept, no duplicate
ACK counted, no fast recovery, and cwnd not grown.

* `synRecv_go_cong_sync`: `RowMatchesInc.cong_sync` of the processed row
  against the record's new last log
  `procInc inc (.received x m :: (headEs t optRtt optUrg ++ [.congestion t cv] ++ optCwnd b t))`,
  `cv` the processed row's congestion state, the shape of the advancing ACK's
  log (`TcpLayerTopDataGeneralGoAdvCongCc.adv_cong_sync_full`), with
  `cwndReduced` after it on a `handle_ece` cut (`b`).
-/

/-- What the ACK stage of the processed SYN-RECEIVED row leaves of the
congestion state of the old row `c`. -/
structure SynRecvGoCongNative (c c' : conn.Conn Bf Rn) : Prop where
  mss : c'.congestion.mss = c.congestion.mss
  dup_zero : c'.congestion.duplicate_acks = 0#u64
  not_fast : c'.congestion.recovery ≠ .Fast
  prev_loss : c'.send_cold.prev_loss_end = c.send_cold.prev_loss_end
  /-- RFC 5681 section 3.1: the ACK of the SYN,ACK acknowledges no text, so the
  window does not grow; an ECN-Echo only lowers it. -/
  cwnd_le : c'.congestion.cwnd.val ≤ c.congestion.cwnd.val
  epoch : c'.cc.cubic.epoch_active = true → c.cc.cubic.epoch_active = true
  /-- `open_ack`, CUBIC's new ACK and `handle_ece` keep `recover`. -/
  recover : c'.congestion.recover = c.congestion.recover
  /-- The ACK of everything sent leaves no recovery (`open_ack`, CUBIC's new ACK, the ECE path). -/
  recovery_none : c'.congestion.recovery = .None
  /-- The ACK of our SYN puts ssthresh at its initial value, the largest window; then
  `handle_ece` lowers it at most, and `open_ack` and CUBIC's new ACK keep it. -/
  ssthresh_le : c'.congestion.ssthresh.val ≤ 1073725440

section AckStage

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopDataGeneralGoAdvCong (CcKeep open_ack_step)
open TcpLayerTopDataGeneralGoAdvCongCc (CubicShape cc_step_mss prevAfter_zero)

/-! ## The ACK stage's congestion state (`SynRecvGoCongNative`)

In SYN-RECEIVED `arrive_ack_with` is `accept_ack` on the row `synAckedRow`
makes (ESTABLISHED, or FIN-WAIT-1 when a CLOSE queued a FIN), with SEG.ACK
`ack` past SND.UNA and at most SND.MAX; with SND.UNA = ISS and
SND.MAX <= ISS + 1, `ack` = SND.MAX. Its steps on the congestion state:

* `ingest_sack_blocks` (SACK agreed and blocks present): the scoreboard and
  the cold mask only;
* `handle_ece` (ECN agreed and ECE set, RFC 3168 section 6.1.2): cwnd and
  ssthresh lowered at most, SMSS, the recovery flag and the duplicate count
  kept (`EceAckFrame`);
* `advance_una_inner`: on the hot path `open_ack`, on the cold path Reno's
  `new_ack` (`open_ack` outside fast recovery) or CUBIC's new ACK
  (`CubicShape`), or with ECE taken the duplicate count cleared and the
  recovery flag off. Each keeps SMSS and leaves no duplicate ACK counted and
  no fast recovery; the previous loss window's end stays 0;
* `enter_sack_recovery` returns at once: at most one octet is outstanding
  after the ACK, so the scoreboard holds no run past SND.UNA and the lost
  edge is not past it (with SND.UNA = SND.MAX nothing is outstanding);
* `take_window`, `zwp_acked`, `arm_idle` and `after_ack` keep the congestion
  and cold send state.

The receive tail after it keeps both (`open_tail_shape`).
-/

/-- `after_ack` on an ESTABLISHED or FIN-WAIT-1 row keeps the congestion and
cold send state: ESTABLISHED is kept, FIN-WAIT-1 moves to FIN-WAIT-2 with
the idle timers re-armed at most. -/
theorem after_ack_opened_cc {x d : conn.Conn Bf Rn} {st : arrive.Step}
    (h : arrive.Conn.after_ack bR bM eR eM x = ok (st, d))
    (hst : x.state = .Established ∨ x.state = .FinWait1 ∨ x.state = .Closing) :
    CcKeep x d ∧ d.cc.cubic = x.cc.cubic := by
  obtain ⟨st', d', hrun, hnot, hfa⟩ := TcpLayerTopCloseArriveSpec.after_ack_spec bR bM eR eM x
  rw [hrun] at h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj h)
  by_cases hf : (match x.send.fin with | .Sent at' => x.send.una.val > at'.val | _ => false)
  · obtain ⟨hfw, hcl, -, other⟩ := hfa hf
    rcases hst with hst | hst | hst
    · rw [(other (by change x.state ≠ _; rw [hst]; intro h; cases h)
        (by change x.state ≠ _; rw [hst]; intro h; cases h)
        (by change x.state ≠ _; rw [hst]; intro h; cases h)).2]
      exact ⟨TcpLayerTopDataGeneralGoAdvCong.CcKeep.refl x, rfl⟩
    · obtain ⟨-, hoff, hon⟩ := hfw hst
      cases hidle : x.incarnation.idle with
      | Off => rw [hoff hidle]; unfold TcpEffect.armedFinWait2; split <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
      | On =>
        obtain ⟨idl, w, heq, -⟩ := hon hidle
        rw [heq]; unfold TcpEffect.armedFinWait2; split <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
    · obtain ⟨-, tm, heq, -⟩ := hcl hst
      rw [heq]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  · rw [(hnot hf).2]; exact ⟨TcpLayerTopDataGeneralGoAdvCong.CcKeep.refl x, rfl⟩

#print axioms after_ack_opened_cc

/-- `ingest_sack_blocks` changes the scoreboard, the episode's segment count
and the cold mask only, leaves the cold mask sound and keeps the scoreboard
within [SND.UNA, SND.MAX]. -/
theorem ingest_sack_blocks_cc (lwE : PoolProofs.Lawful eR eM) {r r' : conn.Conn Bf Rn}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {insp learned : Bool} {newUna : U64}
    (h : arrive.Conn.ingest_sack_blocks bR bM eR eM r sack sack_len insp newUna = ok (learned, r'))
    (hinv : TcpLayerSackInv.SackBoardInv lwE r)
    (hlim : r.incarnation.send.una.val < seq.LIMIT.val) :
    r'.congestion = r.congestion ∧
      r'.send_cold = { r.send_cold with ep_seg_sent := r'.send_cold.ep_seg_sent } ∧
      r'.send = { r.send with next := r'.send.next } ∧ r'.settings = r.settings ∧ r'.state = r.state ∧ r'.agreed = r.agreed ∧
      r'.cc = r.cc ∧ ColdMaskSound r' ∧ r'.send_buffer = r.send_buffer ∧
      r'.rtt_config = r.rtt_config ∧ r'.rtt = r.rtt ∧ TcpLayerSackInv.SackBoardInv lwE r' ∧
      r'.ecn = r.ecn := by
  obtain ⟨learned', sk, segments, mask, _, hrun, board, -, -, sound, -⟩ :=
    TcpLayerTopCloseArriveAckSpec.ingest_sack_blocks_total_spec bR bM eR eM lwE r sack sack_len
      insp newUna hinv hlim
  rw [hrun] at h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj h)
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, sound, rfl, rfl, rfl, board, rfl⟩

#print axioms ingest_sack_blocks_cc

/-- `handle_ece` keeps the send buffer and the RTT state, and a sound cold
mask stays sound. -/
theorem handle_ece_keeps {c d : conn.Conn Bf Rn}
    (h : arrive.Conn.handle_ece bR bM eR eM c = ok d)
    (hwf : CongestionWf c.congestion c.cc.cubic) (hcms : ColdMaskSound c) :
    ColdMaskSound d ∧ d.send_buffer = c.send_buffer ∧ d.rtt_config = c.rtt_config ∧
      d.rtt = c.rtt := by
  obtain ⟨cm, tm, cg, ecn', cb, hrun, -, -, hsound, -⟩ :=
    TcpLayerTopCloseArriveAckSpec.handle_ece_total_frame_spec bR bM eR eM c hwf
  rw [hrun] at h
  obtain rfl := TcpLayerArrive.ok_inj h
  exact ⟨hsound hcms, rfl, rfl, rfl⟩

/-- Writing the ECN agreement the row already has keeps the cold mask sound. -/
theorem coldMaskSound_ecn_same {c : conn.Conn Bf Rn} {e : conn.Ecn}
    (h : ColdMaskSound c) (he : c.incarnation.agreed.ecn = e) :
    ColdMaskSound { c with incarnation := { c.incarnation with
      agreed := { c.incarnation.agreed with ecn := e } } } := by
  subst he; exact h

/-! ### The ACK that does not acknowledge our SYN on that row

RFC 5681 section 2: a duplicate ACK needs outstanding data, and with our SYN
unacknowledged (SND.UNA = ISS) only the SYN and our FIN are outstanding
(`arrive.rs`, `una > iss` guard of `duplicate`). RFC 6675 section 4,
`IsLost(SND.UNA)`: DupThresh (3) discontiguous SACKed runs or more than
(DupThresh - 1) * SMSS SACKed octets above SND.UNA; with SND.MAX <= SND.UNA + 2
the scoreboard holds at most one run of at most two octets, so the native loss
edge (`assemble.lost_edge`) is not past SND.UNA and `enter_sack_recovery`
returns. -/

/-- An apart board within [lo, lo + 2] has no loss evidence from any run on:
fewer than three runs (at most one) and at most two octets. -/
theorem short_board_no_loss {b : List (Nat × Nat)} {lo dropped mss k : Nat}
    (hpos : ∀ x ∈ b, x.1 < x.2) (hpw : b.Pairwise (fun r q => r.2 < q.1))
    (hw : ∀ x ∈ b, lo ≤ x.1 ∧ x.2 ≤ lo + 2) :
    ¬ (3 ≤ ((b.drop k).filter (fun r => decide (dropped ≤ r.1))).length ∨
      (0 < mss ∧ 2 * mss < ((b.drop k).map fun r => r.2 - r.1).sum)) := by
  rcases b with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · simp
  · intro h
    have hx := hw x (List.mem_singleton_self x)
    have hlen : (([x].drop k).filter (fun r : Nat × Nat => decide (dropped ≤ r.1))).length ≤ 1 := by
      have h1 := List.length_filter_le (fun r : Nat × Nat => decide (dropped ≤ r.1)) ([x].drop k)
      have h2 : ([x].drop k).length ≤ 1 := by
        rw [List.length_drop, List.length_singleton]
        omega
      omega
    have hsum : (([x].drop k).map fun r : Nat × Nat => r.2 - r.1).sum ≤ 2 := by
      cases k with
      | zero =>
        simp only [List.drop_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        omega
      | succ k => simp
    rcases h with h | ⟨hm, h⟩ <;> omega
  · exfalso
    have h1 := hpos x (by simp)
    have h2 := hpos y (by simp)
    have h3 : x.2 < y.1 := (List.pairwise_cons.mp hpw).1 y (by simp)
    have h4 := hw x (by simp)
    have h5 := hw y (by simp)
    omega

/-- **The loss edge of a short scoreboard** (`assemble.lost_edge`,
`arrive.rs` `enter_sack_recovery`): with the scoreboard within [lo, hi] and
hi <= lo + 2, the edge is not past lo. -/
theorem lost_edge_le_una (lwE : PoolProofs.Lawful eR eM) {r : assemble.Runs Rn} {lo hi : Nat}
    {mss e : U64} (h : TcpLayerSackInv.RunsInv lwE r lo hi) (hhi : hi ≤ lo + 2)
    (he : assemble.Runs.lost_edge eR eM r mss = ok e) : e.val ≤ lo := by
  rw [TcpLayerScoreboard.runs_lost_edge_eq eR eM lwE] at he
  by_contra hlt
  obtain ⟨k, -, -, ev⟩ := TcpLayerScoreboard.lost_edge_suffix _ _ _ _ _ he (by omega)
  obtain ⟨hpos, hpw⟩ := (TcpLayerScoreboard.apart_iff _).mp h.apart
  exact short_board_no_loss hpos hpw
    (fun x hx => ⟨(h.within x hx).1, by have := (h.within x hx).2; omega⟩) ev

#print axioms lost_edge_le_una

end AckStage

/-- **SND.MAX <= ISS + 2 on a row with no text queued and SND.UNA = ISS**: SND.MAX is at
most the first text position plus our FIN octet (`RowsInv.send_max_le_buf`). -/
theorem iss_max_le_of_no_text {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c : conn.Conn Bf Rn}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hslot : SlotSome mem s at_ c)
    (hft : HasFourTuple c.state) (hlen : c.send_buffer.len = 0#usize)
    (hui : c.send.una = c.send.iss) :
    c.send.max.val ≤ c.send.iss.val + 2 := by
  have hmb := hRows.send_max_le_buf at_ c hslot hft
  have hlenv : c.send_buffer.len.val = 0 := by
    have h0 := congrArg UScalar.val hlen
    have hz : (0#usize : Usize).val = 0 := rfl
    omega
  have huiv : c.send.una.val = c.send.iss.val := congrArg UScalar.val hui
  unfold textStart at hmb
  cases hf : c.send.fin <;> simp only [hf] at hmb <;> (try split at hmb) <;> omega

#print axioms iss_max_le_of_no_text

/-- **SND.MAX <= ISS + 2 on the FIN-WAIT-1 row a CLOSE in SYN-RECEIVED left**
(SND.UNA = ISS): no text is queued (`RowMatchesInc.syn_unacked_no_text`,
`iss_max_le_of_no_text`). -/
theorem fw1_iss_max_le {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c : conn.Conn Bf Rn} {inc : Inc Msg}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hslot : SlotSome mem s at_ c)
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hfw1 : c.state = .FinWait1) (hui : c.send.una = c.send.iss) :
    c.send.max.val ≤ c.send.iss.val + 2 := by
  have hft : HasFourTuple c.state := by rw [hfw1]; trivial
  exact iss_max_le_of_no_text hRows hslot hft (hmatch0.syn_unacked_no_text hft hui hfw1) hui

#print axioms fw1_iss_max_le

/-- The ECN window cut's entry `optCwnd b t` is empty or one `cwndReduced`. -/
private theorem optCwnd_cases (b : Bool) (t : Nat) :
    TcpLayerTopDataProcBurst.optCwnd (Message := Msg) b t = [] ∨
      TcpLayerTopDataProcBurst.optCwnd (Message := Msg) b t = [Entry.wire (.cwndReduced t)] := by
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The congestion-avoidance growth over the entries after `i` is zero when no congestion
record of the log follows an earlier one (`congestionNow` of its prefix is none): every
term needs a previous congestion state. -/
private theorem caSum_zero_of_first (a : Agreed) (tr : List (Entry Msg)) (i : Nat)
    (h : ∀ k, k < tr.length → ∀ t0 cv, tr[k]? = some (Entry.congestion t0 cv) →
      congestionNow (tr.take k) = none) :
    (((List.range tr.length).filter (fun k => i < k ∧ k ≤ tr.length - 1)).map fun k =>
      match tr[k]?, congestionNow (tr.take k) with
      | some (.congestion _ c), some pc =>
        if cubicOn (tr.take k) = false ∧ pc.ssthresh ≤ pc.cwnd ∧ caGrowth a (tr.take k) = true
        then c.cwnd - pc.cwnd else 0
      | _, _ => 0).sum = 0 := by
  apply List.sum_eq_zero
  intro v hv
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hv
  have hkl : k < tr.length := List.mem_range.mp (List.mem_filter.mp hk).1
  cases he : tr[k]? with
  | none => rfl
  | some e =>
    cases hp : congestionNow (tr.take k) with
    | none => cases e <;> rfl
    | some pc =>
      cases e <;> first
        | rfl
        | (rename_i t0 cv; rw [h k hkl t0 cv he] at hp; cases hp)

/-- **`cong_sync` of the processed row whose ACK first acknowledges our SYN** (RFC 5681
section 3.1, RFC 6675 section 5.1): a SYN-RECEIVED row, or a FIN-WAIT-1 row a CLOSE in
SYN-RECEIVED left (SND.UNA = ISS, our FIN possibly still outstanding after the ACK). The old
log is not established, so it holds no congestion record (`noCong`) and no loss (`noLoss`):
no duplicate ACK is counted, no recovery latched, no loss episode or previous loss window, and
no congestion record has a previous one, so no congestion-avoidance growth is recorded. The
post-RTO RecoveryPoint, if any, is reached, or it is the old row's `recover` + 1 past the new
SND.UNA, which the ACK stage keeps (`hk_recover`). The SMSS is the send MSS the old row's
`agreed_sync` bounds; the congestion record is the processed row's state, followed by
`cwndReduced` when `b` (a `handle_ece` cut, RFC 3168 section 6.1.2), which no congestion
observer reads. `hm`, `hrec`, `hmss_eq`, `hprev0` and `hflight` are the old row's, `noLoss`
and `noCong` the old log's; `hk_*`, `hmss`, `hstamps` and `hends` relate the processed row to it. -/
theorem synRecv_go_cong_sync
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {t : Nat} {optRtt optUrg : Option Nat} {b : Bool}
    (hm : TcpLayerTopFrame.RowMatchesIncButKarn deviceMtu lwB lwE l nm c inc)
    (hrto : HasFourTuple c.state → c.send.iss.val < c.send.max.val →
      ∀ rp, rtoRecoveryPoint inc.agreed (entries inc.log) = some rp →
        rp = UInt32.ofNat (c.congestion.recover.val + 1) ∧
        c.send.una.val ≤ c.congestion.recover.val ∧
        c.congestion.recover.val + 1 ≤ c.send.max.val)
    (hft : HasFourTuple c.state) (hnss : c.state ≠ .SynSent)
    (hmss_eq : c.congestion.mss = c.agreed.send_mss)
    (hprev0 : c.send_cold.prev_loss_end = 0#u64)
    (noLoss : ∀ e ∈ entries inc.log, ∀ t y, e ≠ Entry.lossDetected t y)
    (noCong : ∀ k, congestionNow ((entries inc.log).take k) = none)
    (hui : c.send.una = c.send.iss)
    (hflight : c.send.max.val - c.send.una.val < 2147483648)
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hnew : acksNew inc.agreed inc.proto x = true)
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      UInt32.ofNat c'.send.una.val)
    (hk_una : c.send.una.val < c'.send.una.val) (hk_le : c'.send.una.val ≤ c'.send.max.val)
    (hk_max : c'.send.max = c.send.max) (hmss : c'.agreed.send_mss = c.agreed.send_mss)
    (hstamps : c'.agreed.stamps = c.agreed.stamps)
    (hends : c'.ends = c.ends)
    (hk_mss : c'.congestion.mss = c.congestion.mss)
    (hk_dup : c'.congestion.duplicate_acks = 0#u64)
    (hk_nf : c'.congestion.recovery ≠ .Fast)
    (hk_prev : c'.send_cold.prev_loss_end = c.send_cold.prev_loss_end)
    (hk_recover : c'.send.una.val < c'.send.max.val →
      c'.congestion.recover = c.congestion.recover)
    (hwin : c'.has_rx_ack_window = true)
    (hlast : c'.last_rx_ack_window.val = x.seg.header.window.toNat) :
    Fld.cong_sync.holds deviceMtu lwB lwE l' nm' c'
      (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++
        [Entry.congestion t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
          c'.congestion.mss.val⟩] ++ TcpLayerTopDataProcBurst.optCwnd b t))) := by
  dsimp only [Fld.holds]
  intro _ _
  obtain ⟨hdupE, hrecE, hlossE0, hrtoE0⟩ :=
    TcpLayerTopDataGeneralGoAdvCongCc.adv_head_observers inc x m t optRtt optUrg
      ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩ hnew
  set cv : CongestionVars := ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
    c'.congestion.mss.val⟩
  set tr := entries inc.log with htr
  set hs : List (Entry Msg) := headEs t optRtt optUrg
  set ws : List (Entry Msg) := TcpLayerTopDataProcBurst.optCwnd b t with hws
  -- the cut's entry: at most one `cwndReduced`, which no congestion observer reads
  have hwsN : ∀ e ∈ ws, TcpLayerTopDataGeneralGoAdvCong.Neutral e := by
    intro e he
    rcases optCwnd_cases b t with h | h <;> rw [hws, h] at he
    · cases he
    · rw [List.mem_singleton] at he
      exact Or.inr (Or.inr (Or.inr ⟨t, he⟩))
  have hwsR : ∀ e ∈ ws, TcpLayerTopDataGeneralGoAckObs.ReactEntry e := by
    intro e he
    rcases optCwnd_cases b t with h | h <;> rw [hws, h] at he
    · cases he
    · rw [List.mem_singleton] at he
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t, he⟩)))
  have hwsL : ∀ e ∈ ws, ∀ ti y, e ≠ Entry.lossDetected ti y := by
    intro e he ti y
    rcases optCwnd_cases b t with h | h <;> rw [hws, h] at he
    · cases he
    · rw [List.mem_singleton] at he
      subst he; intro h'; cases h'
  have hwsC : ∀ e ∈ ws, ∀ ti cv', e ≠ Entry.congestion ti cv' := by
    intro e he ti cv'
    rcases optCwnd_cases b t with h | h <;> rw [hws, h] at he
    · cases he
    · rw [List.mem_singleton] at he
      subst he; intro h'; cases h'
  have hcnW : ∀ L : List (Entry Msg), congestionNow (L ++ ws) = congestionNow L := by
    intro L
    rcases optCwnd_cases b t with h | h <;> rw [hws, h]
    · rw [List.append_nil]
    · exact TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong _ _
        (fun _ _ h => by cases h) (fun _ _ h => by cases h)
  have hrecW : ∀ L : List (Entry Msg), inRecovery inc.agreed (L ++ ws) = inRecovery inc.agreed L := by
    intro L
    rcases optCwnd_cases b t with h | h <;> rw [hws, h]
    · rw [List.append_nil]
    · exact TcpLayerTopCloseArriveOpenFinRfc.inRecovery_snoc_nonCong_reaction _ _ _
        (Or.inr (Or.inr ⟨t, rfl⟩))
  have hiss_lt : c.send.iss.val < c.send.max.val := by
    have := congrArg UScalar.val hui
    have := congrArg UScalar.val hk_max
    omega
  have hent : entries (procInc inc (Entry.received x m :: (hs ++ [Entry.congestion t cv] ++ ws))).log =
      ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv]) ++ ws := by
    rw [TcpLayerTopDataGeneralGoLog.procInc_entries, htr]; simp
  have hagr : (procInc inc (Entry.received x m :: (hs ++ [Entry.congestion t cv] ++ ws))).agreed =
      inc.agreed := rfl
  have hq3 : ∀ e ∈ hs ++ [Entry.congestion t cv], Quiet3 e := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact (headEs_quiet3 t optRtt optUrg e he).1
    · rw [List.mem_singleton] at he; exact Or.inr (Or.inr ⟨t, cv, he⟩)
  have hprojE : proj (hs ++ [Entry.congestion t cv]) = [] := by
    unfold proj
    apply List.filterMap_eq_nil_iff.mpr
    intro e he
    rcases hq3 e he with ⟨t, r, rfl⟩ | ⟨t, rep, rfl⟩ | ⟨t, c, rfl⟩ <;> rfl
  have hproto : (procInc inc (Entry.received x m :: (hs ++ [Entry.congestion t cv] ++ ws))).proto =
      inc.proto ++ [.received x] ++ proj ws := by
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc, TcpLayerTopDataRfc.proj_append, hprojE,
      List.nil_append]
  -- no loss entry before or after the ACK
  have hnoloss1 : ∀ e ∈ tr ++ [Entry.received x m], ∀ ti y, e ≠ Entry.lossDetected ti y := by
    intro e he ti y
    rcases List.mem_append.mp he with he | he
    · exact noLoss e he ti y
    · rw [List.mem_singleton] at he; subst he; intro h; cases h
  have hnoloss' : ∀ e ∈ ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv]) ++ ws,
      ∀ ti y, e ≠ Entry.lossDetected ti y := by
    intro e he ti y
    rcases List.mem_append.mp he with he | he
    · rw [show (tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv] =
        (tr ++ [Entry.received x m]) ++ (hs ++ [Entry.congestion t cv]) by simp] at he
      rcases List.mem_append.mp he with he | he
      · exact hnoloss1 e he ti y
      · rcases hq3 e he with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> (subst h; intro h'; cases h')
    · exact hwsL e he ti y
  have hle1 := TcpLayerTopHandshakeSynSentEstFields.lossEpisode_none_none inc.agreed _ hnoloss1
  have hlossE : lossEpisode inc.agreed (((tr ++ Entry.received x m :: hs) ++
      [Entry.congestion t cv]) ++ ws) = (none, none) := by
    rw [TcpLayerTopDataGeneralGoAdvCong.lossEpisode_append_neutral _ _ _ hwsN, hlossE0, hle1]
  have hlossE1 : (lossEpisode inc.agreed (((tr ++ Entry.received x m :: hs) ++
      [Entry.congestion t cv]) ++ ws)).1 = none := by
    rw [hlossE]
  -- the post-RTO recovery point: reached by the ACK, or the old one past the new SND.UNA
  have hrpOld : ∀ rp, rtoRecoveryPoint inc.agreed (((tr ++ Entry.received x m :: hs) ++
      [Entry.congestion t cv]) ++ ws) = some rp →
      rtoRecoveryPoint inc.agreed tr = some rp ∧ le32 rp (UInt32.ofNat c'.send.una.val) = false := by
    intro rp h
    rw [TcpLayerTopDataGeneralGoAdvCong.rtoRecoveryPoint_append_neutral _ _ _ hwsN, hrtoE0,
      TcpLayerTopRowRecovery.rtoRecoveryPoint_snoc_received] at h
    have hp : proj (tr ++ [Entry.received x m]) = inc.proto ++ [.received x] := by
      rw [TcpLayerTopDataRfc.proj_append]; rfl
    have hproj : proj tr = inc.proto := rfl
    cases h0 : rtoRecoveryPoint inc.agreed tr with
    | none => rw [h0] at h; simp at h
    | some rp0 =>
      rw [h0] at h
      simp only [hp, huna', hproj, hnew, Bool.true_and] at h
      split at h
      · cases h
      · rename_i hl
        obtain rfl := Option.some.inj h
        exact ⟨rfl, by simpa using hl⟩
  have hrpE : ∀ rp, rtoRecoveryPoint inc.agreed (((tr ++ Entry.received x m :: hs) ++
      [Entry.congestion t cv]) ++ ws) = some rp →
      rp = UInt32.ofNat (c'.congestion.recover.val + 1) ∧
      c'.send.una.val ≤ c'.congestion.recover.val + 1 ∧
      c'.congestion.recover.val + 1 ≤ c'.send.max.val := by
    intro rp h
    obtain ⟨hold, hnle⟩ := hrpOld rp h
    obtain ⟨hrp', hle, hle2⟩ := hrto hft hiss_lt rp hold
    have hmx := congrArg UScalar.val hk_max
    have hlt : c'.send.una.val < c.congestion.recover.val + 1 := by
      by_contra hge
      have htrue := TcpLayerTopDataGeneralGoAdvCongCc.le32_ofNat_of_le
        (c.congestion.recover.val + 1) c'.send.una.val (by omega) (by omega)
      rw [← hrp'] at htrue
      rw [htrue] at hnle
      cases hnle
    have hrc := hk_recover (by omega)
    rw [hrc]
    exact ⟨hrp', by omega, by omega⟩
  have hdupW : dupAcks inc.agreed (((tr ++ Entry.received x m :: hs) ++
      [Entry.congestion t cv]) ++ ws) =
      dupAcks inc.agreed ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv]) :=
    TcpLayerTopDataGeneralGoAdvCong.dupAcks_append_neutral _ _ _ hwsN
  -- the old row's send MSS bound
  have hagr_old := (hm .agreed_sync (by decide))
  simp only [Fld.holds] at hagr_old
  have hsm := (hagr_old hft hnss).1
  have hmss' : c'.congestion.mss = c'.agreed.send_mss := by
    rw [hk_mss, hmss_eq, hmss]
  have hrxs : (rxs (inc.proto ++ [.received x] ++ proj ws)).filter
      (fun r => r.d.action == .process && r.seg.header.flags.ack) =
      ((rxs inc.proto).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)) ++
        [x] := by
    rw [TcpLayerTopDataGeneralGoAckObs.rxs_cwnd _ _
        (TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hwsR),
      TcpLayerTopDataRfcRx.rxs_snoc_received, List.filter_append]
    simp [hact, hack]
  -- no congestion record of the new log has a previous one
  have hR : ∀ e ∈ Entry.received x m :: hs, (∀ ti cv', e ≠ Entry.congestion ti cv') ∧
      ∀ ti cv', e ≠ Entry.idleRestart ti cv' := by
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
    · refine ⟨(headEs_quiet3 t optRtt optUrg e he).2, ?_⟩
      intro ti cv' h
      subst h
      rcases (headEs_quiet3 t optRtt optUrg _ he).1 with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;>
        cases h
  have hfirst : ∀ k, k < (((tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv]) ++
      ws).length → ∀ t0 cv0,
      (((tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv]) ++ ws)[k]? =
        some (Entry.congestion t0 cv0) →
      congestionNow ((((tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv]) ++ ws).take k)
        = none := by
    intro k hk t0 cv0 he
    by_cases hkN : k ≤ (tr ++ Entry.received x m :: hs).length
    · rw [List.take_append_of_le_length (by rw [List.length_append]; omega),
        List.take_append_of_le_length hkN, List.take_append,
        TcpLayerTopDataGeneralGoAdvCong.congestionNow_append_noCong _ _
          (fun e he => (hR e (List.mem_of_mem_take he)).1)
          (fun e he => (hR e (List.mem_of_mem_take he)).2)]
      exact noCong k
    · have hk1 : ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv]).length ≤ k := by
        simp only [List.length_append, List.length_singleton] at hkN ⊢; omega
      rw [List.getElem?_append_right hk1] at he
      exact (hwsC _ (List.mem_of_getElem? he) t0 cv0 rfl).elim
  have hrc : rowCongestionHistory c'
      (procInc inc (Entry.received x m :: (hs ++ [Entry.congestion t cv] ++ ws))) := by
    refine ⟨?_, ?_, ?_⟩
    · unfold rowPreviousLoss
      rw [hagr, hent, hlossE]
      show c'.send_cold.prev_loss_end = 0#u64
      rw [hk_prev, hprev0]
    · dsimp only [rowAvoidanceHistory]
      rw [hagr, hent]
      intro i _ _ _ _ _ y _ _ _ _
      have hz := caSum_zero_of_first inc.agreed _ i hfirst
      exact ⟨fun _ => hz, fun _ => Nat.le_trans (Nat.le_of_eq hz) (Nat.zero_le _)⟩
    · dsimp only [rowRepairHistory]
      intro i x0 _ _ _ hrep
      exfalso
      rw [hagr, hent] at hrep
      unfold repairs at hrep
      rw [TcpLayerTopHandshakeSynSentEstFields.lossEpisode_none_none _ _
        (fun e he => hnoloss' e (List.mem_of_mem_take he))] at hrep
      cases hrep
  rw [hent, hproto, hagr]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrc⟩
  · exact ⟨cv, by rw [hcnW, TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_congestion],
      rfl, rfl, rfl⟩
  · exact Nat.le_of_eq (by rw [hmss'])
  · rw [hmss', hmss, hstamps, hends]; exact hsm
  · rw [hdupW, hdupE, hk_dup]; exact Iff.rfl
  · intro _; rw [hdupW, hdupE, hk_dup]; rfl
  · rw [hrecW, hrecE, hlossE1]
    constructor
    · intro h; exact absurd h hk_nf
    · intro h; simp at h
  · rw [hrecW, hrecE]; intro h; cases h
  · rw [hlossE1]; intro ep h; cases h
  · refine ⟨fun hne => ?_, fun rp h => ⟨(hrpE rp h).1, (hrpE rp h).2.2⟩⟩
    obtain ⟨rp, h⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr hne)
    exact (hrpE rp h).2.1
  · rw [hwin, hrxs]; simp
  · intro r hr
    rw [hrxs] at hr
    simp at hr
    subst hr; exact hlast

#print axioms synRecv_go_cong_sync

end TcpLayerTopHandshakeSynRecvGoCong
