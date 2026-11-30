import TcpLayerTopDataGeneralGoAdvCongRecovery
import TcpLayerTopHandshakeSynSentEstFields
import TcpLayerTopRowRecovery
import TcpLayerTopHandshakeSynRecvGoFields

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

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvGoCong

open TcpLayerTopFrame (Fld rowMatchesInc_field)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoAdvCong (headEs Quiet3 headEs_quiet3)
open TcpLayerTopHandshakeSynRecvClassifyAck (synAckedRow)

variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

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
  /-- `handle_ece` lowers ssthresh at most; `open_ack` and CUBIC's new ACK keep it. -/
  ssthresh_le : c'.congestion.ssthresh.val ≤ c.congestion.ssthresh.val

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

section AckStage

open TcpLayerTopDataGeneralGoAdvCong (CcKeep open_ack_step take_window_cc zwp_acked_cc)
open TcpLayerTopDataGeneralGoAdvCongCc (CubicShape cc_step_mss advance_una_inner_cc
  advance_una_inner_ece handle_ece_cc prevAfter_zero)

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
      | Off => rw [hoff hidle]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
      | On =>
        obtain ⟨idl, w, heq, -⟩ := hon hidle
        rw [heq]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
    · obtain ⟨-, tm, heq, -⟩ := hcl hst
      rw [heq]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  · rw [(hnot hf).2]; exact ⟨TcpLayerTopDataGeneralGoAdvCong.CcKeep.refl x, rfl⟩

#print axioms after_ack_opened_cc

/-- `ingest_sack_blocks` changes the scoreboard, the episode's segment count
and the cold mask only, leaves the cold mask sound and keeps the scoreboard
within [SND.UNA, SND.MAX]. -/
theorem ingest_sack_blocks_cc (lwE : PoolProofs.Lawful eR eM) {r r' : conn.Conn Bf Rn}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {insp learned : Bool}
    (h : arrive.Conn.ingest_sack_blocks bR bM eR eM r sack sack_len insp = ok (learned, r'))
    (hinv : TcpLayerSackInv.SackBoardInv lwE r)
    (hlim : r.incarnation.send.una.val < seq.LIMIT.val) :
    r'.congestion = r.congestion ∧
      r'.send_cold = { r.send_cold with ep_seg_sent := r'.send_cold.ep_seg_sent } ∧
      r'.send = r.send ∧ r'.settings = r.settings ∧ r'.state = r.state ∧ r'.agreed = r.agreed ∧
      r'.cc = r.cc ∧ ColdMaskSound r' ∧ r'.send_buffer = r.send_buffer ∧
      r'.rtt_config = r.rtt_config ∧ r'.rtt = r.rtt ∧ TcpLayerSackInv.SackBoardInv lwE r' ∧
      r'.ecn = r.ecn := by
  obtain ⟨learned', sk, segments, mask, hrun, board, -, -, sound⟩ :=
    TcpLayerTopCloseArriveAckSpec.ingest_sack_blocks_total_spec bR bM eR eM lwE r sack sack_len
      insp hinv hlim
  rw [hrun] at h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj h)
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, sound, rfl, rfl, rfl, board, rfl⟩

#print axioms ingest_sack_blocks_cc

/-- `handle_ece` keeps the send buffer and the RTT state, and a sound cold
mask stays sound. -/
private theorem handle_ece_keeps {c d : conn.Conn Bf Rn}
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
private theorem coldMaskSound_ecn_same {c : conn.Conn Bf Rn} {e : conn.Ecn}
    (h : ColdMaskSound c) (he : c.incarnation.agreed.ecn = e) :
    ColdMaskSound { c with incarnation := { c.incarnation with
      agreed := { c.incarnation.agreed with ecn := e } } } := by
  subst he; exact h

/-- After `advance_una_inner` to `ack` the scoreboard lies within
[SEG.ACK, SND.MAX] (`advance_una_inner_total_spec`). -/
private theorem advance_una_inner_board (lwB : PoolProofs.Lawful bR bM)
    (lwE : PoolProofs.Lawful eR eM)
    {c d : conn.Conn Bf Rn} {ack : U64} {stamps : Option (U32 × U32)} {ece : Bool}
    (h : arrive.Conn.advance_una_inner bR bM eR eM c ack stamps ece = ok d)
    (hcms : ColdMaskSound c) (hring : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val) (huna_lt : c.send.una.val < ack.val)
    (hack_le : ack.val ≤ c.send.max.val) (hmax_lim : c.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid) (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hspan : ack.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits) :
    TcpLayerSackInv.RunsInv lwE d.sacked ack.val c.send.max.val := by
  obtain ⟨d', hrun, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hR, -, -, -, -, -, -, -⟩ :=
    TcpLayerTopCloseArriveUnaSpec.advance_una_inner_total_spec bR bM eR eM lwB lwE c ack stamps
      ece hcms hring hsacked hiss_lo hiss_hi huna_ge huna_lt hack_le hmax_lim hwf hvalid hbound
      (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le_sub_right (Nat.min_le_left _ _) _)
        (Nat.sub_le_sub_left (Nat.le_max_left _ _) _)) hspan)
  rw [hrun] at h
  obtain rfl := TcpLayerArrive.ok_inj h
  exact hR

/-- **`accept_ack` on the row the SYN-RECEIVED ACK opens** (ESTABLISHED or
FIN-WAIT-1), for an ACK `ack` past SND.UNA with at most one octet left
outstanding after it (SND.MAX <= SEG.ACK + 1), outside fast recovery
and with no previous loss window: SMSS kept, no duplicate ACK counted, no
fast recovery and no previous loss window after it, for Reno and CUBIC, with
ECE taken or not, on the hot and the cold path of `advance_una_inner`. The
SACK entry is not taken: the scoreboard after the ACK lies within
[SEG.ACK, SND.MAX], so a run starts at SEG.ACK if at all, and the lost edge,
a run start (`lost_edge_suffix`), is not past SND.UNA. An ACK at most
ISS + 1 covers no text (`advance_una_inner_cc`: the octets acknowledged start
at ISS + 1), nor does one past our FIN sent at ISS + 1 (they end at the FIN), so
cwnd does not grow (RFC 5681 section 3.1); `handle_ece` only lowers it. -/
theorem accept_ack_opened_cong (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    {x c2 : conn.Conn Bf Rn} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    {st : arrive.Step}
    (hgo : arrive.Conn.accept_ack bR bM eR eM x seg sack sack_len ack = ok (st, c2))
    (hsacked : TcpLayerSackInv.RunsInv lwE x.sacked x.send.una.val x.send.max.val)
    (hlim : x.send.una.val < seq.LIMIT.val) (hwfc : CongestionWf x.congestion x.cc.cubic)
    (hst : x.state = .Established ∨ x.state = .FinWait1 ∨ x.state = .Closing)
    (hcms : ColdMaskSound x)
    (hring : RingWf lwB x.send_buffer)
    (hiss_lo : seq.CYCLE.val ≤ x.send.iss.val) (hiss_hi : x.send.iss.val < seq.LIMIT.val)
    (huna_ge : x.send.iss.val ≤ x.send.una.val) (hmax_lim : x.send.max.val ≤ seq.LIMIT.val)
    (hvalid : (RttProofs.config x.rtt_config).Valid) (hbound : (RttProofs.tcp x.rtt).Bounded)
    (hflight : x.send.max.val - x.send.una.val < 2 ^ UScalarTy.Usize.numBits)
    (hadv : x.send.una.val < ack.val) (hle : ack.val ≤ x.send.max.val)
    (hone : x.send.max.val ≤ ack.val + 1)
    (hnf : x.congestion.recovery ≠ .Fast) (hprev : x.send_cold.prev_loss_end = 0#u64) :
    c2.congestion.mss = x.congestion.mss ∧ c2.congestion.duplicate_acks = 0#u64 ∧
      c2.congestion.recovery ≠ .Fast ∧ c2.send_cold.prev_loss_end = 0#u64 ∧
      ((ack.val ≤ x.send.iss.val + 1 ∨
          ∃ at' : U64, x.send.fin = .Sent at' ∧ at'.val ≤ x.send.iss.val + 1) →
        c2.congestion.cwnd.val ≤ x.congestion.cwnd.val ∧
        (c2.cc.cubic.epoch_active = true → x.cc.cubic.epoch_active = true)) ∧
      c2.congestion.recover = x.congestion.recover ∧ c2.congestion.recovery = .None ∧
      c2.congestion.ssthresh.val ≤ x.congestion.ssthresh.val := by
  have hmss : x.congestion.mss.val ≤ 65535 := hwfc.1
  unfold arrive.Conn.accept_ack at hgo
  obtain ⟨i, -, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  obtain ⟨offered, -, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  obtain ⟨mw, -, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  obtain ⟨⟨s0, b0⟩, hsb, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  have hsb' : s0 = x.incarnation.state ∧ b0 = false := by
    rcases hst with h | h
    · rw [show x.incarnation.state = .Established from h] at hsb ⊢
      exact ⟨(Prod.mk.inj (TcpLayerArrive.ok_inj hsb)).1.symm,
        (Prod.mk.inj (TcpLayerArrive.ok_inj hsb)).2.symm⟩
    · rcases h with h | h
      · rw [show x.incarnation.state = .FinWait1 from h] at hsb ⊢
        exact ⟨(Prod.mk.inj (TcpLayerArrive.ok_inj hsb)).1.symm,
          (Prod.mk.inj (TcpLayerArrive.ok_inj hsb)).2.symm⟩
      · rw [show x.incarnation.state = .Closing from h] at hsb ⊢
        exact ⟨(Prod.mk.inj (TcpLayerArrive.ok_inj hsb)).1.symm,
          (Prod.mk.inj (TcpLayerArrive.ok_inj hsb)).2.symm⟩
  obtain ⟨hs0, rfl⟩ := hsb'
  subst hs0
  simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hgo
  obtain ⟨⟨s1, b1⟩, hs1, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  have hs1e : s1 = x.agreed.sack := by
    cases hk : x.agreed.sack <;> rw [hk] at hs1 <;>
      exact (Prod.mk.inj (TcpLayerArrive.ok_inj hs1)).1.symm
  subst hs1e
  obtain ⟨⟨self1, newSack⟩, h1, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  simp only [uncurry_apply_pair] at hgo
  have s1Fin : self1.send.fin = x.send.fin := by
    split at h1
    · obtain ⟨⟨learned, row1⟩, ingested, h1⟩ := TcpLayerArrive.bind_ok_inv h1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj h1)
      obtain ⟨-, -, e3, -⟩ := ingest_sack_blocks_cc lwE ingested hsacked hlim
      rw [e3]
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj h1)
      rfl
  have hself1 : self1.congestion = x.congestion ∧
      self1.send_cold.prev_loss_end = x.send_cold.prev_loss_end ∧
      self1.send.una = x.send.una ∧ self1.send.max = x.send.max ∧
      self1.settings = x.settings ∧ self1.state = x.state ∧
      self1.agreed.ecn = x.agreed.ecn ∧ self1.cc = x.cc ∧
      ColdMaskSound self1 ∧
      self1.send.iss = x.send.iss ∧ self1.send_buffer = x.send_buffer ∧
      self1.rtt_config = x.rtt_config ∧ self1.rtt = x.rtt ∧
      TcpLayerSackInv.RunsInv lwE self1.sacked self1.send.una.val self1.send.max.val := by
    split at h1
    · obtain ⟨⟨learned, row1⟩, ingested, h1⟩ := TcpLayerArrive.bind_ok_inv h1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj h1)
      obtain ⟨e1, e2, e3, e4, e5, e6, e7, sound, e8, e9, e10, board, -⟩ :=
        ingest_sack_blocks_cc lwE ingested hsacked hlim
      have e3u := congrArg conn.Sending.una e3
      have e3m := congrArg conn.Sending.max e3
      have e3i := congrArg conn.Sending.iss e3
      have e6e := congrArg conn.Agreed.ecn e6
      have p2 := congrArg conn.SendCold.prev_loss_end e2
      exact ⟨e1, p2, e3u, e3m, e4, e5, e6e, e7, sound, e3i, e8, e9, e10, board⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj h1)
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcms, rfl, rfl, rfl, rfl, hsacked⟩
  obtain ⟨s1Cong, s1Prev, s1Una, s1Max, s1Settings, s1State, s1Ecn, s1Cc, s1Sound, s1Iss,
    s1Buf, s1Rttc, s1Rtt, s1Board⟩ := hself1
  have s1Wf : CongestionWf self1.congestion self1.cc.cubic := by rw [s1Cong, s1Cc]; exact hwfc
  obtain ⟨⟨e, b2⟩, he, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  have hee : e = x.agreed.ecn := by
    rw [show self1.incarnation.agreed.ecn = x.agreed.ecn from s1Ecn] at he
    revert he
    cases x.agreed.ecn <;> intro he <;> exact (Prod.mk.inj (TcpLayerArrive.ok_inj he)).1.symm
  subst hee
  obtain ⟨b3, -, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  obtain ⟨self2, h2, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  have eceEpoch : self2.cc.cubic.epoch_active = true → x.cc.cubic.epoch_active = true := by
    intro active
    cases hb : (b2 && b3)
    · rw [hb] at h2
      simp only [Bool.false_eq_true, ↓reduceIte] at h2
      obtain rfl := TcpLayerArrive.ok_inj h2
      rwa [s1Cc] at active
    · rw [hb] at h2
      simp only [eq_self_iff_true, ite_true, ↓reduceIte] at h2
      rcases TcpLayerTopDataGeneralGoReactCong.handle_ece_epoch h2 with reset | ⟨kept, _⟩
      · rw [reset] at active
        cases active
      · rwa [kept, s1Cc] at active
  -- what the ECN-Echo stage leaves
  have hself2 : self2.congestion.mss = x.congestion.mss ∧
      self2.congestion.recovery = x.congestion.recovery ∧
      self2.congestion.recover = x.congestion.recover ∧
      self2.congestion.ssthresh.val ≤ x.congestion.ssthresh.val ∧
      self2.send_cold.prev_loss_end = x.send_cold.prev_loss_end ∧
      self2.send.una = x.send.una ∧ self2.send.max = x.send.max ∧ self2.state = x.state ∧
      ((b2 && b3) = false → self2.congestion = x.congestion ∧ self2.settings = x.settings ∧
        (coldRx self2 = true → (self2.cold_mask.val &&& conn.COLD_RX.val) ≠ 0)) ∧
      self2.send.iss = x.send.iss ∧ self2.congestion.cwnd.val ≤ x.congestion.cwnd.val ∧
      ColdMaskSound self2 ∧ self2.send_buffer = x.send_buffer ∧
      self2.rtt_config = x.rtt_config ∧ self2.rtt = x.rtt ∧
      TcpLayerSackInv.RunsInv lwE self2.sacked self2.send.una.val self2.send.max.val ∧
      CongestionWf self2.congestion self2.cc.cubic := by
    have sound1 := coldMaskSound_ecn_same s1Sound s1Ecn
    cases hb : (b2 && b3)
    · rw [hb] at h2
      simp only [Bool.false_eq_true, ↓reduceIte] at h2
      obtain rfl := TcpLayerArrive.ok_inj h2
      refine ⟨congrArg congestion.Congestion.mss s1Cong,
        congrArg congestion.Congestion.recovery s1Cong,
        congrArg congestion.Congestion.recover s1Cong, Nat.le_of_eq (by rw [s1Cong]), s1Prev, s1Una, s1Max, s1State,
        fun _ => ⟨s1Cong, s1Settings, sound1.2⟩,
        s1Iss, Nat.le_of_eq (by rw [s1Cong]), sound1, s1Buf, s1Rttc, s1Rtt, s1Board, s1Wf⟩
    · rw [hb] at h2
      simp only [eq_self_iff_true, ite_true, ↓reduceIte] at h2
      obtain ⟨frame2, -, cold2, send2, -, state2, -, sacked2, wf2⟩ :=
        handle_ece_cc (iR := bR) (iM := bM) (eR := eR) (eM := eM) h2 s1Wf
      obtain ⟨sound2, buf2, rttc2, rtt2⟩ := handle_ece_keeps h2 s1Wf sound1
      refine ⟨frame2.1.trans (congrArg congestion.Congestion.mss s1Cong),
        frame2.2.2.1.trans (congrArg congestion.Congestion.recovery s1Cong),
        frame2.2.1.trans (congrArg congestion.Congestion.recover s1Cong),
        (by rw [← s1Cong]; exact frame2.2.2.2.2.2.1),
        (congrArg conn.SendCold.prev_loss_end cold2).trans s1Prev,
        (congrArg conn.Sending.una send2).trans s1Una,
        (congrArg conn.Sending.max send2).trans s1Max, state2.trans s1State,
        (fun h => by cases h), (congrArg conn.Sending.iss send2).trans s1Iss,
        (by rw [← s1Cong]; exact frame2.2.2.2.2.1), sound2, buf2.trans s1Buf,
        rttc2.trans s1Rttc, rtt2.trans s1Rtt, (by rw [sacked2, send2]; exact s1Board), wf2⟩
  obtain ⟨s2Mss, s2Rec, s2Recover, s2Ss, s2Prev, s2Una, s2Max, s2State, s2Quiet, s2Iss, s2Cwnd, s2Sound,
    s2Buf, s2Rttc, s2Rtt, s2Board, s2Wf⟩ := hself2
  have s2Fin : self2.send.fin = x.send.fin := by
    cases hb : (b2 && b3)
    · rw [hb] at h2
      simp only [Bool.false_eq_true, ↓reduceIte] at h2
      obtain rfl := TcpLayerArrive.ok_inj h2
      exact s1Fin
    · rw [hb] at h2
      simp only [eq_self_iff_true, ite_true, ↓reduceIte] at h2
      obtain ⟨-, -, -, send2, -⟩ :=
        handle_ece_cc (iR := bR) (iM := bM) (eR := eR) (eM := eM) h2 s1Wf
      exact (congrArg conn.Sending.fin send2).trans s1Fin
  have hnf2 : self2.congestion.recovery ≠ .Fast := by rw [s2Rec]; exact hnf
  obtain ⟨self3, h3, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  have hadv3 : ((self2.incarnation.send.una < ack) && (ack <= self2.incarnation.send.max)) =
      true := by
    rw [show self2.incarnation.send.una = x.send.una from s2Una,
      show self2.incarnation.send.max = x.send.max from s2Max]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hadv, hle⟩
  simp only [hadv3, ↓reduceIte] at h3
  -- `advance_una_inner`: hot or cold path, Reno or CUBIC, ECE taken or not
  have hself3 : self3.congestion.mss = x.congestion.mss ∧
      self3.congestion.duplicate_acks = 0#u64 ∧ self3.congestion.recovery = .None ∧
      self3.send_cold.prev_loss_end = 0#u64 ∧
      ((ack.val ≤ x.send.iss.val + 1 ∨
          ∃ at' : U64, x.send.fin = .Sent at' ∧ at'.val ≤ x.send.iss.val + 1) →
        self3.congestion.cwnd.val ≤ x.congestion.cwnd.val ∧
          (self3.cc.cubic.epoch_active = true → x.cc.cubic.epoch_active = true)) ∧
      self3.congestion.recover = x.congestion.recover ∧
      self3.congestion.ssthresh.val ≤ x.congestion.ssthresh.val := by
    cases hb : (b2 && b3)
    · rw [hb] at h3
      obtain ⟨cong2, -, rx2⟩ := s2Quiet hb
      obtain ⟨bytes, cg, hcg, hc3, hk3, -, hacked, hzero, -, -, hfinB⟩ :=
        advance_una_inner_cc (iR := bR) (iM := bM) (eR := eR) (eM := eM) h3
          (by rw [cong2]; exact hmss) hnf2 rx2
      -- an ACK at most ISS + 1, or one past a FIN at most at ISS + 1, acknowledges no text
      have hb0 : (ack.val ≤ x.send.iss.val + 1 ∨
          ∃ at' : U64, x.send.fin = .Sent at' ∧ at'.val ≤ x.send.iss.val + 1) →
          bytes = 0#u64 := by
        intro hai
        apply UScalar.eq_of_val_eq
        have hi : self2.send.iss.val = x.send.iss.val := congrArg UScalar.val s2Iss
        have hz : (0#u64 : U64).val = 0 := rfl
        rcases hai with hai | ⟨at', hs, hat⟩
        · omega
        · have hb := hfinB at' (s2Fin.trans hs)
          omega
      have hdr : cg.duplicate_acks = 0#u64 ∧ cg.recovery = .None ∧
          cg.recover = self2.congestion.recover ∧ cg.ssthresh = self2.congestion.ssthresh := by
        rcases hcg with h | ⟨-, h⟩
        · have e := (open_ack_step h).1
          exact ⟨congrArg congestion.Congestion.duplicate_acks e,
            congrArg congestion.Congestion.recovery e, by rw [e], by rw [e]⟩
        · unfold CubicShape at h
          exact ⟨congrArg congestion.Congestion.duplicate_acks h.1,
            congrArg congestion.Congestion.recovery h.1, by rw [h.1], by rw [h.1]⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hc3, cc_step_mss hcg]; exact s2Mss
      · rw [hc3]; exact hdr.1
      · rw [hc3]; exact hdr.2.1
      · rw [hk3.2.2.2.2, s2Prev, hprev, prevAfter_zero]
      · intro hai
        obtain ⟨cwnd, epoch⟩ := hzero (hb0 hai)
        exact ⟨Nat.le_of_eq (by rw [hc3, cwnd, cong2]), fun active => eceEpoch (by rwa [← epoch])⟩
      · rw [hc3, hdr.2.2.1, s2Recover]
      · rw [hc3, hdr.2.2.2]; exact s2Ss
    · rw [hb] at h3
      obtain ⟨hc3, hk3, epoch⟩ := TcpLayerTopDataGeneralGoAdvCongCc.advance_una_inner_ece_with_epoch (iR := bR) (iM := bM) (eR := eR) (eM := eM) h3
        hnf2
      refine ⟨(congrArg congestion.Congestion.mss hc3).trans s2Mss,
        congrArg congestion.Congestion.duplicate_acks hc3,
        congrArg congestion.Congestion.recovery hc3, ?_, ?_, ?_, ?_⟩
      · rw [hk3.2.2.2.2, s2Prev, hprev, prevAfter_zero]
      · exact fun _ => ⟨by rw [hc3]; exact s2Cwnd, fun active => eceEpoch (by rwa [← epoch])⟩
      · exact (congrArg congestion.Congestion.recover hc3).trans s2Recover
      · rw [hc3]; exact s2Ss
  obtain ⟨s3Mss, s3Dup, s3Rec, s3Prev, s3Cwnd, s3Recover, s3Ss⟩ := hself3
  -- the scoreboard after the ACK lies within [SEG.ACK, SND.MAX]
  have hboard3 : TcpLayerSackInv.RunsInv lwE self3.sacked ack.val x.send.max.val := by
    have hu2 : self2.send.una.val = x.send.una.val := congrArg UScalar.val s2Una
    have hm2 : self2.send.max.val = x.send.max.val := congrArg UScalar.val s2Max
    have hi2 : self2.send.iss.val = x.send.iss.val := congrArg UScalar.val s2Iss
    have hb := advance_una_inner_board lwB lwE h3 s2Sound (by rw [s2Buf]; exact hring) s2Board
      (by rw [hi2]; exact hiss_lo) (by rw [hi2]; exact hiss_hi) (by rw [hi2, hu2]; exact huna_ge)
      (by rw [hu2]; exact hadv) (by rw [hm2]; exact hle) (by rw [hm2]; exact hmax_lim) s2Wf
      (by rw [s2Rttc]; exact hvalid) (by rw [s2Rtt]; exact hbound)
      (by rw [hu2]; exact Nat.lt_of_le_of_lt (Nat.sub_le_sub_right hle _) hflight)
    rw [hm2] at hb
    exact hb
  have advanceFrame :=
    TcpLayerArrive.advance_una_inner_frame bR bM eR eM _ _ _ _ _ h3
  have s3State : self3.state = x.state := advanceFrame.2.1.trans s2State
  have s3Una : self3.send.una = ack := advanceFrame.2.2
  have s3Max : self3.send.max = x.send.max :=
    (TcpLayerTopDataGeneralPredictedRxw.advance_una_inner_keeps _ _ _ _ _ _ _ _ _ h3).2.2.2.2.2.2.trans
      s2Max
  -- `enter_sack_recovery` returns: at most one octet is outstanding after the ACK, so no
  -- scoreboard run starts past SND.UNA and the lost edge is not past it
  obtain ⟨self4, h4, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  have e4 : self4 = self3 := by
    split at h4
    · split at h4
      · split at h4
        · obtain ⟨-, -, -, -, outcome⟩ :=
            TcpLayerTopDataGeneralGoReactCong.enter_sack_recovery_cong
              (by rw [s3Mss]; exact hmss) h4
          rcases outcome with same | entry
          · exact same
          · exfalso
            obtain ⟨edge, hedge, hlt⟩ := entry.2.2.2.1
            rw [TcpLayerScoreboard.runs_lost_edge_eq eR eM lwE] at hedge
            have hu3 : self3.send.una.val = ack.val := congrArg UScalar.val s3Una
            obtain ⟨k, hk, hek, -⟩ :=
              TcpLayerScoreboard.lost_edge_suffix _ _ _ _ _ hedge (by omega)
            have hmem := List.getElem_mem hk
            have hw := hboard3.within _ hmem
            have hp := ((TcpLayerScoreboard.apart_iff _).mp hboard3.apart).1 _ hmem
            omega
        · exact (TcpLayerArrive.ok_inj h4).symm
      · exact (TcpLayerArrive.ok_inj h4).symm
    · exact (TcpLayerArrive.ok_inj h4).symm
  rw [e4] at hgo
  -- the window, the zero-window probe, the idle timers and the state's own steps
  obtain ⟨self5, h5, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  have e5 : CcKeep self3 self5 ∧ self5.state = self3.state ∧ self5.cc.cubic = self3.cc.cubic := by
    split at h5
    · obtain ⟨_, _, h5⟩ := TcpLayerArrive.bind_ok_inv h5
      have frame := take_window_cc h5
      exact ⟨frame,
        (TcpLayerArrive.take_window_frame bR bM eR eM _ _ _ _ _ _ h5).2.1,
        congrArg (·.cubic) (TcpLayerTopDataGeneralGoReactCong.take_window_cong_with_epoch h5).2.2.2⟩
    · rw [← TcpLayerArrive.ok_inj h5]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  obtain ⟨self6, h6, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  have e6 : CcKeep self5 self6 ∧ self6.state = self5.state ∧ self6.cc.cubic = self5.cc.cubic := by
    split at h6
    · exact ⟨zwp_acked_cc h6, (TcpLayerArrive.zwp_acked_frame bR bM eR eM _ _ h6).2.1,
        congrArg (·.cubic) (TcpLayerTopDataGeneralGoReactCong.zwp_acked_cong_with_epoch h6).2.2.2⟩
    · rw [← TcpLayerArrive.ok_inj h6]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  obtain ⟨b4, -, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  obtain ⟨self7, h7, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  have e7 : CcKeep self6 self7 ∧ self7.state = self6.state ∧ self7.cc.cubic = self6.cc.cubic := by
    split at h7
    · obtain ⟨idl, w, hrun, -⟩ :=
        TcpLayerTopCloseArriveSpec.arm_idle_general_spec bR bM eR eM self6
      rw [hrun] at h7
      rw [← TcpLayerArrive.ok_inj h7]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
    · rw [← TcpLayerArrive.ok_inj h7]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  have s7State : self7.state = .Established ∨ self7.state = .FinWait1 ∨ self7.state = .Closing := by
    rw [e7.2.1, e6.2.1, e5.2.1, s3State]; exact hst
  have e8 := after_ack_opened_cc hgo s7State
  have keep : CcKeep self3 c2 := ((e5.1.trans e6.1).trans e7.1).trans e8.1
  have epoch := e8.2.trans (e7.2.2.trans (e6.2.2.trans e5.2.2))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [keep.1]; exact s3Mss
  · rw [keep.1]; exact s3Dup
  · rw [keep.1, s3Rec]; intro h; cases h
  · rw [keep.2.1]; exact s3Prev
  · intro hai; rw [keep.1, epoch]; exact s3Cwnd hai
  · rw [keep.1]; exact s3Recover
  · rw [keep.1]; exact s3Rec
  · rw [keep.1]; exact s3Ss

#print axioms accept_ack_opened_cong

/-- **The ACK of our SYN on a FIN-WAIT-1 row takes no SACK entry** (the row a
CLOSE in SYN-RECEIVED left: SND.UNA = ISS, our SYN and FIN sent, SND.MAX <=
ISS + 2). `arrive_ack_with` runs `ack_of_syn` and then `accept_ack` (RFC 9293
section 3.10.7.4). After the advancing ACK at most the FIN octet is
outstanding, so the scoreboard holds no run past SEG.ACK and RFC 6675's
`IsLost(SND.UNA)` has no evidence (`accept_ack_opened_cong`): the ACK check
leaves the row outside fast recovery, with SMSS kept, no duplicate ACK counted and no
previous loss window. -/
theorem fw1_iss_ack_cong (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn Bf Rn} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {ack pos : U64} {st : arrive.Step}
    (hgo : arrive.Conn.arrive_ack_with bR bM eR eM c sg sack sack_len = ok (st, c2))
    (hst : c.state = .FinWait1) (hui : c.send.una = c.send.iss)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (hring : RingWf lwB c.send_buffer) (hwfc : CongestionWf c.congestion c.cc.cubic)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hmax_lt : c.send.max.val < seq.LIMIT.val)
    (hsh : c.agreed.send_shift.val ≤ 14)
    (hvalid : (RttProofs.config c.rtt_config).Valid) (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits)
    (hnf : c.congestion.recovery ≠ .Fast) (hprev : c.send_cold.prev_loss_end = 0#u64)
    (hmax2 : c.send.max.val ≤ c.send.iss.val + 2)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hpos : seq.lift_seq c.recv.next sg.seq = ok pos)
    (hin1 : c.send.una.val - c.send.max_window.val ≤ ack.val) (hin2 : ack.val ≤ c.send.max.val)
    (hadv : c.send.una.val < ack.val) :
    c2.congestion.mss = c.congestion.mss ∧ c2.congestion.duplicate_acks = 0#u64 ∧
      c2.congestion.recovery ≠ .Fast ∧ c2.send_cold.prev_loss_end = 0#u64 ∧
      (ack.val ≤ c.send.iss.val + 1 →
        c2.cc.cubic.epoch_active = true → c.cc.cubic.epoch_active = true) ∧
      ((ack.val ≤ c.send.iss.val + 1 ∨
          ∃ at' : U64, c.send.fin = .Sent at' ∧ at'.val ≤ c.send.iss.val + 1) →
        c2.congestion.cwnd.val ≤ c.congestion.cwnd.val) := by
  have huiv : c.send.una.val = c.send.iss.val := congrArg UScalar.val hui
  obtain ⟨low, lowRun, lowVal⟩ :=
    TcpLayerTopCloseArriveSyncSpec.seq_sub0_spec c.send.una c.send.max_window
  have inside : ((ack < low) || (ack > c.send.max)) = false := by
    have below : ¬ ack < low := by
      change ¬ ack.val < low.val
      omega
    have above : ¬ ack > c.send.max := by
      change ¬ c.send.max.val < ack.val
      omega
    simp [below, above]
  have hns : c.incarnation.state ≠ .SynReceived := by
    intro e
    rw [show c.incarnation.state = .FinWait1 from hst] at e
    cases e
  obtain ⟨-, initial⟩ := TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec
    bR bM eR eM c sg sack sack_len ack low hlift lowRun inside hns
  obtain ⟨wnd, hwnd, -⟩ :=
    TcpLayerTopCloseArriveAckOfSynSpec.window_shift_spec sg.window c.agreed.send_shift hsh
  obtain ⟨cm, -, -, hcms1, hrun⟩ := initial ⟨hui, hadv⟩ wnd pos hpos hwnd
  rw [hrun] at hgo
  have h := accept_ack_opened_cong lwB lwE hgo hsacked
    (show c.send.una.val < seq.LIMIT.val by omega) hwfc (Or.inr (Or.inl hst)) hcms1 hring hiss_lo
    (show c.send.iss.val < seq.LIMIT.val by omega) (show c.send.iss.val ≤ c.send.una.val by omega)
    (show c.send.max.val ≤ seq.LIMIT.val by omega) hvalid hbound hflight hadv hin2
    (show c.send.max.val ≤ ack.val + 1 by omega) hnf hprev
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun hai => (h.2.2.2.2.1 (Or.inl hai)).2,
    fun hf => (h.2.2.2.2.1 hf).1⟩

#print axioms fw1_iss_ack_cong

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

/-- `handle_ece` past its guard records the data end as the reduction marker (arrive.rs
`handle_ece`: `reduced_until = data_end`; RFC 3168 section 6.1.2, one reduction per window). -/
theorem handle_ece_cut_marker {x d : conn.Conn Bf Rn}
    (h : arrive.Conn.handle_ece bR bM eR eM x = ok d)
    (hg : ¬ (x.send.una.val < x.ecn.reduced_until.val ∨
      (TcpLayerTier1.eceDataEnd x.send).val ≤ x.ecn.reduced_until.val)) :
    d.ecn.reduced_until = TcpLayerTier1.eceDataEnd x.send := by
  unfold arrive.Conn.handle_ece at h
  rw [TcpLayerTier1.eceDataEnd_read, bind_ok] at h
  split at h
  · rename_i hguard
    exact absurd (by simp only [Bool.or_eq_true, decide_eq_true_eq] at hguard; exact hguard) hg
  obtain ⟨flight, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  split at h
  · obtain ⟨rto, -, h⟩ := TcpLayerArrive.bind_ok_inv h
    simp only [lift, bind_ok] at h
    obtain ⟨self1, hself1, h⟩ := TcpLayerArrive.bind_ok_inv h
    obtain ⟨⟨i1, cc1⟩, -, h⟩ := TcpLayerArrive.bind_ok_inv h
    obtain ⟨m, hm⟩ := TcpLayerTier1.refresh_cold_mask_result bR bM eR eM _ _ h
    have he : self1.ecn =
        ({ x.ecn with cwr_owed := true, reduced_until := TcpLayerTier1.eceDataEnd x.send, timer_hold := true } : conn.EcnState) := by
      split at hself1
      · unfold conn.Conn.set_retransmit at hself1
        obtain ⟨t, -, hself1⟩ := TcpLayerArrive.bind_ok_inv hself1
        rw [← TcpLayerArrive.ok_inj hself1]
      · rw [← TcpLayerArrive.ok_inj hself1]
    rw [hm]
    dsimp only
    rw [he]
  · obtain ⟨⟨ci, ci1, ci2, ci3, cr, ci4, ci5, cr1, cb_out⟩, -, h⟩ := TcpLayerArrive.bind_ok_inv h
    obtain ⟨m, hm⟩ := TcpLayerTier1.refresh_cold_mask_result bR bM eR eM _ _ h
    rw [hm]

#print axioms handle_ece_cut_marker

/-- **`accept_ack` on an ESTABLISHED or FIN-WAIT-1 row at SND.UNA = ISS for an
ACK at most SND.UNA** (SND.MAX <= SND.UNA + 2): `ingest_sack_blocks` keeps the
congestion state, `handle_ece` lowers cwnd at most (`EceAckFrame`), no
duplicate ACK is counted (SND.UNA = ISS), `enter_sack_recovery` returns
(`lost_edge_le_una`), and the window, probe, idle and state steps keep the
congestion and cold send state (`CcKeep`): so the previous loss window's end and
Limited Transmit's octets (`limited_sent`) are kept. -/
theorem accept_ack_iss_dup_cong (lwE : PoolProofs.Lawful eR eM)
    {x c2 : conn.Conn Bf Rn} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    {st : arrive.Step}
    (hgo : arrive.Conn.accept_ack bR bM eR eM x seg sack sack_len ack = ok (st, c2))
    (hsacked : TcpLayerSackInv.RunsInv lwE x.sacked x.send.una.val x.send.max.val)
    (hlim : x.send.una.val < seq.LIMIT.val) (hwfc : CongestionWf x.congestion x.cc.cubic)
    (hst : x.state = .Established ∨ x.state = .FinWait1 ∨ x.state = .Closing)
    (hui : x.send.una = x.send.iss) (hmax2 : x.send.max.val ≤ x.send.una.val + 2)
    (hnadv : ack.val ≤ x.send.una.val) :
    c2.congestion.mss = x.congestion.mss ∧ c2.congestion.recovery = x.congestion.recovery ∧
      c2.congestion.cwnd.val ≤ x.congestion.cwnd.val ∧
      c2.send_cold.prev_loss_end = x.send_cold.prev_loss_end ∧
      c2.send_cold.limited_sent = x.send_cold.limited_sent ∧
      (x.ecn.timer_hold = false →
        (x.congestion.cwnd.val ≤ x.congestion.mss.val →
          (TcpLayerTier1.eceDataEnd x.send).val ≤ x.ecn.reduced_until.val) →
        c2.ecn.timer_hold = false ∧
          (c2.congestion.cwnd.val ≤ c2.congestion.mss.val →
            (TcpLayerTier1.eceDataEnd x.send).val ≤ c2.ecn.reduced_until.val)) ∧
      (c2.cc.cubic.epoch_active = true → x.cc.cubic.epoch_active = true) := by
  have hmss : x.congestion.mss.val ≤ 65535 := hwfc.1
  unfold arrive.Conn.accept_ack at hgo
  obtain ⟨i, -, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  obtain ⟨offered, -, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  obtain ⟨mw, -, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  obtain ⟨⟨s0, b0⟩, hsb, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  have hsb' : s0 = x.incarnation.state ∧ b0 = false := by
    rcases hst with h | h | h
    · rw [show x.incarnation.state = .Established from h] at hsb ⊢
      exact ⟨(Prod.mk.inj (TcpLayerArrive.ok_inj hsb)).1.symm,
        (Prod.mk.inj (TcpLayerArrive.ok_inj hsb)).2.symm⟩
    · rw [show x.incarnation.state = .FinWait1 from h] at hsb ⊢
      exact ⟨(Prod.mk.inj (TcpLayerArrive.ok_inj hsb)).1.symm,
        (Prod.mk.inj (TcpLayerArrive.ok_inj hsb)).2.symm⟩
    · rw [show x.incarnation.state = .Closing from h] at hsb ⊢
      exact ⟨(Prod.mk.inj (TcpLayerArrive.ok_inj hsb)).1.symm,
        (Prod.mk.inj (TcpLayerArrive.ok_inj hsb)).2.symm⟩
  obtain ⟨hs0, rfl⟩ := hsb'
  subst hs0
  simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hgo
  obtain ⟨⟨s1, b1⟩, hs1, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  have hs1e : s1 = x.agreed.sack := by
    cases hk : x.agreed.sack <;> rw [hk] at hs1 <;>
      exact (Prod.mk.inj (TcpLayerArrive.ok_inj hs1)).1.symm
  subst hs1e
  obtain ⟨⟨self1, newSack⟩, h1, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  simp only [uncurry_apply_pair] at hgo
  have hself1 : self1.congestion = x.congestion ∧
      self1.send_cold = { x.send_cold with ep_seg_sent := self1.send_cold.ep_seg_sent } ∧
      self1.send.una = x.send.una ∧ self1.send.max = x.send.max ∧
      self1.state = x.state ∧ self1.agreed.ecn = x.agreed.ecn ∧ self1.cc = x.cc ∧
      self1.send.iss = x.send.iss ∧ self1.ecn = x.ecn ∧ self1.send.fin = x.send.fin ∧
      TcpLayerSackInv.RunsInv lwE self1.sacked self1.send.una.val self1.send.max.val := by
    split at h1
    · obtain ⟨⟨learned, row1⟩, ingested, h1⟩ := TcpLayerArrive.bind_ok_inv h1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj h1)
      obtain ⟨e1, e2, e3, -, e5, e6, e7, -, -, -, -, board, eEcn⟩ :=
        ingest_sack_blocks_cc lwE ingested hsacked hlim
      have e3u := congrArg conn.Sending.una e3
      have e3m := congrArg conn.Sending.max e3
      have e3i := congrArg conn.Sending.iss e3
      have e6e := congrArg conn.Agreed.ecn e6
      exact ⟨e1, e2, e3u, e3m, e5, e6e, e7, e3i, eEcn, (by have h := congrArg conn.Sending.fin e3; exact h), board⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj h1)
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsacked⟩
  obtain ⟨s1Cong, s1Cold, s1Una, s1Max, s1State, s1Ecn, s1Cc, s1Iss, s1EcnS, s1Fin, s1Board⟩ :=
    hself1
  have s1De : TcpLayerTier1.eceDataEnd self1.send = TcpLayerTier1.eceDataEnd x.send := by
    unfold TcpLayerTier1.eceDataEnd
    rw [s1Fin, s1Max]
  have s1Wf : CongestionWf self1.congestion self1.cc.cubic := by rw [s1Cong, s1Cc]; exact hwfc
  obtain ⟨⟨e, b2⟩, he, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  have hee : e = x.agreed.ecn := by
    rw [show self1.incarnation.agreed.ecn = x.agreed.ecn from s1Ecn] at he
    revert he
    cases x.agreed.ecn <;> intro he <;> exact (Prod.mk.inj (TcpLayerArrive.ok_inj he)).1.symm
  subst hee
  obtain ⟨b3, -, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  obtain ⟨self2, h2, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  have eceEpoch : self2.cc.cubic.epoch_active = true → x.cc.cubic.epoch_active = true := by
    intro active
    cases hb : (b2 && b3)
    · rw [hb] at h2
      simp only [Bool.false_eq_true, ↓reduceIte] at h2
      obtain rfl := TcpLayerArrive.ok_inj h2
      rwa [s1Cc] at active
    · rw [hb] at h2
      simp only [eq_self_iff_true, ite_true, ↓reduceIte] at h2
      rcases TcpLayerTopDataGeneralGoReactCong.handle_ece_epoch h2 with reset | ⟨kept, _⟩
      · rw [reset] at active
        cases active
      · rwa [kept, s1Cc] at active
  -- what the ECN-Echo stage leaves
  have hself2 : self2.congestion.mss = x.congestion.mss ∧
      self2.congestion.recovery = x.congestion.recovery ∧
      self2.send_cold = { x.send_cold with ep_seg_sent := self2.send_cold.ep_seg_sent } ∧
      self2.send.una = x.send.una ∧ self2.send.max = x.send.max ∧ self2.state = x.state ∧
      self2.send.iss = x.send.iss ∧ self2.congestion.cwnd.val ≤ x.congestion.cwnd.val ∧
      (x.ecn.timer_hold = false →
        (x.congestion.cwnd.val ≤ x.congestion.mss.val →
          (TcpLayerTier1.eceDataEnd x.send).val ≤ x.ecn.reduced_until.val) →
        self2.ecn.timer_hold = false ∧
          (self2.congestion.cwnd.val ≤ self2.congestion.mss.val →
            (TcpLayerTier1.eceDataEnd x.send).val ≤ self2.ecn.reduced_until.val)) ∧
      TcpLayerSackInv.RunsInv lwE self2.sacked self2.send.una.val self2.send.max.val := by
    cases hb : (b2 && b3)
    · rw [hb] at h2
      simp only [Bool.false_eq_true, ↓reduceIte] at h2
      obtain rfl := TcpLayerArrive.ok_inj h2
      exact ⟨congrArg congestion.Congestion.mss s1Cong,
        congrArg congestion.Congestion.recovery s1Cong, s1Cold, s1Una, s1Max, s1State,
        s1Iss, Nat.le_of_eq (by rw [s1Cong]),
        fun h0 g => by rw [s1EcnS, s1Cong]; exact ⟨h0, g⟩, s1Board⟩
    · rw [hb] at h2
      simp only [eq_self_iff_true, ite_true, ↓reduceIte] at h2
      -- RFC 3168 section 6.1.2: a cut records the data end; the hold only at one SMSS
      have guard2 : (x.ecn.timer_hold = false →
        (x.congestion.cwnd.val ≤ x.congestion.mss.val →
          (TcpLayerTier1.eceDataEnd x.send).val ≤ x.ecn.reduced_until.val) →
        self2.ecn.timer_hold = false ∧
          (self2.congestion.cwnd.val ≤ self2.congestion.mss.val →
            (TcpLayerTier1.eceDataEnd x.send).val ≤ self2.ecn.reduced_until.val)) := by
        intro h0 g
        have h1h : self1.ecn.timer_hold = false := by rw [s1EcnS]; exact h0
        have g1 : self1.congestion.cwnd.val ≤ self1.congestion.mss.val →
            (TcpLayerTier1.eceDataEnd self1.send).val ≤ self1.ecn.reduced_until.val := by
          rw [s1Cong, s1EcnS, s1De]; exact g
        by_cases gd : self1.send.una.val < self1.ecn.reduced_until.val ∨
            (TcpLayerTier1.eceDataEnd self1.send).val ≤ self1.ecn.reduced_until.val
        · rw [TcpLayerTopCloseArriveAckSpec.handle_ece_guard_same h2 gd, s1EcnS, s1Cong]
          exact ⟨h0, g⟩
        · obtain ⟨-, -, hh⟩ := TcpLayerTopCloseArriveAckSpec.handle_ece_hold h2
          refine ⟨?_, fun _ => Nat.le_of_eq (by rw [handle_ece_cut_marker h2 gd, s1De])⟩
          cases hs2 : self2.ecn.timer_hold
          · rfl
          · rcases hh hs2 with h | ⟨-, cw⟩
            · rw [h1h] at h; cases h
            · exact absurd (Or.inr (g1 cw)) gd
      obtain ⟨frame2, -, cold2, send2, -, state2, -, sacked2, -⟩ :=
        handle_ece_cc (iR := bR) (iM := bM) (eR := eR) (eM := eM) h2 s1Wf
      exact ⟨frame2.1.trans (congrArg congestion.Congestion.mss s1Cong),
        frame2.2.2.1.trans (congrArg congestion.Congestion.recovery s1Cong),
        (by rw [cold2]; exact s1Cold),
        (congrArg conn.Sending.una send2).trans s1Una,
        (congrArg conn.Sending.max send2).trans s1Max, state2.trans s1State,
        (congrArg conn.Sending.iss send2).trans s1Iss,
        (by rw [← s1Cong]; exact frame2.2.2.2.2.1), guard2, (by rw [sacked2, send2]; exact s1Board)⟩
  obtain ⟨s2Mss, s2Rec, s2Cold, s2Una, s2Max, s2State, s2Iss, s2Cwnd, s2Guard, s2Board⟩ := hself2
  have hu2 : self2.send.una.val = x.send.una.val := congrArg UScalar.val s2Una
  have hm2 : self2.send.max.val = x.send.max.val := congrArg UScalar.val s2Max
  have hi2 : self2.send.iss.val = x.send.iss.val := congrArg UScalar.val s2Iss
  have huiv : x.send.una.val = x.send.iss.val := congrArg UScalar.val hui
  -- no advance, and no duplicate ACK counted: SND.UNA = ISS
  obtain ⟨self3, h3, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  have hnadv3 : ((self2.incarnation.send.una < ack) && (ack <= self2.incarnation.send.max)) =
      false := by
    have hn : ¬ self2.incarnation.send.una < ack := by
      change ¬ self2.send.una.val < ack.val
      omega
    simp [hn]
  simp only [hnadv3, Bool.false_eq_true, ↓reduceIte] at h3
  obtain ⟨b4, -, h3⟩ := TcpLayerArrive.bind_ok_inv h3
  have e3 : self3 = self2 := by
    split at h3
    · rename_i hcond
      exfalso
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hgt := hcond.2
      change self2.send.iss.val < self2.send.una.val at hgt
      omega
    · exact (TcpLayerArrive.ok_inj h3).symm
  rw [e3] at hgo
  -- `enter_sack_recovery` returns: the loss edge is not past SND.UNA
  obtain ⟨self4, h4, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  have e4 : self4 = self2 := by
    split at h4
    · split at h4
      · split at h4
        · obtain ⟨-, -, -, -, outcome⟩ :=
            TcpLayerTopDataGeneralGoReactCong.enter_sack_recovery_cong
              (by rw [s2Mss]; exact hmss) h4
          rcases outcome with same | entry
          · exact same
          · exfalso
            obtain ⟨edge, hedge, hlt⟩ := entry.2.2.2.1
            have hle := lost_edge_le_una lwE s2Board (by omega) hedge
            omega
        · exact (TcpLayerArrive.ok_inj h4).symm
      · exact (TcpLayerArrive.ok_inj h4).symm
    · exact (TcpLayerArrive.ok_inj h4).symm
  rw [e4] at hgo
  -- the window, the zero-window probe, the idle timers and the state's own steps
  obtain ⟨self5, h5, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  have e5 : CcKeep self2 self5 ∧ self5.state = self2.state := by
    split at h5
    · obtain ⟨_, _, h5⟩ := TcpLayerArrive.bind_ok_inv h5
      have frame := take_window_cc h5
      exact ⟨frame,
        (TcpLayerArrive.take_window_frame bR bM eR eM _ _ _ _ _ _ h5).2.1⟩
    · rw [← TcpLayerArrive.ok_inj h5]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  obtain ⟨self6, h6, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  have e6 : CcKeep self5 self6 ∧ self6.state = self5.state := by
    split at h6
    · exact ⟨zwp_acked_cc h6, (TcpLayerArrive.zwp_acked_frame bR bM eR eM _ _ h6).2.1⟩
    · rw [← TcpLayerArrive.ok_inj h6]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  obtain ⟨b5, -, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  obtain ⟨self7, h7, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  have e7 : CcKeep self6 self7 ∧ self7.state = self6.state := by
    split at h7
    · obtain ⟨idl, w, hrun, -⟩ :=
        TcpLayerTopCloseArriveSpec.arm_idle_general_spec bR bM eR eM self6
      rw [hrun] at h7
      rw [← TcpLayerArrive.ok_inj h7]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
    · rw [← TcpLayerArrive.ok_inj h7]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  have s7State : self7.state = .Established ∨ self7.state = .FinWait1 ∨ self7.state = .Closing := by
    rw [e7.2, e6.2, e5.2, s2State]; exact hst
  have e8 := after_ack_opened_cc hgo s7State
  have keep : CcKeep self2 c2 := ((e5.1.trans e6.1).trans e7.1).trans e8.1
  have ep5 : self5.cc.cubic = self2.cc.cubic := by
    split at h5
    · obtain ⟨_, _, h5⟩ := TcpLayerArrive.bind_ok_inv h5
      exact congrArg (·.cubic) (TcpLayerTopDataGeneralGoReactCong.take_window_cong_with_epoch h5).2.2.2
    · rw [← TcpLayerArrive.ok_inj h5]
  have ep6 : self6.cc.cubic = self5.cc.cubic := by
    split at h6
    · exact congrArg (·.cubic) (TcpLayerTopDataGeneralGoReactCong.zwp_acked_cong_with_epoch h6).2.2.2
    · rw [← TcpLayerArrive.ok_inj h6]
  have ep7 : self7.cc.cubic = self6.cc.cubic := by
    split at h7
    · obtain ⟨idl, w, hrun, -⟩ :=
        TcpLayerTopCloseArriveSpec.arm_idle_general_spec bR bM eR eM self6
      rw [hrun] at h7
      rw [← TcpLayerArrive.ok_inj h7]
    · rw [← TcpLayerArrive.ok_inj h7]
  have epochFinal : c2.cc.cubic.epoch_active = true → x.cc.cubic.epoch_active = true := by
    intro active
    apply eceEpoch
    rw [← ep5, ← ep6, ← ep7, ← e8.2]
    exact active
  refine ⟨?_, ?_, ?_, ?_, ?_, fun h0 g => ?_, epochFinal⟩
  · rw [keep.1]; exact s2Mss
  · rw [keep.1]; exact s2Rec
  · rw [keep.1]; exact s2Cwnd
  · rw [keep.2.1, s2Cold]
  · rw [keep.2.1, s2Cold]
  · obtain ⟨a, b⟩ := s2Guard h0 g
    refine ⟨by rw [keep.2.2.1]; exact a, fun cw => by rw [keep.2.2.1]; exact b (by rw [keep.1] at cw; exact cw)⟩

#print axioms accept_ack_iss_dup_cong

/-- **The ACK that does not acknowledge our SYN on the FIN-WAIT-1 row a CLOSE in
SYN-RECEIVED left** (SND.UNA = ISS, SND.MAX <= ISS + 2, SEG.ACK <= SND.UNA):
`arrive_ack_with` runs `accept_ack` alone (no `ack_of_syn`), which keeps SMSS,
the recovery flag, the previous loss window's end and Limited Transmit's octets
and does not raise cwnd (`accept_ack_iss_dup_cong`). The non-advancing twin of `fw1_iss_ack_cong`. -/
theorem fw1_iss_dup_cong (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn Bf Rn} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {ack : U64} {st : arrive.Step}
    (hgo : arrive.Conn.arrive_ack_with bR bM eR eM c sg sack sack_len = ok (st, c2))
    (hst : c.state = .FinWait1 ∨ c.state = .Closing) (hui : c.send.una = c.send.iss)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (hwfc : CongestionWf c.congestion c.cc.cubic)
    (hmax_lt : c.send.max.val < seq.LIMIT.val) (hle : c.send.una.val ≤ c.send.max.val)
    (hmax2 : c.send.max.val ≤ c.send.iss.val + 2)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hin1 : c.send.una.val - c.send.max_window.val ≤ ack.val)
    (hnadv : ack.val ≤ c.send.una.val) :
    c2.congestion.mss = c.congestion.mss ∧ c2.congestion.recovery = c.congestion.recovery ∧
      c2.congestion.cwnd.val ≤ c.congestion.cwnd.val ∧
      c2.send_cold.prev_loss_end = c.send_cold.prev_loss_end ∧
      c2.send_cold.limited_sent = c.send_cold.limited_sent ∧
      (c.ecn.timer_hold = false →
        (c.congestion.cwnd.val ≤ c.congestion.mss.val →
          (TcpLayerTier1.eceDataEnd c.send).val ≤ c.ecn.reduced_until.val) →
        c2.ecn.timer_hold = false ∧
          (c2.congestion.cwnd.val ≤ c2.congestion.mss.val →
            (TcpLayerTier1.eceDataEnd c.send).val ≤ c2.ecn.reduced_until.val)) ∧
      (c2.cc.cubic.epoch_active = true → c.cc.cubic.epoch_active = true) := by
  have huiv : c.send.una.val = c.send.iss.val := congrArg UScalar.val hui
  obtain ⟨low, lowRun, lowVal⟩ :=
    TcpLayerTopCloseArriveSyncSpec.seq_sub0_spec c.send.una c.send.max_window
  have inside : ((ack < low) || (ack > c.send.max)) = false := by
    have below : ¬ ack < low := by
      change ¬ ack.val < low.val
      omega
    have above : ¬ ack > c.send.max := by
      change ¬ c.send.max.val < ack.val
      omega
    simp [below, above]
  have hns : c.incarnation.state ≠ .SynReceived := by
    intro e
    rcases hst with h | h <;> rw [show c.incarnation.state = _ from h] at e <;> cases e
  obtain ⟨wrapper, -⟩ := TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec
    bR bM eR eM c sg sack sack_len ack low hlift lowRun inside hns
  rw [wrapper (fun h => absurd h.2 (by change ¬ c.send.una.val < ack.val; omega))] at hgo
  exact accept_ack_iss_dup_cong lwE hgo hsacked (by omega) hwfc (Or.inr hst) hui (by omega) hnadv

#print axioms fw1_iss_dup_cong

end AckStage

/-- **SND.MAX <= ISS + 2 on a row with no text queued and SND.UNA = ISS**: SND.MAX is at
most the first text position plus our FIN octet (`RowsInv.send_max_le_buf`). -/
theorem iss_max_le_of_no_text {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c : conn.Conn Bf Rn}
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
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
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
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
and `noCong` the old log's; `hk_*`, `hagreed` and `hends` relate the processed row to it. -/
theorem synRecv_go_cong_sync
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {t : Nat} {optRtt optUrg : Option Nat} {b : Bool}
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hrec : TcpLayerTopRowRecovery.RowRecovery c inc)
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
    (hk_max : c'.send.max = c.send.max) (hagreed : c'.agreed = c.agreed)
    (hends : c'.ends = c.ends)
    (hk_mss : c'.congestion.mss = c.congestion.mss)
    (hk_dup : c'.congestion.duplicate_acks = 0#u64)
    (hk_nf : c'.congestion.recovery ≠ .Fast)
    (hk_prev : c'.send_cold.prev_loss_end = c.send_cold.prev_loss_end)
    (hk_recover : c'.send.una.val < c'.send.max.val →
      c'.congestion.recover = c.congestion.recover)
    (hwin : c'.has_rx_ack_window = true)
    (hlast : c'.last_rx_ack_window.val = x.seg.header.window.toNat) :
    Fld.cong_sync.holds lwB lwE l' nm' c'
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
    obtain ⟨hrp', hle, hle2⟩ := hrec.rto_sync hft hiss_lt rp hold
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
  have hagr_old := (rowMatchesInc_field hm .agreed_sync)
  simp only [Fld.holds] at hagr_old
  have hsm := (hagr_old hft hnss).1
  have hmss' : c'.congestion.mss = c'.agreed.send_mss := by
    rw [hk_mss, hmss_eq, hagreed]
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
      intro i _ _ _ _ _ y _ _ _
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
  · rw [hmss', hagreed, hends]; exact hsm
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

/-- **`SynRecvGoCongNative` of the processed SYN-RECEIVED row.** The native
run of the ACK that establishes the connection (`arrive_ack_with` is
`accept_ack` on `synAckedRow`, `accept_ack_opened_cong`) and the receive tail
after it (`open_tail_shape`, which keeps the congestion and cold send state)
leave SMSS, no duplicate ACK counted, no fast recovery and the previous loss
window's end of the old row. The premises are `synRecv_go_send`'s, the old
row's `SynRecvCong.not_fast` and `prev_loss_zero`, SND.UNA = ISS and
`RowReads.synrecv_max`. -/
theorem synRecv_go_cong_native {M B E Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {nm : Nat} {l : List (CallsEv Msg)}
    {last : Option (TcpProtoSpec.HostForm.Inc Msg)}
    {c c2 c' : conn.Conn B E}
    (state : c.incarnation.state = .SynReceived)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf laws config last l nm c)
    (hlo : 4294967296 ≤ c.recv.next.val)
    (hwnd : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (hruns : TcpLayerSackInv.RunsInv (runsLaw laws) c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      ((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnot : ¬ TcpLayerTopDataRunsMem.inBoard
      (TcpLayerSackInv.boardOf ((runsLaw laws).view c.early.rows) c.early.len) c.recv.next.val)
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {seg : Segment} {reply : arrive.Reply} (hseg : TcpLayerTopDataGeneralRxBridge.SegRel sg seg)
    (hrst : seg.header.flags.rst = false) (hsyn : seg.header.flags.syn = false)
    (hack : seg.header.flags.ack = true)
    (hverd : TcpLayerTopHandshakeSynRecvGoTail.GoVerdict c seg)
    (hrfin : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce = ok (reply, c'))
    (hnf : c.congestion.recovery ≠ .Fast) (hprev : c.send_cold.prev_loss_end = 0#u64)
    (hui : c.send.una = c.send.iss) (hmax1 : c.send.max.val ≤ c.send.iss.val + 1) :
    SynRecvGoCongNative c c' := by
  have hst : c.state = .SynReceived := state
  have connected : HasFourTuple c.state := by rw [hst]; trivial
  have wf0 := wf
  unfold TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf at wf0
  obtain ⟨recvRing, sendRing, _, _, _, _, board, _, _, _, _, _, _, _, _, hConnected⟩ := wf0
  obtain ⟨issCycle, issUna, unaNxt, nxtMax, maxLimit, span, _, _, shift, _, _, _,
    nxtEdge, _, _, edgeLimit, rttConfig, rtt, _, _, _, _, _, _, _, congestion, _⟩ :=
    hConnected connected
  have edge : c.recv.edge.val < seq.LIMIT.val := by omega
  have recvLimit := nxtEdge.trans_lt edge
  have unaLimit := unaNxt.trans_lt (nxtMax.trans_lt maxLimit)
  have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  -- The ACK check: an advancing ACK, through `synAckedRow`.
  obtain ⟨ack, -, hout, hle, hadv⟩ :=
    TcpLayerTopHandshakeSynRecvOpen.arrive_ack_syn_received_stage
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      c sg sack sack_len state (by rw [limit] at unaLimit; exact unaLimit)
      (by rw [limit] at recvLimit; exact recvLimit) shift
  have hin1 : c.incarnation.send.una.val - c.incarnation.send.max_window.val ≤ ack.val := by
    by_contra h
    have := hout (Or.inl (by omega))
    rw [hgo] at this
    cases (Prod.mk.inj (TcpLayerArrive.ok_inj this)).1
  have hin2 : ack.val ≤ c.incarnation.send.max.val := by
    by_contra h
    have := hout (Or.inr (by omega))
    rw [hgo] at this
    cases (Prod.mk.inj (TcpLayerArrive.ok_inj this)).1
  have advancing : c.incarnation.send.una.val < ack.val := by
    by_contra h
    have := hle hin1 hin2 (by omega)
    rw [hgo] at this
    cases (Prod.mk.inj (TcpLayerArrive.ok_inj this)).1
  obtain ⟨w, mw, wl1, cm, -, -, -, -, mask, hacc⟩ := hadv hin1 hin2 advancing
  have hgo' := hgo
  rw [hacc] at hgo'
  let opened := synAckedRow c w mw wl1 ack cm
  have openedState := TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow_state c w mw wl1 ack cm
  -- SND.UNA = ISS and SND.MAX <= ISS + 1: the ACK is at SND.MAX
  have hfull : ack.val = opened.send.max.val := by
    have := congrArg UScalar.val hui
    change ack.val = c.send.max.val
    change c.send.una.val < ack.val at advancing
    change ack.val ≤ c.send.max.val at hin2
    omega
  have flight : opened.send.max.val - opened.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    change c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits
    apply span.trans_lt
    simp only [UScalarTy.numBits]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  have hack1 : ack.val ≤ c.send.iss.val + 1 := by
    have h := hfull
    change ack.val = c.send.max.val at h
    omega
  obtain ⟨n2mss, n2dup, n2rec, n2prev, n2cwnd, n2recover, n2none, n2ss⟩ :=
    accept_ack_opened_cong (bufLaw laws) (runsLaw laws) (x := opened) hgo' board unaLimit
      congestion (openedState.imp_right Or.inl) mask sendRing issCycle (issUna.trans_lt unaLimit) issUna
      (Nat.le_of_lt maxLimit) rttConfig rtt flight advancing hin2
      (Nat.le_succ_of_le (Nat.le_of_eq hfull.symm)) hnf hprev
  -- `c2`'s state and receive side, for the tail.
  have inRange : opened.send.una.val - opened.send.max_window.val ≤ ack.val ∧
      ack.val ≤ opened.send.max.val :=
    ⟨le_trans (Nat.sub_le _ _) (Nat.le_of_lt advancing), hin2⟩
  obtain ⟨step', next', run', core, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.accept_ack_sync_retransmit_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) (runsLaw laws) opened sg sack sack_len ack inRange
      (by rcases openedState with e | f
          · exact Or.inl e
          · exact Or.inr (Or.inl f))
      mask sendRing board issCycle (issUna.trans_lt unaLimit) issUna (unaNxt.trans nxtMax)
      (Nat.le_of_lt maxLimit) unaLimit recvLimit shift congestion rttConfig rtt flight
  obtain ⟨-, sameNext⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (hgo'.symm.trans run'))
  have afterAck := core
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hrecv2, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := core
  have h2 : c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, aa⟩ :=
      afterAck
    dsimp only at aa
    rw [sameNext]
    cases done : (match opened.send.fin with
        | .Sent at' => decide ((if opened.send.una.val < ack.val then ack.val else opened.send.una.val) > at'.val)
        | _ => false) with
    | false =>
      obtain ⟨-, hs, -⟩ := aa.1 done
      rw [hs]
      rcases openedState with e | f
      · exact Or.inl e
      · exact Or.inr (Or.inl f)
    | true =>
      rcases openedState with established | waiting
      · obtain ⟨-, hs, -⟩ := (aa.2 done).2.2.2 (by rw [established]; nofun)
          (by rw [established]; nofun) (by rw [established]; nofun)
        rw [hs]; exact Or.inl established
      · obtain ⟨-, hs, -⟩ := (aa.2 done).1 waiting
        rw [hs]; exact Or.inr (Or.inr rfl)
  have k2recv : c2.recv = c.recv := by rw [sameNext]; exact hrecv2
  have cms2 : ColdMaskSound c2 := by rw [sameNext]; exact afterAck.1
  -- The receive tail, with or without <FIN>, keeps the congestion and cold send state
  -- (`open_tail_frame`: it changes only `TailFrame`'s fields).
  obtain ⟨-, c3, c4, c5, c6, hc3, hc4a, hc4b, hc5a, hc5b, -, -, -, -, -, -, frame, -, -, -, -, -, hfinal⟩ :=
    TcpLayerTopHandshakeSynRecvGoTail.open_tail_frame (bufLaw laws) (runsLaw laws)
      hlo recvLimit hwnd recvRing hruns hroom nxtEdge
      edge hnot hseg hrst hsyn hack hverd hrfin hnoKept hbytes hgo hrun h2 k2recv (fun _ => cms2)
  have keep := TcpLayerTopHandshakeSynRecvGoTail.tailKeep_of_tailFrame frame
  have e_final : c'.congestion = c6.congestion ∧ c'.send_cold = c6.send_cold ∧
      c'.cc.cubic = c6.cc.cubic := by
    rcases hfinal with ⟨_, _, _, h⟩ | ⟨_, h⟩ <;> rw [h] <;> exact ⟨rfl, rfl, rfl⟩
  obtain ⟨hc5s, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any (c2 := c2)
      (by rw [k2recv]; exact recvLimit) hc3 hc4a hc4b hc5a hc5b
  have e_cong : c'.congestion = c2.congestion := by
    rw [e_final.1, keep.cong, hc5s]
  have e_prev : c'.send_cold.prev_loss_end = c2.send_cold.prev_loss_end := by
    rw [e_final.2.1, keep.cold, hc5s]
  have epoch : c'.cc.cubic = c2.cc.cubic := by
    rw [e_final.2.2, show c6.cc.cubic = c5.cc.cubic from by
      unfold TcpLayerTopCloseArriveFinTake.TailFrame at frame
      rw [frame], hc5s]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e_cong]; exact n2mss
  · rw [e_cong]; exact n2dup
  · rw [e_cong]; exact n2rec
  · rw [e_prev, hprev]; exact n2prev
  · rw [e_cong]; exact (n2cwnd (Or.inl hack1)).1
  · rw [epoch]
    exact (n2cwnd (Or.inl hack1)).2
  · rw [e_cong]; exact n2recover
  · rw [e_cong]; exact n2none
  · rw [e_cong]; exact n2ss

#print axioms synRecv_go_cong_native

end TcpLayerTopHandshakeSynRecvGoCong
