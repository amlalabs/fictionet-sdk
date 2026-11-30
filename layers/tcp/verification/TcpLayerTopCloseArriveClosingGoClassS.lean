import TcpLayerTopCloseArriveClosingGoClasses
import TcpLayerTopEceCutReaction
import TcpLayerTopHandshakeSynRecvGoReact

/-! # Class S of `CloseGoInputs` (`TcpLayerTopCloseArriveClosingGoClassS`)

SND.UNA = ISS on a row past the ACK check: a CLOSE in SYN-RECEIVED, then the peer's FIN
acknowledging only ISS (RFC 9293 section 3.10.7.4), so the row is CLOSING
(`RowsInv.syn_una_iss_sync`: SND.UNA = ISS only in SYN-SENT, SYN-RECEIVED, FIN-WAIT-1 and
CLOSING). Our SYN and FIN are all that was sent (`RowReads.closing_no_text`), so SND.MAX is at
most ISS + 2 and our FIN sits at ISS + 1.

* An ACK of our SYN (SEG.ACK > SND.UNA): the old log is not established, so the processed row
  writes the first congestion record (`synRecv_adv_reaction_none`, `synRecv_go_cong_sync`), at
  most the old window (the ACK covers no text: `accept_ack_opened_cong`), and `cwndReduced`
  after it exactly on a `handle_ece` cut (RFC 3168 section 6.1.2,
  `TcpLayerTopEceCutReaction.adv_reaction_ece_cut`).
* An ACK of nothing new (SEG.ACK ≤ SND.UNA): no duplicate is counted at SND.UNA = ISS
  (`fw1_iss_dup_cong`), the log stays unestablished, so no congestion record is written and
  `cong_sync` holds vacuously; a cut is answered by `cwndReduced` alone
  (`same_ack_ecn_sync_open`); a cut at one SMSS is excluded by `RowReads.iss_guard`.

The processed row's `ProcRowOk` is `out_of_parts_iss`, `out_of_parts` at SND.UNA = ISS.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralOpenBranch
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk burstEs advRest)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf)
open TcpLayerTopDataGeneralGoSameAckFields (eceCut)
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)
open TcpLayerTopDataGeneralGoSameAckCong (ColdKeep)

open TcpLayerTopCloseArriveClosingGoClasses

set_option autoImplicit false

namespace TcpLayerTopCloseArriveClosingGoClassS

section Native

variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- **The ACK of our SYN on the CLOSING row a CLOSE in SYN-RECEIVED left** (SND.UNA = ISS,
SND.MAX ≤ ISS + 2): `arrive_ack_with` runs `ack_of_syn` and then `accept_ack`, which takes no
SACK entry, counts no duplicate, leaves no fast recovery and no previous loss window, and, since
the ACK covers no text (SEG.ACK ≤ ISS + 1, or our FIN at most at ISS + 1), does not grow cwnd
(RFC 5681 section 3.1) nor start a CUBIC epoch (`accept_ack_opened_cong`). -/
theorem closing_iss_ack_cong (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn Bf Rn} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {ack pos : U64} {st : arrive.Step}
    (hgo : arrive.Conn.arrive_ack_with bR bM eR eM c sg sack sack_len = ok (st, c2))
    (hst : c.state = .Closing) (hui : c.send.una = c.send.iss)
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
    (hadv : c.send.una.val < ack.val)
    (hcover : ack.val ≤ c.send.iss.val + 1 ∨
      ∃ at' : U64, c.send.fin = .Sent at' ∧ at'.val ≤ c.send.iss.val + 1) :
    c2.congestion.mss = c.congestion.mss ∧ c2.congestion.duplicate_acks = 0#u64 ∧
      c2.congestion.recovery ≠ .Fast ∧ c2.send_cold.prev_loss_end = 0#u64 ∧
      c2.congestion.cwnd.val ≤ c.congestion.cwnd.val ∧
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
    rw [show c.incarnation.state = .Closing from hst] at e
    cases e
  obtain ⟨-, initial⟩ := TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec
    bR bM eR eM c sg sack sack_len ack low hlift lowRun inside hns
  obtain ⟨wnd, hwnd, -⟩ :=
    TcpLayerTopCloseArriveAckOfSynSpec.window_shift_spec sg.window c.agreed.send_shift hsh
  obtain ⟨cm, -, -, hcms1, hrun⟩ := initial ⟨hui, hadv⟩ wnd pos hpos hwnd
  rw [hrun] at hgo
  have h := TcpLayerTopHandshakeSynRecvGoCong.accept_ack_opened_cong lwB lwE hgo hsacked
    (show c.send.una.val < seq.LIMIT.val by omega) hwfc (Or.inr (Or.inr hst)) hcms1 hring hiss_lo
    (show c.send.iss.val < seq.LIMIT.val by omega) (show c.send.iss.val ≤ c.send.una.val by omega)
    (show c.send.max.val ≤ seq.LIMIT.val by omega) hvalid hbound hflight hadv hin2
    (show c.send.max.val ≤ ack.val + 1 by omega) hnf hprev
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, (h.2.2.2.2.1 hcover).1, (h.2.2.2.2.1 hcover).2⟩

#print axioms closing_iss_ack_cong

end Native

section Classes

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}
  {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
  {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
  {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
  {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
  {ack : U64} {tv : U32}

set_option hygiene false in
local notation "CTX" => Ctx mem laws config key s s' cs l h now at_ c c2 c' init inc rs net bts arv
  m sg bytes netR decoded sack sack_len ce ack tv

set_option hygiene false in
local notation "OUT" => Out mem laws config key s' l at_ c c' inc net bts arv m sg ack tv

set_option hygiene false in
local notation "X" => xOf c bts arv sg ack tv

set_option hygiene false in
local notation "NM" => slotRecordId at_ c

/-- A class S row is CLOSING (`RowsInv.syn_una_iss_sync`). -/
theorem classS_closing (H : CTX) (hS : ClassS c c2 sg ack) : c.state = .Closing := by
  have hft : HasFourTuple c.state := by rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> trivial
  rcases (H.rows.syn_una_iss_sync at_ c H.slot hft).2 hS with h0 | h0 | h0 | h0 <;>
    rcases H.st with h1 | h1 | h1 <;> first | exact h0 | (rw [h1] at h0; cases h0)

/-- The row facts of class S: the congestion state of SYN-RECEIVED (`RowReads.fw1_syn_cong`),
SND.MAX past ISS and at most ISS + 2 (no text queued, `RowReads.closing_no_text`), and our FIN,
if sent, at most at ISS + 1. -/
theorem classS_rows (H : CTX) (hS : ClassS c c2 sg ack) :
    TcpLayerTopRowReads.SynUnackedCong c ∧
    (synLost inc.proto = true → c.congestion.cwnd.val ≤ c.congestion.mss.val) ∧
    c.send.iss.val < c.send.max.val ∧ c.send.max.val ≤ c.send.iss.val + 2 ∧
    (∀ at' : U64, c.send.fin = .Sent at' → at'.val ≤ c.send.iss.val + 1) := by
  have hcl := classS_closing H hS
  have hft : HasFourTuple c.state := by rw [hcl]; trivial
  obtain ⟨hcong, hlost⟩ := H.recs.2.1.fw1_syn_cong (Or.inr hcl) hS
  have hlast : (cs (slotRecordId at_ c)).getLast? = some inc := by rw [H.cs_nm]; simp
  have hst6 : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := by simp [hcl]
  have hiss_max := TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot H.rows H.reads H.slot hst6
    hlast H.match0
  have hmax2 := TcpLayerTopHandshakeSynRecvGoCong.iss_max_le_of_no_text H.rows H.slot hft
    (H.recs.2.1.closing_no_text hcl hS) hS
  refine ⟨hcong, fun hl => hlost (Or.inl hl), hiss_max, hmax2, fun at' hs => ?_⟩
  have := (TcpLayerTopDataGeneralGoTakesText.close_fin_flight H.reads H.rows H.slot H.cs_nm
    H.match0 (Or.inl hcl) at' hs).2
  omega

/-- Every ACK up to SND.MAX covers no text on a class S row: it is at most ISS + 1, or our FIN
is sent at most at ISS + 1 (with no text queued SND.MAX is ISS + 1 until the FIN goes). -/
theorem classS_ack_cover (H : CTX) (hS : ClassS c c2 sg ack) (a : Nat)
    (ha : a ≤ c.send.max.val) :
    a ≤ c.send.iss.val + 1 ∨
      ∃ at' : U64, c.send.fin = .Sent at' ∧ at'.val ≤ c.send.iss.val + 1 := by
  have hcl := classS_closing H hS
  have hft : HasFourTuple c.state := by rw [hcl]; trivial
  obtain ⟨-, -, -, -, hfin1⟩ := classS_rows H hS
  have hlen := H.recs.2.1.closing_no_text hcl hS
  have hmb := H.rows.send_max_le_buf at_ c H.slot hft
  have hlenv : c.send_buffer.len.val = 0 := by
    have h0 := congrArg UScalar.val hlen
    have hz : (0#usize : Usize).val = 0 := rfl
    omega
  have huiv : c.send.una.val = c.send.iss.val := congrArg UScalar.val hS
  unfold textStart at hmb
  cases hf : c.send.fin with
  | Sent at' => exact Or.inr ⟨at', rfl, hfin1 at' hf⟩
  | None =>
    left
    simp only [hf] at hmb
    omega
  | Queued =>
    left
    simp only [hf] at hmb
    omega

/-- **The ACK check on a class S row**: the ACK lies in the acceptable range; the check keeps
SMSS and the previous loss window, leaves no fast recovery, does not grow cwnd and starts no
CUBIC epoch; an advancing one counts no duplicate and keeps `recover` (`closing_iss_ack_cong`,
`AckSackStage.advancing_recovery`), one of nothing new keeps the recovery state
(`fw1_iss_dup_cong`). -/
theorem classS_stage (H : CTX) (hS : ClassS c c2 sg ack) :
    c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val ∧
    c2.congestion.mss = c.congestion.mss ∧ c2.congestion.recovery ≠ .Fast ∧
    c2.congestion.cwnd.val ≤ c.congestion.cwnd.val ∧
    c2.send_cold.prev_loss_end = c.send_cold.prev_loss_end ∧
    (c2.cc.cubic.epoch_active = true → c.cc.cubic.epoch_active = true) ∧
    (c.send.una.val < ack.val → c2.congestion.duplicate_acks = 0#u64 ∧
      c2.congestion.recover = c.congestion.recover) ∧
    (¬ c.send.una.val < ack.val → c2.congestion.recovery = c.congestion.recovery) := by
  have hcl := classS_closing H hS
  obtain ⟨hcong0, -, -, hmax2, -⟩ := classS_rows H hS
  have hfl : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := H.env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨a0, st0, r0, hs0, hl0, ho0, -, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len H.env.state H.env.cold H.env.send_buf
      H.env.sacked H.env.iss_lo
      (by have := H.env.iss_le_una; have := H.env.una_le_max; have := H.env.max_lim; omega)
      H.env.iss_le_una H.env.una_le_max (le_of_lt H.env.max_lim)
      (by have := H.env.una_le_max; have := H.env.max_lim; omega) H.env.next_lim H.env.send_shift
      H.env.cong H.env.rtt_valid H.env.rtt_bounded hfl
  rw [H.go] at hs0
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hs0)
  rw [H.lift] at hl0
  have ha0 : a0 = ack := (TcpLayerArrive.ok_inj hl0).symm
  subst ha0
  have hrng : c.send.una.val - c.send.max_window.val ≤ a0.val ∧ a0.val ≤ c.send.max.val := by
    by_contra hn; cases (ho0 (by omega)).1
  have hlt62 : c.recv.next.val < 2 ^ 62 := by
    rw [← show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide]
    exact H.env.next_lim
  obtain ⟨pos, hpos, -⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq hlt62)
  by_cases hadv : c.send.una.val < a0.val
  · obtain ⟨n_mss, n_dup, n_nf, n_prev, n_cwnd, n_ep⟩ :=
      closing_iss_ack_cong (bufLaw laws) (runsLaw laws) H.go hcl hS H.env.sacked H.env.send_buf
        H.env.cong H.env.iss_lo H.env.max_lim H.env.send_shift H.env.rtt_valid H.env.rtt_bounded
        hfl hcong0.not_fast hcong0.prev_loss_zero hmax2 H.lift hpos hrng.1 hrng.2 hadv
        (classS_ack_cover H hS a0.val hrng.2)
    obtain ⟨_step, c3, r, hrun3, -, stage, -, -, -, -, hcr, -⟩ :=
      TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sack_stage_spec _ _ _ _
        (bufLaw laws) (runsLaw laws) c sg sack sack_len a0 H.lift hrng H.env.state H.env.cold
        H.env.send_buf H.env.sacked H.env.iss_lo
        (by have := H.env.iss_le_una; have := H.env.una_le_max; have := H.env.max_lim; omega)
        H.env.iss_le_una H.env.una_le_max (le_of_lt H.env.max_lim)
        (by have := H.env.una_le_max; have := H.env.max_lim; omega) H.env.next_lim H.env.send_shift
        H.env.cong H.env.rtt_valid H.env.rtt_bounded hfl
    rw [H.go] at hrun3
    obtain ⟨-, hc3⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun3)
    subst hc3
    have hrecover : c2.congestion.recover = c.congestion.recover := by
      rcases TcpLayerTopCloseArriveAckSyncSpec.AckSackStage.advancing_recovery _ _ _ _ stage hadv
        with h0 | ⟨-, -, hfast, -⟩
      · rw [hcr]; exact h0
      · rw [← hcr] at hfast; exact absurd hfast n_nf
    exact ⟨hrng.1, hrng.2, n_mss, n_nf, n_cwnd, by rw [n_prev, hcong0.prev_loss_zero], n_ep,
      fun _ => ⟨n_dup, hrecover⟩, fun h0 => absurd hadv h0⟩
  · obtain ⟨d_mss, d_rec, d_cwnd, d_prev, -, -, d_ep⟩ :=
      TcpLayerTopHandshakeSynRecvGoCong.fw1_iss_dup_cong (runsLaw laws) H.go (Or.inr hcl) hS
        H.env.sacked H.env.cong H.env.max_lim H.env.una_le_max hmax2 H.lift hrng.1
        (Nat.le_of_not_lt hadv)
    exact ⟨hrng.1, hrng.2, d_mss, by rw [d_rec]; exact hcong0.not_fast, d_cwnd, d_prev, d_ep,
      fun h0 => absurd h0 hadv, fun _ => d_rec⟩

/-- No CUBIC epoch on a processed class S row outside TIME-WAIT: the old row has none (its log
is not established, `RowMatchesInc.cubic_sync`), the ACK check starts none (`classS_stage`) and
the receive tail keeps the CUBIC state (`close_tail_any`). -/
theorem classS_epoch (H : CTX) (hS : ClassS c c2 sg ack) :
    c'.state ≠ .TimeWait → c'.cc.cubic.epoch_active = false := by
  intro _
  have hcl := classS_closing H hS
  have hft : HasFourTuple c.state := by rw [hcl]; trivial
  have hntw : c.state ≠ .TimeWait := by rw [hcl]; intro h0; cases h0
  have huiv : c.send.una.val = c.send.iss.val := congrArg UScalar.val hS
  have hold : c.cc.cubic.epoch_active = false := by
    cases hep : c.cc.cubic.epoch_active
    · rfl
    · have sync := H.match0.cubic_sync hft hntw hep
      have := sync.2.2.2.1
      omega
  obtain ⟨-, -, -, -, -, -, h2, -⟩ := classS_stage H hS
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hshape, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any (bufLaw laws) (runsLaw laws) H.env H.st
      (ctx_recv_fin H) hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run
  have hcc : c'.cc = c2.cc := by rw [hshape]
  cases hep' : c'.cc.cubic.epoch_active
  · rfl
  · rw [hcc] at hep'
    rw [h2 hep'] at hold
    cases hold

theorem karn_iss (H : CTX) (hui : c.send.una = c.send.iss) :
    ∀ ack0 : U64, seq.lift_seq c.send.una sg.ack = ok ack0 → c.send.una.val < ack0.val →
      c'.agreed.stamps = .Off → c'.karn.active = false → c.karn.active = true →
      c.karn.seq.val ≤ ack0.val := by
  intro ack0 hl0 hadv off cleared wasActive
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hcwfin : c.state = .CloseWait → ∀ at' : U64, c.send.fin ≠ .Sent at' := by
    exact ctx_cw_fin H
  have hst3 : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := H.st
  obtain ⟨ack1, r, hl1, hack_le, -, -, -, -, -, -, hagreed, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTiming.close_go_stage (bufLaw laws) (runsLaw laws) H.env
      hst3 (ctx_recv_fin H) hcwfin hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run
  rw [hl0] at hl1
  obtain rfl := TcpLayerArrive.ok_inj hl1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hshape, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any (bufLaw laws) (runsLaw laws) H.env hst3
      (ctx_recv_fin H) hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run
  have hkarn : c'.karn = c2.karn := by rw [hshape]
  have offBefore : c.agreed.stamps = .Off := by rw [← hagreed]; exact off
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := H.env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  have hst6 : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := by
    rcases H.st with h0 | h0 | h0 <;> simp [h0]
  have hlt62 : c.recv.next.val < 2 ^ 62 := by
    rw [← show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide]
    exact H.env.next_lim
  obtain ⟨pos, hpos, -⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq hlt62)
  have kept := TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_karn_kept_syn _ _ _ _
    (bufLaw laws) (runsLaw laws) c sg sack sack_len ack0 pos H.env.send_buf H.env.sacked
    H.env.iss_lo
    (by have := H.env.iss_le_una; have := H.env.una_le_max; have := H.env.max_lim; omega)
    H.env.iss_le_una H.env.una_le_max (le_of_lt H.env.max_lim)
    (by have := H.env.una_le_max; have := H.env.max_lim; omega) H.env.next_lim H.env.send_shift
    H.env.cong H.env.rtt_valid H.env.rtt_bounded hflight c2 hst6 hui hadv hack_le hl0 hpos H.go
  by_contra covered
  have active := kept offBefore wasActive (Nat.lt_of_not_le covered)
  rw [← hkarn, cleared] at active
  cases active

theorem adv_tail_iss (H : CTX) (hui : c.send.una = c.send.iss)
    (hadv : c.send.una.val < ack.val) :
    c'.congestion = c2.congestion ∧
      (sndState inc.agreed (inc.proto ++ [.received X])).una = UInt32.ofNat ack.val ∧
      ack.val ≤ c.send.max.val ∧ c'.ends = c2.ends ∧
      c'.has_rx_ack_window = c2.has_rx_ack_window ∧
      c'.last_rx_ack_window = c2.last_rx_ack_window ∧ c'.send = c2.send ∧
      c'.agreed = c2.agreed ∧ ColdKeep c2 c' ∧
      (sndState inc.agreed (inc.proto ++ [.received X])).synAcked = true ∧
      c'.send.una = ack ∧ c'.send.max = c.send.max ∧ c'.send.iss = c.send.iss ∧
      c'.agreed = c.agreed ∧ c'.ends = c.ends ∧ c'.has_rx_ack_window = true ∧
      c'.last_rx_ack_window = sg.window ∧ c'.send_cold = c2.send_cold := by
  have hlast : (cs (slotRecordId at_ c)).getLast? = some inc := by rw [H.cs_nm]; simp
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hst3 : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := H.st
  have hrfin := ctx_recv_fin H
  have hverd := ctx_verd H
  -- the receive tail keeps the ACK check's row's state, send side and congestion state
  obtain ⟨-, hst2, hst', -, -, -, -, -, hsend', hagr', -, -, -, -, -, -, -, hshape, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any (bufLaw laws) (runsLaw laws) H.env hst3
      hrfin hseg H.rst H.syn H.ackf hverd H.go H.run
  have hkeep : c'.congestion = c2.congestion := by rw [hshape]
  -- the ACK check's send side
  have hfl : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := H.env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨a0, st0, r0, hs0, hl0, ho0, hi0, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len H.env.state H.env.cold H.env.send_buf
      H.env.sacked H.env.iss_lo
      (by have := H.env.iss_le_una; have := H.env.una_le_max; have := H.env.max_lim; omega)
      H.env.iss_le_una H.env.una_le_max (le_of_lt H.env.max_lim)
      (by have := H.env.una_le_max; have := H.env.max_lim; omega) H.env.next_lim H.env.send_shift
      H.env.cong H.env.rtt_valid H.env.rtt_bounded hfl
  rw [H.go] at hs0
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hs0)
  rw [H.lift] at hl0
  obtain rfl := TcpLayerArrive.ok_inj hl0
  have hrng : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn; cases (ho0 (by omega)).1
  have iss2 : c2.send.iss = c.send.iss := (hi0 hrng).2.2.2.2.2.2.2.2.2.1
  have una2 : c2.send.una = (if c.send.una.val < ack.val then ack else c.send.una) :=
    (hi0 hrng).2.2.2.2.2.2.2.2.2.2.1
  have max2 : c2.send.max = c.send.max := (hi0 hrng).2.2.2.2.2.2.2.2.2.2.2.1
  have hc'una : c'.send.una = ack := by rw [hsend', una2]; simp [hadv]
  have hc'im : c'.send.iss.val < c'.send.max.val := by
    rw [hsend', iss2, max2]
    exact TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot H.rows H.reads H.slot
      (by rcases H.st with h0 | h0 | h0 <;> simp [h0]) hlast H.match0
  have hft' : HasFourTuple c'.state := by
    rw [hst']; rcases hst2 with h0 | h0 | h0 | h0 <;> rw [h0] <;> trivial
  -- the receive acknowledges new data
  have hshift := TcpLayerTopCloseArriveClosingGoRest.close_shift H.reads hlast H.match0 hst3
    H.recs.2.1.shift_off
  have hft : HasFourTuple c.state := by rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hiss_max0 : c.send.iss.val < c.send.max.val := by rw [← iss2, ← max2, ← hsend']; exact hc'im
  have hsnd := TcpLayerTopCloseArriveClosingGoMatch.go_snd_sync_syn (bufLaw laws) (runsLaw laws)
    (l' := l) (nm' := NM) (m := m) (x := X) (es := []) H.env H.match0 hft hui hiss_max0 hshift hseg
    H.syn H.ackf rfl rfl H.go hsend' (fun _ h0 => nomatch h0) (by rw [hc'una]; exact hadv)
  dsimp only [Fld.holds] at hsnd
  have hunaq : (sndState inc.agreed (inc.proto ++ [.received X])).una = UInt32.ofNat ack.val := by
    have h1 := (hsnd hft' hc'im).2.1
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc inc X m [],
      show proj ([] : List (Entry Msg)) = [] from rfl, List.append_nil, hc'una] at h1
    exact h1
  have hsaq : (sndState inc.agreed (inc.proto ++ [.received X])).synAcked = true := by
    have h1 := (hsnd hft' hc'im).2.2.2.1
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc inc X m [],
      show proj ([] : List (Entry Msg)) = [] from rfl, List.append_nil, hc'una, hsend', iss2] at h1
    have h2 : (sndState inc.agreed (inc.proto ++ [.received X])).synAcked =
        decide (c.send.iss.val < ack.val) := h1
    rw [h2]
    exact decide_eq_true (by have := congrArg UScalar.val hui; omega)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ends2, agr2,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, has2, last2, -⟩ := hi0 hrng
  exact ⟨hkeep, hunaq, hrng.2, by rw [hshape], by rw [hshape], by rw [hshape], hsend', hagr',
    ColdKeep.of_eq (by rw [hshape]), hsaq, hc'una, by rw [hsend', max2], by rw [hsend', iss2],
    hagr'.trans agr2, (show c'.ends = c2.ends by rw [hshape]).trans ends2,
    (show c'.has_rx_ack_window = c2.has_rx_ack_window by rw [hshape]).trans has2,
    (show c'.last_rx_ack_window = c2.last_rx_ack_window by rw [hshape]).trans last2,
    by rw [hshape]⟩


theorem out_of_parts_iss (H : CTX) (hui : c.send.una = c.send.iss)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hepoch : c'.state ≠ .TimeWait → c'.cc.cubic.epoch_active = false)
    (hretx : RetxArmed c' s'.clock)
    (optCong : Option CongestionVars) (emit : Bool) (rr : List (Entry Msg))
    (hrs : ∀ e ∈ rr, Reaction e ∧ e.time = c.now.val)
    (hrs_rtt : ∀ e ∈ rr, e.isRtt = false)
    (hsingle : ((burstEs (X).t (rttOf c sg.stamps ack tv) none optCong emit ++ rr).filter
      Entry.isCongestion).length ≤ 1)
    (hstep : ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received X m ::
        burstEs c.now.val (rttOf c sg.stamps ack tv) none optCong emit) rr)
    (hreact : AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed
      (entries inc.log) X m (rttOf c sg.stamps ack tv) none optCong emit)
    (hcong : Fld.cong_sync.holds (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf c sg.stamps ack tv) optCong emit rr) NM c'
      (incOf inc X m (rttOf c sg.stamps ack tv) optCong emit rr))
    (hecn : Fld.rto_sync.holds (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf c sg.stamps ack tv) optCong emit rr) NM c'
      (incOf inc X m (rttOf c sg.stamps ack tv) optCong emit rr) →
      Fld.ecn_sync.holds (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf c sg.stamps ack tv) optCong emit rr) NM c'
      (incOf inc X m (rttOf c sg.stamps ack tv) optCong emit rr)) :
    OUT (rttOf c sg.stamps ack tv) optCong emit rr := by
  have hRows := H.rows
  have hlast : (cs (slotRecordId at_ c)).getLast? = some inc := by rw [H.cs_nm]; simp
  have hmem : inc ∈ cs (slotRecordId at_ c) := List.mem_of_getLast? hlast
  have hrec := H.recs.1
  have hreads := H.recs.2.1
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hst3 : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := H.st
  have hst6 : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := by
    rcases H.st with h0 | h0 | h0 <;> simp [h0]
  have hft : HasFourTuple c.state := by rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hnss : c.state ≠ .SynSent := by
    rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hrfin := ctx_recv_fin H
  have hverd := ctx_verd H
  -- the old row's facts
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hle_rcv, -, -, -, -, -, -, o_rhi, -⟩ :=
    (hRows.slot_wf at_ c H.slot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  have hiss_max := TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot hRows H.reads H.slot hst6
    hlast H.match0
  obtain ⟨_, -, -, htr⟩ := (H.reads.1 (slotRecordId at_ c) H.match0.in_names).2.2.2.2.2.2.2.2 inc
    hmem
  have hshift := TcpLayerTopCloseArriveClosingGoRest.close_shift H.reads hlast H.match0 hst3
    hreads.shift_off
  have hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val ∧ at'.val + 1 = c.send.max.val := by
    rcases H.st with h0 | h0 | h0
    · exact fun at' hs => absurd hs (ctx_cw_fin H h0 at')
    · exact TcpLayerTopDataGeneralGoTakesText.close_fin_flight H.reads hRows H.slot H.cs_nm H.match0
        (Or.inl h0)
    · exact TcpLayerTopDataGeneralGoTakesText.close_fin_flight H.reads hRows H.slot H.cs_nm H.match0
        (Or.inr (Or.inl h0))
  -- no out-of-order position is queued after the peer's FIN
  obtain ⟨rs1, hrs1, -, hrfd, -⟩ := H.match0.rcv_sync hft hnss
  rw [H.env.rcv] at hrs1
  obtain rfl := Option.some.inj hrs1
  have hq0 : rs.queued = [] :=
    TcpLayerTopCloseArriveTwSpec.receiveState_queued_empty_of_finDone
      htr.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2 H.env.rcv (hrfd.trans hrfin)
  -- the clocks and the ECN hold
  have hs_le : s.clock.val ≤ s'.clock.val := by
    rw [H.clk, H.rel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
  have hnow' : c.now.val ≤ s'.clock.val := by rw [H.now_eq, H.clk]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, t_rhi, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTimers.close_go_timer_clauses hRows H.nb H.slot H.cs_nm H.match0
      H.env hst3 hrfin hseg H.rst H.syn H.ackf hverd H.go H.run hs_le
  have hecn_hold_clock : EcnHoldClock c' s'.clock :=
    TcpLayerTopCloseArriveClosingGoTiming.close_go_ecn_hold_clock (bufLaw laws) (runsLaw laws) H.env
      hst3 hrfin hseg H.rst H.syn H.ackf hverd H.go H.run
      (H.rel.clock_inv.row_ecn_hold_clock at_ c H.slot) o_rhi t_rhi hs_le hnow'
  -- the reaction's entries and the call log after `l`
  have hes0 : ∀ e ∈ burstEs (X).t (rttOf c sg.stamps ack tv) none optCong emit ++ rr, ReactEntry e :=
    TcpLayerTopCloseArrivePeerFinResidual.burstEs_react hrs
  have hes2 : ∀ e ∈ es2Of (X).t optCong emit rr, ReactEntry e := by
    rw [es2Of_eq]; exact TcpLayerTopCloseArrivePeerFinResidual.burstEs_react hrs
  have hes1 : ∀ e ∈ TcpLayerTopDataProcBurst.optEntry (rttOf c sg.stamps ack tv) (Entry.rtt (X).t) ++
      es2Of (X).t optCong emit rr, ReactEntry e := by
    rw [← burstEs_split]; exact hes0
  have hrest_log : toHostLog (advRest NM (X).t (rttOf c sg.stamps ack tv) none optCong emit rr) =
      (burstEs (X).t (rttOf c sg.stamps ack tv) none optCong emit ++ rr).map
        fun e => HostEv.conn NM (TcpLayerTopDataGeneralGoReads.reactTag e) :=
    TcpLayerTopDataGeneralGoAdvReact.toHostLog_advRest NM (X).t (rttOf c sg.stamps ack tv) none
      optCong emit rr
  have hr_names : ∀ n ∈ names (toHostLog (procEv NM inc.pair X m ::
      advRest NM (X).t (rttOf c sg.stamps ack tv) none optCong emit rr)), n = NM := by
    intro n hn
    simp only [toHostLog, procEv, names, List.mem_cons] at hn
    rcases hn with hn | hn
    · exact hn
    · rw [hrest_log] at hn
      exact TcpLayerTopDataGeneralGoAdvRow.names_react _ _ _ hn
  -- the host reads the record's new log with no endpoint obligation pending
  have hrq : ReceiveQueueOk inc.agreed inc.proto X := by
    unfold ReceiveQueueOk
    split
    · rfl
    · intro y hy; cases hy
  obtain ⟨hsamp, -⟩ := TcpLayerTopDataGeneralGoRttInputs.open_rtt_inputs (config := config)
    (key := key) hRows H.slot H.match0 H.env hseg H.rst H.syn H.ackf H.net_eq H.dst H.src H.go
    H.lift H.tsval
  have hrecvx : RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto X :=
    TcpLayerTopDataGeneralGoTextRecv.recvOk_go config.receive_bytes key net H.env c.now.val bts arv
      H.recv rfl H.disc H.v2 H.rst H.syn H.ackf (arv.ce && rxInWin c arv.segment)
      (fun h0 => by simp only [Bool.and_eq_true] at h0; exact h0.1)
      (fun h0 hacc _ => by simp [h0, rxInWin_of_accept hacc])
      (fun h0 => (H.match0.ecn_sync hft).2.2.1 h0 H.env.peer_syn) [] (sampOf c sg.stamps ack tv)
      (H.act _ _ _) hrq (hsamp bts (arv.ce && rxInWin c arv.segment && ecnOn c) [])
  have hnpo := TcpLayerTopCloseArriveClosingGoReplies.close_go_no_pending_obl (m := m) H.rel H.reads
    hRows H.slot hst3 hrfin H.cs_nm H.match0 H.env H.now_eq H.net_eq H.loc H.dst H.src
    (fun h => by simp [H.ret] at h) H.syn
    H.ingress (arv.ce && rxInWin c arv.segment && ecnOn c) [] (sampOf c sg.stamps ack tv) hrecvx
    hreads.shift_off (rttOf c sg.stamps ack tv) optCong emit hreact rr hrs hstep
    (logOf l NM inc X m (rttOf c sg.stamps ack tv) optCong emit rr) NM c'
  -- the timing fields
  have htime : ∀ e ∈ entries inc.log, e.time ≤ c.now.val := by
    have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
      intro ev hev te hte
      have h1 := H.rel.clock_inv.host_time_le ev hev te hte
      have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
        rw [H.rel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
      rw [H.now_eq]; omega
    exact TcpLayerTopRecoverable.entries_time_le_of_hostReads H.reads htimeH H.match0.in_names inc
      hmem
  have w_rtt_native : ∀ ack0 : U64, seq.lift_seq c.send.una sg.ack = ok ack0 →
      c.send.una.val < ack0.val → ∀ tv0 : U32, conn.Conn.tx_tsval
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c =
          ok tv0 →
      rttOf c sg.stamps ack tv =
        (TcpLayerTopCloseArriveAckSpec.ackRttSample c sg.stamps ack0 tv0).map
          fun sample => sample.acknowledged_at.val - sample.sent_at.val := by
    intro ack0 hl0 hadv0
    rw [H.lift] at hl0
    obtain rfl := TcpLayerArrive.ok_inj hl0
    exact TcpLayerTopDataGeneralGoRttInputs.w_rtt_native_of hadv0 H.tsval
  have w_rtt_stay : ∀ ack0 : U64, seq.lift_seq c.send.una sg.ack = ok ack0 →
      ¬ c.send.una.val < ack0.val → rttOf c sg.stamps ack tv = none := by
    intro ack0 hl0 hadv0
    rw [H.lift] at hl0
    obtain rfl := TcpLayerArrive.ok_inj hl0
    unfold TcpLayerTopDataGeneralGoRttInputs.rttOf
    simp [hadv0]
  have hcfg := (TcpLayerTopTimersTickCloseRow.tick_premises
    (TcpLayerTopTimersTickSlot.slotInv_of_invs H.rel.clock_inv H.rel.host_queue hRows H.nb H.due
      H.slot) hft).2.2.2.2.1
  have hsnd : Fld.snd_sync.holds (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf c sg.stamps ack tv) optCong emit rr) NM c'
      (procInc inc (Entry.received X m ::
        (TcpLayerTopDataProcBurst.optEntry (rttOf c sg.stamps ack tv) (Entry.rtt (X).t) ++
          es2Of (X).t optCong emit rr))) := by
    obtain ⟨ack1, _r, hl1, -, s_una, -⟩ :=
      TcpLayerTopCloseArriveClosingGoTiming.close_go_stage (bufLaw laws) (runsLaw laws) H.env hst3
        hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match H.match0 hrfin) hseg
        H.rst H.syn H.ackf hverd H.go H.run
    rw [H.lift] at hl1
    obtain rfl := TcpLayerArrive.ok_inj hl1
    by_cases hadv : c.send.una.val < ack.val
    · obtain ⟨-, -, -, -, -, -, -, -, hsend', -⟩ :=
        TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any (bufLaw laws) (runsLaw laws) H.env
          hst3 hrfin hseg H.rst H.syn H.ackf hverd H.go H.run
      exact TcpLayerTopCloseArriveClosingGoMatch.go_snd_sync_syn (bufLaw laws) (runsLaw laws)
        (l' := logOf l NM inc X m (rttOf c sg.stamps ack tv) optCong emit rr) (nm' := NM) (m := m)
        (x := X) H.env H.match0 hft hui hiss_max hshift hseg H.syn H.ackf rfl rfl H.go hsend' hes1
        (by rw [s_una]; simp [hadv])
    · exact TcpLayerTopCloseArriveClosingGoFields.close_go_snd_sync (bufLaw laws) (runsLaw laws)
        (l' := logOf l NM inc X m (rttOf c sg.stamps ack tv) optCong emit rr) (nm' := NM) (m := m)
        (x := X) H.env H.match0 hst3 hrfin (Or.inr (by rw [s_una]; simp [hadv])) hshift hseg H.rst
        H.syn H.ackf hverd rfl rfl H.go H.run hes1
  obtain ⟨t_ts, t_rto, t_ls, t_rt, t_rs, t_karn, t_est⟩ :=
    TcpLayerTopCloseArriveClosingGoTiming.close_go_timing_fields (bufLaw laws) (runsLaw laws)
      (l' := logOf l NM inc X m (rttOf c sg.stamps ack tv) optCong emit rr) (nm' := NM) (m := m)
      (x := X) (t := (X).t) (es2 := es2Of (X).t optCong emit rr) H.env H.match0 hst3 hrfin hle_rcv
      hseg H.rst H.syn H.ackf hverd rfl H.go H.run hiss_max htr.1 hes2
      (es2Of_nortt (X).t optCong emit hrs_rtt)
      hfin_flight htime w_rtt_native w_rtt_stay (karn_iss H hui) hcfg
      (hrec.rto_est_sync hft) hsnd
      (by intro _ _ _ hiu'; rw [hui] at hiu'; exact absurd hiu' (Nat.lt_irrefl _))
  rw [← burstEs_split] at t_ts t_rto t_ls t_rt t_rs t_karn t_est
  unfold Out
  refine ⟨hrs, hstep, hreact, ?_, fun _ => t_est⟩
  exact TcpLayerTopCloseArriveClosingGoSyn.close_go_procRowOk_reads (x := X) H.reads hRows H.nb
    H.due H.slot
    H.cs_nm H.match0 H.env hst3 hrfin hseg H.rst H.syn H.ackf hverd rfl rfl rfl rfl rfl hq0.symm H.go
    H.run hes0 hs_le hr_names
    (fun hcw hlt => TcpLayerTopCloseArriveClosingGoTiming.closeWait_go_rto_armed (bufLaw laws)
      (runsLaw laws) H.env H.match0 hcw hrfin hseg H.rst H.syn H.ackf hverd H.go H.run
      (TcpLayerTopCloseArriveClosingGoRest.close_go_old_rto H.reads hRows H.due H.slot H.cs_nm
        H.match0 H.env hst3)
      (H.rel.clock_inv.row_ecn_hold_clock at_ c H.slot) o_rhi hs_le hnow' hlt)
    hretx hreads hnpo ⟨t_ts, hcong, hecn t_rto, t_rs, t_rto, t_rt, t_ls, t_karn⟩ hecn_hold_clock
    (Or.inr hepoch) (fun _ => hsingle)
    (fun hf => absurd hf hnf)

theorem adv_ecn_iss (H : CTX) (hui : c.send.una = c.send.iss)
    (hadv : c.send.una.val < ack.val)
    (hno_ent : ¬ TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack)
    (hnoCong : congestionNow (entries inc.log) = none)
    (hrto : Fld.rto_sync.holds (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf c sg.stamps ack tv) (some (congOf c')) (decide (eceCut c sg)) [])
        NM c'
      (incOf inc X m (rttOf c sg.stamps ack tv) (some (congOf c')) (decide (eceCut c sg)) [])) :
    Fld.ecn_sync.holds (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf c sg.stamps ack tv) (some (congOf c')) (decide (eceCut c sg)) [])
        NM c'
      (incOf inc X m (rttOf c sg.stamps ack tv) (some (congOf c')) (decide (eceCut c sg)) []) := by
  have hrec : TcpLayerTopRowsInvPlus.RowRecords (runsLaw laws) c inc :=
    H.recs
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hst3 : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := H.st
  obtain ⟨-, hst2, hst', -, hrtt', -, -, -, -, -, -, -, -, -, -, htimers, -, hshape, -, hecnS, hece', -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any (bufLaw laws) (runsLaw laws) H.env hst3
      (ctx_recv_fin H) hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run
  obtain ⟨-, hunaq, -, -, -, -, hsend, hagr, -⟩ := adv_tail_iss H hui hadv
  -- the reduction marker's facts (clause 11): the row stays out of SYN-SENT, our FIN (if sent)
  -- lies past ISS and below SND.MAX, and the tail keeps the ACK check's cwnd
  have hsynS : c'.state ≠ .SynSent := by
    rw [hst']; rcases hst2 with h0 | h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hfinmax : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' → at'.val < c.send.max.val := by
    intro at' hs
    rcases H.st with h0 | h0 | h0
    · exact absurd hs (ctx_cw_fin H h0 at')
    · have := (TcpLayerTopDataGeneralGoTakesText.close_fin_flight H.reads H.rows H.slot H.cs_nm
        H.match0 (Or.inl h0) at' hs).2
      omega
    · have := (TcpLayerTopDataGeneralGoTakesText.close_fin_flight H.reads H.rows H.slot H.cs_nm
        H.match0 (Or.inr (Or.inl h0)) at' hs).2
      omega
  have hkeepC : c'.congestion = c2.congestion := by rw [hshape]
  have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := c.now) (bts := bts)
    (arv := arv) (m := m) (sg := sg) H.rel H.reads H.rows H.slot (H.st.imp_left fun hcw => by rw [hcw]; trivial) H.cs_nm
    H.match0 hrec H.net_eq H.syn
  -- the closing tail's ECN state is the CE and `<CWR>` steps on the ACK check's
  have hecn' : c'.ecn = TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe c2 sg
      (rxInWin c arv.segment && ce) := by
    have htl : ∃ b, TcpLayerTopDataGeneralGo.tailEcn c2 sg = { c2.ecn with ece_owed := b } := by
      unfold TcpLayerTopDataGeneralGo.tailEcn
      split
      · exact ⟨false, rfl⟩
      · exact ⟨c2.ecn.ece_owed, rfl⟩
    obtain ⟨b, hb2⟩ := htl
    have hb : TcpLayerTopDataGeneralGo.ecnB c2.agreed.ecn = ecnOn c2 := by
      unfold TcpLayerTopDataGeneralGo.ecnB ecnOn
      cases c2.agreed.ecn <;> rfl
    rw [hecnS, hece']
    unfold TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe
    rw [hb, hb2]
    cases h1 : (rxInWin c arv.segment && ce && ecnOn c2)
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte]
  -- the CE mark honored: in the window, with ECN on
  have hcex : (X).d.ceHonored = ((rxInWin c arv.segment && ce) && ecnOn c) := by
    show (arv.ce && rxInWin c arv.segment && ecnOn c) = _
    unfold ecnOn
    cases hE : c.agreed.ecn with
    | Off => cases arv.ce <;> cases rxInWin c arv.segment <;> cases ce <;> rfl
    | On =>
      have hce : ce = arv.ce :=
        Bool.eq_iff_iff.mpr ⟨fun h0 => H.ce_arv h0, fun h0 => H.ce_back h0 hE⟩
      rw [hce]
      cases arv.ce <;> cases rxInWin c arv.segment <;> rfl
  have hrt' : c'.state ≠ .TimeWait → c'.timers.retransmit = c2.timers.retransmit := by
    intro hn
    rcases htimers with h0 | h0
    · exact h0.1
    · exact absurd (hst'.trans h0.1) hn
  have hft' : HasFourTuple c'.state := by
    rw [hst']; rcases hst2 with h0 | h0 | h0 | h0 <;> rw [h0] <;> trivial
  have heq : incOf inc X m (rttOf c sg.stamps ack tv) (some (congOf c')) (decide (eceCut c sg)) [] =
      procInc inc (Entry.received X m ::
        (TcpLayerTopDataGeneralGoAdvCong.headEs (X).t (rttOf c sg.stamps ack tv) none ++
          [Entry.congestion (X).t (congOf c')] ++
          TcpLayerTopDataProcBurst.optCwnd (decide (eceCut c sg)) (X).t)) := by
    simp [incOf, burstEs, TcpLayerTopDataGeneralGoAdvCong.headEs,
      TcpLayerTopDataProcBurst.optEntry]
  rw [heq] at hrto ⊢
  dsimp only [Fld.holds] at hrto
  have hrto' : (rtoAfter tcpEndpointConfig.rto inc.agreed
      (entries (procInc inc (Entry.received X m ::
        (TcpLayerTopDataGeneralGoAdvCong.headEs (X).t (rttOf c sg.stamps ack tv) none ++
          [Entry.congestion (X).t (congOf c')] ++
          TcpLayerTopDataProcBurst.optCwnd (decide (eceCut c sg)) (X).t))).log)).rto ≤
        (c'.rtt.rto.val : Rat) := (hrto hft').1
  rw [TcpLayerTopDataGeneralGoLog.procInc_entries] at hrto'
  exact TcpLayerTopCloseArrivePeerFinResidual.peerFin_adv_ecn_sync (nm' := NM) (x := X) (m := m)
    (ce := rxInWin c arv.segment && ce) (t := (X).t) (optRtt := rttOf c sg.stamps ack tv)
    (optUrg := none) (cv := congOf c') H.env H.match0 (Or.inr (Or.inr (Or.inr (H.st))))
    hseg H.syn H.go (fun hn h2 => hn (hst'.trans h2)) hagr hsend hrtt' hecn' hrt' (Or.inr hnoCong) rfl
    hcex rfl H.lift hadv hunaq hrb.ecn_off_quiet hrb.ecn_may_mark hrto' hno_ent
    hsynS hrec.2.1.fin_past_iss hfinmax
    (by show c'.congestion.cwnd.val = _; rw [hkeepC])

/-- **Class S, an ACK of our SYN** (SND.UNA = ISS < SEG.ACK): the first congestion record, at
most the old window (`classS_stage`), within the initial window of its SMSS and at one SMSS after
a lost SYN or SYN,ACK (`RowReads.fw1_syn_cong`, RFC 5681 section 3.1), with `cwndReduced` after
it exactly on a `handle_ece` cut (`adv_reaction_ece_cut`; the window is not yet reduced at
SND.UNA = ISS, `cut_not_reduced_of_una_iss`; CLOSING is no LAST-ACK). -/
theorem classS_adv_out (H : CTX) (hS : ClassS c c2 sg ack) (hadv : c.send.una.val < ack.val) :
    ∃ optRtt optCong emit rr, OUT optRtt optCong emit rr := by
  have hcl := classS_closing H hS
  have hft : HasFourTuple c.state := by rw [hcl]; trivial
  have hntw : c.state ≠ .TimeWait := by rw [hcl]; intro h0; cases h0
  have hnss : c.state ≠ .SynSent := by rw [hcl]; intro h0; cases h0
  have hrec : TcpLayerTopRowsInvPlus.RowRecords (runsLaw laws) c inc := H.recs
  obtain ⟨hcong0, hlost0, hiss_max, -, -⟩ := classS_rows H hS
  obtain ⟨-, hack_le, n_mss, n_nf, n_cwnd, n_prev, -, n_adv, -⟩ := classS_stage H hS
  obtain ⟨n_dup, n_rec⟩ := n_adv hadv
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  obtain ⟨hkeepC, hunaq, -, -, -, -, -, -, -, hsa', hc'una, hc'max, -, hc'agr, hc'ends, hc'has,
    hc'last, hc'cold⟩ := adv_tail_iss H hS hadv
  have hmem : inc ∈ cs (slotRecordId at_ c) := by rw [H.cs_nm]; simp
  obtain ⟨net', hnet', -, htr⟩ := (H.reads.1 _ H.match0.in_names).2.2.2.2.2.2.2.2 inc hmem
  rw [H.net_eq] at hnet'
  obtain rfl := Option.some.inj hnet'
  have hss0 := H.match0.snd_sync hft hiss_max
  have hnest : established inc.agreed inc.proto = false := by
    unfold established; rw [hss0.2.2.2.1, hS]; simp
  have records := htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have noCong : ∀ j, congestionNow ((entries inc.log).take j) = none :=
    TcpLayerTopHandshakeTickTrace.congestionNow_none_of_not_established records hnest
  have hnoCong : congestionNow (entries inc.log) = none := by
    have h0 := noCong (entries inc.log).length
    rwa [List.take_length] at h0
  have noLoss := TcpLayerTopDataGeneralGoReactInputs.noLoss_before_establishment records hnest
    H.match0.no_pending_obl
  have hsynx : (X).seg.header.flags.syn = false := H.syn
  have hsyn' : (X).seg.isSyn = false := by simpa [Segment.isSyn] using hsynx
  have hest' : established inc.agreed (inc.proto ++ [.received X]) = true := by
    unfold established
    rw [TcpLayerTopCloseArriveTwRfc.peerSyn_snoc_tw (Or.inl hsyn'), H.env.peer_syn, hsa']
    rfl
  -- the RTT witnesses (Karn, RFC 6298 section 3)
  obtain ⟨-, hrtt⟩ := TcpLayerTopDataGeneralGoRttInputs.open_rtt_inputs (config := config)
    (key := key) H.rows H.slot H.match0 H.env hseg H.rst H.syn H.ackf H.net_eq H.dst H.src H.go
    H.lift H.tsval
  have htime : ∀ e ∈ entries inc.log, e.time ≤ c.now.val := by
    have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
      intro ev hev te hte
      have h1 := H.rel.clock_inv.host_time_le ev hev te hte
      have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
        rw [H.rel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
      rw [H.now_eq]; omega
    exact TcpLayerTopRecoverable.entries_time_le_of_hostReads H.reads htimeH H.match0.in_names inc
      hmem
  have tsAfter : tsOkNow inc.agreed (inc.proto ++ [.received X]) = tsOkNow inc.agreed inc.proto := by
    unfold tsOkNow handshakeSeen
    rw [TcpLayerTopCloseArriveTwRfc.peerSyn_snoc_tw (Or.inl hsyn'),
      TcpLayerTopCloseArriveTwRfc.peerSyns_snoc_tw (Or.inl hsyn')
        (TcpLayerTopCloseArriveClosingGo.crossingSynAck_false_of_no_syn _ _ hsynx),
      TcpLayerTopDataRfcRx.ourSyns_snoc_received]
  have hports := TcpLayerTopDataGeneralGo.connectionPortsOk_snoc_rx (x := X) H.reads
    H.match0.in_names hmem ⟨H.dst, H.src⟩
  unfold ConnectionPortsOk at hports
  dsimp only at hports
  have honce := TcpLayerTopDataGeneralGoRttInputs.honce_open (x := X) (m := m) H.match0 hrec.1 hft
    htr H.env.ts_now tsAfter H.env.snd_una H.env.snd_nxt H.env.una_le_max
    (by have := H.env.flight_le; omega) hadv hack_le hunaq htime hseg rfl
    (TcpLayerTopDataGeneralGoRttInputs.ts_offset_of_pair H.rows H.slot hft (H.match0.pair_eq hft)
      H.net_eq H.dst H.src)
    (fun y hy => hports y (by rw [List.filterMap_append]; exact List.mem_append_left _ hy) _
      (by
        rw [List.filterMap_append]
        exact List.mem_append_right _
          (List.mem_filterMap.mpr ⟨.received X, List.mem_singleton_self _, rfl⟩)))
    H.tsval
  -- SMSS within the cap (the congestion SMSS is the send MSS, `SynUnackedCong.mss_eq`)
  have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := c.now) (bts := bts)
    (arv := arv) (m := m) (sg := sg) H.rel H.reads H.rows H.slot
    (H.st.imp_left fun hcw => by rw [hcw]; trivial) H.cs_nm H.match0 hrec H.net_eq H.syn
  have hcap0 : c.congestion.mss.val ≤
      smssCap (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log) :=
    TcpLayerTopRowPath.RowPathCong.smss_le_smssCap_of_cap H.match0 hrec.2.2.1 hrb.routes_empty hft
      hntw hnss (by show (peerSyn inc.proto).isSome = true; rw [H.env.peer_syn])
      (by rw [hcong0.mss_eq]; exact (H.match0.agreed_sync hft hnss).1)
      config.receive_bytes key net H.net_eq
  have quiet := TcpLayerTopHandshakeSynRecvGoReact.synRecv_adv_reaction_none config.receive_bytes
    key net (m := m) (optRtt := rttOf c sg.stamps ack tv) (optUrg := none) (cv := congOf c')
    htr H.match0 hnest hest' H.syn H.ret
    (by show c'.congestion.mss.val ≤ _; rw [hkeepC, n_mss]; exact hcap0)
    (by
      show c'.congestion.cwnd.val ≤ initialWindow c'.congestion.mss.val
      rw [hkeepC, n_mss]; exact le_trans n_cwnd hcong0.iw_cap)
    (fun hl => by
      show c'.congestion.cwnd.val ≤ c'.congestion.mss.val
      rw [hkeepC, n_mss]; exact le_trans n_cwnd (hlost0 hl))
    (fun r hr => hrtt bts (arv.ce && rxInWin c arv.segment && ecnOn c) [] r hr) honce
  -- the cut: CLOSING is no LAST-ACK (the log's close is active)
  have hac : activeClose inc.agreed inc.proto = true := by
    have h0 := (H.match0.state_sync hft).2.1
    rw [hcl] at h0
    unfold closing at h0
    simp only [Bool.and_eq_true] at h0
    exact h0.1.1
  have hlastAll : ∀ y : Rx, lastAck inc.agreed (inc.proto ++ [.received y]) = false := by
    intro y
    unfold lastAck
    rw [TcpLayerTopCloseArriveRfc.activeClose_snoc_received, hac]
    rfl
  have hreact := TcpLayerTopEceCutReaction.adv_reaction_ece_cut (c := c) (sg := sg) quiet
    (fun hc => ⟨TcpLayerTopEceCutReaction.canReduce_of_row H.match0 (x := X) rfl
      (fun h => absurd h (by rw [hlastAll]; decide)),
      TcpLayerTopEceCutReaction.eceCut_ece hseg hc, hrb.ecn_may_mark hc,
      TcpLayerTopReducedWindowCut.cut_not_reduced_of_una_iss H.match0 hft rfl rfl rfl hS hc⟩)
  -- `cong_sync`: the first congestion record (`synRecv_go_cong_sync`)
  have hcong : Fld.cong_sync.holds (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf c sg.stamps ack tv) (some (congOf c')) (decide (eceCut c sg)) [])
        NM c'
      (incOf inc X m (rttOf c sg.stamps ack tv) (some (congOf c')) (decide (eceCut c sg)) []) := by
    have heq : incOf inc X m (rttOf c sg.stamps ack tv) (some (congOf c')) (decide (eceCut c sg))
        [] = procInc inc (Entry.received X m ::
          (TcpLayerTopDataGeneralGoAdvCong.headEs (X).t (rttOf c sg.stamps ack tv) none ++
            [Entry.congestion (X).t (congOf c')] ++
            TcpLayerTopDataProcBurst.optCwnd (decide (eceCut c sg)) (X).t)) := by
      simp [incOf, burstEs, TcpLayerTopDataGeneralGoAdvCong.headEs,
        TcpLayerTopDataProcBurst.optEntry]
    rw [heq]
    have hiss_some : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [hss0.1]; rfl
    have hnew : acksNew inc.agreed inc.proto X = true := by
      rw [TcpLayerTopCloseArrivePeerFinInputs.peerFin_go_acks_new (mem := mem) (laws := laws)
        H.env hiss_some hseg H.ackf H.go H.lift]
      exact decide_eq_true hadv
    have hlastw : c'.last_rx_ack_window.val = (X).seg.header.window.toNat := by
      rw [hc'last]
      change sg.window.val = arv.segment.header.window.toNat
      rw [hseg.window, UInt16.toNat_ofNat']
      have hb : sg.window.val < 65536 := sg.window.hBounds
      exact (Nat.mod_eq_of_lt hb).symm
    exact TcpLayerTopHandshakeSynRecvGoCong.synRecv_go_cong_sync H.match0 hrec.1 hft hnss
      hcong0.mss_eq hcong0.prev_loss_zero noLoss noCong hS
      (by have := H.env.flight_le; omega) rfl H.ackf hnew (by rw [hc'una]; exact hunaq)
      (by rw [hc'una]; exact hadv) (by rw [hc'una, hc'max]; exact hack_le) hc'max hc'agr hc'ends
      (by rw [hkeepC]; exact n_mss) (by rw [hkeepC]; exact n_dup) (by rw [hkeepC]; exact n_nf)
      (by rw [hc'cold, n_prev])
      (fun _ => by rw [hkeepC]; exact n_rec) hc'has hlastw
  exact ⟨_, _, _, _, out_of_parts_iss H hS hcong0.not_fast (classS_epoch H hS)
    (close_go_retransmit_armed H) (some (congOf c')) (decide (eceCut c sg)) []
    (fun _ h0 => nomatch h0) (fun _ h0 => nomatch h0)
    (TcpLayerTopCloseArrivePeerFinResidual.burst_single (Or.inr rfl))
    (TcpLayerTopDataGeneralGoReact.reactionStep_nil config.receive_bytes key net inc.agreed
      inc.start.isReopened _)
    hreact hcong (adv_ecn_iss H hS hadv (fun h0 => n_nf h0.1) hnoCong)⟩

/-- **Class S, an ACK of nothing new** (SEG.ACK ≤ SND.UNA = ISS): no duplicate is counted
(`fw1_iss_dup_cong`), so the log stays unestablished: no congestion record, `cong_sync` holds
vacuously; a `handle_ece` cut (RFC 3168 section 6.1.2) is answered by `cwndReduced` alone
(`TcpLayerTopDataGeneralGoReactInputs.adv_reaction_initial_ecn_cut`,
`same_ack_ecn_sync_open`), and a cut at one SMSS is excluded by `RowReads.iss_guard`. -/
theorem classS_nonadv_out (H : CTX) (hS : ClassS c c2 sg ack) (hnadv : ¬ c.send.una.val < ack.val) :
    ∃ optRtt optCong emit rr, OUT optRtt optCong emit rr := by
  have hcl := classS_closing H hS
  have hft : HasFourTuple c.state := by rw [hcl]; trivial
  have hntw : c.state ≠ .TimeWait := by rw [hcl]; intro h0; cases h0
  have hnss : c.state ≠ .SynSent := by rw [hcl]; intro h0; cases h0
  have hrec : TcpLayerTopRowsInvPlus.RowRecords (runsLaw laws) c inc := H.recs
  have hreads := hrec.2.1
  obtain ⟨hcong0, -, hiss_max, -, -⟩ := classS_rows H hS
  obtain ⟨-, -, -, -, -, -, -, -, n_rec⟩ := classS_stage H hS
  have hkept := n_rec hnadv
  have hle : ack.val ≤ c.send.una.val := Nat.le_of_not_lt hnadv
  have huiv : c.send.una.val = c.send.iss.val := congrArg UScalar.val hS
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hst3 : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := H.st
  have hrfin := ctx_recv_fin H
  have hcwfin : c.state = .CloseWait → ∀ at' : U64, c.send.fin ≠ .Sent at' := ctx_cw_fin H
  have hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val ∧ at'.val + 1 = c.send.max.val :=
    TcpLayerTopDataGeneralGoTakesText.close_fin_flight H.reads H.rows H.slot H.cs_nm H.match0
      (Or.inl hcl)
  have hfinmax : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' → at'.val < c.send.max.val := by
    intro at' hs
    have := (hfin_flight at' hs).2
    omega
  have hr : rttOf c sg.stamps ack tv = none := by
    unfold TcpLayerTopDataGeneralGoRttInputs.rttOf; simp [hnadv]
  have hs0 : sampOf c sg.stamps ack tv = none := by
    unfold TcpLayerTopDataGeneralGoRttInputs.sampOf; simp [hnadv]
  have hx : X = openRx c c.now.val bts arv .process (arv.ce && rxInWin c arv.segment && ecnOn c) []
      none := by
    simp only [xOf, hs0]
  have hss0 := H.match0.snd_sync hft hiss_max
  have hnest : established inc.agreed inc.proto = false := by
    unfold established; rw [hss0.2.2.2.1, hS]; simp
  have hmem : inc ∈ cs (slotRecordId at_ c) := by rw [H.cs_nm]; simp
  obtain ⟨net', -, -, htr⟩ := (H.reads.1 _ H.match0.in_names).2.2.2.2.2.2.2.2 inc hmem
  have noCong : ∀ j, congestionNow ((entries inc.log).take j) = none :=
    TcpLayerTopHandshakeTickTrace.congestionNow_none_of_not_established
      htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hnest
  have hnoCong : congestionNow (entries inc.log) = none := by
    have h0 := noCong (entries inc.log).length
    rwa [List.take_length] at h0
  have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := c.now) (bts := bts)
    (arv := arv) (m := m) (sg := sg) H.rel H.reads H.rows H.slot
    (H.st.imp_left fun hcw => by rw [hcw]; trivial) H.cs_nm H.match0 hrec H.net_eq H.syn
  -- CLOSING is no LAST-ACK (the log's close is active)
  have hac : activeClose inc.agreed inc.proto = true := by
    have h0 := (H.match0.state_sync hft).2.1
    rw [hcl] at h0
    unfold closing at h0
    simp only [Bool.and_eq_true] at h0
    exact h0.1.1
  have hlastAll : ∀ y : Rx, lastAck inc.agreed (inc.proto ++ [.received y]) = false := by
    intro y
    unfold lastAck
    rw [TcpLayerTopCloseArriveRfc.activeClose_snoc_received, hac]
    rfl
  -- `AdvReactionOk`: no RTT sample, no congestion record, `cwndReduced` exactly on a cut
  have hreact : AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed
      (entries inc.log) X m (rttOf c sg.stamps ack tv) none none (decide (eceCut c sg)) := by
    have base := TcpLayerTopCloseArrivePeerFinResidual.peerFin_nonAdv_advReactionOk (config := config)
      (key := key) (net := net) (bts := bts) (m := m)
      (ceHon := arv.ce && rxInWin c arv.segment && ecnOn c)
      H.match0 H.env hft hiss_max hseg H.ackf H.go H.lift hnadv
    rw [hr, hx]
    by_cases hc : eceCut c sg
    · rw [decide_eq_true hc]
      exact TcpLayerTopDataGeneralGoReactInputs.adv_reaction_initial_ecn_cut base
        (TcpLayerTopEceCutReaction.canReduce_of_row H.match0 rfl
          (fun h => absurd h (by rw [hlastAll]; decide)))
        (TcpLayerTopEceCutReaction.eceCut_ece hseg hc) (hrb.ecn_may_mark hc)
        (TcpLayerTopReducedWindowCut.cut_not_reduced_of_una_iss H.match0 hft rfl rfl rfl hS hc)
    · rw [decide_eq_false hc]
      exact base
  -- the row: the ECN state (`close_go_same_ack_ecn_row`)
  obtain ⟨rst, ragr, runa, rmax, rece, rcut, rkeep, -, -, rhold, -, -, -, -, rmono, -, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTiming.close_go_same_ack_ecn_row (bufLaw laws) (runsLaw laws)
      H.env hst3 hrfin hcwfin hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run H.lift hle hfin_flight
  have hfinS : c'.send.fin = c.send.fin := nonadv_fin_kept H hle
  have hissK : c'.send.iss = c.send.iss :=
    (TcpLayerTopCloseArriveClosingGoFields.close_go_send_any (bufLaw laws) (runsLaw laws) H.env
      hst3 hrfin hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run).2.2.2.1
  have hsynS : c'.state ≠ .SynSent := by rw [rst, hcl]; intro h1; cases h1
  -- `cong_sync`: the log after the arrival is not established
  have hshift := TcpLayerTopCloseArriveClosingGoRest.close_shift H.reads
    (by rw [H.cs_nm]; simp) H.match0 hst3 hreads.shift_off
  have hsndN := TcpLayerTopCloseArriveClosingGoFields.close_go_snd_sync (bufLaw laws)
    (runsLaw laws) (l' := logOf l NM inc X m (rttOf c sg.stamps ack tv) none (decide (eceCut c sg)) [])
    (nm' := NM) (m := m) (x := X)
    (es := burstEs (X).t (rttOf c sg.stamps ack tv) none none (decide (eceCut c sg)) ++ [])
    H.env H.match0 hst3 hrfin (Or.inr runa) hshift hseg H.rst H.syn H.ackf (ctx_verd H) rfl rfl
    H.go H.run (TcpLayerTopCloseArrivePeerFinResidual.burstEs_react (fun _ h0 => nomatch h0))
  have hcong : Fld.cong_sync.holds (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf c sg.stamps ack tv) none (decide (eceCut c sg)) []) NM c'
      (incOf inc X m (rttOf c sg.stamps ack tv) none (decide (eceCut c sg)) []) := by
    show Fld.cong_sync.holds (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf c sg.stamps ack tv) none (decide (eceCut c sg)) []) NM c'
      (procInc inc (Entry.received X m ::
        (burstEs (X).t (rttOf c sg.stamps ack tv) none none (decide (eceCut c sg)) ++ [])))
    dsimp only [Fld.holds] at hsndN ⊢
    intro hft' hest'
    exfalso
    have hc'im : c'.send.iss.val < c'.send.max.val := by rw [hissK, rmax]; exact hiss_max
    have hsa := (hsndN hft' hc'im).2.2.2.1
    unfold established at hest'
    rw [hsa, runa, hissK] at hest'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hest'
    exact absurd hest'.2 (by omega)
  -- `ecn_sync`: the cut's `cwndReduced` alone (`same_ack_ecn_sync_open`)
  have hiss_some : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [hss0.1]; rfl
  have hnew_f : acksNew inc.agreed inc.proto X = false := by
    rw [TcpLayerTopCloseArrivePeerFinInputs.peerFin_go_acks_new (mem := mem) (laws := laws) H.env
      hiss_some hseg H.ackf H.go H.lift]
    exact decide_eq_false hnadv
  have hun : (sndState inc.agreed (inc.proto ++ [.received X])).una =
      (sndState inc.agreed inc.proto).una := by
    have hlt_f : lt32 (sndState inc.agreed inc.proto).una
        (sndState inc.agreed (inc.proto ++ [.received X])).una = false := hnew_f
    have h1 := (TcpLayerTopCloseArriveFinAckRfc.una_snoc_process inc.agreed inc.proto X rfl H.ackf
      hiss_some).1
    rw [h1] at hlt_f ⊢
    cases hc : (lt32 (sndState inc.agreed inc.proto).una (X).seg.header.ack &&
        le32 (X).seg.header.ack (sndState inc.agreed inc.proto).nxt) with
    | false => rfl
    | true =>
      simp only [hc, ↓reduceIte] at hlt_f
      have hlt_t := (Bool.and_eq_true_iff.mp hc).1
      rw [hlt_t] at hlt_f; cases hlt_f
  have hb : TcpLayerTopDataGeneralGo.ecnB c.agreed.ecn = ecnOn c := by
    unfold TcpLayerTopDataGeneralGo.ecnB ecnOn; rfl
  have hceq : (rxInWin c arv.segment && ce && ecnOn c) =
      (arv.ce && rxInWin c arv.segment && ecnOn c) := by
    cases hE : c.agreed.ecn with
    | Off => simp [ecnOn, hE]
    | On =>
      have hce : ce = arv.ce :=
        Bool.eq_iff_iff.mpr ⟨fun h0 => H.ce_arv h0, fun h0 => H.ce_back h0 hE⟩
      rw [hce]
      cases arv.ce <;> cases rxInWin c arv.segment <;> rfl
  have hfl : arv.segment.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := hseg.flags
  have hblk_of : arv.segment.header.flags.ece = true → c.agreed.ecn = .On →
      TcpLayerTopDataGeneralGoSameAckFields.eceBlock c sg = true := by
    intro hece hon
    unfold TcpLayerTopDataGeneralGoSameAckFields.eceBlock ecnOn
    rw [hon, TcpLayerTopDataGeneralGoSameAckFields.ece_bit, ← hfl]
    simp [hece]
  have hnil : TcpProtoSpec.proj (TcpLayerTopDataProcBurst.optCwnd (decide (eceCut c sg)) (X).t :
      List (Entry Msg)) = [] → ¬ eceCut c sg := by
    intro hp hc
    rw [decide_eq_true hc] at hp
    have h1 := TcpLayerTopDataRfcLoss.proj_snoc_cwndReduced ([] : List (Entry Msg)) (X).t
    simp only [List.nil_append] at h1
    rw [TcpLayerTopDataProcBurst.optCwnd_true, h1] at hp
    simp at hp
  have hecn : Fld.ecn_sync.holds (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf c sg.stamps ack tv) none (decide (eceCut c sg)) []) NM c'
      (incOf inc X m (rttOf c sg.stamps ack tv) none (decide (eceCut c sg)) []) := by
    have heq : incOf inc X m (rttOf c sg.stamps ack tv) none (decide (eceCut c sg)) [] =
        procInc inc (Entry.received X m ::
          TcpLayerTopDataProcBurst.optCwnd (decide (eceCut c sg)) (X).t) := by
      simp [incOf, burstEs, hr, TcpLayerTopDataProcBurst.optEntry]
    rw [heq]
    refine TcpLayerTopDataGeneralGoSameAckFields.same_ack_ecn_sync_open (x := X) H.match0
      hft hntw (fun _ => hnoCong) (fun h0 => by rw [hnest] at h0; cases h0)
      rfl H.syn hun rfl ?_ ragr runa rmax hfinS hiss_max ?_
      (hreads.ecn_off_quiet hft) ?_ rhold rmono ?_ hissK hsynS ?_ ?_ ?_
    · intro e he
      cases hd : decide (eceCut c sg) <;> rw [hd] at he <;>
        simp [TcpLayerTopDataProcBurst.optCwnd] at he
      subst he
      exact Or.inl (Or.inr (Or.inl ⟨_, rfl⟩))
    · rw [rece, hb, hceq, ← hfl]
      try rfl
    · by_cases hc : eceCut c sg
      · obtain ⟨cw, -, rule⟩ := rcut hc
        refine Or.inr ⟨[], (X).t, by rw [decide_eq_true hc]; rfl, cw, rule, ?_⟩
        exact TcpLayerTopDataGeneralGoAdvEcn.ece_cut_signal hfl rfl (by intro e he; cases he) hc
          (hrb.ecn_may_mark hc)
      · have hnofirst : ¬ (ack = c.send.una ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
            TcpLayerTopDataGeneralGoSameAckFields.SameAckFirst c sg) := by
          rintro ⟨-, -, -, -, -, hiu'⟩
          omega
        obtain ⟨kcwr, kru⟩ := rkeep hc hnofirst hkept
        exact Or.inl ⟨by rw [decide_eq_false hc]; rfl, kcwr, kru⟩
    · intro _ _ _ hng hcw
      exact absurd (Or.inr ((hreads.iss_guard (Or.inr (Or.inr (Or.inr hcl))) hS).2 hcw)) hng
    · intro rs0 t h0
      by_cases hc : eceCut c sg
      · exact ⟨TcpLayerTopCloseArrivePeerFinResidual.peerFin_iss_lt_dataEnd H.env H.match0
          (Or.inr (Or.inr (Or.inr H.st))) hreads.fin_past_iss hfinmax, (rcut hc).2.1⟩
      · rw [decide_eq_false hc] at h0
        simp at h0
    · intro hp hece hon
      by_contra hng
      exact hnil hp ⟨hblk_of hece hon, hng⟩
    · intro hp _
      have hc := hnil hp
      rw [decide_eq_false hc]
      exact ⟨(fun _ _ h0 => nomatch h0), (fun i _ _ _ h0 => by simp at h0)⟩
  exact ⟨_, _, _, _, out_of_parts_iss H hS hcong0.not_fast (classS_epoch H hS)
    (close_go_retransmit_armed H) none (decide (eceCut c sg)) []
    (fun _ h0 => nomatch h0) (fun _ h0 => nomatch h0)
    (TcpLayerTopCloseArrivePeerFinResidual.burst_single (Or.inr rfl))
    (TcpLayerTopDataGeneralGoReact.reactionStep_nil config.receive_bytes key net inc.agreed
      inc.start.isReopened _)
    hreact hcong (fun _ => hecn)⟩

/-- **Class S**: SND.UNA = ISS, with or without an ECN-Echo cut. -/
theorem classS_any_out (H : CTX) (hS : ClassS c c2 sg ack) :
    ∃ optRtt optCong emit rr, OUT optRtt optCong emit rr := by
  by_cases hadv : c.send.una.val < ack.val
  · exact classS_adv_out H hS hadv
  · exact classS_nonadv_out H hS hadv

#print axioms classS_any_out

end Classes

end TcpLayerTopCloseArriveClosingGoClassS
