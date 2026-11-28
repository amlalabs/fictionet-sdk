import TcpLayerTopHandshakeSynRecvClassifyEnv
import TcpLayerTopCloseArriveSyncSpec

/-! # Classifying a run of `arrive_open_general_with` on a SYN-RECEIVED row (`TcpLayerTopHandshakeSynRecvClassify`)

`classify_synReceived`: a run of `arrive_open_general_with` on a
SYN-RECEIVED row (`SynRecvEnv`) ends in one of the `Outcome`s of
`TcpLayerTopHandshakeSynRecvClassifyEnv`, each with the receiver's decision
`openRx` and its `RecvOk` (or, for a processed segment, its `ActionOk`):

* `nonProc`: dropped, no reply or an ACK owed (no TSopt, PAWS R1, not
  acceptable, an <RST> off RCV.NXT, a SYN on an actively opened row, no <ACK>,
  an ACK outside the window);
* `reset`: an <RST> at RCV.NXT on an actively opened row;
* `toListenPassive`: an <RST> at RCV.NXT or a SYN at or past it on a
  passively opened row: back to LISTEN;
* `toListenRestore`: the same on a row reopened from TIME-WAIT: back to the
  saved TIME-WAIT;
* `replyRst`: an acceptable <ACK> at or below SND.UNA;
* `process`: an acceptable <ACK> past SND.UNA.

RFC 9293 section 3.10.7.4 (SYN-RECEIVED), RFC 5961 sections 3, 4 and 5,
RFC 7323 sections 3.2 and 5. The run is read branch by branch through
`TcpLayerTopDataGeneralOpenBranch`, the callees through their own specs
(`arrive_reset_syn_recv_spec`, `reset_syn_recv_spec`,
`arrive_open_syn_syn_recv_spec`, `arrive_ack_with_syn_recv_spec`,
`owe_challenge_ack_spec`, `refresh_cold_mask_spec`, `time_wait_again_eq`),
and each branch's decision against `rfc/tcp` through
`TcpLayerTopHandshakeSynRecvClassifyRfc`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxAction TcpLayerTopDataGeneralRxRecv
open TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralOpenBranch
open TcpLayerTopDataGeneralClassify (NonProcRow NonProcRow.owing challenge_row challengeOk_of)
open TcpLayerTopHandshakeSynRecvClassifyAck TcpLayerTopHandshakeSynRecvClassifyRfc
open TcpLayerTopHandshakeSynRecvClassifyEnv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvClassify

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

private theorem ok_pair_inj {α β : Type} {a a' : α} {b b' : β}
    (h : (ok (a, b) : Result (α × β)) = ok (a', b')) : a = a' ∧ b = b' :=
  Prod.mk.inj (TcpLayerArrive.ok_inj h)

private theorem ite_ne_process (b : Bool) :
    (if b = true then RxAction.replyAck else RxAction.dropSilent) ≠ .process := by
  cases b <;> decide

private theorem limit_eq : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide

private theorem cycle_eq : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl

/-- The receive-side bounds of a SYN-RECEIVED row (`OpenRowWf`). -/
private theorem recv_bounds {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {c : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : SynRecvEnv lwB lwE c a p rs) :
    4294967296 ≤ c.recv.next.val ∧ c.recv.next.val < 2 ^ 62 ∧
      c.recv.edge.val - c.recv.next.val ≤ 1073741824 := by
  have h1 : seq.CYCLE.val ≤ c.recv.irs.val := env.recv_cycle
  have h2 : c.recv.irs.val ≤ c.recv.next.val := env.recv_irs_nxt
  have h3 : c.recv.next.val < seq.LIMIT.val := env.recv_nxt_lim
  have h4 : c.recv.edge.val - c.recv.next.val ≤ 1073741824 := env.recv_win
  rw [cycle_eq] at h1
  rw [limit_eq] at h3
  exact ⟨by omega, h3, h4⟩

/-- The send-side bounds of a SYN-RECEIVED row (`OpenRowWf`). -/
private theorem send_bounds {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {c : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : SynRecvEnv lwB lwE c a p rs) :
    4294967296 ≤ c.send.una.val ∧ c.send.una.val ≤ c.send.max.val ∧
      c.send.max.val ≤ c.send.una.val + 1073741826 ∧ c.send.una.val < 2 ^ 62 ∧
      c.send.max_window.val ≤ 1073725440 ∧ c.agreed.send_shift.val ≤ 14 := by
  have h1 : seq.CYCLE.val ≤ c.send.iss.val := env.send_cycle
  have h2 : c.send.iss.val ≤ c.send.una.val := env.send_iss_una
  have h3 : c.send.una.val ≤ c.send.next.val := env.send_una_nxt
  have h4 : c.send.next.val ≤ c.send.max.val := env.send_nxt_max
  have h5 : c.send.max.val < seq.LIMIT.val := env.send_max_lim
  have h6 : c.send.max.val - c.send.una.val ≤ 1073741826 := env.send_span
  have h7 : c.send.max_window.val ≤ 1073725440 := env.send_max_win
  have h8 : c.agreed.send_shift.val ≤ 14 := env.send_shift
  rw [cycle_eq] at h1
  rw [limit_eq] at h5
  exact ⟨by omega, by omega, by omega, by omega, h7, h8⟩

/-- A SYN-RECEIVED row's `synInWindow` is the current window's test on
SEG.SEQ (`SynRecvEnv.windows`). -/
private theorem synInWindow_open {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {c : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : SynRecvEnv lwB lwE c a p rs) (t : Nat) (bts : Bytes) (arv : Arrival)
    (act : RxAction) (ceHon : Bool) (q : List UInt32) (samp : Option UInt32) :
    synInWindow a p (openRx c t bts arv act ceHon q samp) =
      inRange32 (rxRcvNxt c) (rxRcvWnd c) arv.segment.header.seq :=
  synInWindow_eq a p _ env.windows

/-! ## Decisions that are no crossing SYN,ACK -/

/-- A decision on a segment without SYN, or with RST. -/
private theorem cross_of_seg (p : List Event) (arv : Arrival)
    (h : arv.segment.header.flags.syn = false ∨ arv.segment.header.flags.rst = true) :
    ∀ x : Rx, x.arrival = arv → crossingSynAck p x = false := by
  intro x hx
  subst hx
  rcases h with h | h
  · exact crossingSynAck_false_of_shape p x (Or.inl h)
  · exact crossingSynAck_false_of_shape p x (Or.inr (Or.inl h))

/-- A decision answered neither by processing nor by an ACK. -/
private theorem cross_of_act (p : List Event) (c : conn.Conn B E) (t : Nat) (bts : Bytes)
    (arv : Arrival) (act : RxAction) (ceHon : Bool) (q : List UInt32) (samp : Option UInt32)
    (thr : Bool) (h1 : act ≠ .process) (h2 : act ≠ .replyAck) :
    crossingSynAck p (openRxWithThrottle c t bts arv act ceHon q samp thr) = false :=
  crossingSynAck_false_of_shape p _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))))

/-- A decision whose verdict is a PAWS rejection. -/
private theorem cross_of_reject (p : List Event) (c : conn.Conn B E) (t : Nat) (bts : Bytes)
    (arv : Arrival) (act : RxAction) (ceHon : Bool) (q : List UInt32) (samp : Option UInt32)
    (thr : Bool) (h : rxVerd c arv.segment = .rejectSendAck) :
    crossingSynAck p (openRxWithThrottle c t bts arv act ceHon q samp thr) = false :=
  crossingSynAck_false_of_shape p _ (Or.inr (Or.inr (Or.inl h)))

/-! ## The ACK stage -/

/-- Past the first checks and the SYN check (`PostSyn` with the row itself):
the segment has no SYN, or a SYN before the window on a passively opened row.
The ACK check (RFC 9293 section 3.10.7.4, fifth check, SYN-RECEIVED STATE;
RFC 5961 section 5.2) decides. -/
theorem classify_ack_stage (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : SynRecvEnv lwB lwE c a p rs)
    {sg : arrive.Seg} {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {reply : arrive.Reply}
    (t : Nat) (bts : Bytes) (arv : Arrival) (hseg : SegRel sg arv.segment) (ht : t = c.now.val)
    (hrecv : Received net bts (.accept arv.segment))
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hr' : (Flags.ofNat sg.flags.val).rst = false)
    (hunsent : user.Conn.syn_ack_unsent iR iM eR eM c = ok false)
    (hm' : missingStamp c sg = false)
    (hpass : ChecksPass iR iM eR eM c sg)
    (hv1 : rxVerd c arv.segment ≠ .rejectSendAck) (hv2 : rxVerd c arv.segment ≠ .dropMissingTs)
    (hpass_spec : arv.segment.header.flags.rst = true ∨ rxInWin c arv.segment = true ∨
      (rxRcvWnd c = 0 ∧ arv.segment.header.flags.syn = false ∧
        (arv.segment.header.seq = rxRcvNxt c ∨
          (arv.segment.header.flags.ack = true ∧ arv.segment.header.seq = rxRcvNxt c + 1))))
    (hpost : PostSyn iR iM eR eM c sg c) :
    Outcome iR iM eR eM rb key net c c' a p rs t bts arv sg sack sack_len reply := by
  have hrs : arv.segment.header.flags.rst = false := by rw [hseg.flags]; exact hr'
  obtain ⟨_, hB2, _⟩ := recv_bounds env
  have hsynX : ∀ act ceHon q samp,
      (openRx c t bts arv act ceHon q samp).seg.header.flags.syn = false := by
    intro act ceHon q samp
    show arv.segment.header.flags.syn = false
    rw [hseg.flags]; exact hpost.1
  -- No SYN past the SYN check: no decision on this arrival is a crossing SYN,ACK.
  have crossNo : ∀ x : Rx, x.arrival = arv → crossingSynAck p x = false :=
    cross_of_seg p arv (Or.inl (by rw [hseg.flags]; exact hpost.1))
  have hunproc := fun act ceHon (hne : act ≠ .process)
      (hce1 : ceHon = true → arv.ce = true ∧ arv.segment.header.flags.rst = false) hact =>
    recvOk_unprocessed_sr rb key net env t bts arv hrecv ht hdisc act ceHon false hne hce1
      (crossNo _ rfl) hact
  by_cases hack : (Flags.ofNat sg.flags.val).ack = true
  · -- The ACK check.
    have has : arv.segment.header.flags.ack = true := by rw [hseg.flags]; exact hack
    obtain ⟨step, c2, hstep, hng, hg⟩ :=
      aogw_ack iR iM eR eM c sg bytes sack sack_len ce reply c' c h hr' hunsent hm' hpass hpost hack
    obtain ⟨hU, hun, hspan, hU2, hmw, hsh⟩ := send_bounds env
    obtain ⟨ack, hack_l, hout, hrst, hproc⟩ :=
      arrive_ack_with_syn_recv_spec iR iM eR eM c sg sack sack_len env.state hU2 hB2 hsh
    obtain ⟨ack', hack'', hackv⟩ := TcpLayerAcceptable.ok_of_spec
      (TcpLayerAcceptable.lift_seq_spec c.send.una sg.ack hU2)
    rw [hack_l] at hack''
    have hacke : ack = ack' := TcpLayerArrive.ok_inj hack''
    rw [← hacke] at hackv
    have hw : sg.ack.val < 4294967296 := by have := sg.ack.hBounds; simpa using this
    have haa : ackAction true true (sndState a p).una (sndState a p).nxt
        (sndState a p).maxWnd arv.segment.header.ack =
        (if c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val then
          (if c.send.una.val < ack.val then .process else .replyRst)
         else .replyAck) := by
      rw [env.snd_una, env.snd_nxt, env.snd_max_wnd, hseg.ack, hackv]
      exact ackAction_sr _ _ _ _ hU hun hspan hmw hw
    by_cases hrange : c.incarnation.send.una.val - c.incarnation.send.max_window.val ≤ ack.val ∧
        ack.val ≤ c.incarnation.send.max.val
    · by_cases hpast : c.incarnation.send.una.val < ack.val
      · -- Past SND.UNA: ESTABLISHED (or FIN-WAIT-1), the segment goes on.
        obtain ⟨w, mw, wl1, cm, hwv, hmwv, hwl1, hdef, hcms, heq⟩ := hproc hrange.1 hrange.2 hpast
        refine Outcome.process ⟨hv1, hv2⟩ ⟨hrs, has⟩ (fun ceHon q samp => ?_)
          ⟨ack, w, mw, wl1, cm, step, c2, hack_l, hpast, hrange.2, hrange.1, hwv, hmwv, hwl1, hdef, hcms,
            by rw [← heq]; exact hstep, hng, fun hs => (hg hs).1⟩
          (by rw [hseg.flags]; exact hpost.1) crossNo
        refine actionOk_sr_synced rb key a p _ env.phase env.time_wait hv1 hv2 hpass_spec ?_
        refine sr_ack rb key a p _ _ env.phase hrs (hsynX _ _ _ _) has ?_
        show RxAction.process = ackAction true true (sndState a p).una (sndState a p).nxt
          (sndState a p).maxWnd arv.segment.header.ack
        rw [haa, ite_eq_left_of_eq_true _ _ (eq_true hrange),
          ite_eq_left_of_eq_true _ _ (eq_true hpast)]
      · -- At or below SND.UNA: the reset <SEQ=SEG.ACK><CTL=RST>.
        have hrst_eq := hrst hrange.1 hrange.2 (Nat.le_of_not_gt hpast)
        rw [hrst_eq] at hstep
        obtain ⟨e1, e2⟩ := ok_pair_inj hstep
        obtain ⟨hrep, hcc⟩ := hng (by rw [← e1]; intro hh; cases hh)
        refine Outcome.replyRst (by rw [hrep, ← e1]; rfl) ?_ hrst_eq (by rw [hcc, ← e2]) has hrs
          ⟨ack, hack_l, hrange.1, Nat.le_of_not_gt hpast⟩ (crossNo _ rfl)
        refine hunproc .replyRst false (by decide) (fun hh => by cases hh) ?_
        refine actionOk_sr_synced rb key a p _ env.phase env.time_wait hv1 hv2 hpass_spec ?_
        refine sr_ack rb key a p _ _ env.phase hrs (hsynX _ _ _ _) has ?_
        show RxAction.replyRst = ackAction true true (sndState a p).una (sndState a p).nxt
          (sndState a p).maxWnd arv.segment.header.ack
        rw [haa, ite_eq_left_of_eq_true _ _ (eq_true hrange),
          ite_eq_right_of_eq_false _ _ (eq_false hpast)]
    · -- RFC 5961 section 5.2: an ACK outside the window is answered with an ACK.
      have hout_eq := hout (by omega)
      rw [hout_eq] at hstep
      obtain ⟨e1, e2⟩ := ok_pair_inj hstep
      obtain ⟨hrep, hcc⟩ := hng (by rw [← e1]; intro hh; cases hh)
      rw [hcc, ← e2]
      refine Outcome.nonProc .replyAck false false (by rw [hrep, ← e1]; rfl) (Or.inr rfl) ?_
        (NonProcRow.owing env.cold env.challenge_le true (true || c.owes) (fun _ => rfl)
          (fun _ => by simp))
        (by simp) (fun _ => ⟨by simp, rfl⟩) (by simp) (crossNo _ rfl)
      refine hunproc .replyAck false (by decide) (fun hh => by cases hh) ?_
      refine actionOk_sr_synced rb key a p _ env.phase env.time_wait hv1 hv2 hpass_spec ?_
      refine sr_ack rb key a p _ _ env.phase hrs (hsynX _ _ _ _) has ?_
      show RxAction.replyAck = ackAction true true (sndState a p).una (sndState a p).nxt
        (sndState a p).maxWnd arv.segment.header.ack
      rw [haa, ite_eq_right_of_eq_false _ _ (eq_false hrange)]
  · have hack' : (Flags.ofNat sg.flags.val).ack = false := Bool.eq_false_iff.mpr hack
    have has : arv.segment.header.flags.ack = false := by rw [hseg.flags]; exact hack'
    obtain ⟨hrep, hrow⟩ :=
      aogw_no_ack iR iM eR eM c sg bytes sack sack_len ce reply c' c h hr' hunsent hm' hpass hpost hack'
    rw [hrow]
    refine Outcome.nonProc .dropSilent false false hrep (Or.inl rfl) ?_
      (NonProcRow.owing env.cold env.challenge_le c.ack_owed c.owes id id) (by simp)
      (fun h => by cases h) (by simp) (crossNo _ rfl)
    refine hunproc .dropSilent false (by decide) (fun h => by cases h) ?_
    exact actionOk_sr_synced rb key a p _ env.phase env.time_wait hv1 hv2 hpass_spec
      (sr_no_ack rb key a p _ _ hrs (hsynX _ _ _ _) has rfl)

/-! ## The classifier -/

/-- The row with its crossing marked `Arrived` (`crossing_syn_ack_arrived`). -/
def crossingMarked (c : conn.Conn B E) : conn.Conn B E :=
  { c with incarnation.send_cold := { c.send_cold with crossing := .Arrived } }

/-- The run marked the first SYN,ACK crossing this end's SYN: on a
SYN-RECEIVED row awaiting it, a SYN,ACK with SEG.SEQ the peer's ISN and SEG.ACK
covering our SYN, answered with an ACK, outside the window or by the
challenge ACK the SYN check owes (RFC 9293 section 3.10.7.4, RFC 5961 sections
4.2 and 7). The row is the marked row with only what it owes changed;
`arrive_open_with` then takes the SYN,ACK's options (`crossing_syn_ack`). -/
structure CrossingTimestampOutcome (c c' : conn.Conn B E) (sg : arrive.Seg)
    (arv : Arrival) (reply : arrive.Reply) : Prop where
  reply_none : reply = .None
  flags : sg.flags &&& (arrive.SYN ||| arrive.ACK) = (arrive.SYN ||| arrive.ACK)
  syn_received : c.state = .SynReceived
  awaited : c.send_cold.crossing = .Awaited
  peer : seq.wire c.recv.irs = ok sg.seq
  covers : ∃ ack, seq.lift_seq c.send.iss sg.ack = ok ack ∧ c.send.iss < ack ∧ ack ≤ c.send.max
  answered : rxVerd c arv.segment = .outsideWindow ∨
    (rxInWin c arv.segment = true ∧ TcpLayerTopCloseArriveSyncSpec.challengeAckAvailable c = true)
  row : NonProcRow (crossingMarked c) c'
  owed : c'.owes = true ∧ c'.ack_owed = true
  /-- No <RST>: an <RST> is read by the first check and never marked. -/
  rst : arv.segment.header.flags.rst = false
  /-- Past the Timestamps checks (RFC 7323 sections 3.2 and 5.3). -/
  checks : rxVerd c arv.segment ≠ .rejectSendAck ∧ rxVerd c arv.segment ≠ .dropMissingTs

private theorem crossing_mask_of_flags (fl : U8) (hs : (Flags.ofNat fl.val).syn = true)
    (ha : (Flags.ofNat fl.val).ack = true) :
    fl &&& (arrive.SYN ||| arrive.ACK) = (arrive.SYN ||| arrive.ACK) := by
  have bits : (arrive.SYN ||| arrive.ACK).val = 18 := by
    simp [UScalar.val_or, arrive.SYN, arrive.ACK]
  have h1 : fl.val.testBit 1 = true := hs
  have h4 : fl.val.testBit 4 = true := ha
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_and, bits]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and]
  match k with
  | 0 => have e : (18 : Nat).testBit 0 = false := by decide
         simp [e]
  | 1 => have e : (18 : Nat).testBit 1 = true := by decide
         simp [e, h1]
  | 2 => have e : (18 : Nat).testBit 2 = false := by decide
         simp [e]
  | 3 => have e : (18 : Nat).testBit 3 = false := by decide
         simp [e]
  | 4 => have e : (18 : Nat).testBit 4 = true := by decide
         simp [e, h4]
  | k + 5 =>
    have big : 18 < 2 ^ (k + 5) := by
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 5 ≤ k + 5 by omega)
      have h32 : (2 : Nat) ^ 5 = 32 := by decide
      omega
    have e : (18 : Nat).testBit (k + 5) = false := Nat.testBit_eq_false_of_lt big
    simp [e]

private theorem challenge_ack_due_eq (c : conn.Conn B E) :
    conn.Conn.challenge_ack_due iR iM eR eM c =
      ok (TcpLayerTopCloseArriveSyncSpec.challengeAckAvailable c) := by
  unfold conn.Conn.challenge_ack_due
  obtain ⟨diff, hdiff, diffVal⟩ :=
    TcpLayerTopCloseArriveSyncSpec.seq_sub0_spec c.now c.incarnation.challenge.window_ms
  rw [hdiff, bind_ok]
  have restart :
      ((c.incarnation.challenge.count = 0#u32) || (diff >= c.settings.challenge_interval_ms)) =
      TcpLayerTopCloseArriveSyncSpec.challengeWindowRestart c := by
    unfold TcpLayerTopCloseArriveSyncSpec.challengeWindowRestart
    change (decide (c.incarnation.challenge.count = 0#u32) ||
      decide (c.settings.challenge_interval_ms.val ≤ diff.val)) = _
    rw [diffVal]
  unfold TcpLayerTopCloseArriveSyncSpec.challengeAckAvailable
    TcpLayerTopCloseArriveSyncSpec.challengeWindowUsed
  rw [restart]
  cases TcpLayerTopCloseArriveSyncSpec.challengeWindowRestart c <;>
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] <;>
    exact congrArg ok (decide_eq_decide.mpr Iff.rfl)

theorem classify_synReceived (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : SynRecvEnv lwB lwE c a p rs)
    {sg : arrive.Seg} {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {reply : arrive.Reply}
    (t : Nat) (bts : Bytes) (arv : Arrival) (hseg : SegRel sg arv.segment) (ht : t = c.now.val)
    (hrecv : Received net bts (.accept arv.segment))
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hsent : c.send.iss.val < c.send.max.val)
    (hnc : ∀ x : Rx, x.arrival = arv → x.d.verdict = rxVerd c arv.segment → x.d.action = .replyAck →
      c'.ack_owed = true → crossingSynAck p x = true →
      c.send_cold.crossing = .Awaited ∧ seq.wire c.recv.irs = ok sg.seq ∧
      (∃ ack, seq.lift_seq c.send.iss sg.ack = ok ack ∧ c.send.iss < ack ∧ ack ≤ c.send.max) ∧
      (rxInWin c arv.segment = true → c.incarnation.ack_owed = true →
        TcpLayerTopCloseArriveSyncSpec.challengeAckAvailable c = true))
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c')) :
    (Outcome iR iM eR eM rb key net c c' a p rs t bts arv sg sack sack_len reply ∧
      ¬ CrossingTimestampOutcome c c' sg arv reply) ∨ CrossingTimestampOutcome c c' sg arv reply := by
  classical
  by_cases crossing : CrossingTimestampOutcome c c' sg arv reply
  · exact Or.inr crossing
  refine Or.inl ⟨?_, crossing⟩
  obtain ⟨hB, hB2, hW⟩ := recv_bounds env
  have hst := env.state
  have hunsent : user.Conn.syn_ack_unsent iR iM eR eM c = ok false :=
    TcpLayerArrive.syn_ack_unsent_false iR iM eR eM c (.inr (fun e =>
      Nat.ne_of_gt hsent (congrArg UScalar.val e)))
  have hntw : c.state ≠ .TimeWait := by rw [hst]; intro hh; cases hh
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have heff : ∀ act ceHon q samp,
      effectiveRcvWnd a p (openRx c t bts arv act ceHon q samp) = rxRcvWnd c :=
    fun _ _ _ _ => env.eff_wnd _ rfl rfl
  have hunproc := fun act ceHon (hne : act ≠ .process)
      (hce1 : ceHon = true → arv.ce = true ∧ arv.segment.header.flags.rst = false) hcr hact =>
    recvOk_unprocessed_sr rb key net env t bts arv hrecv ht hdisc act ceHon false hne hce1 hcr hact
  by_cases hr : (Flags.ofNat sg.flags.val).rst = true
  · -- An <RST>.
    have hrs : arv.segment.header.flags.rst = true := by rw [hfl]; exact hr
    have crossRst := cross_of_seg p arv (Or.inr hrs)
    obtain ⟨hrep, hreset⟩ := aogw_rst iR iM eR eM c sg bytes sack sack_len ce reply c' h hr
    have hmiss : rxMissing c arv.segment = false := by simp [rxMissing, hrs]
    have hrej : rxPawsRej c arv.segment = false := by simp [rxPawsRej, hrs]
    have hv1 : rxVerd c arv.segment ≠ .rejectSendAck := by
      unfold rxVerd; rw [hmiss, hrej]; simp only [Bool.false_eq_true, ↓reduceIte]; split <;> simp
    have hv2 : rxVerd c arv.segment ≠ .dropMissingTs := by
      unfold rxVerd; rw [hmiss, hrej]; simp only [Bool.false_eq_true, ↓reduceIte]; split <;> simp
    obtain ⟨_, a2, a3⟩ := TcpLayerArrive.arrive_reset_eq iR iM eR eM c c' sg.seq hB hB2 hW hreset
    have hsq : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
    have hseqeq : arv.segment.header.seq = rxRcvNxt c ↔ sg.seq.val = c.recv.next.val % 4294967296 := by
      rw [hseg.seq, rxRcvNxt, TcpLayerArrive.ofNat32_eq, Nat.mod_eq_of_lt hsq]
    have hsub : (UInt32.ofNat sg.seq.val - UInt32.ofNat c.recv.next.val) =
        arv.segment.header.seq - rxRcvNxt c := by rw [hseg.seq]; rfl
    by_cases hq : arv.segment.header.seq = rxRcvNxt c
    · -- At RCV.NXT: `reset` (RFC 9293 section 3.10.7.4, second check).
      have hq' : sg.seq.val = c.recv.next.val % 4294967296 := hseqeq.mp hq
      obtain ⟨pos, hpos, hposv⟩ := TcpLayerAcceptable.ok_of_spec
        (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq hB2)
      have hpn : pos = c.recv.next := by
        apply UScalar.eq_of_val_eq
        rw [hposv]
        exact (TcpLayerAcceptable.at_next _ _ hB hsq).mpr hq'
      have hc1 : arrive.Conn.reset iR iM eR eM c = ok c' := by
        unfold arrive.Conn.arrive_reset at hreset
        rw [hpos, bind_ok, hpn] at hreset
        simpa only [↓reduceIte] using hreset
      obtain ⟨hcold, htw_c, hpas_c, hact_c⟩ := reset_syn_recv_spec iR iM eR eM c c' hst hc1
      have hactOk : ∀ act, act = (if passiveOpen p then RxAction.toListen else RxAction.reset) →
          ActionOk (tcpLocalConfigOf rb key) a p (openRx c t bts arv act false rs.queued none) :=
        fun act hact => actionOk_sr_synced rb key a p _ env.phase env.time_wait hv1 hv2 (Or.inl hrs)
          (sr_rst_at rb key a p _ _ env.phase hrs hq hact)
      cases hftw : c.reopen.from_tw with
      | true =>
        -- Reopened from TIME-WAIT: back to the saved TIME-WAIT (RFC 6191).
        have hsa := env.reopen_saved hftw
        have hpo : passiveOpen p = true := env.passive.mpr (Or.inr hftw)
        refine Outcome.toListenRestore hrep ?_ hftw (htw_c hftw hsa) (crossRst _ rfl)
        refine hunproc .toListen false (by decide) (fun hh => by cases hh) (crossRst _ rfl) (hactOk _ ?_)
        simp [hpo, openRx]
      | false =>
        have hn : ¬ (c.reopen.from_tw = true ∧ c.reopen.saved.isSome = true) := by
          rw [hftw]; intro hh; cases hh.1
        cases hop : c.opened with
        | Passive =>
          -- Opened passively: back to LISTEN.
          have hpo : passiveOpen p = true := env.passive.mpr (Or.inl hop)
          obtain ⟨m, rs', hc1', hm, hr1, hr2⟩ := hpas_c hn hop
          refine Outcome.toListenPassive hrep ?_ hop hftw
            ⟨rs', hr1, hr2,
              fun (hh : arv.segment.header.flags.rst = false) => (by rw [hrs] at hh; cases hh),
              fun (_ : arv.segment.header.flags.rst = true) => ⟨m, hc1', hm, hcold⟩⟩
            (crossRst _ rfl)
          refine hunproc .toListen false (by decide) (fun hh => by cases hh) (crossRst _ rfl) (hactOk _ ?_)
          simp [hpo, openRx]
        | Active =>
          -- Opened actively: the connection is reset.
          have hpo : passiveOpen p = false := by
            cases hpp : passiveOpen p with
            | false => rfl
            | true =>
              rcases env.passive.mp hpp with hh | hh
              · rw [hop] at hh; cases hh
              · rw [hftw] at hh; cases hh
          obtain ⟨m, rs', hc1', hm, hr1, hr2⟩ := hact_c hn hop
          refine Outcome.reset hrep ?_ hq hrs hop hftw
            ⟨hc1, hcold, m, rs', hc1', hm, hr1, hr2⟩ (crossRst _ rfl)
          refine hunproc .reset false (by decide) (fun hh => by cases hh) (crossRst _ rfl) (hactOk _ ?_)
          simp [hpo, openRx]
    · have hq' : sg.seq.val ≠ c.recv.next.val % 4294967296 := fun e => hq (hseqeq.mpr e)
      by_cases hw : rstInCurrentWindow 0 (rxRcvWnd c)
          ((arv.segment.header.seq - rxRcvNxt c).toNat : Int)
      · -- In the window, off RCV.NXT: the challenge ACK (RFC 5961 section 3.2).
        obtain ⟨c1, howe, hc'⟩ := a2 hq' (by rw [hsub]; exact hw)
        obtain ⟨c1', howe', sent, ch, hc1, hlim, hint, hle⟩ :=
          TcpLayerTopCloseArriveSyncSpec.owe_challenge_ack_spec iR iM eR eM c
        rw [howe] at howe'
        have e1 : c1 = c1' := TcpLayerArrive.ok_inj howe'
        rw [hc', e1]
        obtain ⟨hrow, hece, hreply⟩ := challenge_row env.cold env.challenge_le sent ch hle
        rw [← hc1] at hrow hece hreply
        let bit := c1'.incarnation.ack_owed
        let act := if bit then RxAction.replyAck else .dropSilent
        refine Outcome.nonProc act false (!bit) hrep (by dsimp [act]; split <;> simp)
          ?_ hrow hece hreply ?_ (crossRst _ rfl)
        · refine recvOk_unprocessed_sr rb key net env t bts arv hrecv ht hdisc act false (!bit)
            (ite_ne_process _) (by simp) (crossRst _ rfl) ?_
          refine actionOk_sr_synced rb key a p _ env.phase env.time_wait hv1 hv2 (Or.inl hrs) ?_
          refine synced_rst_challenge rb key a p _ _ hrs hq ?_ (challengeOk_of rb key bit)
          have window := heff act false rs.queued none
          change rstInCurrentWindow 0 (effectiveRcvWnd a p (openRx c t bts arv act false rs.queued none))
            ((arv.segment.header.seq - rxRcvNxt c).toNat : Int)
          rw [window]
          exact hw
        · intro held
          have noAck : c1'.incarnation.ack_owed = false := by simpa [bit] using held
          exact ⟨by simp [act, bit, noAck], rfl, c1', by rw [← e1]; exact howe, noAck⟩
      · -- Outside the window: dropped.
        have hcc : c' = c := a3 hq' (by rw [hsub]; exact hw)
        rw [hcc]
        refine Outcome.nonProc .dropSilent false false hrep (Or.inl rfl) ?_
          (NonProcRow.owing env.cold env.challenge_le c.ack_owed c.owes id id) (by simp)
          (fun hh => by cases hh) (by simp) (crossRst _ rfl)
        refine hunproc .dropSilent false (by decide) (fun hh => by cases hh) (crossRst _ rfl) ?_
        refine actionOk_sr_synced rb key a p _ env.phase env.time_wait hv1 hv2 (Or.inl hrs) ?_
        refine synced_rst_drop rb key a p _ _ hrs hq ?_ rfl
        rw [openRxWithThrottle_false, heff]; exact hw
  · -- Not an <RST>.
    have hr' : (Flags.ofNat sg.flags.val).rst = false := Bool.eq_false_iff.mpr hr
    have hrs : arv.segment.header.flags.rst = false := by rw [hfl]; exact hr'
    by_cases hm : missingStamp c sg = true
    · -- RFC 7323 section 3.2: no TSopt.
      obtain ⟨hrep, hcc⟩ := aogw_missing iR iM eR eM c sg bytes sack sack_len ce reply c' h hr' hunsent hm
      rw [hcc]
      have hmiss : rxMissing c arv.segment = true := by rw [← missingStamp_eq c hseg hrs]; exact hm
      have hv : rxVerd c arv.segment = .dropMissingTs := by simp [rxVerd, hmiss]
      have crossD := cross_of_act p c t bts arv .dropSilent false rs.queued none false
        (by decide) (by decide)
      refine Outcome.nonProc .dropSilent false false hrep (Or.inl rfl) ?_
        (NonProcRow.owing env.cold env.challenge_le c.ack_owed c.owes id id) (by simp)
        (fun hh => by cases hh) (by simp) crossD
      exact hunproc .dropSilent false (by decide) (fun hh => by cases hh) crossD
        (actionOk_sr_missing rb key a p _ env.phase env.time_wait hv rfl)
    · have hm' : missingStamp c sg = false := Bool.eq_false_iff.mpr hm
      have hmiss : rxMissing c arv.segment = false := by
        rw [← missingStamp_eq c hseg hrs]; exact hm'
      obtain ⟨L, W, isAcc, ls, hL, hW', hacc, hls, hpaws_case, hout_case⟩ :=
        aogw_checks iR iM eR eM c sg bytes sack sack_len ce reply c' h hr' hunsent hm'
      obtain ⟨W', hW'', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
      rw [hW'] at hW''
      have hWe : W = W' := TcpLayerArrive.ok_inj hW''
      rw [← hWe] at hWv
      have hacc_eq : isAcc = rxInWin c arv.segment :=
        acceptable_eq c hseg hB hB2 hW L W isAcc hL hWv hacc
      have hzw_iff := zeroWindowAllow_iff c hseg hB hB2 W ls hWv hls
      have hprej := pawsRejects_eq c hseg
      by_cases hp : pawsRejects c sg = true
      · -- PAWS R1.
        obtain ⟨hrep, hcc⟩ := hpaws_case hp
        rw [hcc]
        have hrej : rxPawsRej c arv.segment = true := by rw [← hprej]; exact hp
        have hv : rxVerd c arv.segment = .rejectSendAck := by simp [rxVerd, hmiss, hrej]
        have crossP := cross_of_reject p c t bts arv .replyAck false rs.queued none false hv
        refine Outcome.nonProc .replyAck false false hrep (Or.inr rfl) ?_
          (NonProcRow.owing env.cold env.challenge_le true true (fun _ => rfl) (fun _ => rfl))
          (by simp) (fun _ => ⟨rfl, rfl⟩) (by simp) crossP
        exact hunproc .replyAck false (by decide) (fun hh => by cases hh) crossP
          (actionOk_sr_reject rb key a p _ env.phase env.time_wait hv rfl)
      · have hp' : pawsRejects c sg = false := Bool.eq_false_iff.mpr hp
        have hrej : rxPawsRej c arv.segment = false := by rw [← hprej]; exact hp'
        have hv1 : rxVerd c arv.segment ≠ .rejectSendAck := by
          unfold rxVerd; rw [hmiss, hrej]; simp only [Bool.false_eq_true, ↓reduceIte]; split <;> simp
        have hv2 : rxVerd c arv.segment ≠ .dropMissingTs := by
          unfold rxVerd; rw [hmiss, hrej]; simp only [Bool.false_eq_true, ↓reduceIte]; split <;> simp
        by_cases hgo : isAcc = true ∨ zeroWindowAllow c sg W ls = true
        · have hpass : ChecksPass iR iM eR eM c sg := by
            refine ⟨hp', fun L' W'' isAcc' ls' hL' hW''' hacc' hls' => ?_⟩
            rw [hL] at hL'; obtain rfl := TcpLayerArrive.ok_inj hL'
            rw [hW'] at hW'''; obtain rfl := TcpLayerArrive.ok_inj hW'''
            rw [hacc] at hacc'; obtain rfl := TcpLayerArrive.ok_inj hacc'
            rw [hls] at hls'; obtain rfl := TcpLayerArrive.ok_inj hls'
            exact hgo
          have hpass_spec : arv.segment.header.flags.rst = true ∨ rxInWin c arv.segment = true ∨
              (rxRcvWnd c = 0 ∧ arv.segment.header.flags.syn = false ∧
                (arv.segment.header.seq = rxRcvNxt c ∨
                  (arv.segment.header.flags.ack = true ∧
                    arv.segment.header.seq = rxRcvNxt c + 1))) := by
            rcases hgo with hg | hg
            · exact Or.inr (Or.inl (by rw [← hacc_eq]; exact hg))
            · obtain ⟨hw0, hsy, hsq⟩ := hzw_iff.mp hg
              refine Or.inr (Or.inr ⟨hw0, hsy, ?_⟩)
              rcases hsq with ⟨h1, _⟩ | ⟨h1, h2⟩
              · exact Or.inl h1
              · exact Or.inr ⟨h2, h1⟩
          have hstage := fun (hpost : PostSyn iR iM eR eM c sg c) =>
            classify_ack_stage rb key net lwB lwE env t bts arv hseg ht hrecv hdisc h hr'
              hunsent hm' hpass hv1 hv2 hpass_spec hpost
          by_cases hsyn : (Flags.ofNat sg.flags.val).syn = true
          · -- The SYN check (RFC 9293 section 3.10.7.4, fourth check).
            have hss : arv.segment.header.flags.syn = true := by rw [hfl]; exact hsyn
            have hin : rxInWin c arv.segment = true := by
              rcases hgo with hg | hg
              · rw [← hacc_eq]; exact hg
              · obtain ⟨-, hsy, -⟩ := hzw_iff.mp hg
                rw [hss] at hsy; cases hsy
            obtain ⟨hrep, hsy1⟩ :=
              aogw_syn_handled iR iM eR eM c sg bytes sack sack_len ce reply c' h hr' hunsent hm' hpass hsyn
            obtain ⟨htwcase, hpascase, hactcase⟩ := arrive_open_syn_syn_recv_spec iR iM eR eM c sg hst
            have hlistenOk : passiveOpen p = true →
                RecvOk net (tcpLocalConfigOf rb key) a p
                  (openRx c t bts arv .toListen false rs.queued none) := fun hpo =>
              hunproc .toListen false (by decide) (fun hh => by cases hh)
                (cross_of_act p c t bts arv .toListen false rs.queued none false (by decide) (by decide))
                (actionOk_sr_synced rb key a p _ env.phase env.time_wait hv1 hv2 hpass_spec
                  (sr_syn_listen rb key a p _ _ env.phase hpo hrs hss rfl))
            cases hftw : c.reopen.from_tw with
            | true =>
              -- Reopened from TIME-WAIT: back to the saved TIME-WAIT.
              have hsa := env.reopen_saved hftw
              have hpo : passiveOpen p = true := env.passive.mpr (Or.inr hftw)
              obtain ⟨c2, hrtw, hsy2⟩ := htwcase hftw hsa
              rw [hsy1] at hsy2
              have e2 : c' = c2 := TcpLayerArrive.ok_inj hsy2
              rw [e2]
              exact Outcome.toListenRestore hrep (hlistenOk hpo) hftw hrtw
                (cross_of_act p c t bts arv .toListen false rs.queued none false (by decide) (by decide))
            | false =>
              have hn : ¬ (c.reopen.from_tw = true ∧ c.reopen.saved.isSome = true) := by
                rw [hftw]; intro hh; cases hh.1
              cases hop : c.opened with
              | Passive =>
                -- Opened passively: back to LISTEN.
                have hpo : passiveOpen p = true := env.passive.mpr (Or.inl hop)
                obtain ⟨rs', hsy2, hr1, hr2⟩ := hpascase hn hop
                rw [hsy1] at hsy2
                have e2 := TcpLayerArrive.ok_inj hsy2
                rw [e2]
                exact Outcome.toListenPassive hrep (hlistenOk hpo) hop hftw
                  ⟨rs', hr1, hr2, fun (_ : arv.segment.header.flags.rst = false) => rfl,
                    fun (hh : arv.segment.header.flags.rst = true) => by rw [hrs] at hh; cases hh⟩
                  (cross_of_act p c t bts arv .toListen false rs.queued none false (by decide) (by decide))
              | Active =>
                -- Opened actively: the crossing mark, then the challenge ACK (RFC 5961
                -- section 4.2).
                have hpo : passiveOpen p = false := by
                  cases hpp : passiveOpen p with
                  | false => rfl
                  | true =>
                    rcases env.passive.mp hpp with hh | hh
                    · rw [hop] at hh; cases hh
                    · rw [hftw] at hh; cases hh
                obtain ⟨_, _, _, unaBound, _, _⟩ := send_bounds env
                have hI : c.incarnation.send.iss.val < 2 ^ 62 := by
                  rw [← env.una_iss]; exact unaBound
                obtain ⟨c0, hc0, hmark⟩ := crossing_challenged_run iR iM eR eM c sg hI
                obtain ⟨cc, hcc1, hsy2⟩ := hactcase hn hop c0 hc0
                rw [hsy1] at hsy2
                have e2 := TcpLayerArrive.ok_inj hsy2
                obtain ⟨c1', howe', sent, ch, hc1, hlim, hint, hle, hsentAv, -, -⟩ :=
                  TcpLayerTopCloseArriveSyncSpec.owe_challenge_ack_window_spec iR iM eR eM c0
                rw [hcc1] at howe'
                have e3 : cc = c1' := TcpLayerArrive.ok_inj howe'
                rw [e3] at e2
                rcases hmark with same | ⟨hackf, hdue, _, haw, hpeer, ack, hlift, hlo, hhi, hshape⟩
                · subst c0
                  rw [e2]
                  obtain ⟨hrow, hece, hreply⟩ := challenge_row env.cold env.challenge_le sent ch hle
                  rw [← hc1] at hrow hece hreply
                  let bit := c1'.incarnation.ack_owed
                  let act := if bit then RxAction.replyAck else .dropSilent
                  -- An ACK answers the SYN only when one is owed after it: then the
                  -- caller's `hnc`.
                  have crossS : crossingSynAck p
                      (openRxWithThrottle c t bts arv act false rs.queued none (!bit)) = false := by
                    cases hb : c1'.incarnation.ack_owed with
                    | false =>
                      exact cross_of_act p c t bts arv act false rs.queued none (!bit)
                        (by simp [act, bit, hb]) (by simp [act, bit, hb])
                    | true =>
                      -- A crossing SYN,ACK meets the native tests and finds the challenge
                      -- ACK available: `crossing_syn_ack_challenged` would have marked it.
                      cases hcs : crossingSynAck p
                          (openRxWithThrottle c t bts arv act false rs.queued none (!bit)) with
                      | false => rfl
                      | true =>
                        exfalso
                        obtain ⟨aw, peer, ⟨ack, lifted, lo, hi⟩, avail⟩ :=
                          hnc _ rfl rfl (by simp [openRxWithThrottle, openRx, act, bit, hb])
                            (by rw [e2, ite_eq_left_of_eq_true _ _ (eq_true hb)]; exact hb) hcs
                        have hackf : (Flags.ofNat sg.flags.val).ack = true := by
                          rw [← hfl]; exact (synAck_of_crossingSynAck hcs).2
                        obtain ⟨due, hdue, heq⟩ := TcpLayerArrive.crossing_challenged_eq iR iM eR eM c sg
                        -- With no ACK owed before, the ACK owed after is the challenge ACK.
                        have availT : TcpLayerTopCloseArriveSyncSpec.challengeAckAvailable c = true := by
                          cases hco : c.incarnation.ack_owed with
                          | true => exact avail hin hco
                          | false =>
                            have h1 : c1'.incarnation.ack_owed =
                                (if sent then true else c.incarnation.ack_owed) := by rw [hc1]
                            rw [hb, hco] at h1
                            cases hs : sent with
                            | true => rw [← hsentAv]; exact hs
                            | false => simp [hs] at h1
                        have hdueT : due = true := by
                          rw [challenge_ack_due_eq] at hdue
                          rw [← TcpLayerArrive.ok_inj hdue]; exact availT
                        rw [heq, hackf, hdueT] at hc0
                        simp only [Bool.and_self, ↓reduceIte] at hc0
                        have marked := (TcpLayerArrive.crossing_arrived_result iR iM eR eM c sg ack hst aw
                          peer lifted ⟨lo, hi⟩).symm.trans hc0
                        have hcr : conn.Crossing.Arrived = conn.Crossing.Awaited :=
                          (congrArg (fun r : conn.Conn B E => r.incarnation.send_cold.crossing)
                            (TcpLayerArrive.ok_inj marked)).trans aw
                        cases hcr
                  refine Outcome.nonProc act false (!bit) hrep (by dsimp [act]; split <;> simp)
                    ?_ hrow hece hreply ?_ crossS
                  · refine recvOk_unprocessed_sr rb key net env t bts arv hrecv ht hdisc act false
                      (!bit) (ite_ne_process _) (by simp) crossS ?_
                    refine actionOk_sr_synced rb key a p _ env.phase env.time_wait hv1 hv2 hpass_spec ?_
                    exact sr_syn_challenge rb key a p _ _ env.phase hpo hrs hss (challengeOk_of rb key bit)
                  · intro held
                    have noAck : c1'.incarnation.ack_owed = false := by simpa [bit] using held
                    exact ⟨by simp [act, bit, noAck], rfl, c1', by rw [← e3]; exact hcc1, noAck⟩
                · -- The crossing SYN,ACK, marked: not an ordinary outcome.
                  subst hshape
                  have avail : TcpLayerTopCloseArriveSyncSpec.challengeAckAvailable c = true := by
                    rw [challenge_ack_due_eq] at hdue
                    exact TcpLayerArrive.ok_inj hdue
                  have hsentT : sent = true := hsentAv.trans avail
                  obtain ⟨hrow, -, -⟩ := challenge_row
                    (c := { c with incarnation.send_cold := { c.incarnation.send_cold with crossing := .Arrived } })
                    env.cold env.challenge_le sent ch hle
                  rw [← hc1] at hrow
                  have owedAck : c1'.incarnation.ack_owed = true := by
                    rw [hc1, hsentT]; rfl
                  refine (crossing ⟨hrep, crossing_mask_of_flags sg.flags hsyn hackf, hst, haw, hpeer,
                    ⟨ack, hlift, hlo, hhi⟩, Or.inr ⟨hin, avail⟩, ?_, ?_, hrs, hv1, hv2⟩).elim
                  · rw [e2]; exact hrow
                  · have hif : (if c1'.ack_owed = true then { c1' with owes := true } else c1') =
                        { c1' with owes := true } := ite_eq_left_of_eq_true _ _ (eq_true owedAck)
                    rw [e2, hif]
                    exact ⟨rfl, owedAck⟩
          · have hsyn' : (Flags.ofNat sg.flags.val).syn = false := Bool.eq_false_iff.mpr hsyn
            exact hstage ⟨hsyn', rfl⟩
        · -- Not acceptable, no zero-window allowance: an ACK is owed.
          have hgo' : isAcc = false ∧ zeroWindowAllow c sg W ls = false := by
            constructor
            · cases hh : isAcc
              · rfl
              · exact absurd (Or.inl hh) hgo
            · cases hh : zeroWindowAllow c sg W ls
              · rfl
              · exact absurd (Or.inr hh) hgo
          obtain ⟨hrep, crossed, hcrossed, htwa⟩ := hout_case hp' hgo'.1 hgo'.2
          let challenge : conn.Conn B E := { c with owes := true, incarnation.ack_owed := true }
          have hinw : rxInWin c arv.segment = false := by rw [← hacc_eq]; exact hgo'.1
          have hv : rxVerd c arv.segment = .outsideWindow := by
            simp [rxVerd, hmiss, hrej, hinw]
          by_cases quiet : crossed = challenge
          · rw [quiet] at htwa
            obtain ⟨-, htw2⟩ := TcpLayerArrive.time_wait_again_eq iR iM eR eM
              { c with owes := true, incarnation.ack_owed := true } c' sg.flags sg.seq
              sg.text hB2 htwa
            have hcc : c' = { c with owes := true, incarnation.ack_owed := true } :=
              htw2 (fun hh => hntw hh.1)
            -- A crossing SYN,ACK meets the native tests: `crossing_syn_ack_arrived` would
            -- have marked it.
            have crossO : crossingSynAck p
                (openRxWithThrottle c t bts arv .replyAck false rs.queued none false) = false := by
              cases hcs : crossingSynAck p
                  (openRxWithThrottle c t bts arv .replyAck false rs.queued none false) with
              | false => rfl
              | true =>
                exfalso
                obtain ⟨aw, peer, ⟨ack, lifted, lo, hi⟩, -⟩ :=
                  hnc _ rfl rfl rfl (by rw [hcc]) hcs
                obtain ⟨hsyn1, hack1⟩ := synAck_of_crossingSynAck hcs
                have mask : sg.flags &&& (arrive.SYN ||| arrive.ACK) = (arrive.SYN ||| arrive.ACK) :=
                  crossing_mask_of_flags sg.flags (by rw [← hfl]; exact hsyn1) (by rw [← hfl]; exact hack1)
                simp only [mask, ↓reduceIte] at hcrossed
                have marked := (TcpLayerArrive.crossing_arrived_result iR iM eR eM challenge sg ack hst aw
                  peer lifted ⟨lo, hi⟩).symm.trans hcrossed
                have hcr : conn.Crossing.Arrived = conn.Crossing.Awaited :=
                  (congrArg (fun r : conn.Conn B E => r.incarnation.send_cold.crossing)
                    ((TcpLayerArrive.ok_inj marked).trans quiet)).trans aw
                cases hcr
            rw [hcc]
            refine Outcome.nonProc .replyAck false false hrep (Or.inr rfl) ?_
              (NonProcRow.owing env.cold env.challenge_le true true (fun _ => rfl) (fun _ => rfl))
              (by simp) (fun _ => ⟨rfl, rfl⟩) (by simp) crossO
            refine hunproc .replyAck false (by decide) (fun hh => by cases hh) crossO ?_
            refine actionOk_sr_outside rb key a p _ env.phase env.time_wait
              (by show rxVerd c arv.segment ≠ _; rw [hv]; decide)
              (by show rxVerd c arv.segment ≠ _; rw [hv]; decide) hrs hinw ?_ rfl
            rintro ⟨hw0, hsy, hsq, hu⟩
            have : zeroWindowAllow c sg W ls = true := hzw_iff.mpr ⟨hw0, hsy, Or.inl ⟨hsq, Or.inr hu⟩⟩
            rw [hgo'.2] at this; cases this
          · have mask : sg.flags &&& (arrive.SYN ||| arrive.ACK) = (arrive.SYN ||| arrive.ACK) := by
              by_contra missing
              simp only [missing, ↓reduceIte] at hcrossed
              exact quiet (TcpLayerArrive.ok_inj hcrossed).symm
            simp only [mask, ↓reduceIte] at hcrossed
            obtain ⟨_, _, _, unaBound, _, _⟩ := send_bounds env
            have bound : challenge.incarnation.send.iss.val < 2 ^ 62 := by
              change c.send.iss.val < 2 ^ 62
              rw [← env.una_iss]
              exact unaBound
            obtain ⟨observed, run, guard⟩ :=
              TcpLayerArrive.crossing_arrived_run iR iM eR eM challenge sg bound
            have observedEq : observed = crossed := TcpLayerArrive.ok_inj (run.symm.trans hcrossed)
            subst observed
            rcases guard with unchanged | ⟨state, awaited, peer, ack, liftedAck, low, high, shape⟩
            · exact (quiet unchanged).elim
            have recvBound : crossed.recv.next.val < 2 ^ 62 := by rw [shape]; exact hB2
            obtain ⟨_, unchanged⟩ := TcpLayerArrive.time_wait_again_eq iR iM eR eM
              crossed c' sg.flags sg.seq sg.text recvBound htwa
            have final : c' = crossed := unchanged (fun rejected => by
              apply hntw
              simpa only [shape, challenge] using rejected.1)
            refine (crossing ⟨hrep, mask, hst, awaited, peer, ⟨ack, liftedAck, low, high⟩, Or.inl hv,
              ?_, ?_, hrs, by rw [hv]; decide, by rw [hv]; decide⟩).elim
            · rw [final, shape]
              exact NonProcRow.owing (c := crossingMarked c) env.cold env.challenge_le true true
                (fun _ => rfl) (fun _ => rfl)
            · rw [final, shape]
              exact ⟨rfl, rfl⟩


#print axioms classify_synReceived

end TcpLayerTopHandshakeSynRecvClassify
