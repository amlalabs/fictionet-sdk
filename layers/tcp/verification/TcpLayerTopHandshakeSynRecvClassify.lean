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
  have h1 : seq.CYCLE.val ≤ c.recv.irs.val := env.open_wf.recv_cycle
  have h2 : c.recv.irs.val ≤ c.recv.next.val := env.open_wf.recv_irs_nxt
  have h3 : c.recv.next.val < seq.LIMIT.val := env.open_wf.recv_nxt_lim
  have h4 : c.recv.edge.val - c.recv.next.val ≤ 1073741824 := env.open_wf.recv_win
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
  have h1 : seq.CYCLE.val ≤ c.send.iss.val := env.open_wf.send_cycle
  have h2 : c.send.iss.val ≤ c.send.una.val := env.open_wf.send_iss_una
  have h3 : c.send.una.val ≤ c.send.next.val := env.open_wf.send_una_nxt
  have h4 : c.send.next.val ≤ c.send.max.val := env.open_wf.send_nxt_max
  have h5 : c.send.max.val < seq.LIMIT.val := env.open_wf.send_max_lim
  have h6 : c.send.max.val - c.send.una.val ≤ 1073741826 := env.open_wf.send_span
  have h7 : c.send.max_window.val ≤ 1073725440 := env.open_wf.send_max_win
  have h8 : c.agreed.send_shift.val ≤ 14 := env.open_wf.send_shift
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
    (hnc : ∀ x : Rx, x.arrival = arv → crossingSynAck p x = false)
    (hce : ce = true → arv.ce = true)
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hr' : (Flags.ofNat sg.flags.val).rst = false)
    (hm' : missingStamp c sg = false)
    (hpass : ChecksPass iR iM eR eM c sg)
    (hv1 : rxVerd c arv.segment ≠ .rejectSendAck) (hv2 : rxVerd c arv.segment ≠ .dropMissingTs)
    (hpass_spec : arv.segment.header.flags.rst = true ∨ rxInWin c arv.segment = true ∨
      (rxRcvWnd c = 0 ∧ arv.segment.header.flags.syn = false ∧
        (arv.segment.header.seq = rxRcvNxt c ∨
          (arv.segment.header.flags.ack = true ∧ arv.segment.header.seq = rxRcvNxt c + 1))))
    (hpost : PostSyn iR iM eR eM c sg c)
    (hsynR : arv.segment.header.flags.syn = false ∨
      (passiveOpen p = true ∧ inRange32 (rxRcvNxt c) (rxRcvWnd c) arv.segment.header.seq = false)) :
    Outcome iR iM eR eM rb key net c c' a p rs t bts arv sg sack sack_len reply := by
  have hrs : arv.segment.header.flags.rst = false := by rw [hseg.flags]; exact hr'
  obtain ⟨_, hB2, _⟩ := recv_bounds env
  have hsynX : ∀ act ceHon q samp,
      (openRx c t bts arv act ceHon q samp).seg.header.flags.syn = false ∨
        (passiveOpen p = true ∧ synInWindow a p (openRx c t bts arv act ceHon q samp) = false) := by
    intro act ceHon q samp
    rcases hsynR with h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by rw [synInWindow_open env]; exact h2⟩
  have hunproc := fun act ceHon (hne : act ≠ .process)
      (hce1 : ceHon = true → arv.ce = true ∧ arv.segment.header.flags.rst = false) hact =>
    recvOk_unprocessed_sr rb key net env t bts arv hrecv ht hdisc hnc act ceHon hne hce1 hact
  by_cases hack : (Flags.ofNat sg.flags.val).ack = true
  · -- The ACK check.
    have has : arv.segment.header.flags.ack = true := by rw [hseg.flags]; exact hack
    obtain ⟨step, c2, hstep, hng, hg⟩ :=
      aogw_ack iR iM eR eM c sg bytes sack sack_len ce reply c' c h hr' hm' hpass hpost hack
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
    by_cases hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val
    · by_cases hpast : c.send.una.val < ack.val
      · -- Past SND.UNA: ESTABLISHED (or FIN-WAIT-1), the segment goes on.
        obtain ⟨w, mw, wl1, cm, hwv, hmwv, hwl1, hdef, hcms, heq⟩ := hproc hrange.1 hrange.2 hpast
        refine Outcome.process ⟨hv1, hv2⟩ ⟨hrs, has⟩ (fun ceHon q samp => ?_)
          ⟨ack, w, mw, wl1, cm, step, c2, hack_l, hpast, hrange.2, hrange.1, hwv, hmwv, hwl1, hdef, hcms,
            by rw [← heq]; exact hstep, hng, fun hs => (hg hs).1⟩
        refine actionOk_sr_synced rb key a p _ env.phase env.time_wait hv1 hv2 hpass_spec ?_
        refine sr_ack rb key a p _ _ env.phase hrs (hsynX _ _ _ _) has ?_
        show RxAction.process = ackAction true true (sndState a p).una (sndState a p).nxt
          (sndState a p).maxWnd arv.segment.header.ack
        rw [haa, ite_eq_left_of_eq_true _ _ (eq_true hrange),
          ite_eq_left_of_eq_true _ _ (eq_true hpast)]
      · -- At or below SND.UNA: the reset <SEQ=SEG.ACK><CTL=RST>.
        have hrst_eq := hrst hrange.1 hrange.2 (by omega)
        rw [hrst_eq] at hstep
        obtain ⟨e1, e2⟩ := ok_pair_inj hstep
        obtain ⟨hrep, hcc⟩ := hng (by rw [← e1]; intro hh; cases hh)
        refine Outcome.replyRst (by rw [hrep, ← e1]; rfl) ?_ hrst_eq (by rw [hcc, ← e2]) has hrs
          ⟨ack, hack_l, hrange.1, by omega⟩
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
      refine Outcome.nonProc (hce_ecn := (fun marked => by cases marked)) .replyAck false (by rw [hrep, ← e1]; rfl) (Or.inr rfl) ?_
        (NonProcRow.owing env.cold env.challenge_le true (true || c.owes) (fun _ => rfl)
          (fun _ => by simp))
        (by simp) (fun _ => ⟨by simp, rfl⟩)
      refine hunproc .replyAck false (by decide) (fun hh => by cases hh) ?_
      refine actionOk_sr_synced rb key a p _ env.phase env.time_wait hv1 hv2 hpass_spec ?_
      refine sr_ack rb key a p _ _ env.phase hrs (hsynX _ _ _ _) has ?_
      show RxAction.replyAck = ackAction true true (sndState a p).una (sndState a p).nxt
        (sndState a p).maxWnd arv.segment.header.ack
      rw [haa, ite_eq_right_of_eq_false _ _ (eq_false hrange)]
  · -- No <ACK>: dropped; the CE mark taken (RFC 3168 section 6.1.3).
    have hack' : (Flags.ofNat sg.flags.val).ack = false := Bool.eq_false_iff.mpr hack
    have has : arv.segment.header.flags.ack = false := by rw [hseg.flags]; exact hack'
    obtain ⟨hrep, hce_on, hce_off⟩ :=
      aogw_no_ack iR iM eR eM c sg bytes sack sack_len ce reply c' c h hr' hm' hpass hpost hack'
    have hact : ∀ ceHon, ActionOk (tcpLocalConfigOf rb key) a p
        (openRx c t bts arv .dropSilent ceHon rs.queued none) := fun ceHon =>
      actionOk_sr_synced rb key a p _ env.phase env.time_wait hv1 hv2 hpass_spec
        (sr_no_ack rb key a p _ _ env.phase hrs (hsynX _ _ _ _) has rfl)
    by_cases hcon : ce = true ∧ c.agreed.ecn = .On
    · have hrf := hce_on hcon
      obtain ⟨cm, hrf', hdef, hsound⟩ := TcpLayerTopCloseArriveSpec.refresh_cold_mask_spec
        iR iM eR eM { c with ecn := { c.ecn with ece_owed := true } }
      rw [hrf] at hrf'
      have hcm : c' = { { c with ecn := { c.ecn with ece_owed := true } } with cold_mask := cm } :=
        TcpLayerArrive.ok_inj hrf'
      rw [hcm]
      refine Outcome.nonProc (hce_ecn := (fun _ => hcon.2)) .dropSilent true hrep (Or.inl rfl) ?_
        ⟨rfl, id, id, env.challenge_le, ⟨rfl, rfl⟩, hdef, hsound⟩ (by simp)
        (fun hh => by cases hh)
      exact hunproc .dropSilent true (by decide) (fun _ => ⟨hce hcon.1, hrs⟩) (hact true)
    · have hcc := hce_off hcon
      rw [hcc]
      refine Outcome.nonProc (hce_ecn := (fun marked => by cases marked)) .dropSilent false hrep (Or.inl rfl) ?_
        (NonProcRow.owing env.cold env.challenge_le c.ack_owed c.owes id id) (by simp)
        (fun hh => by cases hh)
      exact hunproc .dropSilent false (by decide) (fun hh => by cases hh) (hact false)

/-! ## The classifier -/

/-- The actual outside-window reply can complete timestamp negotiation on a
crossing SYN,ACK. The changed result carries the emitted offer, the sequence
checks, and the exact row that remains in SYN-RECEIVED. -/
structure CrossingTimestampOutcome (c c' : conn.Conn B E) (sg : arrive.Seg)
    (arv : Arrival) (reply : arrive.Reply) : Prop where
  reply_none : reply = .None
  outside : rxVerd c arv.segment = .outsideWindow
  flags : sg.flags &&& (arrive.SYN ||| arrive.ACK) = (arrive.SYN ||| arrive.ACK)
  syn_received : c.state = .SynReceived
  offered : c.send_cold.crossing_ts_offer = true
  peer : seq.wire c.recv.irs = ok sg.seq
  written : ∃ ack value echo sendMss cwndMss,
    seq.lift_seq c.send.iss sg.ack = ok ack ∧
    c.send.iss < ack ∧ ack ≤ c.send.max ∧ sg.stamps = some (value, echo) ∧
    sendMss.val = c.agreed.send_mss.val - arrive.TIMESTAMPS_LEN.val ∧
    cwndMss.val = c.congestion.mss.val - arrive.TIMESTAMPS_LEN.val ∧
    c' = { c with
      owes := true
      ack_owed := true
      ts_recent := value
      agreed := { c.agreed with send_mss := sendMss, stamps := .On }
      congestion := { c.congestion with mss := cwndMss }
      karn := { c.karn with active := false }
      send_cold := { c.send_cold with crossing_ts_offer := false }
      recv_cold := { c.recv_cold with ts_recent_at := c.now }
    }

theorem classify_synReceived (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : SynRecvEnv lwB lwE c a p rs)
    {sg : arrive.Seg} {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {reply : arrive.Reply}
    (t : Nat) (bts : Bytes) (arv : Arrival) (hseg : SegRel sg arv.segment) (ht : t = c.now.val)
    (hrecv : Received net bts (.accept arv.segment))
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hnc : ¬ CrossingTimestampOutcome c c' sg arv reply →
      ∀ x : Rx, x.arrival = arv → crossingSynAck p x = false)
    (hce : ce = true → arv.ce = true)
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c')) :
    (Outcome iR iM eR eM rb key net c c' a p rs t bts arv sg sack sack_len reply ∧
      ¬ CrossingTimestampOutcome c c' sg arv reply) ∨ CrossingTimestampOutcome c c' sg arv reply := by
  classical
  by_cases crossing : CrossingTimestampOutcome c c' sg arv reply
  · exact Or.inr crossing
  refine Or.inl ⟨?_, crossing⟩
  have ordinary := hnc crossing
  obtain ⟨hB, hB2, hW⟩ := recv_bounds env
  have hst := env.state
  have hntw : c.state ≠ .TimeWait := by rw [hst]; intro hh; cases hh
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have heff : ∀ act ceHon q samp,
      effectiveRcvWnd a p (openRx c t bts arv act ceHon q samp) = rxRcvWnd c :=
    fun _ _ _ _ => env.eff_wnd _ rfl rfl
  have hunproc := fun act ceHon (hne : act ≠ .process)
      (hce1 : ceHon = true → arv.ce = true ∧ arv.segment.header.flags.rst = false) hact =>
    recvOk_unprocessed_sr rb key net env t bts arv hrecv ht hdisc ordinary act ceHon hne hce1 hact
  by_cases hr : (Flags.ofNat sg.flags.val).rst = true
  · -- An <RST>.
    have hrs : arv.segment.header.flags.rst = true := by rw [hfl]; exact hr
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
      obtain ⟨pos, -, c0, hpos, -, harr, hres, -, -⟩ :=
        TcpLayerTopHandshakeSynRecvSpecs.arrive_reset_syn_recv_spec iR iM eR eM c sg.seq hst hB2
      rw [hreset] at harr
      have hcc : c' = c0 := TcpLayerArrive.ok_inj harr
      obtain ⟨pos', hpos', hposv⟩ := TcpLayerAcceptable.ok_of_spec
        (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq hB2)
      rw [hpos] at hpos'
      have hpe : pos = pos' := TcpLayerArrive.ok_inj hpos'
      have hpn : pos = c.recv.next := by
        apply UScalar.eq_of_val_eq
        rw [hpe, hposv]
        exact (TcpLayerAcceptable.at_next _ _ hB hsq).mpr hq'
      have hrst_ok := hres hpn
      obtain ⟨c1, hc1, hcold, htw_c, hpas_c, hact_c⟩ :=
        TcpLayerTopHandshakeSynRecvSpecs.reset_syn_recv_spec iR iM eR eM c hst
      have e1 : c0 = c1 := TcpLayerArrive.ok_inj (hrst_ok.symm.trans hc1)
      rw [hcc, e1]
      have hactOk : ∀ act, act = (if passiveOpen p then RxAction.toListen else RxAction.reset) →
          ActionOk (tcpLocalConfigOf rb key) a p (openRx c t bts arv act false rs.queued none) :=
        fun act hact => actionOk_sr_synced rb key a p _ env.phase env.time_wait hv1 hv2 (Or.inl hrs)
          (sr_rst_at rb key a p _ _ env.phase hrs hq hact)
      cases hftw : c.reopen.from_tw with
      | true =>
        -- Reopened from TIME-WAIT: back to the saved TIME-WAIT (RFC 6191).
        have hsa := env.reopen_saved hftw
        have hpo : passiveOpen p = true := env.passive.mpr (Or.inr hftw)
        refine Outcome.toListenRestore hrep ?_ hftw (htw_c hftw hsa)
        refine hunproc .toListen false (by decide) (fun hh => by cases hh) (hactOk _ ?_)
        simp [hpo]
      | false =>
        have hn : ¬ (c.reopen.from_tw = true ∧ c.reopen.saved.active = true) := by
          rw [hftw]; intro hh; cases hh.1
        cases hop : c.opened with
        | Passive =>
          -- Opened passively: back to LISTEN.
          have hpo : passiveOpen p = true := env.passive.mpr (Or.inl hop)
          obtain ⟨m, rs', hc1', hm, hr1, hr2, hr3⟩ := hpas_c hn hop
          refine Outcome.toListenPassive hrep ?_ hop hftw
            ⟨rs', hr1, hr2, hr3,
              fun (hh : arv.segment.header.flags.rst = false) => (by rw [hrs] at hh; cases hh),
              fun (_ : arv.segment.header.flags.rst = true) => ⟨m, by rw [hc1']; rfl, hm, hcold⟩⟩
          refine hunproc .toListen false (by decide) (fun hh => by cases hh) (hactOk _ ?_)
          simp [hpo]
        | Active =>
          -- Opened actively: the connection is reset.
          have hpo : passiveOpen p = false := by
            cases hpp : passiveOpen p with
            | false => rfl
            | true =>
              rcases env.passive.mp hpp with hh | hh
              · rw [hop] at hh; cases hh
              · rw [hftw] at hh; cases hh
          obtain ⟨m, rs', hc1', hm, hr1, hr2, hr3⟩ := hact_c hn hop
          refine Outcome.reset hrep ?_ hq hrs hop hftw
            ⟨hc1, hcold, m, rs', by rw [hc1']; rfl, hm, hr1, hr2, hr3⟩
          refine hunproc .reset false (by decide) (fun hh => by cases hh) (hactOk _ ?_)
          simp [hpo]
    · have hq' : sg.seq.val ≠ c.recv.next.val % 4294967296 := fun e => hq (hseqeq.mpr e)
      by_cases hw : rstInCurrentWindow 0 (rxRcvWnd c)
          ((arv.segment.header.seq - rxRcvNxt c).toNat : Int)
      · -- In the window, off RCV.NXT: the challenge ACK (RFC 5961 section 3.2).
        obtain ⟨c1, howe, hc'⟩ := a2 hq' (by rw [hsub]; exact hw)
        obtain ⟨c1', howe', sent, ch, hc1, hlim, hint, hle⟩ :=
          TcpLayerTopCloseArriveSyncSpec.owe_challenge_ack_spec iR iM eR eM c
        rw [howe] at howe'
        have e1 : c1 = c1' := TcpLayerArrive.ok_inj howe'
        rw [hc', e1, hc1]
        obtain ⟨hrow, hece, hreply⟩ := challenge_row env.cold env.challenge_le sent ch hlim hint hle
        refine Outcome.nonProc (hce_ecn := (fun marked => by cases marked)) _ false hrep ?_ ?_ hrow hece hreply
        · split <;> simp
        · refine hunproc _ false (ite_ne_process _) (fun hh => by cases hh) ?_
          refine actionOk_sr_synced rb key a p _ env.phase env.time_wait hv1 hv2 (Or.inl hrs) ?_
          refine synced_rst_challenge rb key a p _ _ hrs hq ?_ (challengeOk_of rb key _)
          rw [heff]; exact hw
      · -- Outside the window: dropped.
        have hcc : c' = c := a3 hq' (by rw [hsub]; exact hw)
        rw [hcc]
        refine Outcome.nonProc (hce_ecn := (fun marked => by cases marked)) .dropSilent false hrep (Or.inl rfl) ?_
          (NonProcRow.owing env.cold env.challenge_le c.ack_owed c.owes id id) (by simp)
          (fun hh => by cases hh)
        refine hunproc .dropSilent false (by decide) (fun hh => by cases hh) ?_
        refine actionOk_sr_synced rb key a p _ env.phase env.time_wait hv1 hv2 (Or.inl hrs) ?_
        refine synced_rst_drop rb key a p _ _ hrs hq ?_ rfl
        rw [heff]; exact hw
  · -- Not an <RST>.
    have hr' : (Flags.ofNat sg.flags.val).rst = false := Bool.eq_false_iff.mpr hr
    have hrs : arv.segment.header.flags.rst = false := by rw [hfl]; exact hr'
    by_cases hm : missingStamp c sg = true
    · -- RFC 7323 section 3.2: no TSopt.
      obtain ⟨hrep, hcc⟩ := aogw_missing iR iM eR eM c sg bytes sack sack_len ce reply c' h hr' hm
      rw [hcc]
      have hmiss : rxMissing c arv.segment = true := by rw [← missingStamp_eq c hseg hrs]; exact hm
      have hv : rxVerd c arv.segment = .dropMissingTs := by simp [rxVerd, hmiss]
      refine Outcome.nonProc (hce_ecn := (fun marked => by cases marked)) .dropSilent false hrep (Or.inl rfl) ?_
        (NonProcRow.owing env.cold env.challenge_le c.ack_owed c.owes id id) (by simp)
        (fun hh => by cases hh)
      exact hunproc .dropSilent false (by decide) (fun hh => by cases hh)
        (actionOk_sr_missing rb key a p _ env.phase env.time_wait hv rfl)
    · have hm' : missingStamp c sg = false := Bool.eq_false_iff.mpr hm
      have hmiss : rxMissing c arv.segment = false := by
        rw [← missingStamp_eq c hseg hrs]; exact hm'
      obtain ⟨L, W, isAcc, ls, hL, hW', hacc, hls, hpaws_case, hout_case⟩ :=
        aogw_checks iR iM eR eM c sg bytes sack sack_len ce reply c' h hr' hm'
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
        refine Outcome.nonProc (hce_ecn := (fun marked => by cases marked)) .replyAck false hrep (Or.inr rfl) ?_
          (NonProcRow.owing env.cold env.challenge_le true true (fun _ => rfl) (fun _ => rfl))
          (by simp) (fun _ => ⟨rfl, rfl⟩)
        exact hunproc .replyAck false (by decide) (fun hh => by cases hh)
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
          have hstage := fun (hpost : PostSyn iR iM eR eM c sg c) hsynR =>
            classify_ack_stage rb key net lwB lwE env t bts arv hseg ht hrecv hdisc ordinary hce h hr' hm'
              hpass hv1 hv2 hpass_spec hpost hsynR
          by_cases hsyn : (Flags.ofNat sg.flags.val).syn = true
          · -- The SYN check (RFC 9293 section 3.10.7.4, fourth check).
            have hss : arv.segment.header.flags.syn = true := by rw [hfl]; exact hsyn
            have hin : rxInWin c arv.segment = true := by
              rcases hgo with hg | hg
              · rw [← hacc_eq]; exact hg
              · obtain ⟨-, hsy, -⟩ := hzw_iff.mp hg
                rw [hss] at hsy; cases hsy
            obtain ⟨handled, c1, hsy1, hhand⟩ :=
              aogw_syn_handled iR iM eR eM c sg bytes sack sack_len ce reply c' h hr' hm' hpass hsyn
            obtain ⟨pos, hpos, htwcase, hpascase, hactcase⟩ :=
              arrive_open_syn_syn_recv_spec iR iM eR eM c sg hst hB2
            have hposiff := syn_pos_iff c hseg hB hB2 hW hss hin pos hpos
            have hsynIn : ∀ act ceHon q samp, c.recv.next.val ≤ pos.val →
                synInWindow a p (openRx c t bts arv act ceHon q samp) = true :=
              fun act ceHon q samp hle => by rw [synInWindow_open env]; exact hposiff.mp hle
            have hnotIn : pos.val < c.recv.next.val →
                inRange32 (rxRcvNxt c) (rxRcvWnd c) arv.segment.header.seq = false := by
              intro hlt
              cases hh : inRange32 (rxRcvNxt c) (rxRcvWnd c) arv.segment.header.seq with
              | false => rfl
              | true => exact absurd (hposiff.mpr hh) (by omega)
            have hlistenOk : passiveOpen p = true → c.recv.next.val ≤ pos.val →
                RecvOk net (tcpLocalConfigOf rb key) a p
                  (openRx c t bts arv .toListen false rs.queued none) := fun hpo hle =>
              hunproc .toListen false (by decide) (fun hh => by cases hh)
                (actionOk_sr_synced rb key a p _ env.phase env.time_wait hv1 hv2 hpass_spec
                  (sr_syn_listen rb key a p _ _ env.phase hpo hrs hss (hsynIn _ _ _ _ hle) rfl))
            cases hftw : c.reopen.from_tw with
            | true =>
              have hsa := env.reopen_saved hftw
              have hpo : passiveOpen p = true := env.passive.mpr (Or.inr hftw)
              by_cases hle : c.recv.next.val ≤ pos.val
              · -- At or past RCV.NXT: back to the saved TIME-WAIT.
                obtain ⟨c2, hrtw, hsy2⟩ := (htwcase hftw hsa).1 hle
                rw [hsy1] at hsy2
                obtain ⟨e1, e2⟩ := ok_pair_inj hsy2
                obtain ⟨hrep, hcc⟩ := hhand e1
                rw [hcc, e2]
                exact Outcome.toListenRestore hrep (hlistenOk hpo hle) hftw hrtw
              · -- Before RCV.NXT: on to the ACK check.
                have hlt : pos.val < c.recv.next.val := by omega
                exact hstage (Or.inr ⟨hsyn, (htwcase hftw hsa).2 hlt⟩)
                  (Or.inr ⟨hpo, hnotIn hlt⟩)
            | false =>
              have hn : ¬ (c.reopen.from_tw = true ∧ c.reopen.saved.active = true) := by
                rw [hftw]; intro hh; cases hh.1
              cases hop : c.opened with
              | Passive =>
                have hpo : passiveOpen p = true := env.passive.mpr (Or.inl hop)
                by_cases hle : c.recv.next.val ≤ pos.val
                · -- At or past RCV.NXT: back to LISTEN.
                  obtain ⟨rs', hsy2, hr1, hr2, hr3⟩ := (hpascase hn hop).1 hle
                  rw [hsy1] at hsy2
                  obtain ⟨e1, e2⟩ := ok_pair_inj hsy2
                  obtain ⟨hrep, hcc⟩ := hhand e1
                  rw [hcc, e2]
                  exact Outcome.toListenPassive hrep (hlistenOk hpo hle) hop hftw
                    ⟨rs', hr1, hr2, hr3, fun (_ : arv.segment.header.flags.rst = false) => rfl,
                      fun (hh : arv.segment.header.flags.rst = true) => by rw [hrs] at hh; cases hh⟩
                · have hlt : pos.val < c.recv.next.val := by omega
                  exact hstage (Or.inr ⟨hsyn, (hpascase hn hop).2 hlt⟩)
                    (Or.inr ⟨hpo, hnotIn hlt⟩)
              | Active =>
                -- Opened actively: the challenge ACK (RFC 5961 section 4.2).
                have hpo : passiveOpen p = false := by
                  cases hpp : passiveOpen p with
                  | false => rfl
                  | true =>
                    rcases env.passive.mp hpp with hh | hh
                    · rw [hop] at hh; cases hh
                    · rw [hftw] at hh; cases hh
                obtain ⟨cc, hcc1, hsy2⟩ := hactcase hn hop
                rw [hsy1] at hsy2
                obtain ⟨e1, e2⟩ := ok_pair_inj hsy2
                obtain ⟨hrep, hcc⟩ := hhand e1
                obtain ⟨c1', howe', sent, ch, hc1, hlim, hint, hle⟩ :=
                  TcpLayerTopCloseArriveSyncSpec.owe_challenge_ack_spec iR iM eR eM c
                rw [hcc1] at howe'
                have e3 : cc = c1' := TcpLayerArrive.ok_inj howe'
                rw [hcc, e2, e3, hc1]
                obtain ⟨hrow, hece, hreply⟩ :=
                  challenge_row env.cold env.challenge_le sent ch hlim hint hle
                refine Outcome.nonProc (hce_ecn := (fun marked => by cases marked)) _ false hrep ?_ ?_ hrow hece hreply
                · split <;> simp
                · refine hunproc _ false (ite_ne_process _) (fun hh => by cases hh) ?_
                  refine actionOk_sr_synced rb key a p _ env.phase env.time_wait hv1 hv2 hpass_spec ?_
                  exact sr_syn_challenge rb key a p _ _ env.phase hpo hrs hss (challengeOk_of rb key _)
          · have hsyn' : (Flags.ofNat sg.flags.val).syn = false := Bool.eq_false_iff.mpr hsyn
            have hss : arv.segment.header.flags.syn = false := by rw [hfl]; exact hsyn'
            exact hstage (Or.inl ⟨hsyn', rfl⟩) (Or.inl hss)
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
          let challenge : conn.Conn B E := { c with owes := true, ack_owed := true }
          have hinw : rxInWin c arv.segment = false := by rw [← hacc_eq]; exact hgo'.1
          have hv : rxVerd c arv.segment = .outsideWindow := by
            simp [rxVerd, hmiss, hrej, hinw]
          by_cases quiet : crossed = challenge
          · rw [quiet] at htwa
            obtain ⟨-, htw2⟩ := TcpLayerArrive.time_wait_again_eq iR iM eR eM
              { c with owes := true, ack_owed := true } c' sg.flags sg.seq
              sg.text hB2 htwa
            have hcc : c' = { c with owes := true, ack_owed := true } :=
              htw2 (fun hh => hntw hh.1)
            rw [hcc]
            refine Outcome.nonProc (hce_ecn := (fun marked => by cases marked)) .replyAck false hrep (Or.inr rfl) ?_
              (NonProcRow.owing env.cold env.challenge_le true true (fun _ => rfl) (fun _ => rfl))
              (by simp) (fun _ => ⟨rfl, rfl⟩)
            refine hunproc .replyAck false (by decide) (fun hh => by cases hh) ?_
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
            have native : arrive.Conn.crossing_syn_ack_timestamp iR iM eR eM challenge sg = ok crossed := hcrossed
            obtain ⟨_, _, _, unaBound, _, _⟩ := send_bounds env
            have bound : challenge.send.iss.val < 2 ^ 62 := by
              change c.send.iss.val < 2 ^ 62
              rw [← env.una_iss]
              exact unaBound
            obtain ⟨observed, run, guard⟩ :=
              TcpLayerArrive.crossing_timestamp_run iR iM eR eM challenge sg bound
            have observedEq : observed = crossed := TcpLayerArrive.ok_inj (run.symm.trans native)
            subst observed
            rcases guard with unchanged | ⟨state, offer, peer, ack, value, echo, liftedAck, low, high, stamps⟩
            · exact (quiet unchanged).elim
            obtain ⟨sendMss, cwndMss, sendVal, cwndVal, write⟩ :=
              TcpLayerArrive.crossing_timestamp_result iR iM eR eM challenge sg ack value echo
                state offer peer liftedAck ⟨low, high⟩ stamps
            have crossedEq := TcpLayerArrive.ok_inj (native.symm.trans write)
            have recvBound : crossed.recv.next.val < 2 ^ 62 := by rw [crossedEq]; exact hB2
            obtain ⟨_, unchanged⟩ := TcpLayerArrive.time_wait_again_eq iR iM eR eM
              crossed c' sg.flags sg.seq sg.text recvBound htwa
            have final : c' = crossed := unchanged (fun rejected => by
              apply hntw
              simpa only [crossedEq, challenge] using rejected.1)
            exact (crossing ⟨hrep, hv, mask, state, offer, peer, ack, value, echo, sendMss, cwndMss,
              liftedAck, low, high, stamps, sendVal, cwndVal, final.trans crossedEq⟩).elim


#print axioms classify_synReceived

end TcpLayerTopHandshakeSynRecvClassify
