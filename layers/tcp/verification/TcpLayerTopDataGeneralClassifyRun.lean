import TcpLayerTopDataGeneralClassify
import TcpLayerSackEcn
import TcpLayerTopCloseArriveSyncSpec
import TcpLayerTopCloseArriveAckSyncSpecSync
import TcpLayerTopDataProcText
import TcpLayerTopCloseArriveTextSpecOpenFrame
import TcpLayerTopDataGeneralPredictedFall

/-! # Classifying a run of `arrive_open_general_with` (`TcpLayerTopDataGeneralClassifyRun`)

`classify_general_with`: a run of `arrive_open_general_with` on an open row
(`OpenEnv`) answers no reply and ends in one of the `Outcome`s. The run is
read branch by branch through `TcpLayerTopDataGeneralOpenBranch`, the
callees through their own specs (`arrive_reset_eq`, `owe_challenge_ack_spec`,
`arrive_open_syn_sync_spec`, `refresh_cold_mask_spec`, `time_wait_again_eq`,
`arrive_ack_with_sync_total_retransmit_spec`), and each branch's decision against
`rfc/tcp` through `TcpLayerTopDataGeneralRxAction` and
`TcpLayerTopDataGeneralRxBridge`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopCloseArriveAckSpec (AckRtoArmed)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxAction TcpLayerTopDataGeneralRxRecv
open TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralOpenBranch TcpLayerTopDataGeneralClassify

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralClassifyRun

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

/-- The checked non-SYN ACK branch uses the decoded window and the
retransmission outcome of the actual ACK call. -/
private theorem classify_checked_ack (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv lwB lwE c a p rs)
    {sg : arrive.Seg} {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {reply : arrive.Reply}
    (t : Nat) (bts : Bytes) (arv : Arrival) (hseg : SegRel sg arv.segment) (ht : t = c.now.val)
    (hrecv : Received net bts (.accept arv.segment))
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hr' : (Flags.ofNat sg.flags.val).rst = false)
    (hunsent : user.Conn.syn_ack_unsent iR iM eR eM c = ok false) (hm' : missingStamp c sg = false)
    (hpass : ChecksPass iR iM eR eM c sg) (hpost : PostSyn iR iM eR eM c sg c)
    (hack : (Flags.ofNat sg.flags.val).ack = true)
    (hrs : arv.segment.header.flags.rst = false) (hss : arv.segment.header.flags.syn = false)
    (hv1 : rxVerd c arv.segment ≠ .rejectSendAck) (hv2 : rxVerd c arv.segment ≠ .dropMissingTs)
    (hpass_spec : arv.segment.header.flags.rst = true ∨ rxInWin c arv.segment = true ∨
      (rxRcvWnd c = 0 ∧ arv.segment.header.flags.syn = false ∧
        (arv.segment.header.seq = rxRcvNxt c ∨
          (arv.segment.header.flags.ack = true ∧ arv.segment.header.seq = rxRcvNxt c + 1)))) :
    Outcome iR iM eR eM rb key net c c' a p rs t bts arv sg sack sack_len reply := by
  have hfl := hseg.flags
  have has : arv.segment.header.flags.ack = true := by rw [hfl]; exact hack
  obtain ⟨step, c2, hstep, hng, hg⟩ :=
    aogw_ack iR iM eR eM c sg bytes sack sack_len ce reply c' c h hr' hunsent hm' hpass hpost hack
  have hcycle : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
  have hU : 4294967296 ≤ c.send.una.val := by
    rw [← hcycle]
    exact Nat.le_trans env.iss_lo env.iss_le_una
  have hUnaLim := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have hU2 : c.send.una.val < 2 ^ 62 := by
    rw [← limit_eq]
    exact hUnaLim
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;>
      exact Nat.lt_of_le_of_lt env.flight_le (by decide)
  have hspan : c.send.max.val ≤ c.send.una.val + 1073741826 := calc
    _ = c.send.max.val - c.send.una.val + c.send.una.val :=
      (Nat.sub_add_cancel env.una_le_max).symm
    _ ≤ 1073741826 + c.send.una.val := Nat.add_le_add_right env.flight_le _
    _ = _ := Nat.add_comm _ _
  obtain ⟨ack, step', c2', hstep', hack_l, hout, _, harm, _, _⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_retransmit_spec iR iM eR eM lwB lwE
      c sg sack sack_len env.state env.cold env.send_buf env.sacked env.iss_lo
      (Nat.lt_of_le_of_lt env.iss_le_una hUnaLim)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      hUnaLim env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hstep] at hstep'
  obtain ⟨rfl, rfl⟩ := ok_pair_inj hstep'
  obtain ⟨ack', hack'', hackv⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.send.una sg.ack hU2)
  rw [hack_l] at hack''
  obtain rfl := TcpLayerArrive.ok_inj hack''
  have hw : sg.ack.val < 4294967296 := by have := sg.ack.hBounds; simpa using this
  have haa : ackAction true false (sndState a p).una (sndState a p).nxt
      (sndState a p).maxWnd arv.segment.header.ack =
      (if c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val
       then .process else .replyAck) := by
    rw [env.snd_una, env.snd_nxt, env.snd_max_wnd, hseg.ack, hackv]
    exact ackAction_open _ _ _ _ hU env.una_le_max hspan env.max_window_le hw
  by_cases hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧
      ack.val ≤ c.send.max.val
  · -- In range: the segment goes on to be processed.
    refine Outcome.ackStage ⟨hv1, hv2⟩ ⟨hrs, hss, has⟩ (fun ceHon q samp => ?_)
      ⟨ack, step, c2, hstep, hack_l, hrange.1, hrange.2, hng, fun hs => (hg hs).1⟩
      (by
        intro actualAck actualStep actual run lifted
        rw [hstep] at run
        obtain ⟨rfl, rfl⟩ := ok_pair_inj run
        rw [hack_l] at lifted
        obtain rfl := TcpLayerArrive.ok_inj lifted
        exact harm) ⟨hm', hpass⟩
    refine actionOk_synced rb key a p _ env.phase env.time_wait hv1 hv2 hpass_spec ?_
    refine synced_ack rb key a p _ _ env.phase hrs hss has ?_
    show RxAction.process = ackAction true false (sndState a p).una (sndState a p).nxt
      (sndState a p).maxWnd arv.segment.header.ack
    rw [haa, ite_eq_left_of_eq_true _ _ (eq_true hrange)]
  · -- RFC 5961 section 5.2: an ACK outside the window is answered with an ACK.
    have houtside : ack.val < c.send.una.val - c.send.max_window.val ∨
        c.send.max.val < ack.val := by
      by_cases hlo : c.send.una.val - c.send.max_window.val ≤ ack.val
      · exact Or.inr (Nat.lt_of_not_ge (fun hhi => hrange ⟨hlo, hhi⟩))
      · exact Or.inl (Nat.lt_of_not_ge hlo)
    obtain ⟨hst_d, hc2⟩ := hout houtside
    subst hst_d hc2
    obtain ⟨hrep, hcc⟩ := hng (by intro hh; cases hh)
    rw [hcc]
    refine Outcome.nonProc .replyAck false false hrep (Or.inr rfl) ?_
      (NonProcRow.owing env.cold env.challenge_le true (true || c.owes) (fun _ => rfl)
        (fun _ => by simp))
      (by simp) (fun _ => ⟨by simp, rfl⟩) (by simp)
    refine recvOk_unprocessed rb key net env t bts arv hrecv ht hdisc
      .replyAck false false (by decide) (fun hh => by cases hh) ?_
    refine actionOk_synced rb key a p _ env.phase env.time_wait hv1 hv2 hpass_spec ?_
    refine synced_ack rb key a p _ _ env.phase hrs hss has ?_
    show RxAction.replyAck = ackAction true false (sndState a p).una (sndState a p).nxt
      (sndState a p).maxWnd arv.segment.header.ack
    rw [haa, ite_eq_right_of_eq_false _ _ (eq_false hrange)]

private theorem classify_checked (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv lwB lwE c a p rs)
    {sg : arrive.Seg} {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {reply : arrive.Reply}
    (t : Nat) (bts : Bytes) (arv : Arrival) (hseg : SegRel sg arv.segment) (ht : t = c.now.val)
    (hrecv : Received net bts (.accept arv.segment))
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (_hce : ce = true → arv.ce = true)
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (notReset : (Flags.ofNat sg.flags.val).rst = false)
    (notMissing : missingStamp c sg = false) :
    Outcome iR iM eR eM rb key net c c' a p rs t bts arv sg sack sack_len reply := by
  have hB2 : c.recv.next.val < 2 ^ 62 := by have := env.next_lim; rw [limit_eq] at this; exact this
  have hns : c.state ≠ .SynReceived := by
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> intro hh <;> cases hh
  have hunsent := TcpLayerArrive.syn_ack_unsent_false iR iM eR eM c (.inl hns)
  have hntw : c.state ≠ .TimeWait := by
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> intro hh <;> cases hh
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  -- The decision's verdict and window fields.
  have hd_nxt : ∀ act ceHon q samp, (openRx c t bts arv act ceHon q samp).d.rcvNxt = rxRcvNxt c :=
    fun _ _ _ _ => rfl
  have hd_wnd : ∀ act ceHon q samp, (openRx c t bts arv act ceHon q samp).d.rcvWnd = rxRcvWnd c :=
    fun _ _ _ _ => rfl
  have heff : ∀ act ceHon q samp,
      effectiveRcvWnd a p (openRx c t bts arv act ceHon q samp) = rxRcvWnd c :=
    fun act ceHon q samp => env.eff_wnd _ (hd_nxt act ceHon q samp) (hd_wnd act ceHon q samp)
  have hunproc := fun act ceHon throttled (hne : act ≠ .process)
      (hce1 : ceHon = true → arv.ce = true ∧ arv.segment.header.flags.rst = false) hact =>
    recvOk_unprocessed rb key net env t bts arv hrecv ht hdisc act ceHon throttled hne hce1 hact
  have hr' := notReset
  have hm' := notMissing
  have hrs : arv.segment.header.flags.rst = false := by rw [hfl]; exact hr'
  have hmiss : rxMissing c arv.segment = false := by
    rw [← missingStamp_eq c hseg hrs]; exact hm'
  obtain ⟨L, W, isAcc, ls, hL, hW, hacc, hls, hpaws_case, hout_case⟩ :=
    aogw_checks iR iM eR eM c sg bytes sack sack_len ce reply c' h hr' hunsent hm'
  obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
  rw [hW] at hW'
  obtain rfl := TcpLayerArrive.ok_inj hW'
  have hacc_eq : isAcc = rxInWin c arv.segment :=
    acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL hWv hacc
  have hzw_iff := zeroWindowAllow_iff c hseg env.next_lo hB2 W ls hWv hls
  have hprej := pawsRejects_eq c hseg
  by_cases hp : pawsRejects c sg = true
  · -- PAWS R1.
    obtain ⟨hrep, hcc⟩ := hpaws_case hp
    rw [hcc]
    have hrej : rxPawsRej c arv.segment = true := by rw [← hprej]; exact hp
    have hv : rxVerd c arv.segment = .rejectSendAck := by simp [rxVerd, hmiss, hrej]
    refine Outcome.nonProc .replyAck false false hrep (Or.inr rfl) ?_
      (NonProcRow.owing env.cold env.challenge_le true true (fun _ => rfl) (fun _ => rfl))
      (by simp) (fun _ => ⟨rfl, rfl⟩) (by simp)
    exact hunproc .replyAck false false (by decide) (fun hh => by cases hh)
      (actionOk_reject rb key a p _ env.phase env.time_wait hv rfl)
  · have hp' : pawsRejects c sg = false := Bool.eq_false_iff.mpr hp
    have hrej : rxPawsRej c arv.segment = false := by rw [← hprej]; exact hp'
    have hv1 : rxVerd c arv.segment ≠ .rejectSendAck := by
      unfold rxVerd; rw [hmiss, hrej]; simp only [Bool.false_eq_true, ↓reduceIte]; split <;> simp
    have hv2 : rxVerd c arv.segment ≠ .dropMissingTs := by
      unfold rxVerd; rw [hmiss, hrej]; simp only [Bool.false_eq_true, ↓reduceIte]; split <;> simp
    by_cases hgo : isAcc = true ∨ zeroWindowAllow c sg W ls = true
    · have hpass : ChecksPass iR iM eR eM c sg := by
        refine ⟨hp', fun L' W'' isAcc' ls' hL' hW'' hacc' hls' => ?_⟩
        rw [hL] at hL'; obtain rfl := TcpLayerArrive.ok_inj hL'
        rw [hW] at hW''; obtain rfl := TcpLayerArrive.ok_inj hW''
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
      by_cases hsyn : (Flags.ofNat sg.flags.val).syn = true
      · -- A SYN in the window: RFC 5961 section 4.2's challenge ACK.
        have hss : arv.segment.header.flags.syn = true := by rw [hfl]; exact hsyn
        obtain ⟨hrep, hsy1⟩ :=
          aogw_syn_handled iR iM eR eM c sg bytes sack sack_len ce reply c' h hr' hunsent hm' hpass hsyn
        obtain ⟨c2, hsy2, sent, ch, hc2, _, _, hle, hchallenge⟩ :=
          TcpLayerTopCloseArriveSyncSpec.arrive_open_syn_sync_spec iR iM eR eM c sg hns env.next_lim
        rw [hsy1] at hsy2
        obtain rfl := TcpLayerArrive.ok_inj hsy2
        rw [hc2]
        obtain ⟨hrow, hece, hreply⟩ := challenge_row env.cold env.challenge_le sent ch hle
        let challenge : conn.Conn B E :=
          { c with incarnation.ack_owed := if sent then true else c.ack_owed
                   incarnation.challenge := ch }
        let bit := challenge.incarnation.ack_owed
        let act := if bit then RxAction.replyAck else .dropSilent
        refine Outcome.nonProc act false (!bit) hrep (by dsimp [act]; split <;> simp)
          ?_ hrow hece hreply ?_
        · refine hunproc act false (!bit) (ite_ne_process _) (by simp) ?_
          refine actionOk_synced rb key a p _ env.phase env.time_wait hv1 hv2 hpass_spec ?_
          exact synced_syn rb key a p _ _ env.phase hrs hss (challengeOk_of rb key bit)
        · intro held
          have noAck : challenge.incarnation.ack_owed = false := by simpa [bit] using held
          exact ⟨by simp [act, bit, noAck], rfl, challenge, hchallenge, noAck⟩
      · have hsyn' : (Flags.ofNat sg.flags.val).syn = false := Bool.eq_false_iff.mpr hsyn
        have hss : arv.segment.header.flags.syn = false := by rw [hfl]; exact hsyn'
        have hpost : PostSyn iR iM eR eM c sg c := ⟨hsyn', rfl⟩
        by_cases hack : (Flags.ofNat sg.flags.val).ack = true
        · exact classify_checked_ack rb key net lwB lwE env t bts arv hseg ht hrecv hdisc
            h hr' hunsent hm' hpass hpost hack hrs hss hv1 hv2 hpass_spec
        · -- No <ACK>: the native check returns before processing ECN.
          have hack' : (Flags.ofNat sg.flags.val).ack = false := Bool.eq_false_iff.mpr hack
          have has : arv.segment.header.flags.ack = false := by rw [hfl]; exact hack'
          obtain ⟨hrep, hcc⟩ :=
            aogw_no_ack iR iM eR eM c sg bytes sack sack_len ce reply c' c h hr' hunsent hm' hpass hpost hack'
          subst c'
          refine Outcome.nonProc .dropSilent false false hrep (Or.inl rfl) ?_
            (NonProcRow.owing env.cold env.challenge_le c.ack_owed c.owes id id) (by simp)
            (fun hh => by cases hh) (by simp)
          refine hunproc .dropSilent false false (by decide) (fun hh => by cases hh) ?_
          refine actionOk_synced rb key a p _ env.phase env.time_wait hv1 hv2 hpass_spec ?_
          exact synced_no_ack rb key a p _ _ hrs hss has rfl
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
      simp only [TcpLayerArrive.crossing_arrived_inactive iR iM eR eM
        { c with owes := true, incarnation.ack_owed := true } sg (Or.inl hns), ite_self] at hcrossed
      obtain rfl := (TcpLayerArrive.ok_inj hcrossed).symm
      obtain ⟨-, htw2⟩ := TcpLayerArrive.time_wait_again_eq iR iM eR eM
        { c with owes := true, incarnation.ack_owed := true } c' sg.flags sg.seq
        sg.text hB2 htwa
      have hcc : c' = { c with owes := true, incarnation.ack_owed := true } :=
        htw2 (fun hh => hntw hh.1)
      rw [hcc]
      have hinw : rxInWin c arv.segment = false := by rw [← hacc_eq]; exact hgo'.1
      have hv : rxVerd c arv.segment = .outsideWindow := by
        simp [rxVerd, hmiss, hrej, hinw]
      refine Outcome.nonProc .replyAck false false hrep (Or.inr rfl) ?_
        (NonProcRow.owing env.cold env.challenge_le true true (fun _ => rfl) (fun _ => rfl))
        (by simp) (fun _ => ⟨rfl, rfl⟩) (by simp)
      refine hunproc .replyAck false false (by decide) (fun hh => by cases hh) ?_
      refine actionOk_outside rb key a p _ env.phase env.time_wait (by show rxVerd c arv.segment ≠ _; rw [hv]; decide)
        (by show rxVerd c arv.segment ≠ _; rw [hv]; decide) hrs hinw ?_ rfl
      rintro ⟨hw0, hsy, hsq, hu⟩
      have : zeroWindowAllow c sg W ls = true := hzw_iff.mpr ⟨hw0, hsy, Or.inl ⟨hsq, Or.inr hu⟩⟩
      rw [hgo'.2] at this; cases this

theorem classify_general_with (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv lwB lwE c a p rs)
    {sg : arrive.Seg} {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {reply : arrive.Reply}
    (t : Nat) (bts : Bytes) (arv : Arrival) (hseg : SegRel sg arv.segment) (ht : t = c.now.val)
    (hrecv : Received net bts (.accept arv.segment))
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c')) :
    Outcome iR iM eR eM rb key net c c' a p rs t bts arv sg sack sack_len reply := by
  have hB2 : c.recv.next.val < 2 ^ 62 := by have := env.next_lim; rw [limit_eq] at this; exact this
  have hns : c.state ≠ .SynReceived := by
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> intro hh <;> cases hh
  have hunsent := TcpLayerArrive.syn_ack_unsent_false iR iM eR eM c (.inl hns)
  have hntw : c.state ≠ .TimeWait := by
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> intro hh <;> cases hh
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  -- The decision's verdict and window fields.
  have hd_nxt : ∀ act ceHon q samp, (openRx c t bts arv act ceHon q samp).d.rcvNxt = rxRcvNxt c :=
    fun _ _ _ _ => rfl
  have hd_wnd : ∀ act ceHon q samp, (openRx c t bts arv act ceHon q samp).d.rcvWnd = rxRcvWnd c :=
    fun _ _ _ _ => rfl
  have heff : ∀ act ceHon q samp,
      effectiveRcvWnd a p (openRx c t bts arv act ceHon q samp) = rxRcvWnd c :=
    fun act ceHon q samp => env.eff_wnd _ (hd_nxt act ceHon q samp) (hd_wnd act ceHon q samp)
  have hunproc := fun act ceHon throttled (hne : act ≠ .process)
      (hce1 : ceHon = true → arv.ce = true ∧ arv.segment.header.flags.rst = false) hact =>
    recvOk_unprocessed rb key net env t bts arv hrecv ht hdisc act ceHon throttled hne hce1 hact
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
    obtain ⟨a1, a2, a3⟩ := TcpLayerArrive.arrive_reset_eq iR iM eR eM c c' sg.seq env.next_lo hB2
      env.wnd_le hreset
    have hsq : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
    have hseqeq : arv.segment.header.seq = rxRcvNxt c ↔ sg.seq.val = c.recv.next.val % 4294967296 := by
      rw [hseg.seq, rxRcvNxt, TcpLayerArrive.ofNat32_eq, Nat.mod_eq_of_lt hsq]
    have hsub : (UInt32.ofNat sg.seq.val - UInt32.ofNat c.recv.next.val) =
        arv.segment.header.seq - rxRcvNxt c := by rw [hseg.seq]; rfl
    by_cases hq : arv.segment.header.seq = rxRcvNxt c
    · refine Outcome.reset hrep ?_ hq hrs
      refine hunproc .reset false false (by decide) (fun hh => by cases hh) ?_
      exact actionOk_synced rb key a p _ env.phase env.time_wait hv1 hv2 (Or.inl hrs)
        (synced_rst_at rb key a p _ _ env.phase hrs hq rfl)
    · have hq' : sg.seq.val ≠ c.recv.next.val % 4294967296 := fun e => hq (hseqeq.mpr e)
      by_cases hw : rstInCurrentWindow 0 (rxRcvWnd c)
          ((arv.segment.header.seq - rxRcvNxt c).toNat : Int)
      · obtain ⟨c1, howe, hc'⟩ := a2 hq' (by rw [hsub]; exact hw)
        obtain ⟨c1', howe', sent, ch, hc1, _, _, hle⟩ :=
          TcpLayerTopCloseArriveSyncSpec.owe_challenge_ack_spec iR iM eR eM c
        rw [howe] at howe'
        obtain rfl := TcpLayerArrive.ok_inj howe'
        subst hc1
        obtain ⟨hrow, hece, hreply⟩ := challenge_row env.cold env.challenge_le sent ch hle
        rw [← hc'] at hrow hece hreply
        let challenge : conn.Conn B E :=
          { c with incarnation.ack_owed := if sent then true else c.ack_owed
                   incarnation.challenge := ch }
        let bit := challenge.incarnation.ack_owed
        let act := if bit then RxAction.replyAck else .dropSilent
        refine Outcome.nonProc act false (!bit) hrep (by dsimp [act]; split <;> simp)
          ?_ hrow hece hreply ?_
        · refine hunproc act false (!bit) (ite_ne_process _) (by simp) ?_
          refine actionOk_synced rb key a p _ env.phase env.time_wait hv1 hv2 (Or.inl hrs) ?_
          refine synced_rst_challenge rb key a p _ _ hrs hq ?_ (challengeOk_of rb key bit)
          change rstInCurrentWindow 0 (effectiveRcvWnd a p (openRx c t bts arv act false rs.queued none))
            ((arv.segment.header.seq - rxRcvNxt c).toNat : Int)
          rw [heff]
          exact hw
        · intro held
          have noAck : challenge.incarnation.ack_owed = false := by simpa [bit] using held
          exact ⟨by simp [act, bit, noAck], rfl, challenge, howe, noAck⟩
      · have hcc : c' = c := a3 hq' (by rw [hsub]; exact hw)
        rw [hcc]
        refine Outcome.nonProc .dropSilent false false hrep (Or.inl rfl) ?_
          (NonProcRow.owing env.cold env.challenge_le c.ack_owed c.owes id id) (by simp)
          (fun hh => by cases hh) (by simp)
        refine hunproc .dropSilent false false (by decide) (fun hh => by cases hh) ?_
        refine actionOk_synced rb key a p _ env.phase env.time_wait hv1 hv2 (Or.inl hrs) ?_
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
      refine Outcome.nonProc .dropSilent false false hrep (Or.inl rfl) ?_
        (NonProcRow.owing env.cold env.challenge_le c.ack_owed c.owes id id) (by simp)
        (fun hh => by cases hh) (by simp)
      exact hunproc .dropSilent false false (by decide) (fun hh => by cases hh)
        (actionOk_missing rb key a p _ env.phase env.time_wait hv rfl)
    · exact classify_checked rb key net lwB lwE env t bts arv hseg ht hrecv hdisc hce h
        hr' (Bool.eq_false_iff.mpr hm)

/-- The ACK check on an established row proceeds to receive processing
when the selected ACK advances within the sent sequence range. -/
theorem established_advancing_ack_go
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ack : U64}
    (env : OpenEnv lwB lwE c a p rs) (established : c.state = .Established)
    (lift : seq.lift_seq c.send.una sg.ack = ok ack)
    (advancing : c.send.una.val < ack.val) (sent : ack.val ≤ c.send.max.val) :
    ∃ afterAck, arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sackLen = ok (.Go, afterAck) ∧
      afterAck.state = .Established ∧ afterAck.send.una = ack ∧ afterAck.recv = c.recv := by
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with bits | bits <;> rw [bits] <;> omega
  obtain ⟨selected, step, afterAck, run, read, _, inside⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec iR iM eR eM lwB lwE
      c sg sack sackLen env.state env.cold env.send_buf env.sacked env.iss_lo
      (env.iss_le_una.trans_lt (env.una_le_max.trans_lt env.max_lim))
      env.iss_le_una env.una_le_max env.max_lim.le (env.una_le_max.trans_lt env.max_lim)
      env.next_lim env.send_shift env.cong env.rtt_valid env.rtt_bounded flight
  rw [lift] at read
  obtain rfl := TcpLayerArrive.ok_inj read
  have lower := (Nat.sub_le c.send.una.val c.send.max_window.val).trans advancing.le
  obtain ⟨_, _, _, _, _, _, _, _, _, _, una, _, _, _, recv, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, after⟩ := inside ⟨lower, sent⟩
  have goAndState : step = .Go ∧ afterAck.state = c.state := by
    by_cases finished : (match c.send.fin with
      | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
      | _ => false) = true
    · have other := (after.2 finished).2.2.2
      obtain ⟨go, state, _⟩ := other (by rw [established]; intro h; cases h)
        (by rw [established]; intro h; cases h) (by rw [established]; intro h; cases h)
      exact ⟨go, state⟩
    · obtain ⟨go, state, _⟩ := after.1 (Bool.eq_false_iff.mpr finished)
      exact ⟨go, state⟩
  exact ⟨afterAck, goAndState.1 ▸ run, goAndState.2.trans established,
    una.trans (ite_eq_left advancing), recv⟩

#print axioms established_advancing_ack_go

/-- The option-aware receive on an established row with a backed FIN
reaches general receive and selects an advancing ACK continuation. The
selected CE value agrees with the arrival whenever ECN is active. -/
theorem arrive_open_options_advancing_ack_with_backed_fin
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c final : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {bytes : Slice U8}
    {ends : conn.Ends} {ce : Bool} {now : U64} {reply : arrive.Reply} {ack : U64}
    (env : OpenEnv lwB lwE c a p rs) (established : c.state = .Established)
    (backed : ∃ held ∈ TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len,
      held.2 = c.recv_cold.early_fin.val)
    (lift : seq.lift_seq c.send.una sg.ack = ok ack)
    (advancing : c.send.una.val < ack.val) (sent : ack.val ≤ c.send.max.val)
    (run : arrive.Conn.arrive_open_with iR iM eR eM c decoded sg bytes ends ce now =
      ok (reply, final)) :
    ∃ sacks sackLen marked afterAck,
      arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sacks sackLen marked = ok (reply, final) ∧
      arrive.Conn.arrive_ack_with iR iM eR eM c sg sacks sackLen = ok (.Go, afterAck) ∧
      afterAck.state = .Established ∧ afterAck.send.una = ack ∧ afterAck.recv = c.recv ∧
      (marked = true → ce = true) ∧ (ce = true → c.agreed.ecn = .On → marked = true) := by
  have notWaiting : c.state ≠ .TimeWait := by rw [established]; intro h; cases h
  have notSynReceived : c.state ≠ .SynReceived := by
    rw [established]
    exact conn.State.noConfusion
  rw [TcpLayerTopDataGeneralRowWith.arrive_open_with_open_spec _ _ _ _ c decoded sg bytes ends ce now
    notWaiting (.inl notSynReceived)] at run
  have selected : ∃ sacks sackLen marked,
      arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sacks sackLen marked = ok (reply, final) ∧
      (marked = true → ce = true) ∧ (ce = true → c.agreed.ecn = .On → marked = true) := by
    split_ifs at run with selected
    · exact ⟨decoded.options.sack, decoded.options.sack_len, ce, run, id, fun marked _ => marked⟩
    · have general := TcpLayerTopDataGeneralPredictedFall.arrive_open_with_backed_fin
        iR iM eR eM c final reply sg bytes lwE backed run
      refine ⟨Array.repeat 4#usize { left := 0#u32, right := 0#u32 }, 0#u8, false, general, ?_, ?_⟩
      · intro impossible
        cases impossible
      · intro marked enabled
        change c.incarnation.agreed.ecn = .On at enabled
        simp [marked, enabled] at selected
  obtain ⟨sacks, sackLen, marked, general, ceForward, ceBack⟩ := selected
  obtain ⟨afterAck, ackRun, state, una, recv⟩ :=
    established_advancing_ack_go lwB lwE (sack := sacks) (sackLen := sackLen)
      env established lift advancing sent
  exact ⟨sacks, sackLen, marked, afterAck, general, ackRun, state, una, recv, ceForward, ceBack⟩

#print axioms arrive_open_options_advancing_ack_with_backed_fin

/-- The actual advancing ACK continuation retains its timer up to text processing. -/
theorem ack_stage_text_retransmit_with_frame
    {c afterAck final : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {ce : Bool} {reply : arrive.Reply} {ack : U64}
    (retained : ∀ selected step row,
      arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (step, row) →
      seq.lift_seq c.send.una sg.ack = ok selected →
      c.send.una.val < selected.val → selected.val < c.send.max.val →
      row.state ≠ .Closed → row.state ≠ .TimeWait →
      AckRtoArmed c row)
    (run : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, final))
    (notReset : (Flags.ofNat sg.flags.val).rst = false)
    (notMissing : missingStamp c sg = false)
    (passed : ChecksPass iR iM eR eM c sg)
    (notSyn : (Flags.ofNat sg.flags.val).syn = false)
    (hasAck : (Flags.ofNat sg.flags.val).ack = true)
    (advanced : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, afterAck))
    (lifted : seq.lift_seq c.send.una sg.ack = ok ack)
    (increased : c.send.una.val < ack.val) (notFull : ack.val < c.send.max.val)
    (notClosed : afterAck.state ≠ .Closed) (notWait : afterAck.state ≠ .TimeWait)
    (bounded : afterAck.recv.next.val < seq.LIMIT.val) :
    ∃ textInput textOutput,
      arrive.Conn.arrive_text iR iM eR eM textInput sg bytes = ok textOutput ∧
      AckRtoArmed c textInput ∧
      final.timers.retransmit = textOutput.timers.retransmit ∧
      final.now = textOutput.now ∧ final.rtt = textOutput.rtt ∧
      textInput.recv = afterAck.recv ∧ textInput.state = afterAck.state ∧
      final.state = textOutput.state ∧
      textInput.recv_buffer = afterAck.recv_buffer ∧ textInput.early = afterAck.early ∧
      textInput.recv_cold.early_fin = afterAck.recv_cold.early_fin ∧
      (ColdMaskSound afterAck → ColdMaskSound textInput) ∧
      textInput.reopen.from_tw = afterAck.reopen.from_tw ∧
      final.ecn.timer_hold = textOutput.ecn.timer_hold := by
  have hunsent := TcpLayerSackEcn.syn_ack_unsent_false_of_ack_go
    iR iM eR eM c afterAck sg sack sack_len advanced
  obtain ⟨step, row, actual, _, continued⟩ :=
    aogw_ack_with_text iR iM eR eM c sg bytes sack sack_len ce reply final c
      run notReset hunsent notMissing passed ⟨notSyn, rfl⟩ hasAck
  rw [advanced] at actual
  obtain ⟨rfl, rfl⟩ := ok_pair_inj actual
  obtain ⟨textInput, textOutput, textRun, timer, clock, rtt, entered, finalState, _, _, _, _, _, _, _, _, finalHold⟩ :=
    (continued rfl).2.2
  have armed := retained ack .Go afterAck advanced lifted increased notFull notClosed notWait
  obtain ⟨inputTimer, inputClock, inputRtt, inputRecv, inputState, inputRing, inputEarly, inputCold,
    _, inputSound, inputHold, inputReopen⟩ := entered bounded
  have inputFin := congrArg (fun fields => fields.1.1) inputCold
  refine ⟨textInput, textOutput, textRun, ?_, timer, clock, rtt, inputRecv, inputState, finalState,
    inputRing, inputEarly, inputFin, inputSound, inputReopen, finalHold⟩
  unfold AckRtoArmed
  rw [inputTimer, inputClock, inputRtt, inputHold]
  exact armed

theorem ack_stage_text_retransmit
    {c afterAck final : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {ce : Bool} {reply : arrive.Reply} {ack : U64}
    (retained : ∀ selected step row,
      arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (step, row) →
      seq.lift_seq c.send.una sg.ack = ok selected →
      c.send.una.val < selected.val → selected.val < c.send.max.val →
      row.state ≠ .Closed → row.state ≠ .TimeWait →
      AckRtoArmed c row)
    (run : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, final))
    (notReset : (Flags.ofNat sg.flags.val).rst = false)
    (notMissing : missingStamp c sg = false)
    (passed : ChecksPass iR iM eR eM c sg)
    (notSyn : (Flags.ofNat sg.flags.val).syn = false)
    (hasAck : (Flags.ofNat sg.flags.val).ack = true)
    (advanced : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, afterAck))
    (lifted : seq.lift_seq c.send.una sg.ack = ok ack)
    (increased : c.send.una.val < ack.val) (notFull : ack.val < c.send.max.val)
    (notClosed : afterAck.state ≠ .Closed) (notWait : afterAck.state ≠ .TimeWait)
    (bounded : afterAck.recv.next.val < seq.LIMIT.val) :
    ∃ textInput textOutput,
      arrive.Conn.arrive_text iR iM eR eM textInput sg bytes = ok textOutput ∧
      AckRtoArmed c textInput ∧
      final.timers.retransmit = textOutput.timers.retransmit ∧
      final.now = textOutput.now ∧ final.rtt = textOutput.rtt := by
  obtain ⟨textInput, textOutput, textRun, armed, timer, clock, rtt, _⟩ :=
    ack_stage_text_retransmit_with_frame retained run notReset notMissing passed notSyn hasAck advanced lifted increased notFull notClosed notWait bounded
  exact ⟨textInput, textOutput, textRun, armed, timer, clock, rtt⟩

theorem ack_stage_post_fin_retransmit
    {c afterAck final : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {ce : Bool} {reply : arrive.Reply} {ack : U64}
    (retained : ∀ selected step row,
      arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (step, row) →
      seq.lift_seq c.send.una sg.ack = ok selected →
      c.send.una.val < selected.val → selected.val < c.send.max.val →
      row.state ≠ .Closed → row.state ≠ .TimeWait →
      AckRtoArmed c row)
    (run : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, final))
    (notReset : (Flags.ofNat sg.flags.val).rst = false)
    (notMissing : missingStamp c sg = false)
    (passed : ChecksPass iR iM eR eM c sg)
    (notSyn : (Flags.ofNat sg.flags.val).syn = false)
    (hasAck : (Flags.ofNat sg.flags.val).ack = true)
    (advanced : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, afterAck))
    (lifted : seq.lift_seq c.send.una sg.ack = ok ack)
    (increased : c.send.una.val < ack.val) (notFull : ack.val < c.send.max.val)
    (notClosed : afterAck.state ≠ .Closed) (notWait : afterAck.state ≠ .TimeWait)
    (bounded : afterAck.recv.next.val < seq.LIMIT.val)
    (state : afterAck.state = .CloseWait ∨ afterAck.state = .Closing ∨ afterAck.state = .LastAck)
    (noFin : (sg.flags &&& arrive.FIN) = 0#u8) :
    AckRtoArmed c final := by
  obtain ⟨textInput, textOutput, textRun, armed, timer, clock, rtt, inputRecv, inputState,
    _, _, _, _, _, _, hold⟩ :=
    ack_stage_text_retransmit_with_frame retained run notReset notMissing passed notSyn hasAck advanced lifted increased notFull notClosed notWait bounded
  have idle := TcpLayerTopDataProcText.arrive_text_nofin_after_fin_spec
    iR iM eR eM textInput sg bytes
    (by
      rw [inputState]
      rcases state with same | same | same
      · exact Or.inl same
      · exact Or.inr (Or.inl same)
      · exact Or.inr (Or.inr (Or.inl same)))
    noFin (by rw [inputRecv]; exact bounded)
  rw [textRun] at idle
  obtain rfl := TcpLayerArrive.ok_inj idle
  unfold AckRtoArmed
  rw [timer, clock, rtt, hold]
  exact armed

/-- A supplied actual open-text postcondition carries the armed timer to its output. -/
theorem text_open_post_retransmit
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {textInput textOutput : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    (text : arrive.Conn.arrive_text iR iM eR eM textInput sg bytes = ok textOutput ∧
      TcpLayerTopDataProcText.ArriveTextOpenPost lwB lwE textInput textOutput sg bytes)
    (armed : textInput.timers.retransmit ≠ seq.FAR ∨
      seq.FAR.val ≤ textInput.now.val + max 1000 textInput.rtt.rto.val) :
    textOutput.timers.retransmit ≠ seq.FAR ∨
      seq.FAR.val ≤ textOutput.now.val + max 1000 textOutput.rtt.rto.val := by
  obtain ⟨shape, _, _, _, _, _, _, taken⟩ := text.2
  dsimp only [TcpLayerTopDataProcText.TakeTextBytesPost] at taken
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, timer, _⟩ := taken
  have clock : textOutput.now = textInput.now := by rw [shape]
  have rtt : textOutput.rtt = textInput.rtt := by rw [shape]
  rw [timer, clock, rtt]
  exact armed

section ActualReceiver

open TcpProtoSpec.HostForm

variable {M Rw Ow : Type} {mem : memory.Memory M B E Rw Ow Ls} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}
  {s : Tcp M B E Rw Ow Ls} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {at_ : Usize}

local notation "bR" => mem.coreconvertAsRefSelf_BufferSliceU8Inst
local notation "bM" => mem.coreconvertAsMutSelf_BufferSliceU8Inst
local notation "rR" => mem.coreconvertAsRefSelf_RunsSliceRunInst
local notation "rM" => mem.coreconvertAsMutSelf_RunsSliceRunInst

/-- An actual established receive slot supplies the text phase's physical bounds. -/
private theorem receiver_inputs {c : conn.Conn B E}
    (rows : RowsInv mem laws config key s cs l) (slot : SlotSome mem s at_ c)
    (established : c.state = .Established) :
    RingWf (bufLaw laws) c.recv_buffer ∧
    TcpLayerSackInv.RunsInv (runsLaw laws) c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val))) ∧
    c.recv.next.val ≤ c.recv.edge.val ∧ c.recv.edge.val < seq.LIMIT.val := by
  have := (rows.slot_wf at_ c slot).ack_delay_le
  have := (rows.slot_wf at_ c slot).challenge_le
  have := (rows.slot_wf at_ c slot).early_rows
  have := (rows.slot_wf at_ c slot).keep_alive_ms_ok
  have := (rows.slot_wf at_ c slot).recv_storage
  have := (rows.slot_wf at_ c slot).sacked_rows
  have := (rows.slot_wf at_ c slot).send_storage
  have := (rows.slot_wf at_ c slot).user_timeout_ms_ok
  have ring := (rows.slot_wf at_ c slot).recv_ring
  have early := (rows.slot_wf at_ c slot).early_runs
  have live := (rows.slot_wf at_ c slot).connected
  have four : HasFourTuple c.state := by rw [established]; trivial
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, nextEdge, _, _, edgeLimit, _⟩ := live four
  exact ⟨ring, early, nextEdge, by omega⟩

/-- An advancing partial ACK stays armed through the actual full text continuation,
with intentional CLOSE and TIME-WAIT clearing retained as separate alternatives. -/
theorem ack_stage_established_timer
    {c afterAck final : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {ce : Bool} {reply : arrive.Reply} {ack : U64}
    (rows : RowsInv mem laws config key s cs l) (slot : SlotSome mem s at_ c)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c a p rs)
    (established : c.state = .Established) (_fresh : c.recv.fin = false)
    (run : arrive.Conn.arrive_open_general_with bR bM rR rM c sg bytes sack sack_len ce = ok (reply, final))
    (notReset : (Flags.ofNat sg.flags.val).rst = false)
    (notMissing : missingStamp c sg = false) (passed : ChecksPass bR bM rR rM c sg)
    (notSyn : (Flags.ofNat sg.flags.val).syn = false) (hasAck : (Flags.ofNat sg.flags.val).ack = true)
    (advanced : arrive.Conn.arrive_ack_with bR bM rR rM c sg sack sack_len = ok (.Go, afterAck))
    (lifted : seq.lift_seq c.send.una sg.ack = ok ack)
    (increased : c.send.una.val < ack.val) (notFull : ack.val < c.send.max.val)
    (fits : sg.at.val + sg.text.val ≤ bytes.length)
    (noReopen : afterAck.reopen.from_tw = false) :
    AckRtoArmed c final ∨
    (final.state = .TimeWait ∧ final.timers.retransmit = seq.FAR) ∨
    (final.state = .Closed ∧ final.timers.retransmit = seq.FAR) := by
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨selected, step, actual, ackRun, ackLift, _, inside, armedAfter, _, _⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_retransmit_spec
      bR bM rR rM (bufLaw laws) (runsLaw laws) c sg sack sack_len env.state env.cold
      env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (by have := env.max_lim; omega)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded flight
  rw [advanced] at ackRun
  obtain ⟨rfl, rfl⟩ := ok_pair_inj ackRun
  rw [lifted] at ackLift
  obtain rfl := TcpLayerArrive.ok_inj ackLift
  have range : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by omega
  obtain ⟨afterSound, _, _, _, _, _, _, _, _, _, _, _, _, _, afterRecv,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, transitions⟩ := inside range
  have afterState : afterAck.state = .Established := by
    let done : Bool := match c.send.fin with
      | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
      | _ => false
    change (done = false → _) ∧ (done = true → _) at transitions
    cases hd : done with
    | false => exact (transitions.1 hd).2.1.trans established
    | true =>
      have other := (transitions.2 hd).2.2.2
      exact (other (by rw [established]; intro impossible; cases impossible) (by rw [established]; intro impossible; cases impossible)
        (by rw [established]; intro impossible; cases impossible)).2.1.trans established
  have bound : afterAck.recv.next.val < seq.LIMIT.val := by rw [afterRecv]; exact env.next_lim
  have retained : ∀ selected step row,
      arrive.Conn.arrive_ack_with bR bM rR rM c sg sack sack_len = ok (step, row) →
      seq.lift_seq c.send.una sg.ack = ok selected →
      c.send.una.val < selected.val → selected.val < c.send.max.val →
      row.state ≠ .Closed → row.state ≠ .TimeWait →
      AckRtoArmed c row := by
    intro selected chosen row chosenRun chosenLift
    rw [advanced] at chosenRun
    obtain ⟨rfl, rfl⟩ := ok_pair_inj chosenRun
    rw [lifted] at chosenLift
    obtain rfl := TcpLayerArrive.ok_inj chosenLift
    exact armedAfter
  obtain ⟨textInput, textOutput, textRun, armed, timer, clock, rtt, inputRecv, inputState,
    finalState, inputRing, inputEarly, _, inputSound, inputReopen, finalHold⟩ := ack_stage_text_retransmit_with_frame retained run notReset notMissing
      passed notSyn hasAck advanced lifted increased notFull
      (by rw [afterState]; intro impossible; cases impossible) (by rw [afterState]; intro impossible; cases impossible) bound
  obtain ⟨afterRing, afterEarly⟩ := TcpLayerArrive.arrive_ack_with_go_receive_storage
    bR bM rR rM c afterAck sg sack sack_len advanced
  have ringFrame := inputRing.trans afterRing
  have earlyFrame := inputEarly.trans afterEarly
  obtain ⟨ring, early, nextEdge, edgeLimit⟩ := receiver_inputs rows slot established
  have recv : textInput.recv = c.recv := inputRecv.trans afterRecv
  obtain ⟨textClock, textRtt, _, effect⟩ :=
    TcpLayerTopCloseArriveTextSpec.arrive_text_established_timer_mask_frame
      bR bM rR rM (bufLaw laws) (runsLaw laws) (Or.inl (inputState.trans afterState)) (inputSound afterSound)
      (by rw [ringFrame]; exact ring) (by rw [recv, ringFrame, earlyFrame]; exact early)
      (by rw [recv]; exact nextEdge) (by rw [recv]; exact edgeLimit) fits textRun
  rw [finalState]
  rcases effect with same | cleared
  · left
    have textHold := congrArg conn.EcnState.timer_hold
      (TcpLayerSackEcn.arrive_text_ecn_eq bR bM rR rM textInput textOutput sg bytes
        (inputReopen.trans noReopen) textRun)
    unfold AckRtoArmed
    rw [timer, clock, rtt, same, textClock, textRtt, finalHold, textHold]
    exact armed
  · exact absurd (inputState.trans afterState) cleared.1

/-- A live output outside TIME-WAIT retains an armed retransmission timer. -/
theorem ack_stage_established_live_timer
    {c afterAck final : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {ce : Bool} {reply : arrive.Reply} {ack : U64}
    (rows : RowsInv mem laws config key s cs l) (slot : SlotSome mem s at_ c)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c a p rs)
    (established : c.state = .Established) (fresh : c.recv.fin = false)
    (run : arrive.Conn.arrive_open_general_with bR bM rR rM c sg bytes sack sack_len ce = ok (reply, final))
    (notReset : (Flags.ofNat sg.flags.val).rst = false)
    (notMissing : missingStamp c sg = false) (passed : ChecksPass bR bM rR rM c sg)
    (notSyn : (Flags.ofNat sg.flags.val).syn = false) (hasAck : (Flags.ofNat sg.flags.val).ack = true)
    (advanced : arrive.Conn.arrive_ack_with bR bM rR rM c sg sack sack_len = ok (.Go, afterAck))
    (lifted : seq.lift_seq c.send.una sg.ack = ok ack)
    (increased : c.send.una.val < ack.val) (notFull : ack.val < c.send.max.val)
    (fits : sg.at.val + sg.text.val ≤ bytes.length)
    (noReopen : afterAck.reopen.from_tw = false)
    (live : final.state ≠ .Closed) (notTimeWait : final.state ≠ .TimeWait) :
    AckRtoArmed c final := by
  rcases ack_stage_established_timer rows slot env established fresh run notReset notMissing passed
      notSyn hasAck advanced lifted increased notFull fits noReopen with armed | ⟨waiting, _⟩ | ⟨closed, _⟩
  · exact armed
  · exact False.elim (notTimeWait waiting)
  · exact False.elim (live closed)

end ActualReceiver

#print axioms ack_stage_established_live_timer
#print axioms ack_stage_established_timer
#print axioms ack_stage_text_retransmit_with_frame
#print axioms ack_stage_post_fin_retransmit
#print axioms text_open_post_retransmit
#print axioms ack_stage_text_retransmit
#print axioms classify_general_with

end TcpLayerTopDataGeneralClassifyRun
