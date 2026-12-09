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
import TcpLayer.Lemmas.Emit.Send.Ctx
import TcpLayer.Lemmas.Handshake.SynRecv.ReceiveCursor
import TcpLayer.Lemmas.OwedHeadUnsentSyn
import TcpLayer.Lemmas.Handshake.SynRecv.ReceiveCursor
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.SynUnacked.MemAppendSynced
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.Facts
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits
import TcpLayer.Effect.Arrive.Constants

/-! # Row emit: the owed-replies clause of `SendRules`

The `match owedReplies a p with` conjunct of `TcpProtoSpec.SendRules` for the segment a row
emits (`a := inc.agreed`, `p := inc.proto`). The emitted segment carries no RST
(`EmitSendCtx.hno_rst`), so the empty case holds vacuously and a non-empty list needs `ReplyOk`
of its head. An owed `.rst` is excluded by `RowMatchesInc.no_owed_rst`; SYN-SENT owes nothing
(`SynSentFresh.no_owed`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopEmitSendCtx

set_option autoImplicit false

namespace TcpLayerTopEmitSendHOwedReply

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {end1 : U64}

/-- With a reply owed the row is not in SYN-SENT (`SynSentFresh.no_owed`). -/
theorem not_synSent_of_owed
    (C : EmitSendCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg end1)
    {r : Reply} {rest : List Reply} (hO : owedReplies inc.agreed inc.proto = r :: rest) :
    row.state ≠ .SynSent := by
  intro hs
  have h := (C.hreads.syn_sent hs).no_owed
  rw [hO] at h
  cases h

/-- Outside SYN-SENT the emitted segment carries ACK: a non-SYN plan has ACK
(`ack_unless_syn`), a SYN plan is `SYN | ACK` (`syn_flags`). -/
theorem ack_flag_of_not_synSent
    (C : EmitSendCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg end1)
    (hns : row.state ≠ .SynSent) : seg.header.flags.ack = true := by
  rw [C.hack_bit]
  by_cases hs : s'.built.plan.flags.val.testBit 1 = true
  · have hflags := C.hff.syn_flags hs
    cases hst : row.incarnation.state with
    | SynSent => exact absurd hst hns
    | _ =>
      simp only [hst] at hflags
      have bits : (arrive.SYN ||| arrive.ACK).val = 18 := by
        simp [UScalar.val_or, arrive.SYN_eq, arrive.ACK_eq]
      rw [hflags, bits]
      decide
  · exact C.hff.ack_unless_syn (by simpa using hs)

/-- Outside SYN-SENT the emitted ACK field is the log's RCV.NXT (`rcv_sync`). -/
theorem rcvNxtOk_of_not_synSent
    (C : EmitSendCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg end1)
    (hns : row.state ≠ .SynSent) : RcvNxtOk inc.agreed inc.proto seg.header.ack := by
  obtain ⟨rs, hrs, hnext, -⟩ := C.hrm0.rcv_sync C.hft hns
  simp only [RcvNxtOk, hrs]
  rw [C.hack (ack_flag_of_not_synSent C hns), hnext]

/-- A SYN plan sends no text and no FIN (`syn_at_iss`). -/
theorem syn_no_fin_data
    (C : EmitSendCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg end1)
    (hs : seg.header.flags.syn = true) : seg.header.flags.fin = false ∧ seg.data = [] := by
  obtain ⟨-, htext, hfin⟩ := C.hff.syn_at_iss (C.hsyn.symm.trans hs)
  refine ⟨C.hfin.trans hfin, ?_⟩
  apply List.eq_nil_of_length_eq_zero
  rw [C.hdlen, htext]
  rfl

/-- The FIN bit is clear when neither SYN nor FIN is set. -/
theorem fin_bit_of_no_syn_fin {f : U8} (h : (f &&& (arrive.SYN ||| arrive.FIN)) = 0#u8) :
    f.val.testBit 0 = false := by
  have hv := congrArg UScalar.val h
  rw [UScalar.val_and, UScalar.val_or] at hv
  have hs : arrive.SYN.val = 2 := arrive.SYN_val
  have hf : arrive.FIN.val = 1 := arrive.FIN_val
  rw [hs, hf] at hv
  have := congrArg (fun n => Nat.testBit n 0) hv
  simpa [Nat.testBit_and] using this

/-- Before the log has an ISS, a non-SYN segment carries no FIN and no text: the row's SYN
has not gone (`snd_sync`), so SND.NXT = SND.MAX = ISS, where a row outside TIME-WAIT plans
its SYN (`PreparedRowReady.unsent_syn`) and TIME-WAIT sends a bare ACK (`tw_ack_only`). -/
theorem no_iss_no_fin_data
    (C : EmitSendCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg end1)
    (hnone : (sndState inc.agreed inc.proto).iss = none)
    (hs : seg.header.flags.syn = false) : seg.header.flags.fin = false ∧ seg.data = [] := by
  have hin := C.ready.iss_next
  have hnm := C.ready.next_max
  have hmax : row.send.max.val = row.send.iss.val := by
    refine Nat.le_antisymm ?_ (Nat.le_trans hin hnm)
    refine Nat.le_of_not_lt fun hlt => ?_
    have hi := (C.hrm0.snd_sync C.hft hlt).1
    rw [hi] at hnone
    cases hnone
  have hnext : row.incarnation.send.next = row.incarnation.send.iss :=
    UScalar.eq_of_val_eq (by have := hin; have := hnm; show row.send.next.val = row.send.iss.val; omega)
  have hmaxe : row.incarnation.send.max = row.incarnation.send.iss := UScalar.eq_of_val_eq hmax
  by_cases htw : row.incarnation.state = .TimeWait
  · obtain ⟨htext, hfs⟩ := C.hff.tw_ack_only htw
    refine ⟨C.hfin.trans (fin_bit_of_no_syn_fin hfs), ?_⟩
    apply List.eq_nil_of_length_eq_zero
    rw [C.hdlen, htext]
    rfl
  · have hsyn := C.ready.unsent_syn hnext hmaxe htw
    rw [C.hsyn, hsyn] at hs
    cases hs

/-- A TIME-WAIT row has sent its SYN: its FIN is sent past ISS and below SND.MAX
(`fin_past_iss`); a FIN still queued is not acknowledged, which TIME-WAIT has
(`state_sync`, `fin_sent_iff`). -/
theorem tw_max_ne_iss
    (C : EmitSendCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg end1)
    (htw : row.incarnation.state = .TimeWait) :
    row.incarnation.send.max ≠ row.incarnation.send.iss := by
  intro hmax
  have hfin := C.hrm0.fin_in_closing (Or.inr (Or.inr (Or.inr (Or.inr htw))))
  have hss := (C.hrm0.state_sync C.hft).2.2.2
  cases hf : row.incarnation.send.fin with
  | None => exact hfin hf
  | Queued =>
    have hno := (C.hrm0.fin_sent_iff C.hft).2 (Or.inr hf)
    simp only [ourFinAcked, hno] at hss
    revert hss
    cases hst : row.incarnation.state <;> simp_all
  | Sent at' =>
    have := C.hreads.fin_past_iss C.hft at' hf
    have hv : row.send.max.val = row.send.iss.val := congrArg UScalar.val hmax
    omega

/-- A SYN sent with an `.ack n` at the head of the owed list is the `<SYN,ACK>` at ISS while our
SYN is unacknowledged (`ReplyOk` `.ack`). The plan's SYN goes
at SND.NXT = ISS (`syn_at_iss`, `syn_only_at_unacked`), so SND.UNA = ISS. Once our SYN has gone
(ISS < SND.MAX) the log's ISS is the row's and its SYN is unacknowledged (`snd_sync`). Before it
has gone the log has no SYN of ours (`unsent_syn_no_syns`), so no ISS, and along the valid log
the owed list is then the `<SYN,ACK>` the peer's SYN demanded, behind resets only
(`owedReplies_head_synAck_of_iss_none_le`); no reset is owed (`no_owed_rst`), so its head is not
an `.ack`. -/
theorem syn_ack_of_owed_ack
    (C : EmitSendCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg end1)
    {n : UInt32} {rest : List Reply} (hO : owedReplies inc.agreed inc.proto = .ack n :: rest)
    (hns : row.state ≠ .SynSent) (hs : seg.header.flags.syn = true) :
    (sndState inc.agreed inc.proto).synAcked = false ∧
      (sndState inc.agreed inc.proto).iss = some seg.header.seq ∧
      seg.header.flags.fin = false ∧ seg.data = [] := by
  obtain ⟨hfin0, hdata0⟩ := syn_no_fin_data C hs
  have hbit : s'.built.plan.flags.val.testBit 1 = true := C.hsyn.symm.trans hs
  obtain ⟨hseqIss, -, -⟩ := C.hff.syn_at_iss hbit
  have hnext : row.incarnation.send.next = row.incarnation.send.iss :=
    (C.hff.syn_only_at_unacked hbit).resolve_left hns
  have hune := ((C.hRows.slot_wf at_ row C.hslot).connected C.hft).una_le_next
  have hiu := C.ready.iss_una
  have hin := C.ready.iss_next
  have hnm := C.ready.next_max
  have huna : row.send.una.val = row.send.iss.val := by
    have hv := congrArg UScalar.val hnext
    change row.send.next.val = row.send.iss.val at hv
    omega
  have hseq' : seg.header.seq = UInt32.ofNat row.send.iss.val := by
    rw [C.hseq, hseqIss]
  by_cases hmax : row.send.iss.val < row.send.max.val
  · obtain ⟨hiss, -, -, hsa, -⟩ := C.hrm0.snd_sync C.hft hmax
    refine ⟨?_, ?_, hfin0, hdata0⟩
    · rw [hsa, huna]; simp
    · rw [hiss, hseq']
  · exfalso
    have hmaxv : row.send.max.val = row.send.iss.val := by omega
    have hnil := (C.hrm0.unsent_syn_no_syns C.hft hmaxv).1
    have hissN := TcpLayerTopOwedHeadUnsentSyn.sndState_iss_none_of_ourSyns_nil inc.agreed
      inc.proto hnil
    obtain ⟨net0, -, -, het0⟩ :=
      (C.hR.1 (slotRecordId at_ row) C.hrm0.in_names).2.2.2.2.2.2.2.2 inc
        (by rw [C.hcs_nm]; simp)
    have htk : inc.proto.take inc.proto.length = inc.proto := List.take_of_length_le (le_refl _)
    have hd := TcpLayerTopOwedHeadUnsentSyn.owedReplies_head_synAck_of_iss_none_le
      (p := inc.proto) het0.2.2.2.2.1 C.hrm0.not_ended inc.proto.length (le_refl _)
      (Or.inr ⟨C.hrm0.not_awaiting_rst, C.hrm0.not_pending_abort⟩) (by rw [htk]; exact hissN)
    rw [htk] at hd
    rcases hd with ⟨-, hall⟩ | ⟨-, rsts, rest', how, hrsts⟩
    · obtain ⟨o, ho⟩ := hall (.ack n) (by rw [hO]; exact List.mem_cons_self)
      cases ho
    · cases rsts with
      | nil => rw [hO] at how; simp at how
      | cons q qs =>
        obtain ⟨o, ho⟩ := hrsts q List.mem_cons_self
        apply C.hrm0.no_owed_rst o
        rw [how, ho]; simp

/-- The FIN bit masked alone is clear when neither SYN nor FIN is set. -/
theorem and_fin_of_no_syn_fin {f : U8} (h : (f &&& (arrive.SYN ||| arrive.FIN)) = 0#u8) :
    (f &&& arrive.FIN) = 0#u8 := by
  have hb := fin_bit_of_no_syn_fin h
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_and]
  have hf : arrive.FIN.val = 1 := arrive.FIN_val
  rw [hf, Nat.and_one_is_mod]
  rw [Nat.testBit_zero] at hb
  have h0 : (0#u8).val = 0 := rfl
  rw [h0]
  simp only [decide_eq_false_iff_not] at hb
  omega

/-- An `.ackData` owed is answered at SND.NXT of the log without SYN (`ReplyOk` `.ackData`).
Owed, it means SND.NXT = SND.MAX = SND.UNA past ISS and no resend owed (`owed_sync`).
The plan is no SYN: a SYN goes only at SND.NXT = ISS. A plan with
text, SYN or FIN starts at SND.NXT (`plan_start`, no resend owed); any other is no keep-alive,
which goes only with no ACK owed (`ka_exact`), so it starts at or above SND.NXT and at or below
SND.MAX (`seq_le_max`). Either way at SND.MAX, the log's SND.NXT (`snd_sync`). -/
theorem ack_data_of_owed
    (C : EmitSendCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg end1)
    (hmem : Reply.ackData ∈ owedReplies inc.agreed inc.proto) (hns : row.state ≠ .SynSent)
    (hackF : seg.header.flags.ack = true)
    (hRcv : RcvNxtOk inc.agreed inc.proto seg.header.ack) :
    TcpProtoSpec.ReplyOk inc.agreed inc.proto seg .ackData := by
  rcases C.hrm0.owed_sync C.hft .ackData hmem with ⟨n, hn, -⟩ | ⟨-, hao, hnm, hum, hres, hiu⟩ |
    ⟨hs', -⟩
  · cases hn
  · have hum' := congrArg UScalar.val hum
    have hnm' := congrArg UScalar.val hnm
    have hmaxlt : row.send.iss.val < row.send.max.val := by omega
    obtain ⟨-, -, hnxt, -⟩ := C.hrm0.snd_sync C.hft hmaxlt
    have hsynF : seg.header.flags.syn = false := by
      cases hs : seg.header.flags.syn with
      | false => rfl
      | true =>
        exfalso
        have hbit : s'.built.plan.flags.val.testBit 1 = true := C.hsyn.symm.trans hs
        have hni := congrArg UScalar.val ((C.hff.syn_only_at_unacked hbit).resolve_left hns)
        change row.send.next.val = row.send.iss.val at hni
        omega
    have hseqmax : s'.built.plan.seq.val = row.send.max.val := by
      by_cases hocc : 0 < s'.built.plan.text.val ∨
          (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8
      · obtain ⟨hst, -⟩ := C.ready.plan_start hres hocc
        rw [hst]; exact hnm'
      · have htext : s'.built.plan.text = 0#u64 :=
          UScalar.eq_of_val_eq (by
            have := hocc; simp only [not_or, not_lt] at this; show s'.built.plan.text.val = 0; omega)
        have hsf : (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 := by
          simp only [not_or, not_not] at hocc; exact hocc.2
        have hle := C.ready.plan_facts.seq_le_max
        refine Nat.le_antisymm hle (Nat.le_of_not_lt fun hlt => ?_)
        have hlt' : s'.built.plan.seq.val < row.incarnation.send.next.val := by
          change s'.built.plan.seq.val < row.send.next.val; omega
        have hk := (C.ready.plan_facts.ka_exact hlt' htext (and_fin_of_no_syn_fin hsf)).2.2
        change row.ack_owed = false at hk
        rw [hao] at hk; cases hk
    refine ⟨hackF, hsynF, C.hno_rst, ?_, hRcv⟩
    rw [hnxt, C.hseq, hseqmax]
  · cases hs'

/-- With a `<SYN,ACK>` at the head of the owed list, a prepared segment without SYN is the
bare ACK sent while the `<SYN,ACK>` retransmission is held (`retryAckForm`). The owed
`<SYN,ACK>` puts SND.NXT at ISS (`owed_sync`), where the planner plans the SYN
(`plan_unsent_syn`): a plan without SYN is the standalone ACK at SND.MAX that `prepare` selects
when `retransmission_allowed` denies the resend (`PreparedRowReady.planner_source`), with an
ACK owed. A SYN not yet sent, or the first `<SYN,ACK>` after a crossing SYN, is never denied
(`unsent_syn`, `first_syn_ack`), so a `<SYN,ACK>` has gone before (`RowReads.first_syn_ack`),
the row is in SYN-RECEIVED (a pending `<SYN,ACK>` precedes our FIN, `synack_head`) and the
ACK it owes is in the log's queue (`synack_ack`), at RCV.NXT
(`TcpLayerTopHandshakeSynRecv.retry_ack_form_of_pending`). -/
theorem retry_ack_of_held
    (C : EmitSendCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg end1)
    {rest : List Reply} (hO : owedReplies inc.agreed inc.proto = .synAck :: rest)
    (hns : row.state ≠ .SynSent) (hackF : seg.header.flags.ack = true)
    (hRcv : RcvNxtOk inc.agreed inc.proto seg.header.ack)
    (hni : row.send.next = row.send.iss)
    (hnoSyn : s'.built.plan.flags.val.testBit 1 = false) :
    retryAckForm inc.agreed inc.proto seg (.synAck :: rest) = true := by
  have hmem : Reply.synAck ∈ owedReplies inc.agreed inc.proto := by
    rw [hO]; exact List.mem_cons_self
  have wf := (C.hRows.slot_wf at_ row C.hslot).connected C.hft
  have hiu := C.ready.iss_una
  have hune := wf.una_le_next
  have huna : row.send.una = row.send.iss := by
    apply UScalar.eq_of_val_eq
    have hv := congrArg UScalar.val hni
    change row.send.next.val = row.send.iss.val at hv
    omega
  have hst : TcpLayerTopRowReads.SynUnackedState row.state := by
    rcases (C.hRows.syn_una_iss_sync at_ row C.hslot C.hft).2 huna with e | e | e | e
    · exact absurd e hns
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e)
  have htw : row.incarnation.state ≠ .TimeWait := by
    intro e
    rcases hst with h | h | h <;> (change row.incarnation.state = _ at h; rw [h] at e; cases e)
  have hbitF : ¬ s'.built.plan.flags.val.testBit 1 = true := by rw [hnoSyn]; exact Bool.false_ne_true
  have hmaxne : row.incarnation.send.max ≠ row.incarnation.send.iss :=
    fun hmax => hbitF (C.ready.unsent_syn hni hmax htw)
  have hlt : row.send.iss.val < row.send.max.val := by
    have h1 := C.ready.iss_next
    have h2 := C.ready.next_max
    have hne : row.send.max.val ≠ row.send.iss.val := fun e => hmaxne (UScalar.eq_of_val_eq e)
    omega
  -- the plan is the standalone ACK of a denied retransmission
  obtain ⟨htext, hflags, hseqMax, hao⟩ : s'.built.plan.text = 0#u64 ∧
      s'.built.plan.flags = arrive.ACK ∧ s'.built.plan.seq = row.incarnation.send.max ∧
      row.incarnation.ack_owed = true := by
    rcases C.ready.planner_source with ⟨source, frame, _, run⟩ | ⟨text, ack, seqMax, owed, _⟩
    · exfalso
      have send := congrArg (fun r : conn.Conn Bf Rn => r.incarnation.send) frame
      have state := congrArg (fun r : conn.Conn Bf Rn => r.incarnation.state) frame
      change source.incarnation.send = row.incarnation.send at send
      change source.incarnation.state = row.incarnation.state at state
      obtain ⟨syn, _⟩ := TcpLayerTopTimersBurstSent.plan_unsent_syn _ _ _ _ source s'.built.plan run
        (by rw [send]; exact hni) (by rw [state]; exact htw)
      exact hbitF syn
    · exact ⟨text, ack, seqMax, owed⟩
  -- a `<SYN,ACK>` has gone before
  have hread := (C.hreads.first_syn_ack C.hft).1 hst huna hlt
  have hprior : (ourSyns inc.proto).any (·.isSynAck) = true := by
    cases prior : (ourSyns inc.proto).any (·.isSynAck)
    · simp only [prior, Bool.false_eq_true, ↓reduceIte] at hread
      exact absurd (C.ready.first_syn_ack hread hni htw) hbitF
    · rfl
  have hgone : row.send_cold.first_syn_ack = conn.FirstSynAck.Gone := by
    simpa only [hprior, ↓reduceIte] using hread
  have hhead : TcpLayerTopRowSynUnacked.SynAckHeadLog inc.agreed inc.proto :=
    C.hreads.synack_head C.hft htw
  have hnoFin := hhead.before_fin hmem
  have hsr : row.state = .SynReceived := by
    have closing : (row.state = .FinWait1 ∨ row.state = .Closing) → False := by
      intro hcl
      have hne : row.send.fin ≠ conn.Fin.None := by
        rcases hcl with e | e
        · exact C.hrm0.fin_in_closing (Or.inl e)
        · exact C.hrm0.fin_in_closing (Or.inr (Or.inr (Or.inl e)))
      have hnq : row.send.fin ≠ conn.Fin.Queued := C.hrm0.syn_unacked_fin_sent C.hft huna hcl
      cases hf : row.send.fin with
      | None => exact hne hf
      | Queued => exact hnq hf
      | Sent at0 =>
        have sent := (C.hrm0.fin_sent_iff C.hft).1 at0 hf
        rw [hnoFin] at sent
        cases sent
    rcases hst with h | h | h
    · exact h
    · exact (closing (Or.inl h)).elim
    · exact (closing (Or.inr h)).elim
  have hpending := (C.hreads.synack_ack hst huna).2 hmaxne hgone hsr hao
  obtain ⟨net0, -, -, het0⟩ :=
    (C.hR.1 (slotRecordId at_ row) C.hrm0.in_names).2.2.2.2.2.2.2.2 inc
      (by rw [C.hcs_nm]; simp)
  have hvu := het0.2.2.2.2.1
  have hevents : ∀ pe ∈ withPrefix inc.proto, EventOk _ _ inc.agreed pe :=
    fun _ member => hvu.event_ok member
  obtain ⟨rs, hrs, -⟩ := C.hrm0.rcv_sync C.hft hns
  have hpeer : (peerSyn inc.proto).isSome = true := by
    rw [← TcpLayerTopCloseArriveTwSpec.receiveState_isSome_iff_peerSyn_of_valid hevents, hrs]
    rfl
  have hphase := TcpLayerTopRowSynUnacked.pending_retry_phase C.hrm0 C.hft hmem hprior hpeer
    (fun _ => hhead) hiu hune C.ready.next_max
  obtain ⟨-, -, hnxt, hsa, -⟩ := C.hrm0.snd_sync C.hft hlt
  have hsynF : seg.header.flags.syn = false := C.hsyn.trans hnoSyn
  have hfinF : seg.header.flags.fin = false := by
    rw [C.hfin, hflags]
    exact TcpLayerTopTimersRowEmitResidual.ack_bit0_false
  have hdata : seg.data = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [C.hdlen, htext]
    rfl
  have hsaF : (sndState inc.agreed inc.proto).synAcked = false := by
    rw [hsa, huna]; simp
  have hbare : bareAck inc.agreed inc.proto seg = true := by
    simp [bareAck, keepAliveForm, hackF, hsynF, hfinF, C.hno_rst, hdata, hsaF]
  have hseq : seg.header.seq = (sndState inc.agreed inc.proto).nxt := by
    rw [hnxt, C.hseq, hseqMax]
  exact TcpLayerTopHandshakeSynRecv.retry_ack_form_of_pending hevents hphase hO hpending hprior
    hbare hseq hRcv

/-- **Owed-replies clause of `SendRules`** for the emitted segment. -/
theorem owed_of_ctx
    (C : EmitSendCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg end1) :
    match owedReplies inc.agreed inc.proto with
    | r :: rest =>
      TcpProtoSpec.ReplyOk inc.agreed inc.proto (emitTx s' row inc hd out' seg).seg r ∨
        (emitTx s' row inc hd out' seg).seg.header.flags.rst = true ∧
            ((r :: rest).any fun q =>
                match q with
                | Reply.rst orig => decide (RstFormOk orig (emitTx s' row inc hd out' seg).seg)
                | _ => false) =
              true ∨
          (emitTx s' row inc hd out' seg).seg.header.flags.rst = true ∧
            abortMayRst inc.agreed inc.proto = true ∧
              (emitTx s' row inc hd out' seg).seg.header.seq = (sndState inc.agreed inc.proto).nxt ∧
                (emitTx s' row inc hd out' seg).seg.header.flags.ack = false ∧
                  (emitTx s' row inc hd out' seg).seg.header.flags.syn = false ∨
<<<<<<< HEAD
          retryAckForm inc.agreed inc.proto (emitTx s' row inc hd out' seg).seg (r :: rest) = true
=======
            retryAckForm inc.agreed inc.proto (emitTx s' row inc hd out' seg).seg (r :: rest) = true
>>>>>>> rel/main-candidate
    | [] =>
      (emitTx s' row inc hd out' seg).seg.header.flags.rst = true →
        abortMayRst inc.agreed inc.proto = true ∧
          (emitTx s' row inc hd out' seg).seg.header.seq = (sndState inc.agreed inc.proto).nxt ∧
            (emitTx s' row inc hd out' seg).seg.header.flags.ack = false ∧
              (emitTx s' row inc hd out' seg).seg.header.flags.syn = false := by
  have hseg : (emitTx s' row inc hd out' seg).seg = seg := rfl
  rw [hseg]
  cases hO : owedReplies inc.agreed inc.proto with
  | nil =>
    intro h
    rw [C.hno_rst] at h
    cases h
  | cons r rest =>
    have hmem : r ∈ owedReplies inc.agreed inc.proto := by rw [hO]; exact List.mem_cons_self
    have hns := not_synSent_of_owed C hO
    have hackF := ack_flag_of_not_synSent C hns
    have hRcv := rcvNxtOk_of_not_synSent C hns
    cases r with
    | rst o => exact absurd hmem (C.hrm0.no_owed_rst o)
    | ack n =>
      left
      rcases C.hrm0.owed_sync C.hft (.ack n) hmem with ⟨n', hn', -, hle, -⟩ | ⟨hd', -⟩ | ⟨hs', -⟩
      · obtain rfl : n' = n := (Reply.ack.inj hn').symm
        left
        refine ⟨hackF, ?_, C.hno_rst, ?_, hRcv, ?_⟩
        · cases hs : seg.header.flags.syn with
          | false => exact Or.inl rfl
          | true => exact Or.inr (syn_ack_of_owed_ack C hO hns hs)
        · rw [C.hack hackF]; exact hle
        · intro hnone
          cases hs : seg.header.flags.syn with
          | true => exact syn_no_fin_data C hs
          | false => exact no_iss_no_fin_data C hnone hs
      · cases hd'
      · cases hs'
    | ackData => exact Or.inl (ack_data_of_owed C hmem hns hackF hRcv)
    | synAck =>
      rcases C.hrm0.owed_sync C.hft .synAck hmem with ⟨n, hn, -⟩ | ⟨hd', -⟩ | ⟨-, hni⟩
      · cases hn
      · cases hd'
<<<<<<< HEAD
      by_cases hbit : s'.built.plan.flags.val.testBit 1 = true
      · have hs : seg.header.flags.syn = true := C.hsyn.trans hbit
        exact Or.inl ⟨hs, hackF, C.hno_rst, (syn_no_fin_data C hs).1⟩
      · exact Or.inr (Or.inr (Or.inr
          (retry_ack_of_held C hO hns hackF hRcv hni (by simpa using hbit))))
=======
      have withSyn (hbit : s'.built.plan.flags.val.testBit 1 = true) :
          TcpProtoSpec.ReplyOk inc.agreed inc.proto seg .synAck := by
        have hs : seg.header.flags.syn = true := C.hsyn.trans hbit
        exact ⟨hs, hackF, C.hno_rst, (syn_no_fin_data C hs).1⟩
      by_cases hmax : row.incarnation.send.max = row.incarnation.send.iss
      · left
        apply withSyn
        by_cases htw : row.incarnation.state = .TimeWait
        · exact absurd hmax (tw_max_ne_iss C htw)
        · exact C.ready.unsent_syn hni hmax htw
      · -- Our SYN has gone (ISS < SND.MAX) with SND.NXT = ISS.
        have hiu := C.ready.iss_una
        have hune := ((C.hRows.slot_wf at_ row C.hslot).connected C.hft).una_le_next
        have huna : row.send.una = row.send.iss := by
          apply UScalar.eq_of_val_eq
          have hv := congrArg UScalar.val hni
          change row.send.next.val = row.send.iss.val at hv
          omega
        have hlt : row.send.iss.val < row.send.max.val := by
          have h1 := C.ready.iss_next
          have h2 := C.ready.next_max
          have hne : row.send.max.val ≠ row.send.iss.val := fun e => hmax (UScalar.eq_of_val_eq e)
          omega
        have hst : TcpLayerTopRowReads.SynUnackedState row.state := by
          rcases (C.hRows.syn_una_iss_sync at_ row C.hslot C.hft).2 huna with e | e | e | e
          · exact absurd e hns
          · exact Or.inl e
          · exact Or.inr (Or.inl e)
          · exact Or.inr (Or.inr e)
        have htw : row.incarnation.state ≠ .TimeWait := by
          intro e
          rcases hst with h | h | h <;> (change row.incarnation.state = _ at h; rw [h] at e; cases e)
        have mark := (C.hreads.first_syn_ack C.hft).1 hst huna hlt
        cases prior : (ourSyns inc.proto).any (·.isSynAck) with
        | false =>
          -- The first SYN,ACK after the crossing SYN (`RowReads.first_syn_ack`): the planner
          -- plans it at ISS and `retransmission_allowed` lets it go whatever R2 says.
          left
          simp only [prior, Bool.false_eq_true, ↓reduceIte] at mark
          exact withSyn (C.ready.first_syn_ack mark hni htw)
        | true =>
          -- A SYN,ACK has gone: the owed one answers a repeated passive SYN.
          simp only [prior, ↓reduceIte] at mark
          rcases C.ready.planner_source with ⟨source, same, -, planned⟩ |
            ⟨noText, ackOnly, seqMax, ackOwed, -⟩
          · left
            have send : source.incarnation.send = row.incarnation.send := by rw [← same]
            have sourceState : source.incarnation.state = row.incarnation.state := by rw [← same]
            exact withSyn (TcpLayerTopTimersBurstSent.plan_unsent_syn _ _ _ _ source s'.built.plan
              planned (by rw [send]; exact hni) (by rw [sourceState]; exact htw)).1
          · -- R2 holds the SYN,ACK and the owed ACK goes alone (`retryAckForm`).
            right; right; right
            have hsnd := C.hrm0.snd_sync C.hft hlt
            have received : row.state = .SynReceived := by
              rcases hst with st | later
              · exact st
              · exfalso
                have notQueued := C.hrm0.syn_unacked_fin_sent C.hft huna later
                have notNone := C.hrm0.fin_in_closing (by
                  rcases later with st | st
                  · exact Or.inl st
                  · exact Or.inr (Or.inr (Or.inl st)))
                have finNone := (C.hreads.synack_head C.hft htw).before_fin hmem
                cases fin : row.send.fin with
                | None => exact notNone fin
                | Queued => exact notQueued fin
                | Sent at' =>
                  have sentSeq := (C.hrm0.fin_sent_iff C.hft).1 at' fin
                  rw [finNone] at sentSeq
                  cases sentSeq
            obtain ⟨n, pending⟩ := (C.hreads.synack_ack hst huna).2 hmax mark received ackOwed
            obtain ⟨net0, -, -, het0⟩ :=
              (C.hR.1 (slotRecordId at_ row) C.hrm0.in_names).2.2.2.2.2.2.2.2 inc
                (by rw [C.hcs_nm]; simp)
            obtain ⟨_, _, _, _, _, _, _, _, _, _, events⟩ := het0.2.2.2.2.1
            have phaseRead : phase inc.agreed inc.proto = .synReceived := by
              rw [C.hrm0.phase_eq]; simp [rowPhase, received]
            have synF : seg.header.flags.syn = false := by
              rw [C.hsyn, ackOnly, arrive.ACK_val]; decide
            have finF : seg.header.flags.fin = false := by
              rw [C.hfin, ackOnly, arrive.ACK_val]; decide
            have noData : seg.data = [] := by
              apply List.eq_nil_of_length_eq_zero
              rw [C.hdlen, noText]; rfl
            have notAcked : (sndState inc.agreed inc.proto).synAcked = false := by
              rw [hsnd.2.2.2.1]
              exact decide_eq_false (by have := congrArg UScalar.val huna; omega)
            have bare : bareAck inc.agreed inc.proto seg = true := by
              simp [bareAck, keepAliveForm, hackF, synF, finF, C.hno_rst, noData, notAcked]
            have seqEq : seg.header.seq = (sndState inc.agreed inc.proto).nxt := by
              rw [hsnd.2.2.1, C.hseq, seqMax]
            exact TcpLayerTopHandshakeSynRecv.retry_ack_form_of_pending events phaseRead hO ⟨n, pending⟩ prior bare
              seqEq hRcv
>>>>>>> rel/main-candidate

end TcpLayerTopEmitSendHOwedReply
