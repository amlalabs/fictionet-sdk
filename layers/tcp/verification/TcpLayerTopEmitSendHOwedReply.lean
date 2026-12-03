import TcpLayerTopEmitSendCtx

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

variable {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)}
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
        simp [UScalar.val_or, arrive.SYN, arrive.ACK]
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
  have hs : arrive.SYN.val = 2 := by unfold arrive.SYN; rfl
  have hf : arrive.FIN.val = 1 := by unfold arrive.FIN; rfl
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
                  (emitTx s' row inc hd out' seg).seg.header.flags.syn = false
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
    left
    have hmem : r ∈ owedReplies inc.agreed inc.proto := by rw [hO]; exact List.mem_cons_self
    have hns := not_synSent_of_owed C hO
    have hackF := ack_flag_of_not_synSent C hns
    have hRcv := rcvNxtOk_of_not_synSent C hns
    cases r with
    | rst o => exact absurd hmem (C.hrm0.no_owed_rst o)
    | ack n =>
      rcases C.hrm0.owed_sync C.hft (.ack n) hmem with ⟨n', hn', -, hle, -⟩ | ⟨hd', -⟩ | ⟨hs', -⟩
      · obtain rfl : n' = n := (Reply.ack.inj hn').symm
        refine ⟨hackF, ?_, C.hno_rst, ?_, hRcv, ?_⟩
        · cases hs : seg.header.flags.syn with
          | false => exact Or.inl rfl
          | true =>
            -- MISSING: the SYN,ACK sent with an `.ack n` at the head of the owed list must be in
            -- the log's SYN-RECEIVED phase, at the log's ISS, with SEG.ACK = n.
            sorry
        · rw [C.hack hackF]; exact hle
        · intro hnone
          cases hs : seg.header.flags.syn with
          | true => exact syn_no_fin_data C hs
          | false => exact no_iss_no_fin_data C hnone hs
      · cases hd'
      · cases hs'
    | ackData =>
      -- MISSING: `.ackData` owed means the segment goes at SND.NXT of the log (SND.MAX).
      sorry
    | synAck =>
      rcases C.hrm0.owed_sync C.hft .synAck hmem with ⟨n, hn, -⟩ | ⟨hd', -⟩ | ⟨-, hni⟩
      · cases hn
      · cases hd'
      have hbit : s'.built.plan.flags.val.testBit 1 = true := by
        by_cases hmax : row.incarnation.send.max = row.incarnation.send.iss
        · by_cases htw : row.incarnation.state = .TimeWait
          · exact absurd hmax (tw_max_ne_iss C htw)
          · exact C.ready.unsent_syn hni hmax htw
        · -- MISSING: our SYN has gone (ISS < SND.MAX) and SND.NXT = ISS; the plan is the
          -- SYN,ACK unless the retransmission was denied (`check_retrans_r1_r2`, lib.rs
          -- `plan_row`), which sends the owed ACK at SND.MAX instead.
          sorry
      have hs : seg.header.flags.syn = true := C.hsyn.trans hbit
      exact ⟨hs, hackF, C.hno_rst, (syn_no_fin_data C hs).1⟩

end TcpLayerTopEmitSendHOwedReply
