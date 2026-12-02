import TcpLayerTopEmitSendHeader

/-! # Row emit: the owed-replies clause of `SendRules` for the segment a row emits

The `match owedReplies a p with` conjunct of `TcpProtoSpec.SendRules`, for the segment a row
emits. The emitted segment never carries RST, so the head reply must be answered by `ReplyOk`
(or `owedReplies` is empty, where the RST implication holds vacuously). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersRowEmitResidual (PlanFlagFacts)

namespace TcpLayerTopEmitSendOwed

variable {Bf Rn : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
  {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
  {pl : output.Plan} {seg : Segment}

/-- **Owed-replies clause of `SendRules`** for the emitted segment `seg` (the `match
owedReplies a p with` conjunct, with `a := inc.agreed`, `p := inc.proto`).

Premises, with their sources in `rowEmitStepResidual_of_minimal` (TcpLayerTopTimersRowEmitResidualAssembly):
* `hft : HasFourTuple row.state`: `ready.live` (`have hft`).
* `hrm0 : RowMatchesInc lwB lwE l nm row inc`: the theorem's `hrm0`.
* `hff : PlanFlagFacts row pl`: `hplanF.1` (`have hff`), with `pl := s'.built.plan`.
* `hno_rst`: the theorem's `have hno_rst`.
* `hack_bit`: `emit_ports_from_pair`'s fourth output (`hack_bit`), the same fact `hack_iff` is
  built from.
* `hseq`, `hsyn`, `hack`: the theorem's hypotheses of the same names.

The `.rst` head is excluded by `RowMatchesInc.no_owed_rst`; the `[]` case is vacuous under
`hno_rst`. -/
theorem owed_clause (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hff : PlanFlagFacts row pl)
    (hno_rst : seg.header.flags.rst = false)
    (hack_bit : seg.header.flags.ack = pl.flags.val.testBit 4)
    (hseq : seg.header.seq = UInt32.ofNat pl.seq.val)
    (hsyn : seg.header.flags.syn = pl.flags.val.testBit 1)
    (hack : seg.header.flags.ack = true → seg.header.ack = UInt32.ofNat row.incarnation.recv.next.val) :
    match owedReplies inc.agreed inc.proto with
    | r :: rest => ReplyOk inc.agreed inc.proto seg r ∨
      (seg.header.flags.rst = true ∧
        (r :: rest).any (fun q => match q with
          | .rst orig => decide (RstFormOk orig seg)
          | _ => false) = true) ∨
      (seg.header.flags.rst = true ∧ abortMayRst inc.agreed inc.proto = true ∧
        seg.header.seq = (sndState inc.agreed inc.proto).nxt ∧
        seg.header.flags.ack = false ∧ seg.header.flags.syn = false)
    | [] => seg.header.flags.rst = true →
        abortMayRst inc.agreed inc.proto = true ∧ seg.header.seq = (sndState inc.agreed inc.proto).nxt ∧
          seg.header.flags.ack = false ∧ seg.header.flags.syn = false := by
  cases hO : owedReplies inc.agreed inc.proto with
  | nil =>
    intro h
    rw [hno_rst] at h
    cases h
  | cons r rest =>
    left
    have hmem : r ∈ owedReplies inc.agreed inc.proto := by rw [hO]; exact List.mem_cons_self
    cases r with
    | rst o => exact absurd hmem (hrm0.no_owed_rst o)
    | ack n =>
      rcases hrm0.owed_sync hft (.ack n) hmem with ⟨n', hn', hao, hle, hspan⟩ | ⟨hd, _⟩ | ⟨hs, _⟩
      · obtain rfl : n' = n := (Reply.ack.inj hn').symm
        -- The emitted segment carries ACK: a non-SYN plan has ACK (`ack_unless_syn`); a SYN
        -- plan outside SYN-SENT is SYN|ACK (`syn_flags`).
        have hackF : seg.header.flags.ack = true := by
          rw [hack_bit]
          by_cases hs : pl.flags.val.testBit 1 = true
          · by_cases hss : row.incarnation.state = .SynSent
            · sorry
            · rw [hff.syn_flags hs]
              have bits : (arrive.SYN ||| arrive.ACK).val = 18 := by
                simp [UScalar.val_or, arrive.SYN, arrive.ACK]
              simp only [bits]
              decide
          · exact hff.ack_unless_syn (by simpa using hs)
        -- RCV.NXT of the emitted segment is the row's RCV.NXT, which `rcv_sync` ties to the log.
        have hRcv : RcvNxtOk inc.agreed inc.proto seg.header.ack := by
          by_cases hss : row.state = .SynSent
          · sorry
          · obtain ⟨rs, hrs, hnext, -⟩ := hrm0.rcv_sync hft hss
            simp only [RcvNxtOk, hrs]
            rw [hack hackF, hnext]
        refine ⟨hackF, ?_, hno_rst, ?_, hRcv, ?_⟩
        · by_cases hs : seg.header.flags.syn = true
          · sorry
          · exact Or.inl (by simpa using hs)
        · rw [hack hackF]; exact hle
        · intro _
          -- A SYN-less first segment sends no text or FIN before the ISS is sent.
          sorry
      · cases hd
      · cases hs
    | ackData =>
      -- `.ackData` needs `SEG.SEQ = SND.NXT` (a bare ACK at SND.NXT), not in `PlanFlagFacts`.
      sorry
    | synAck =>
      -- `.synAck` needs the emitted SYN-ACK to carry SYN at SND.NXT = ISS, from `owed_sync`.
      sorry

end TcpLayerTopEmitSendOwed
