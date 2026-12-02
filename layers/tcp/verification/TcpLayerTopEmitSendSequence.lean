import TcpLayerTopEmitSendHeader

/-! # Row emit: the sequence clause of `SendRules` (`SendSequenceOk`)

`TcpProtoSpec.SendSequenceOk a p s` for the segment a TCP row emits, with `a := inc.agreed`,
`p := inc.proto` and `s := tx.seg` as the assembly instantiates them. The clause has three
parts, one lemma each:

* `syn_no_fin_clause`: a SYN carries no FIN. Proved from `PlanFlagFacts.syn_at_iss`.
* `data_octets_clause`: each data octet is either a retransmission of the value the log recorded
  at that sequence number, or new at SND.NXT, and lies before our FIN. Not proved (see below).
* `fin_clause`: a FIN sits at `ourFinSeq`, or at/after SND.NXT. Not proved (see below).

`sendSequenceOk_of_clauses` assembles them into `SendSequenceOk`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersRowEmitResidual (PlanFlagFacts)

namespace TcpLayerTopEmitSendSequence

variable {Bf Rn : Type} {row : conn.Conn Bf Rn} {pl : output.Plan} {seg : Segment}
  {a : Agreed} {p : List Event}

/-- A SYN carries no FIN (RFC 9293 §3.1: SYN and FIN are sequenced separately, and the planner
never sets both). Premises:
* `hff : PlanFlagFacts row pl`: `PlanFlagFacts` of `prepare_row_plan_facts` in the assembly
  (`hff := hplanF.1`).
* `hsyn`, `hfin`: the header flag bits equal the plan's bits 1 and 0, from the assembly's
  `hsyn`/`hfin` hypotheses of `rowEmitStepResidual_of_minimal`. -/
theorem syn_no_fin_clause (hff : PlanFlagFacts row pl)
    (hsyn : seg.header.flags.syn = pl.flags.val.testBit 1)
    (hfin : seg.header.flags.fin = pl.flags.val.testBit 0) :
    seg.header.flags.syn = true → seg.header.flags.fin = false := by
  intro hs
  have h := hff.syn_at_iss (hsyn.symm.trans hs)
  rw [hfin]
  exact h.2.2

/-- The data clause of `SendSequenceOk`: every data octet is either a retransmission of the value
the log recorded at its sequence number, or new at SND.NXT, and lies below our FIN.

NOT PROVED. The retransmission case needs the value link between `sentOctets` and the send
stream: a recorded octet's value equals the stream byte at its position. That fact is not in
`RowMatchesInc` (`sent_before` gives only membership, `send_buf_bytes` only the current buffer),
and nothing in the repository proves it. The emitted data bytes (`out'.val`) must also be tied
to the ring buffer, which lives in the write facts, not in the assembly's hypotheses. -/
theorem data_octets_clause (hrst : seg.header.flags.rst = false)
    (hka : keepAliveForm (sndState a p) seg = false) :
    ∀ i < seg.data.length,
      let y := seg.firstDataSeq + UInt32.ofNat i
      (match (sentOctets a p).find? (fun h => h.seq == y) with
       | some h => seg.data.getD i 0 = h.value
       | none => (sndState a p).iss = none ∨
           inRange32 (sndState a p).nxt seg.data.length y = true) ∧
      (∀ f, ourFinSeq p = some f → lt32 y f = true) := by
  sorry

/-- The FIN clause of `SendSequenceOk`: a FIN sits at our recorded FIN sequence number, or, when
none is recorded, at or after SND.NXT.

NOT PROVED. It needs `ourFinSeq p = some f` to be tied to the row's FIN position
(`send.fin = Sent at`, through `fin_sent_iff`/`fin_sent_fresh`) and the FIN's segment end to
match that position. The plan facts give `fin_sent_fresh`, but the link from the log's
`ourFinSeq` to `row.send.fin` is not among the assembly's hypotheses. -/
theorem fin_clause (hrst : seg.header.flags.rst = false)
    (hka : keepAliveForm (sndState a p) seg = false) :
    seg.header.flags.fin = true →
      match ourFinSeq p with
      | some f => finSeqOf seg = f
      | none => le32 (sndState a p).nxt (finSeqOf seg) = true := by
  sorry

/-- `SendSequenceOk` for an emitted segment, assembled from its three clauses. -/
theorem sendSequenceOk_of_clauses (hff : PlanFlagFacts row pl)
    (hsyn : seg.header.flags.syn = pl.flags.val.testBit 1)
    (hfin : seg.header.flags.fin = pl.flags.val.testBit 0)
    (hrst : seg.header.flags.rst = false) :
    SendSequenceOk a p seg := by
  unfold SendSequenceOk
  cases hka : keepAliveForm (sndState a p) seg
  · simp only [Bool.false_eq_true, ↓reduceIte]
    intro _
    exact ⟨syn_no_fin_clause hff hsyn hfin, data_octets_clause hrst hka, fin_clause hrst hka⟩
  · simp

end TcpLayerTopEmitSendSequence
