import TcpLayer.Lemmas.Row.EmitRecords.Recovery.Origin
import TcpLayer.Lemmas.Row.EmitRecords.Recovery.C
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Sack.Recovery
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan
import TcpLayer.Lemmas.Stream.GoBack.Emit
/-! # TcpLayerTopStreamGoBack: the go-back records across a row emit

After a retransmission timeout with data outstanding and no processed SACK option since, the
scoreboard holds nothing (`RowSackCong.sack_board` reads it against the SACK blocks since the
last timeout, and a timeout empties those), so an occupying planned segment starts at SND.NXT or
at SND.UNA (`plan_owed_origin`, `plan_first_rfc`, `plan_lost_board_ne_nil`). A send therefore
extends the go-back cover (`GoBackCover`) and takes positions off the owed range
(`GoBackPending`) without a gap. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Inc.appendOwn appendOwn_entries appendOwn_agreed)
open TcpLayerTopRowRecovery (RowRecovery GoBackCover GoBackPending)
open TcpLayerTopRowEmitRecords
set_option autoImplicit false

namespace TcpLayerTopStreamGoBack

/-! ## The emit -/

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {tx : Tx} {more : SendMore} {end1 : U64}

/-- **The scoreboard is empty** after a timeout with no SACK since. -/
theorem emit_board_empty
    (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (nosack : NoSackSinceRto inc.agreed (entries inc.log)) :
    row.sacked.len.val = 0 :=
  row_board_empty C.hRowsP.1 C.hslot C.hfour (C.hRowsP.sack C.hslot (by rw [C.hcs_nm]; simp)) nosack

/-- **An occupying send starts at SND.NXT or at SND.UNA** after a timeout with no SACK since:
at SND.NXT, or the first segment again at SND.UNA; `plan_lost` gives nothing with an empty board. -/
theorem emit_seq_origin
    (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (nosack : NoSackSinceRto inc.agreed (entries inc.log))
    (occ : ¬ end1 = s'.built.plan.seq) :
    s'.built.plan.seq.val = row.send.next.val ∨ s'.built.plan.seq.val = row.send.una.val :=
  row_seq_origin C.hRowsP.1 C.hslot C.hfour (C.hRowsP.sack C.hslot (by rw [C.hcs_nm]; simp))
    C.ready C.hcur nosack occ

/-- **An occupying send starts at or below SND.NXT** after a timeout with no SACK since. -/
theorem emit_seq_le_next
    (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (nosack : NoSackSinceRto inc.agreed (entries inc.log))
    (occ : ¬ end1 = s'.built.plan.seq) :
    s'.built.plan.seq.val ≤ row.send.next.val := by
  obtain ⟨_, hun, _, _, _⟩ := emit_send_wf C
  rcases emit_seq_origin C nosack occ with e | e
  · exact Nat.le_of_eq e
  · rw [e]; exact hun

/-- **`RowRecovery.go_back` across the emit.** -/
theorem emit_go_back
    (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    GoBackCover row' (Inc.appendOwn inc [.entry (.sent tx more)]) := by
  have hent : entries (Inc.appendOwn inc [.entry (.sent tx more)]).log =
      entries inc.log ++ [.sent tx more] := by rw [appendOwn_entries]; rfl
  have htxseg : tx.seg = seg := by rw [C.htx]
  have hu : row'.send.una = row.send.una := C.hcur.una
  obtain ⟨_, hun, hnm, _, hspan⟩ := emit_send_wf C
  have hseq_le : s'.built.plan.seq.val ≤ row.send.max.val := C.ready.plan_facts.seq_le_max
  have hend := emit_end_val C
  have hseglen := emit_segLen C
  have hnext := C.hcur.next_val
  have hmax := C.hcur.max_val
  refine h.go_back.of_sent (fun _ => C.hfour) (Nat.le_of_eq (congrArg UScalar.val hu.symm)) ?_
    (appendOwn_agreed _ _) hent ?_
  · intro hlt
    show row.incarnation.send.next.val < row.incarnation.send.max.val
    change row'.incarnation.send.next.val < row'.incarnation.send.max.val at hlt
    rw [hnext, hmax] at hlt
    split_ifs at hlt with hocc
    · have : end1.val = s'.built.plan.seq.val := congrArg UScalar.val hocc
      dsimp only [conn.Conn.send] at *
      omega
    · dsimp only [conn.Conn.send] at *
      omega
  · intro nosack z hz1 hz2
    change row.incarnation.send.next.val ≤ z at hz1
    change z < row'.incarnation.send.next.val at hz2
    rw [hnext] at hz2
    split_ifs at hz2 with hocc
    · omega
    · have hle := emit_seq_le_next C nosack hocc
      refine ⟨emit_stream C hocc, ?_⟩
      apply occupies_lift (σ := s'.built.plan.seq.val) (by rw [htxseg]; exact C.hseq)
      · dsimp only [conn.Conn.send] at *; omega
      · dsimp only [conn.Conn.send] at *; omega

/-- **`RowRecovery.go_back_pending` across the emit.** -/
theorem emit_go_back_pending
    (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    GoBackPending row' (Inc.appendOwn inc [.entry (.sent tx more)]) := by
  have hent : entries (Inc.appendOwn inc [.entry (.sent tx more)]).log =
      entries inc.log ++ [.sent tx more] := by rw [appendOwn_entries]; rfl
  have htxseg : tx.seg = seg := by rw [C.htx]
  have hu : row'.send.una = row.send.una := C.hcur.una
  have hiss : row'.send.iss = row.send.iss := C.hcore.send_iss_eq
  obtain ⟨issUna, hun, hnm, _, hspan⟩ := emit_send_wf C
  have hseq_le : s'.built.plan.seq.val ≤ row.send.max.val := C.ready.plan_facts.seq_le_max
  have hend := emit_end_val C
  have hseglen := emit_segLen C
  have hnext := C.hcur.next_val
  have hmax := C.hcur.max_val
  refine h.go_back_pending.of_sent (fun hf z hz1 hzu hz2 => ?_) (appendOwn_agreed _ _) hent
  change row'.incarnation.send.next.val ≤ z at hz1
  change row'.incarnation.send.una.val ≤ z at hzu
  change z < row'.incarnation.send.max.val at hz2
  rw [hnext] at hz1
  rw [hmax] at hz2
  have hu' : row'.incarnation.send.una.val = row.incarnation.send.una.val := congrArg UScalar.val hu
  rw [hu'] at hzu
  by_cases hocc : end1 = s'.built.plan.seq
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hocc)] at hz1
    have hev : end1.val = s'.built.plan.seq.val := congrArg UScalar.val hocc
    refine ⟨C.hfour, hz1, hzu, by dsimp only [conn.Conn.send] at *; omega, Or.inl ?_,
      fun hz hs => ⟨by rw [hiss]; exact hz, ?_⟩⟩
    · unfold occupies
      have hl0 : tx.seg.segLen = 0 := by omega
      rw [hl0, TcpLayerAcceptable.inRange32_eq]
      simp
    · -- no sequence space: no SYN, so our SYNs are unchanged by this segment
      have hsyn0 : tx.seg.isSyn = false := by
        rw [htxseg]
        unfold Segment.isSyn
        rw [C.hsyn]
        cases hb : s'.built.plan.flags.val.testBit 1
        · rfl
        · rw [hb] at hend; simp only [↓reduceIte] at hend; omega
      change (ourSyns (proj (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log))).any
        (·.isSynAck) = false
      rw [hent, TcpLayerTopHandshakeSynRecvRstObsEnd.proj_snoc_sent,
        TcpLayerTopInv.ourSyns_snoc_sent_keep _ _ hsyn0]
      exact hs
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hocc)] at hz1
    have occ' : 0 < s'.built.plan.text.val ∨
        (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8 := C.hcur.end_ne.mp hocc
    have una_next := ((C.hRowsP.1.slot_wf at_ row C.hslot).connected C.hfour).una_le_next
    have next_max := ((C.hRowsP.1.slot_wf at_ row C.hslot).connected C.hfour).next_le_max
    have seqGe : row.incarnation.send.una.val ≤ s'.built.plan.seq.val :=
      C.hplan.2.2.1 (runsLaw laws) C.ready.iss_una una_next next_max occ'
    have hev : end1.val ≠ s'.built.plan.seq.val := fun e => hocc (UScalar.eq_of_val_eq e)
    refine ⟨C.hfour, by dsimp only [conn.Conn.send] at *; omega, hzu,
      by dsimp only [conn.Conn.send] at *; omega, Or.inl ?_, fun hz _ => ?_⟩
    · exact occupies_lift_false (by rw [htxseg]; exact C.hseq)
        (by dsimp only [conn.Conn.send] at *; omega)
        (by dsimp only [conn.Conn.send] at *; omega)
    · exfalso
      have hz' : z = row.incarnation.send.iss.val := hz
      dsimp only [conn.Conn.send] at *
      omega

/-- **`EmitStreamOblResidual.timResend_new` at the emit** (RFC 2018 section 5.1, RFC 6675
section 5.1): after a timeout with data outstanding and no SACK since, a data segment that
sends its first octet again starts at SND.NXT, with every position from SND.UNA to it taken by
a stream send after the timeout (`GoBackCover`), or at SND.UNA with nothing below it. -/
theorem emit_timResend_new
    (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc)
    (htext_acked : 0 < s'.built.plan.text.val → row.send.iss.val < row.send.una.val) :
    let a := inc.agreed
    let tr := entries inc.log
    let x := tx
    ∀ i t, i < tr.length → tr[i]? = some (.timerExpired t) →
      earliestOutstanding a (proj (tr.take i)) ≠ none →
      let nxt₀ := (sndState a (proj (tr.take i))).nxt
      (rxs (proj (tr.take i))).any (fun r => !r.seg.sackValues.isEmpty) = true →
      (∀ k, i < k → k < tr.length → ∀ r m', tr[k]? = some (.received r m') →
        r.d.action = .process → r.seg.sackValues = []) →
      lt32 (sndState a (proj tr)).una nxt₀ = true →
      x.seg.data ≠ [] →
      retransmits a (proj tr) x.seg x.seg.firstDataSeq = true →
      ∀ z, inRange32 (sndState a (proj tr)).una
          (x.seg.firstDataSeq - (sndState a (proj tr)).una).toNat z = true →
        ∃ k y n, i < k ∧ k < tr.length ∧ tr[k]? = some (.sent y n) ∧
          streamSend a (proj (tr.take k)) y.seg = true ∧ occupies y.seg z = true := by
  have htxseg : tx.seg = seg := by rw [C.htx]
  exact row_timResend_new (x := tx) C.hRowsP.1 C.hslot C.hfour
    (C.hRowsP.sack C.hslot (by rw [C.hcs_nm]; simp)) h C.ready C.hspan C.hcur C.hrm0
    (by rw [htxseg]; exact C.hseq) (by rw [htxseg]; exact C.hdlen) (by rw [htxseg]; exact C.hsyn)
    htext_acked

#print axioms emit_go_back
#print axioms emit_go_back_pending
#print axioms emit_timResend_new

end TcpLayerTopStreamGoBack
