import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Handshake.SynRecv.ReceiveCursor
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Obs.End
import TcpLayer.Lemmas.Row.EmitRecords.Ctx.EmitRecCtx
import TcpLayer.Lemmas.Row.EmitRecords.Recovery.A.EmitDupIdle
import TcpLayer.Lemmas.Row.Recovery.Base.RetryOwedKept
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.PlanNewTxFacts
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowMatchesIncAfterEmit
import TcpLayer.Lemmas.Cookie.Tag

/-! # The passive-retry SYN,ACK stays owed across a row emit

`emit_retry_owed_kept`: the `RetryOwedKept` premise of `GoBackPending.of_sent` at a row emit.
When the ISS is pending again before and after the emit (the passive SYN retry rewound
SND.NXT to ISS after a SYN,ACK went out, and the log owes the SYN,ACK again), the emitted
segment takes no sequence space: a segment that does moves SND.NXT past the ISS. Such a
segment has no SYN and no RST, so the owed SYN,ACK stays owed (`owedStep`):

* the owed replies start with the SYN,ACK and the segment is the bare ACK of the R2-held
  retry (`retryAckForm`): every owed ACK is answered, the SYN,ACK stays
  (`retry_ack_form_of_pending`, as `owed_of_ctx` reads the planner);
* the head is the SYN,ACK and the planner planned the segment itself: the plan carries SYN
  (`plan_unsent_syn`), which a segment that takes no sequence space does not;
* the head is another reply: it answers that reply, and no reply coalesces a SYN,ACK into a
  segment without SYN (`Reply.coalesces`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Inc.appendOwn appendOwn_entries appendOwn_agreed)
open TcpLayerTopRowRecovery (RetryOwedKept)
open TcpLayerTopRowEmitRecords
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopStreamGoBack

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {tx : Tx} {more : SendMore} {end1 : U64}

/-- A send without SYN or RST keeps an owed SYN,ACK, unless the SYN,ACK heads the owed
replies and the send is not the bare ACK of a held retry. -/
theorem synAck_kept_sent_noSyn {a : Agreed} {p : List Event} {x : Tx} {o : List Reply}
    (rst : x.seg.header.flags.rst = false) (syn : x.seg.header.flags.syn = false)
    (head : ∀ rest, o = .synAck :: rest → retryAckForm a p x.seg o = true)
    (member : Reply.synAck ∈ o) : Reply.synAck ∈ TcpProtoSpec.owedStep a o (p, .sent x) := by
  cases o with
  | nil => cases member
  | cons r rest =>
    have step : TcpProtoSpec.owedStep a (r :: rest) (p, .sent x) =
        if retryAckForm a p x.seg (r :: rest) = true then (r :: rest).filter (fun q => !q.isAck)
        else rest.filter (fun q => !(r.coalesces x.seg q)) := by
      simp only [TcpProtoSpec.owedStep, rst, Bool.false_eq_true, ↓reduceIte]
    rw [step]
    by_cases form : retryAckForm a p x.seg (r :: rest) = true
    · simp only [form, ↓reduceIte]
      exact List.mem_filter.mpr ⟨member, rfl⟩
    · simp only [form, Bool.false_eq_true, ↓reduceIte]
      have hr : r ≠ .synAck := fun e => form (by subst e; exact head rest rfl)
      have inRest : Reply.synAck ∈ rest :=
        (List.mem_cons.mp member).resolve_left (fun e => hr e.symm)
      refine List.mem_filter.mpr ⟨inRest, ?_⟩
      have hs : x.seg.isSynAck = false := by simp [Segment.isSynAck, syn]
      have hc : r.coalesces x.seg .synAck = false := by
        cases r with
        | synAck => exact absurd rfl hr
        | ack n =>
          show (Reply.synAck.isAck || (Reply.synAck == Reply.synAck && x.seg.isSynAck &&
            !x.seg.header.flags.rst && !x.seg.header.flags.fin)) = false
          rw [hs]
          simp only [Bool.and_false, Bool.false_and, Bool.or_false]
          rfl
        | ackData => rfl
        | rst o' => rfl
      rw [hc]
      rfl

/-- **The passive-retry SYN,ACK stays owed across a row emit** (`RetryOwedKept`). -/
theorem emit_retry_owed_kept
    (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1) :
    RetryOwedKept row row' inc (Inc.appendOwn inc [.entry (.sent tx more)]) := by
  intro _ next' _ _ next una max prior owed
  have hent : entries (Inc.appendOwn inc [.entry (.sent tx more)]).log =
      entries inc.log ++ [.sent tx more] := by rw [appendOwn_entries]; rfl
  have htxseg : tx.seg = seg := by rw [C.htx]
  obtain ⟨issUna, unaNext, nextMax, _, _⟩ := emit_send_wf C
  have hend := emit_end_val C
  have hnext := C.hcur.next_val
  have hft := C.hfour
  -- the emit takes no sequence space: one that does moves SND.NXT past the ISS
  have hocc : end1 = s'.built.plan.seq := by
    by_contra hocc
    rw [ite_eq_right_of_eq_false _ _ (eq_false hocc)] at hnext
    have occ' : 0 < s'.built.plan.text.val ∨
        (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8 := C.hcur.end_ne.mp hocc
    have seqGe : row.incarnation.send.una.val ≤ s'.built.plan.seq.val :=
      C.hplan.2.2.1 (runsLaw laws) C.ready.iss_una unaNext nextMax occ'
    have hev : end1.val ≠ s'.built.plan.seq.val := fun e => hocc (UScalar.eq_of_val_eq e)
    have hissv : row'.incarnation.send.iss.val = row.incarnation.send.iss.val := by
      rw [C.hcore.send_iss_eq]
    dsimp only [conn.Conn.send] at *
    omega
  -- no SYN, no RST
  have synBit : s'.built.plan.flags.val.testBit 1 = false := by
    cases hb : s'.built.plan.flags.val.testBit 1
    · rfl
    · rw [hb] at hend; simp only [↓reduceIte] at hend
      have := congrArg UScalar.val hocc
      omega
  have synF : seg.header.flags.syn = false := C.hsyn.trans synBit
  obtain ⟨_, _, hrst_bit, hack_bit⟩ :=
    TcpLayerTopTimersRowEmitInputs.emit_ports_from_pair
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row s'.built hd.len out out' seg inc.pair C.ready C.hspan
      ⟨_, (bufLaw laws).as_ref row.send_buffer.storage⟩ (C.hrm0.pair_eq C.hfour) C.hwr C.hencs
  have rstF : seg.header.flags.rst = false := hrst_bit.trans C.hplan.1.no_rst
  -- the log after the send
  change Reply.synAck ∈ owedReplies (Inc.appendOwn inc [.entry (.sent tx more)]).agreed
    (proj (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log))
  rw [appendOwn_agreed, hent, TcpLayerTopHandshakeSynRecvRstObsEnd.proj_snoc_sent,
    TcpProtoSpec.ResetProgress.owedReplies_append]
  refine synAck_kept_sent_noSyn (by rw [htxseg]; exact rstF) (by rw [htxseg]; exact synF)
    (fun rest hO => ?_) owed
  rw [htxseg]
  -- the SYN,ACK heads the owed replies: the planner sent the held retry's bare ACK
  have hO : owedReplies inc.agreed inc.proto = .synAck :: rest := hO
  have hmem : Reply.synAck ∈ owedReplies inc.agreed inc.proto := owed
  have reads : TcpLayerTopRowReads.RowReads deviceMtu row inc := C.hRowsP.reads C.hslot (by rw [C.hcs_nm]; simp)
  have hni : row.send.next = row.send.iss := UScalar.eq_of_val_eq (by
    dsimp only [conn.Conn.send] at *; omega)
  have huna : row.send.una = row.send.iss := UScalar.eq_of_val_eq (by
    dsimp only [conn.Conn.send] at *; omega)
  have hlt : row.send.iss.val < row.send.max.val := max
  have hmax : row.incarnation.send.max ≠ row.incarnation.send.iss := fun e => by
    have := congrArg UScalar.val e
    dsimp only [conn.Conn.send] at *
    omega
  have hns : row.state ≠ .SynSent := by
    intro hs
    have h := (reads.syn_sent hs).no_owed
    rw [hO] at h
    cases h
  have hst : TcpLayerTopRowReads.SynUnackedState row.state := by
    rcases (C.hRowsP.1.syn_una_iss_sync at_ row C.hslot hft).2 huna with e | e | e | e
    · exact absurd e hns
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e)
  have htw : row.incarnation.state ≠ .TimeWait := by
    intro e
    rcases hst with h | h | h <;> (change row.incarnation.state = _ at h; rw [h] at e; cases e)
  have mark := (reads.first_syn_ack hft).1 hst huna hlt
  simp only [prior, ↓reduceIte] at mark
  rcases C.ready.planner_source with ⟨source, same, -, planned⟩ |
    ⟨noText, ackOnly, seqMax, ackOwed, -⟩
  · -- the planner planned the segment itself: it carries SYN
    exfalso
    have send : source.incarnation.send = row.incarnation.send := by rw [← same]
    have sourceState : source.incarnation.state = row.incarnation.state := by rw [← same]
    have synPlanned := (TcpLayerTopTimersBurstSent.plan_unsent_syn _ _ _ _ source s'.built.plan
      planned (by rw [send]; exact hni) (by rw [sourceState]; exact htw)).1
    rw [synBit] at synPlanned
    cases synPlanned
  · -- R2 holds the SYN,ACK and the owed ACK goes alone (`retryAckForm`)
    have hsnd := C.hrm0.snd_sync hft hlt
    have received : row.state = .SynReceived := by
      rcases hst with st | later
      · exact st
      · exfalso
        have notQueued := C.hrm0.syn_unacked_fin_sent hft huna later
        have notNone := C.hrm0.fin_in_closing (by
          rcases later with st | st
          · exact Or.inl st
          · exact Or.inr (Or.inr (Or.inl st)))
        have finNone := (reads.synack_head hft htw).before_fin hmem
        cases fin : row.send.fin with
        | None => exact notNone fin
        | Queued => exact notQueued fin
        | Sent at' =>
          have sentSeq := (C.hrm0.fin_sent_iff hft).1 at' fin
          rw [finNone] at sentSeq
          cases sentSeq
    obtain ⟨n, pending⟩ := (reads.synack_ack hst huna).2 hmax mark received ackOwed
    obtain ⟨net0, -, -, het0⟩ :=
      (C.hR.1 (slotRecordId at_ row) C.hrm0.in_names).2.2.2.2.2.2.2.2 inc
        (by rw [C.hcs_nm]; simp)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, events⟩ := het0.2.2.2.2.1
    have phaseRead : phase inc.agreed inc.proto = .synReceived := by
      rw [C.hrm0.phase_eq]; simp [rowPhase, received]
    have hackF : seg.header.flags.ack = true := by
      rw [hack_bit, ackOnly, arrive.ACK_val]; decide
    have finF : seg.header.flags.fin = false := by
      rw [C.hfin, ackOnly, arrive.ACK_val]; decide
    have noData : seg.data = [] := by
      apply List.eq_nil_of_length_eq_zero
      rw [C.hdlen, noText]; rfl
    have notAcked : (sndState inc.agreed inc.proto).synAcked = false := by
      rw [hsnd.2.2.2.1]
      exact decide_eq_false (by have := congrArg UScalar.val huna; omega)
    have bare : bareAck inc.agreed inc.proto seg = true := by
      simp [bareAck, keepAliveForm, hackF, synF, finF, rstF, noData, notAcked]
    have seqEq : seg.header.seq = (sndState inc.agreed inc.proto).nxt := by
      rw [hsnd.2.2.1, C.hseq, seqMax,
                TcpEffect.emptySeqOf_syn (s := row.incarnation.send) (congrArg UScalar.val huna).le]
    have hRcv : RcvNxtOk inc.agreed inc.proto seg.header.ack := by
      obtain ⟨rs, hrs, hnext', -⟩ := C.hrm0.rcv_sync hft (by rw [received]; intro h; cases h)
      simp only [RcvNxtOk, hrs]
      rw [C.hack hackF, hnext']
    change retryAckForm inc.agreed inc.proto seg (owedReplies inc.agreed inc.proto) = true
    rw [hO]
    exact TcpLayerTopHandshakeSynRecv.retry_ack_form_of_pending events phaseRead hO ⟨n, pending⟩
      prior bare seqEq hRcv

end TcpLayerTopStreamGoBack

#print axioms TcpLayerTopStreamGoBack.synAck_kept_sent_noSyn
#print axioms TcpLayerTopStreamGoBack.emit_retry_owed_kept
