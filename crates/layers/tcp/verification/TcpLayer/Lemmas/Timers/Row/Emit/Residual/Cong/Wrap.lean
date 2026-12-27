import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.Arrive.RfcCore.NonProcess
import TcpLayer.Lemmas.Data.General.Go.Ack.Seq
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Data.User.Helpers.RetransRtoSnocDataUser
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Row.Emit.Active.SentBeforeSnocSentIff
import TcpLayer.Lemmas.Timers.Row.Emit.Active.SndSyncAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Cong.Count
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Cong.Gate

/-! # TcpLayerTopTimersRowEmitResidualCongWrap: the stream and wrap premises of `cong_sync_after_emit_of_gate`

* `hstream` (`stream_send_of_emit`): the emitted segment with sequence space is a stream send
  (`streamSend_of_span` from the plan's text span and the matched SND.UNA, SND.NXT).
* `hwrap` (`wrap_free_of_emit`): a send whose round is still open occupies no position in
  `[SND.MAX, SND.MAX')`. A received entry after the send does not move SND.UNA (it would
  end the round), so its data octets stay in `sentOctets` and are below SND.MAX
  (`sentBefore_false_of_ge_max`); its SYN would leave our SYN unacknowledged to the end;
  its FIN sits one below SND.NXT (`nxt_eq_of_ourFinSeq`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Fld Inc.appendOwn)
open TcpLayerTopTimersBurstSent (SentCursor)
open TcpLayerTopTimersRowEmit (SentCorePreserved)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitResidual

section CongWrap

/-- An appended event does not move SND.UNA forward if it is a received segment. -/
def UnaQuiet (a : Agreed) (p : List Event) (e : Event) : Prop :=
  ∀ x, e = .received x → lt32 (sndState a p).una (sndState a (p ++ [.received x])).una = false

theorem sentBefore_snoc_keep {a : Agreed} {p : List Event} {e : Event} {y : UInt32}
    (hq : UnaQuiet a p e) (h : sentBefore a p y = true) : sentBefore a (p ++ [e]) y = true := by
  cases e with
  | sent t =>
    by_cases hs : (t.seg.header.flags.rst || keepAliveForm (sndState a p) t.seg) = true
    · unfold sentBefore sentOctets at *
      rw [TcpProtoSpec.Progress.withPrefix_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only
      rw [hs]
      exact h
    · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hs
      rw [TcpLayerTopTimersRowEmitActive.sentBefore_snoc_sent_iff a p t y hs.1 hs.2, h, Bool.true_or]
  | received x =>
    unfold sentBefore at *
    rw [TcpLayerTopDataProcSnd.sentOctets_snoc_receive, hq x rfl]
    exact h
  | _ =>
    unfold sentBefore at *
    rw [TcpProtoSpec.SendStream.sentOctets_other _ _ _ rfl rfl]
    exact h

theorem synAcked_snoc_keep {a : Agreed} {p : List Event} {e : Event}
    (hq : UnaQuiet a p e) (h : (sndState a p).synAcked = false) :
    (sndState a (p ++ [e])).synAcked = false := by
  cases e with
  | received x =>
    have hq' := hq x rfl
    rw [TcpProtoSpec.ZeroWindow.sndState_append] at hq' ⊢
    unfold sndStep at hq' ⊢
    dsimp only at hq' ⊢
    split
    · rename_i hc
      simp only [hc, ↓reduceIte] at hq'
      dsimp only at hq' ⊢
      rw [h, Bool.false_or]
      cases hadv : (lt32 (sndState a p).una x.seg.header.ack &&
          le32 x.seg.header.ack (sndState a p).nxt)
      · simp
      · rw [hadv] at hq'
        simp only [Bool.and_eq_true] at hadv
        simp only [↓reduceIte] at hq'
        rw [hadv.1] at hq'
        cases hq'
    · split <;> exact h
  | sent t =>
    rw [TcpProtoSpec.ZeroWindow.sndState_append]
    unfold sndStep
    dsimp only
    split
    · exact h
    · split
      · split <;> exact h
      · exact h
  | _ =>
    rw [TcpProtoSpec.ZeroWindow.sndState_append]
    exact h

/-- The event of a log entry after a send whose round is open does not move SND.UNA. -/
theorem unaQuiet_of_roundOpen {a : Agreed} {tr : List (Entry Msg)} {i k : Nat}
    (hshape : ShapeOk tr) (hopen : RoundOpen a tr i) (hik : i < k) (hk : k < tr.length) :
    ∀ e ∈ (tr[k]'hk).event?.toList, UnaQuiet a (proj (tr.take k)) e := by
  intro e he x hx
  subst hx
  have hmem : tr[k]'hk ∈ tr := List.getElem_mem hk
  have hget : tr[k]? = some (tr[k]'hk) := List.getElem?_eq_getElem hk
  have hend := hopen k hik hk
  generalize tr[k]'hk = en at he hmem hget
  cases en with
  | wire e0 =>
    simp only [Entry.event?, Option.toList_some, List.mem_singleton] at he
    subst he
    exact absurd (hshape _ hmem) id
  | received x' m =>
    simp only [Entry.event?, Option.toList_some, List.mem_singleton, Event.received.injEq] at he
    subst he
    unfold roundEnds at hend
    rw [hget] at hend
    dsimp only at hend
    by_cases hproc : x.d.action = .process
    · by_cases hack : x.seg.header.flags.ack = true
      · simp only [hproc, hack, beq_self_eq_true, Bool.true_and, Bool.or_eq_false_iff] at hend
        exact hend.1.2
      · rw [TcpProtoSpec.ZeroWindow.sndState_append]
        unfold sndStep
        simp only [hack, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        split <;> exact TcpProtoSpec.SendStream.lt32_self _
    · rw [TcpLayerTopDataArriveRfcCore.sndState_snoc_nonProcess _ _ _ hproc]
      exact TcpProtoSpec.SendStream.lt32_self _
  | sent z m =>
    simp [Entry.event?] at he
  | user t c =>
    cases c <;> simp [Entry.event?] at he
  | _ => simp [Entry.event?] at he

/-- A property every quiet step keeps holds from just after an open-round send to the log's end. -/
theorem keep_to_end {a : Agreed} {tr : List (Entry Msg)} {i : Nat} (P : List Event → Prop)
    (hstep : ∀ p e, UnaQuiet a p e → P p → P (p ++ [e]))
    (hshape : ShapeOk tr) (hopen : RoundOpen a tr i) :
    ∀ d k, k + d = tr.length → i < k → P (proj (tr.take k)) → P (proj tr) := by
  intro d
  induction d with
  | zero =>
    intro k hkd _ hP
    rw [List.take_of_length_le (by omega)] at hP
    exact hP
  | succ d ih =>
    intro k hkd hik hP
    have hk : k < tr.length := by omega
    refine ih (k + 1) (by omega) (by omega) ?_
    rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
      TcpProtoSpec.SendStream.proj_snoc]
    have hq := unaQuiet_of_roundOpen hshape hopen hik hk
    cases hev : (tr[k]'hk).event? with
    | none =>
      rw [Option.toList_none, List.append_nil]
      exact hP
    | some e =>
      rw [hev] at hq
      rw [Option.toList_some]
      exact hstep _ e (hq e (by simp)) hP

/-- **No open-round send occupies a position the send raises SND.MAX over.** -/
theorem wrap_free {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tol : Nat} {a : Agreed} {tr : List (Entry Msg)}
    (hshape : ShapeOk tr) (hv : ValidTraceUntimed cfgOf secret net tol a (proj tr))
    (hest : established a (proj tr) = true)
    {una max M' : Nat} (huna : (sndState a (proj tr)).una = UInt32.ofNat una)
    (hnxt : (sndState a (proj tr)).nxt = UInt32.ofNat max) (hum : una ≤ max)
    (hspan : max - una ≤ 1073741826) (hM' : M' ≤ una + 2147483648) :
    ∀ i z m, i < tr.length → tr[i]? = some (.sent z m) →
      streamSend a (proj (tr.take i)) z.seg = true → RoundOpen a tr i →
      ∀ y, max ≤ y → y < M' → occupies z.seg (UInt32.ofNat y) = false := by
  intro i z m hi hget hss hopen y hy1 hy2
  have events := hv.2.2.2.2.2.2.2.2.2.2
  have hpre : proj (tr.take (i + 1)) = proj (tr.take i) ++ [.sent z] := by
    rw [List.take_add_one, hget, Option.toList_some, TcpProtoSpec.SendStream.proj_snoc]
    rfl
  have hsplit : proj tr = proj (tr.take (i + 1)) ++ proj (tr.drop (i + 1)) := by
    conv_lhs => rw [← List.take_append_drop (i + 1) tr]
    rw [TcpProtoSpec.SendStream.proj_append]
  have hevs1 : ∀ pe ∈ withPrefix (proj (tr.take i) ++ [.sent z]),
      EventOk net (cfgOf secret) a pe := fun pe hpe =>
    events pe (by rw [hsplit, hpre]; exact TcpProtoSpec.SendStream.withPrefix_append_mem hpe)
  have hevs0 : ∀ pe ∈ withPrefix (proj (tr.take i)), EventOk net (cfgOf secret) a pe :=
    fun pe hpe => hevs1 pe (TcpProtoSpec.SendStream.withPrefix_append_mem hpe)
  have hev : EventOk net (cfgOf secret) a (proj (tr.take i), .sent z) :=
    hevs1 _ (by rw [TcpProtoSpec.Progress.withPrefix_append]; simp)
  obtain ⟨-, -, -, -, -, -, hsend⟩ := hev
  have hsr : SendRules net (cfgOf secret) a (proj (tr.take i)) z := hsend.2.1
  have hrst : z.seg.header.flags.rst = false := by
    unfold streamSend at hss
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hss
    exact hss.1
  have hka : keepAliveForm (sndState a (proj (tr.take i))) z.seg = false := by
    unfold streamSend at hss
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hss
    exact hss.2
  have hkeep : ∀ P : List Event → Prop, (∀ p e, UnaQuiet a p e → P p → P (p ++ [e])) →
      P (proj (tr.take i) ++ [.sent z]) → P (proj tr) := fun P hstep h0 =>
    keep_to_end P hstep hshape hopen (tr.length - (i + 1)) (i + 1) (by omega) (by omega)
      (by rw [hpre]; exact h0)
  have hquiet_sent : UnaQuiet a (proj (tr.take i)) (.sent z) := fun x hx => by cases hx
  rw [Bool.eq_false_iff]
  intro hocc
  unfold occupies at hocc
  rw [TcpProtoSpec.SendStream.inRange32_toNat] at hocc
  simp only [decide_eq_true_eq] at hocc
  have hyd := TcpProtoSpec.SendStream.pos_of z.seg.header.seq (UInt32.ofNat y)
  generalize (UInt32.ofNat y - z.seg.header.seq).toNat = d at hocc hyd
  cases hsyn : z.seg.header.flags.syn
  · have hfds : z.seg.firstDataSeq = z.seg.header.seq := by
      unfold Segment.firstDataSeq; rw [hsyn]; rfl
    by_cases hd : d < z.seg.data.length
    · have hsb1 : sentBefore a (proj (tr.take i) ++ [.sent z]) (UInt32.ofNat y) = true := by
        rw [TcpLayerTopTimersRowEmitActive.sentBefore_snoc_sent_iff a _ z _ hrst hka]
        rw [Bool.or_eq_true]
        right
        exact List.any_eq_true.mpr ⟨d, List.mem_range.mpr hd, by rw [hfds, hyd]; simp⟩
      have hsb := hkeep (fun p => sentBefore a p (UInt32.ofNat y) = true)
        (fun p e hq h => sentBefore_snoc_keep hq h) hsb1
      have hfalse := TcpLayerTopDataUserHelpers.sentBefore_false_of_ge_max hv
        (Or.inr ⟨huna, hnxt, hum, hspan⟩) hy1 (by omega)
      rw [hsb] at hfalse
      cases hfalse
    · have hfin : z.seg.header.flags.fin = true := by
        unfold Segment.segLen at hocc
        rw [hsyn] at hocc
        cases hf : z.seg.header.flags.fin
        · rw [hf] at hocc; simp at hocc; omega
        · rfl
      have hdl : d = z.seg.data.length := by
        unfold Segment.segLen at hocc
        rw [hsyn, hfin] at hocc
        simp at hocc
        omega
      have hfs : finSeqOf z.seg = UInt32.ofNat y := by
        rw [TcpProtoSpec.SendStream.finSeqOf_eq _ hfin, hfds, hyd, hdl]
      have hsso := hsr.1
      unfold SendSequenceOk at hsso
      simp only [hka, Bool.false_eq_true, ↓reduceIte] at hsso
      have hf3 := (hsso hrst).2.2 hfin
      have hof1 : ourFinSeq (proj (tr.take i) ++ [.sent z]) = some (UInt32.ofNat y) := by
        rw [TcpProtoSpec.SendStream.ourFinSeq_append]
        cases hof : ourFinSeq (proj (tr.take i)) with
        | some f =>
          rw [hof] at hf3
          simp only at hf3 ⊢
          rw [← hf3, hfs]
        | none =>
          simp [hfin, hrst, hfs]
      have hof := hkeep (fun p => ourFinSeq p = some (UInt32.ofNat y))
        (fun p e _ h => by rw [TcpProtoSpec.SendStream.ourFinSeq_append, h]) hof1
      have hn := TcpProtoSpec.SendStream.nxt_eq_of_ourFinSeq events hof
      rw [hnxt] at hn
      have hn' := congrArg UInt32.toNat hn
      simp only [UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_one] at hn'
      omega
  · have hsa0 := TcpProtoSpec.SendStream.syn_not_synAcked hsr
      (TcpProtoSpec.SendStream.synAcked_peerSyn _ hevs0) hsyn
    have hsa1 := synAcked_snoc_keep hquiet_sent hsa0
    have hsa := hkeep (fun p => (sndState a p).synAcked = false)
      (fun p e hq h => synAcked_snoc_keep hq h) hsa1
    unfold established at hest
    rw [hsa] at hest
    simp at hest

/-- **`hwrap` of `cong_sync_after_emit_of_gate`**, for any SND.MAX' within 2^31 of SND.UNA. -/
theorem wrap_free_of_emit {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tol : Nat}
    (hrm0 : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hshape : ShapeOk (entries inc.log))
    (hv : ValidTraceUntimed cfgOf secret net tol inc.agreed inc.proto)
    (hiss_una : row.send.iss.val ≤ row.send.una.val)
    (hunamax : row.send.una.val ≤ row.send.max.val)
    (hmax_span : row.send.max.val - row.send.una.val ≤ 1073741826)
    {M' : Nat} (hM' : M' ≤ row.send.una.val + 2147483648) :
    established inc.agreed inc.proto = true →
      ∀ ep, (lossEpisode inc.agreed (entries inc.log)).1 = some ep →
      ∀ i z m, i < (entries inc.log).length → (entries inc.log)[i]? = some (.sent z m) →
        streamSend inc.agreed (proj ((entries inc.log).take i)) z.seg = true →
        (lossEpisode inc.agreed ((entries inc.log).take i)).1 = some ep →
        (∀ k, i ≤ k → k ≤ (entries inc.log).length →
          (lossEpisode inc.agreed ((entries inc.log).take k)).1.isSome = true) →
        RoundOpen inc.agreed (entries inc.log) i →
        ∀ y, row.send.max.val ≤ y → y < M' →
          occupies z.seg (UInt32.ofNat y) = false := by
  intro hest _ _ i z m hi hget hss _ _ hopen y hy1 hy2
  have hgt := TcpLayerTopTimersBurstHost.established_row_una_gt_iss hrm0 hft hest hiss_una hunamax
  obtain ⟨-, hsu, hsn⟩ := TcpLayerTopDataGeneralGoAckSeq.snd_una_nxt hrm0 hft (by omega)
  exact wrap_free hshape hv hest hsu hsn hunamax hmax_span hM' i z m hi hget hss hopen y hy1 hy2

/-- **`hstream` of `cong_sync_after_emit_of_gate`**: the emitted segment with sequence space is a
stream send, from the plan's text span. -/
theorem stream_send_of_emit {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {plan : output.Plan} {tx : Tx}
    (hrm0 : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hiss_una : row.send.iss.val ≤ row.send.una.val)
    (hunamax : row.send.una.val ≤ row.send.max.val)
    (hmax_span : row.send.max.val - row.send.una.val ≤ 1073741826)
    (hrst : tx.seg.header.flags.rst = false)
    (hseq : tx.seg.header.seq = UInt32.ofNat plan.seq.val)
    (hseq_le : plan.seq.val ≤ row.send.max.val)
    (hdlen : tx.seg.data.length = plan.text.val)
    (hspan : TcpLayerSegmentFin.PlanTextSpan row plan) :
    established inc.agreed inc.proto = true → 0 < tx.seg.segLen →
      streamSend inc.agreed inc.proto tx.seg = true := by
  intro hest hlen
  have hgt := TcpLayerTopTimersBurstHost.established_row_una_gt_iss hrm0 hft hest hiss_una hunamax
  obtain ⟨-, hsu, hsn⟩ := TcpLayerTopDataGeneralGoAckSeq.snd_una_nxt hrm0 hft (by omega)
  exact streamSend_of_span hsu hsn hunamax (by omega) hrst hseq hseq_le
    (fun hd => (hspan (by omega)).1) hlen

/-- **`cong_sync` after the row emit** from `cong_sync_after_emit_of_gate`, with `hsnd'` from
`snd_sync_after_emit` (the first-SYN case is out: established puts SND.UNA past ISS),
`hstream` from `stream_send_of_emit` and `hwrap` from `wrap_free_of_emit`. -/
theorem cong_sync_after_emit_wired {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {row row' : conn.Conn Bf Rn}
    {inc : Inc Msg} {built : output.Built} {now : U64} {tx : Tx} {more : SendMore} {end1 : U64}
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tol : Nat}
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hcore : SentCorePreserved row row')
    (hcur : SentCursor row built.plan row' end1)
    (hcong_eq : row'.congestion = row.congestion)
    (hrun : output.Conn.sent bR bM eR eM row built now = ok row')
    (hsound : ColdMaskSound row)
    (hiss_una : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val)
    (huna_next : row.incarnation.send.una.val ≤ row.incarnation.send.next.val)
    (hnext_max : row.incarnation.send.next.val ≤ row.incarnation.send.max.val)
    (hmax_span : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826)
    (hend_span : end1.val - row.incarnation.send.una.val ≤ 1073741826)
    (hseq_le : built.plan.seq.val ≤ row.incarnation.send.max.val)
    (hseq_ge : row.incarnation.send.una.val ≤ built.plan.seq.val ∨
      built.plan.seq.val + 1 = row.incarnation.send.una.val)
    (hseqw : tx.seg.header.seq = UInt32.ofNat built.plan.seq.val)
    (hseglen : built.plan.seq.val + tx.seg.segLen = end1.val)
    (hrst : tx.seg.header.flags.rst = false)
    (hdlen : tx.seg.data.length = built.plan.text.val)
    (hsyn_bit : tx.seg.header.flags.syn = built.plan.flags.val.testBit 1)
    (hfin_bit : tx.seg.header.flags.fin = built.plan.flags.val.testBit 0)
    (hspan : TcpLayerSegmentFin.PlanTextSpan row built.plan)
    (hshape : ShapeOk (entries inc.log))
    (hv : ValidTraceUntimed cfgOf secret net tol inc.agreed inc.proto)
    (hgate : established inc.agreed inc.proto = true →
      ∀ ep, (lossEpisode inc.agreed (entries inc.log)).1 = some ep →
        episodeDataSend inc.agreed (entries inc.log ++ [.sent tx more]) (entries inc.log).length = true →
        partialAckResend inc.agreed (entries inc.log ++ [.sent tx more]) (entries inc.log).length = false →
        row.send_cold.ep_seg_sent.val < row.send_cold.ep_seg_budget.val) :
    Fld.holds deviceMtu lwB lwE l' nm' row' (Inc.appendOwn inc [.entry (.sent tx more)]) .cong_sync := by
  have hunamax : row.send.una.val ≤ row.send.max.val := by
    dsimp only [conn.Conn.send]; omega
  have hmspan : row.send.max.val - row.send.una.val ≤ 1073741826 := hmax_span
  have hmax'v : row'.send.max.val ≤ row.send.una.val + 2147483648 := by
    have hm := hcur.max_val
    dsimp only [conn.Conn.send]
    omega
  refine cong_sync_after_emit_of_gate hft hrm0 hcore hcur hcong_eq hrun hsound hiss_una
    hunamax hmspan hend_span hseq_le hseq_ge hseqw hseglen hrst ?_
    (stream_send_of_emit hrm0 hft hiss_una hunamax hmspan hrst hseqw hseq_le hdlen hspan) hgate
    (wrap_free_of_emit hrm0 hft hshape hv hiss_una hunamax hmspan hmax'v)
  intro hest
  have hgt := TcpLayerTopTimersBurstHost.established_row_una_gt_iss hrm0 hft hest hiss_una hunamax
  have hsnd := TcpLayerTopTimersRowEmitActive.snd_sync_after_emit (more := more) hft hrm0 hcore hcur
    hrst hseqw hdlen hsyn_bit hfin_bit hiss_una huna_next hunamax hmax_span hseq_ge hseq_le
    (fun _ => hend_span) (fun hmi _ => absurd hmi (by dsimp only [conn.Conn.send] at hgt; omega))
  have hft' : HasFourTuple row'.state := hcore.hasFourTuple_iff.mpr hft
  have hlt' : row'.send.iss.val < row'.send.max.val := by
    have hm := hcur.max_val
    have hi := congrArg UScalar.val hcore.send_iss_eq
    dsimp only [conn.Conn.send] at hgt hi ⊢
    omega
  obtain ⟨-, h1, h2, -⟩ := hsnd hft' hlt'
  have hp : (Inc.appendOwn inc [.entry (.sent tx more)]).proto = inc.proto ++ [.sent tx] := by
    rw [TcpLayerTopFrame.appendOwn_proto]; rfl
  rw [hp] at h1 h2
  exact ⟨h1, h2⟩

end CongWrap

end TcpLayerTopTimersRowEmitResidual

#print axioms TcpLayerTopTimersRowEmitResidual.wrap_free_of_emit
#print axioms TcpLayerTopTimersRowEmitResidual.stream_send_of_emit
#print axioms TcpLayerTopTimersRowEmitResidual.cong_sync_after_emit_wired
