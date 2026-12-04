import Endpoints
import TcpProtoSpec.Replies
import TcpProtoSpec.Progress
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
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Row.Emit.Active.RetransSyncAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Active.SentBeforeSnocSentIff
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Send.Rfc
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame
open TcpLayerTopTimersRowEmit
open TcpLayerTopTimersEmitRow
open TcpLayerTopTimersEmitSent
open TcpLayerTopTimersBurstSent
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitActive

section CoreActiveFields

/-- `activeClose` across `.sent tx` (non-RST): unchanged when an earlier `.closeRequested`/FIN
exists, and equals `(peerFinSeq a p).isNone` when `tx` is the first close/FIN event. -/
theorem activeClose_snoc_sent (a : Agreed) (p : List Event) (tx : Tx)
    (hno_rst : tx.seg.header.flags.rst = false) :
    activeClose a (p ++ [.sent tx]) =
      if (withPrefix p).any (fun pe =>
          match pe.2 with
          | .closeRequested _ => true
          | .sent t => t.seg.header.flags.fin && !t.seg.header.flags.rst
          | _ => false)
      then activeClose a p
      else if tx.seg.header.flags.fin then (peerFinSeq a p).isNone
      else false := by
  let pred : List Event × Event → Bool := fun pe =>
    match pe.2 with
    | .closeRequested _ => true
    | .sent t => t.seg.header.flags.fin && !t.seg.header.flags.rst
    | _ => false
  unfold activeClose
  change (match (withPrefix (p ++ [.sent tx])).find? pred with
      | some pe => (peerFinSeq a pe.1).isNone
      | none => false) =
    if (withPrefix p).any pred then
      (match (withPrefix p).find? pred with | some pe => (peerFinSeq a pe.1).isNone | none => false)
    else if tx.seg.header.flags.fin then (peerFinSeq a p).isNone else false
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.find?_append]
  cases hf : (withPrefix p).find? pred with
  | some pe =>
    have hany : (withPrefix p).any pred = true :=
      List.any_eq_true.mpr ⟨pe, List.mem_of_find?_eq_some hf, List.find?_some hf⟩
    simp only [hany, ↓reduceIte, Option.some_or]
  | none =>
    have hany : (withPrefix p).any pred = false := by
      rw [List.any_eq_false]
      intro x hx
      have := List.find?_eq_none.mp hf x hx
      simpa using this
    simp only [hany, Bool.false_eq_true, ↓reduceIte, Option.none_or, List.find?_cons]
    have hpred_tx : pred (p, .sent tx) = tx.seg.header.flags.fin := by
      dsimp only [pred]; rw [hno_rst]; simp
    rw [hpred_tx]
    cases tx.seg.header.flags.fin <;> simp

private theorem closeRequested_in_proto_of_closeCall {M : Type} (tr : List (Entry M)) :
    tr.any Entry.closeCall = true →
    (withPrefix (proj tr)).any (fun pe =>
      match pe.2 with | .closeRequested _ => true | _ => false) = true := by
  intro h
  let q : Event → Bool := fun e => match e with | .closeRequested _ => true | _ => false
  have hmem : ∀ (p : List Event), (withPrefix p).any (fun pe => q pe.2) = p.any q := by
    intro p
    induction p using List.reverseRecOn with
    | nil => rfl
    | append_singleton init e ih =>
      rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.any_append, List.any_append, ih]
      simp
  change (withPrefix (proj tr)).any (fun pe => q pe.2) = true
  rw [hmem]
  unfold proj
  simp only [List.any_eq_true, List.mem_filterMap] at h ⊢
  obtain ⟨e, he, hcc⟩ := h
  cases e with
  | user t c =>
    cases c <;> simp [Entry.closeCall] at hcc
    exact ⟨.closeRequested t, ⟨.user t .close, he, rfl⟩, rfl⟩
  | _ => simp [Entry.closeCall] at hcc

/-- **Unconditional `RowMatchesInc.state_sync` discharge** across `Layer.emit`
(handling all 9 live states including `SynReceived → FinWait1`, `Established → FinWait1`,
and `CloseWait → LastAck`). -/
theorem state_sync_after_emit {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn}
    {inc : Inc Msg} {pl : output.Plan} {tx : Tx} {more : SendMore}
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hno_rst : tx.seg.header.flags.rst = false)
    (hrcv_eq : receiveState inc.agreed (inc.proto ++ [.sent tx]) = receiveState inc.agreed inc.proto)
    (hseq : tx.seg.header.seq = UInt32.ofNat pl.seq.val)
    (hdlen : tx.seg.data.length = pl.text.val)
    (hfin_step : row'.incarnation.state =
      (if tx.seg.header.flags.fin then
        match row.incarnation.state with
        | .SynReceived | .Established => .FinWait1
        | .CloseWait => .LastAck
        | s => s
      else row.incarnation.state))
    (hfin_no_syn : tx.seg.header.flags.fin = true → tx.seg.header.flags.syn = false)
    (hfin_has_iss : tx.seg.header.flags.fin = true → row.send.iss.val < row.send.max.val)
    (hfin_seq_ge : tx.seg.header.flags.fin = true → row.send.una.val ≤ pl.seq.val)
    (hfin_span_lt : tx.seg.header.flags.fin = true → pl.seq.val + pl.text.val - row.send.una.val < 2147483648)
    (hsyn_fin_iss : tx.seg.isSyn = true → (ourFinSeq inc.proto).isSome = true →
      (sndState inc.agreed inc.proto).iss.isSome = true)
    (hfin_not_tw : tx.seg.header.flags.fin = true → row.state ≠ .TimeWait ∧ row.state ≠ .FinWait2)
    (hfin_not_synSent : tx.seg.header.flags.fin = true → row.state ≠ .SynSent)
    (hfin_called : tx.seg.header.flags.fin = true → row.send.fin ≠ conn.Fin.None)
    (hpeer_fin : tx.seg.header.flags.fin = true →
      ((row.state = .SynReceived ∨ row.state = .Established ∨ row.state = .FinWait1) →
        row.recv.fin = false) ∧
      (row.state = .CloseWait → row.recv.fin = true)) :
    let inc2 := Inc.appendOwn inc [.entry (.sent tx more)]
    HasFourTuple row'.state →
      timeWait inc2.agreed inc2.proto = (match row'.state with | .TimeWait => true | _ => false) ∧
      closing inc2.agreed inc2.proto = (match row'.state with | .Closing => true | _ => false) ∧
      lastAck inc2.agreed inc2.proto = (match row'.state with | .LastAck => true | _ => false) ∧
      ourFinAcked inc2.agreed inc2.proto =
        (match row'.state with | .FinWait2 | .TimeWait => true | _ => false) := by
  intro inc2 _
  have hproto2 : inc2.proto = inc.proto ++ [.sent tx] := by rw [appendOwn_proto]; rfl
  have hag2 : inc2.agreed = inc.agreed := rfl
  rw [hproto2, hag2]
  have hst0 := hrm0.state_sync hft
  have hpfin_eq : peerFinSeq inc.agreed (inc.proto ++ [.sent tx]) = peerFinSeq inc.agreed inc.proto := by
    unfold peerFinSeq; rw [hrcv_eq]
  have hofa_eq : ourFinAcked inc.agreed (inc.proto ++ [.sent tx]) = ourFinAcked inc.agreed inc.proto := by
    apply ourFinAcked_snoc_sent hno_rst
    · intro _ hfin
      have hns := hfin_no_syn hfin
      have his := hfin_has_iss hfin
      have hsnd0 := hrm0.snd_sync hft his
      have huna' : (sndState inc.agreed (inc.proto ++ [.sent tx])).una = UInt32.ofNat row.send.una.val := by
        rw [sndState_una_snoc_sent_of_not_first_syn _ _ _ (Or.inl (by rw [hsnd0.1]; rfl)), hsnd0.2.1]
      rw [huna']
      have hfseq : finSeqOf tx.seg = UInt32.ofNat (pl.seq.val + pl.text.val) := by
        unfold finSeqOf Segment.segLen
        rw [hseq, hdlen, hns, hfin]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.add_sub_cancel]
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_ofNat', UInt32.toNat_ofNat']
        exact (Nat.add_mod _ _ _).symm
      rw [hfseq]
      exact lt32_false_of_nat_le (by have := hfin_seq_ge hfin; omega) (hfin_span_lt hfin)
    · intro hof
      by_cases hs : tx.seg.isSyn = true
      · exact Or.inl (hsyn_fin_iss hs hof)
      · exact Or.inr (Bool.eq_false_iff.mpr hs)
  -- When `tx.seg.header.flags.fin = false`, `activeClose` and `ourFinSeq` and `row'.state` are all unchanged!
  by_cases hfin : tx.seg.header.flags.fin = true
  · have hcc_any : (entries inc.log).any Entry.closeCall = true :=
      (hrm0.fin_called_iff hft).mp (hfin_called hfin)
    have hcr_any : (withPrefix inc.proto).any (fun pe =>
        match pe.2 with
        | .closeRequested _ => true
        | .sent t => t.seg.header.flags.fin && !t.seg.header.flags.rst
        | _ => false) = true := by
      have h1 := closeRequested_in_proto_of_closeCall (entries inc.log) hcc_any
      rw [show proj (entries inc.log) = inc.proto from rfl] at h1
      obtain ⟨pe, hpe, hq⟩ := List.any_eq_true.mp h1
      refine List.any_eq_true.mpr ⟨pe, hpe, ?_⟩
      cases he : pe.2 <;> simp [he] at hq ⊢
    have hac_eq : activeClose inc.agreed (inc.proto ++ [.sent tx]) = activeClose inc.agreed inc.proto := by
      rw [activeClose_snoc_sent _ _ _ hno_rst, hcr_any]; rfl
    have hof_some : (ourFinSeq (inc.proto ++ [.sent tx])).isSome = true := by
      rw [TcpLayerTopTimersSendRfc.ourFinSeq_snoc_sent, hfin, hno_rst]
      cases ourFinSeq inc.proto <;> simp
    have hst' : row'.state = match row.state with
        | .SynReceived | .Established => .FinWait1
        | .CloseWait => .LastAck
        | s => s := by
      show row'.incarnation.state = _; rw [hfin_step, hfin]; rfl
    have hnss : row.state ≠ .SynSent := hfin_not_synSent hfin
    obtain ⟨_, _, _, _, _, hpfin_r, _, _, _⟩ := hrm0.rcv_sync hft hnss
    have hpfin_st := hpeer_fin hfin
    rw [hst']
    cases hrs : row.state with
    | Closed | Listen => rw [hrs] at hft; cases hft
    | SynSent => exact absurd hrs hnss
    | FinWait2 => exact absurd hrs (hfin_not_tw hfin).2
    | TimeWait => exact absurd hrs (hfin_not_tw hfin).1
    | SynReceived | Established =>
      rw [hrs] at hst0
      have hpn : (peerFinSeq inc.agreed inc.proto).isSome = false :=
        hpfin_r.trans (hpfin_st.1 (by rw [hrs]; simp))
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold timeWait; rw [hpfin_eq, hpn]; simp
      · unfold closing; rw [hpfin_eq, hpn]; simp
      · unfold lastAck; rw [hpfin_eq, hpn]; simp
      · rw [hofa_eq]; exact hst0.2.2.2
    | CloseWait =>
      rw [hrs] at hst0
      have hps : (peerFinSeq inc.agreed inc.proto).isSome = true := hpfin_r.trans (hpfin_st.2 hrs)
      have hofa_f : ourFinAcked inc.agreed inc.proto = false := hst0.2.2.2
      have hcl_f : closing inc.agreed inc.proto = false := hst0.2.1
      have hac_f : activeClose inc.agreed inc.proto = false := by
        unfold closing at hcl_f; rw [hps, hofa_f] at hcl_f; simpa using hcl_f
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold timeWait; rw [hac_eq, hac_f]; simp
      · unfold closing; rw [hac_eq, hac_f]; simp
      · unfold lastAck; rw [hac_eq, hac_f, hof_some, hpfin_eq, hps]; rfl
      · rw [hofa_eq, hofa_f]
    | FinWait1 =>
      rw [hrs] at hst0
      have hpn : (peerFinSeq inc.agreed inc.proto).isSome = false :=
        hpfin_r.trans (hpfin_st.1 (by rw [hrs]; simp))
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold timeWait; rw [hpfin_eq, hpn]; simp
      · unfold closing; rw [hpfin_eq, hpn]; simp
      · unfold lastAck; rw [hpfin_eq, hpn]; simp
      · rw [hofa_eq]; exact hst0.2.2.2
    | Closing =>
      rw [hrs] at hst0
      have hcl : closing inc.agreed inc.proto = true := hst0.2.1
      have hac : activeClose inc.agreed inc.proto = true := by
        unfold closing at hcl; simp only [Bool.and_eq_true] at hcl; exact hcl.1.1
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold timeWait; rw [hac_eq, hofa_eq, hpfin_eq]; exact hst0.1
      · unfold closing; rw [hac_eq, hofa_eq, hpfin_eq]; exact hst0.2.1
      · unfold lastAck; rw [hac_eq, hac]; simp
      · rw [hofa_eq]; exact hst0.2.2.2
    | LastAck =>
      rw [hrs] at hst0
      have hla : lastAck inc.agreed inc.proto = true := hst0.2.2.1
      have hla' := hla
      unfold lastAck at hla'
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hla'
      have hps : (peerFinSeq inc.agreed inc.proto).isSome = true := hla'.2
      have hac_f : activeClose inc.agreed inc.proto = false := hla'.1.1
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold timeWait; rw [hac_eq, hac_f]; simp
      · unfold closing; rw [hac_eq, hac_f]; simp
      · unfold lastAck; rw [hac_eq, hac_f, hof_some, hpfin_eq, hps]; rfl
      · rw [hofa_eq]; exact hst0.2.2.2
  · have hff : tx.seg.header.flags.fin = false := Bool.eq_false_iff.mpr hfin
    have hst' : row'.state = row.state := by
      show row'.incarnation.state = row.incarnation.state; rw [hfin_step, hff]; rfl
    have hac_eq : activeClose inc.agreed (inc.proto ++ [.sent tx]) = activeClose inc.agreed inc.proto := by
      let pred : List Event × Event → Bool := fun pe =>
        match pe.2 with
        | .closeRequested _ => true
        | .sent t => t.seg.header.flags.fin && !t.seg.header.flags.rst
        | _ => false
      rw [activeClose_snoc_sent _ _ _ hno_rst, hff]
      change (if (withPrefix inc.proto).any pred then activeClose inc.agreed inc.proto else if false = true then _ else false) = _
      cases hany : (withPrefix inc.proto).any pred with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        unfold activeClose
        change false = match (withPrefix inc.proto).find? pred with | some pe => (peerFinSeq inc.agreed pe.1).isNone | none => false
        cases hf : (withPrefix inc.proto).find? pred with
        | none => rfl
        | some pe =>
          exfalso
          have h1 : (withPrefix inc.proto).any pred = true :=
            List.any_eq_true.mpr ⟨pe, List.mem_of_find?_eq_some hf, List.find?_some hf⟩
          rw [h1] at hany; cases hany
    have hof_eq : ourFinSeq (inc.proto ++ [.sent tx]) = ourFinSeq inc.proto := by
      rw [TcpLayerTopTimersSendRfc.ourFinSeq_snoc_sent, hff]; simp
    rw [hst']
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold timeWait; rw [hac_eq, hofa_eq, hpfin_eq]; exact hst0.1
    · unfold closing; rw [hac_eq, hofa_eq, hpfin_eq]; exact hst0.2.1
    · unfold lastAck; rw [hac_eq, hof_eq, hpfin_eq]; exact hst0.2.2.1
    · rw [hofa_eq]; exact hst0.2.2.2

/-- **Unconditional `RowMatchesInc.phase_eq` discharge** across `Layer.emit`. -/
theorem phase_eq_after_emit {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn}
    {inc : Inc Msg} {tx : Tx} {more : SendMore}
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hno_rst : tx.seg.header.flags.rst = false)
    (hfin_step : row'.incarnation.state =
      (if tx.seg.header.flags.fin then
        match row.incarnation.state with
        | .SynReceived | .Established => .FinWait1
        | .CloseWait => .LastAck
        | s => s
      else row.incarnation.state))
    (hfin_not_synSent : tx.seg.header.flags.fin = true → row.state ≠ .SynSent)
    (hiss_max : row.send.iss.val ≤ row.send.max.val)
    (hss_syn : row.state = .SynSent → row.send.max.val = row.send.iss.val → tx.seg.isSyn = true)
    (hss_max_gt : row.state = .SynSent → row'.send.iss.val < row'.send.max.val)
    (hsyn_sent_emitted : row.state = .SynSent → row.send.iss.val < row.send.max.val →
      (ourSyns inc.proto).isEmpty = false) :
    let inc2 := Inc.appendOwn inc [.entry (.sent tx more)]
    phase inc2.agreed inc2.proto = rowPhase row' := by
  intro inc2
  have hproto2 : inc2.proto = inc.proto ++ [.sent tx] := by rw [appendOwn_proto]; rfl
  have hag2 : inc2.agreed = inc.agreed := rfl
  rw [hproto2, hag2]
  have hph0 := hrm0.phase_eq
  have hest : established inc.agreed (inc.proto ++ [.sent tx]) = established inc.agreed inc.proto :=
    TcpLayerTopTimersSendRfc.established_snoc_sent inc.agreed inc.proto tx
  have hps : peerSyn (inc.proto ++ [.sent tx]) = peerSyn inc.proto :=
    TcpLayerTopTimersSendRfc.peerSyn_snoc_sent inc.proto tx
  have hof : ourFinSeq (inc.proto ++ [.sent tx]) =
      (ourFinSeq inc.proto).or (if tx.seg.header.flags.fin && !tx.seg.header.flags.rst then some (finSeqOf tx.seg) else none) :=
    TcpLayerTopTimersSendRfc.ourFinSeq_snoc_sent inc.proto tx
  have hos : ourSyns (inc.proto ++ [.sent tx]) = ourSyns inc.proto ++ if tx.seg.isSyn then [tx.seg] else [] :=
    TcpLayerTopTimersSendRfc.ourSyns_snoc_sent inc.proto tx
  unfold phase at hph0 ⊢
  rw [hest, hps, hof, hos, hno_rst, Bool.not_false, Bool.and_true]
  cases hrs : row.state with
  | Closed | Listen => rw [hrs] at hft; cases hft
  | SynSent =>
    have hff : tx.seg.header.flags.fin = false :=
      Bool.eq_false_iff.mpr (fun hf => hfin_not_synSent hf hrs)
    have hst' : row'.state = .SynSent := by
      show row'.incarnation.state = .SynSent; rw [hfin_step, hff]; exact hrs
    unfold rowPhase at hph0 ⊢; rw [hrs] at hph0; rw [hst']
    dsimp only at hph0 ⊢
    rw [ite_eq_left (hss_max_gt hrs)]
    cases hps0 : peerSyn inc.proto with
    | some _ =>
      rw [hps0] at hph0; simp only [Option.isSome_some, Bool.true_and, ↓reduceIte] at hph0
      split_ifs at hph0
    | none =>
      rw [hps0] at hph0
      have hest0 : established inc.agreed inc.proto = false := by
        cases he : established inc.agreed inc.proto
        · rfl
        · rw [he] at hph0; simp only [Bool.true_or, ↓reduceIte] at hph0; split_ifs at hph0
      rw [hest0] at hph0 ⊢
      simp only [Option.isSome_none, Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hph0 ⊢
      cases hne0 : (ourSyns inc.proto).isEmpty with
      | false =>
        have : (ourSyns inc.proto ++ if tx.seg.isSyn then [tx.seg] else []).isEmpty = false := by
          cases h : ourSyns inc.proto with
          | nil => rw [h] at hne0; cases hne0
          | cons _ _ => rfl
        rw [this]; rfl
      | true =>
        have hmi : row.send.max.val = row.send.iss.val := by
          by_contra hne
          have hlt : row.send.iss.val < row.send.max.val := by omega
          exact absurd (hsyn_sent_emitted hrs hlt) (by rw [hne0]; decide)
        rw [hss_syn hrs hmi]; simp
  | SynReceived =>
    unfold rowPhase at hph0 ⊢; rw [hrs] at hph0
    dsimp only at hph0
    have hps_some : (peerSyn inc.proto).isSome = true := by
      cases hp : peerSyn inc.proto with
      | some _ => rfl
      | none =>
        rw [hp] at hph0; simp only [Option.isSome_none, Bool.false_and, Bool.or_false,
          Bool.false_eq_true, ↓reduceIte] at hph0
        split_ifs at hph0
    have hest_f : established inc.agreed inc.proto = false := by
      cases he : established inc.agreed inc.proto
      · rfl
      · rw [he] at hph0; simp at hph0
    have hof_none : (ourFinSeq inc.proto).isSome = false := by
      cases ho : (ourFinSeq inc.proto).isSome
      · rfl
      · rw [hps_some, ho] at hph0; simp at hph0
    have hof0 : ourFinSeq inc.proto = none := by
      cases ho : ourFinSeq inc.proto
      · rfl
      · rw [ho] at hof_none; cases hof_none
    have hrs' : row.incarnation.state = .SynReceived := hrs
    cases hfin : tx.seg.header.flags.fin with
    | false =>
      have hst' : row'.state = .SynReceived := by
        show row'.incarnation.state = .SynReceived; rw [hfin_step, hfin]; exact hrs'
      rw [hst', hest_f, hps_some, hof0]; rfl
    | true =>
      have hst' : row'.state = .FinWait1 := by
        show row'.incarnation.state = .FinWait1
        rw [hfin_step, hfin, hrs']; rfl
      rw [hst', hest_f, hps_some, hof0]; rfl
  | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
    unfold rowPhase at hph0 ⊢; rw [hrs] at hph0
    dsimp only at hph0
    have hsync0 : (established inc.agreed inc.proto || ((peerSyn inc.proto).isSome && (ourFinSeq inc.proto).isSome)) = true := by
      cases h : (established inc.agreed inc.proto || ((peerSyn inc.proto).isSome && (ourFinSeq inc.proto).isSome))
      · rw [h] at hph0; simp only [Bool.false_eq_true, ↓reduceIte] at hph0
        split_ifs at hph0
      · rfl
    have hsync' : (established inc.agreed inc.proto ||
        ((peerSyn inc.proto).isSome && ((ourFinSeq inc.proto).or (if tx.seg.header.flags.fin then some (finSeqOf tx.seg) else none)).isSome)) = true := by
      rcases Bool.or_eq_true_iff.mp hsync0 with h1 | h2
      · rw [h1]; rfl
      · rcases Bool.and_eq_true _ _ |>.mp h2 with ⟨hp, ho⟩
        cases hf0 : ourFinSeq inc.proto with
        | none => rw [hf0] at ho; cases ho
        | some _ => simp [hp]
    rw [hsync']
    simp only [↓reduceIte]
    have hst' : row'.state = (if tx.seg.header.flags.fin then
        match row.state with | .SynReceived | .Established => .FinWait1 | .CloseWait => .LastAck | s => s
      else row.state) := hfin_step
    rw [hst', hrs]
    cases tx.seg.header.flags.fin <;> rfl

end CoreActiveFields

section SeqStreamAndTsActiveFields

/-- **`RowMatchesInc.written_eq` discharge** across `Layer.emit`. -/
theorem written_eq_after_emit {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn}
    {inc : Inc Msg} {pl : output.Plan} {tx : Tx} {more : SendMore} {end1 : U64}
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hcore : SentCorePreserved row row')
    (hcur : SentCursor row pl row' end1)
    (hno_rst : tx.seg.header.flags.rst = false)
    (hseq : tx.seg.header.seq = UInt32.ofNat pl.seq.val)
    (hdlen : tx.seg.data.length = pl.text.val)
    (hsyn_no_text : tx.seg.header.flags.syn = true → pl.text = 0#u64)
    (hnsyn_bit : tx.seg.header.flags.syn = false →
      (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = false)
    (hsyn_seq : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true →
      pl.seq = row.send.iss)
    (hfin_end : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true →
      textStart row + row.send_buffer.len.val ≤ pl.seq.val + pl.text.val)
    (htext_ge_ts : 0 < pl.text.val → textStart row ≤ pl.seq.val)
    (htext_le_max : 0 < pl.text.val → pl.seq.val ≤ row.send.max.val)
    (htext_in_buf : 0 < pl.text.val → pl.seq.val + pl.text.val ≤ textStart row + row.send_buffer.len.val)
    (htext_span : 0 < pl.text.val → pl.seq.val + pl.text.val ≤ row.send.una.val + 2147483648)
    (hzero_seq_le_max : pl.text.val = 0 →
      (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = false →
      (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false →
      pl.seq.val ≤ row.send.max.val)
    (hfin_all_sent : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true →
      pl.text.val = 0 → textStart row + row.send_buffer.len.val ≤ row.send.max.val)
    (hmax_span0 : row.send.max.val - row.send.una.val < 2147483648) :
    let inc2 := Inc.appendOwn inc [.entry (.sent tx more)]
    HasFourTuple row'.state →
      written (entries inc2.log) =
        sentNew inc2.agreed (entries inc2.log) +
          (textStart row' + row'.send_buffer.len.val - max row'.send.max.val (textStart row')) := by
  intro inc2 _
  have hent2 : entries inc2.log = entries inc.log ++ [.sent tx more] := by
    rw [appendOwn_entries]; rfl
  have hag2 : inc2.agreed = inc.agreed := rfl
  have hts_eq : textStart row' = textStart row := by
    unfold textStart
    show max row'.incarnation.send.una.val (row'.incarnation.send.iss.val + 1) = _
    rw [hcore.send_una_eq, hcore.send_iss_eq]
  have hwr_eq : written (entries inc.log ++ [.sent tx more]) = written (entries inc.log) := by
    unfold written sendStream; simp [List.filterMap_append]
  have hsn_eq : sentNew inc.agreed (entries inc.log ++ [.sent tx more]) =
      sentNew inc.agreed (entries inc.log) + newOctets inc.agreed inc.proto tx.seg := by
    unfold sentNew
    rw [TcpLayerUser.prefixes_snoc, List.map_append, List.sum_append]
    rfl
  rw [hent2, hag2, hwr_eq, hsn_eq, hts_eq, hcore.send_buffer_eq, hrm0.written_eq hft]
  rw [newOctets_of_sentBefore hft hrm0 hno_rst hseq hdlen hsyn_no_text htext_ge_ts htext_le_max htext_in_buf htext_span hmax_span0]
  show _ = _ + (textStart row + row.send_buffer.len.val - max row'.incarnation.send.max.val (textStart row))
  rw [hcur.max_val, hcur.end_val]
  dsimp only [conn.Conn.send] at hzero_seq_le_max hfin_all_sent ⊢
  by_cases ht0 : pl.text.val = 0
  · rw [ht0]
    by_cases hfin_b : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
    · have hge := hfin_end hfin_b; rw [ht0] at hge
      have hall := hfin_all_sent hfin_b ht0
      rw [hfin_b]; simp only [↓reduceIte, Nat.add_zero]
      omega
    · have hf : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false :=
        Bool.eq_false_iff.mpr hfin_b
      by_cases hsyn_b : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true
      · have hs := congrArg UScalar.val (hsyn_seq hsyn_b)
        dsimp only [conn.Conn.send] at hs
        have hts_ge : row.incarnation.send.iss.val + 1 ≤ textStart row := by
          unfold textStart; dsimp only [conn.Conn.send]; omega
        rw [hf, hsyn_b]; simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero]; omega
      · have hs : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = false :=
          Bool.eq_false_iff.mpr hsyn_b
        have hle_m := hzero_seq_le_max ht0 hs hf
        rw [hf, hs]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega
  · have htpos : 0 < pl.text.val := Nat.pos_of_ne_zero ht0
    have hnsyn : tx.seg.header.flags.syn = false := by
      by_contra hs; have := hsyn_no_text (Bool.eq_true_of_not_eq_false hs)
      rw [this] at ht0; exact ht0 rfl
    have hsb := hnsyn_bit hnsyn
    have hge_ts := htext_ge_ts htpos
    have hle_max := htext_le_max htpos
    dsimp only [conn.Conn.send] at hle_max
    have hin_buf := htext_in_buf htpos
    rw [hsb]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    by_cases hfin_b : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
    · have hge := hfin_end hfin_b; rw [hfin_b]; simp only [↓reduceIte]; omega
    · have hf : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false :=
        Bool.eq_false_iff.mpr hfin_b
      rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega

/-- **Complete `RowMatchesInc.ts_sync` discharge** across `Layer.emit` (all 7 conjuncts),
pairing directly with `TcpLayerTopTimersEmitSent.sent_cold_spec` for `ts_bytes` / `ts_bytes_at`. -/
theorem ts_sync_after_emit {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn}
    {inc : Inc Msg} {tx : Tx} {more : SendMore}
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hcore : SentCorePreserved row row')
    (hno_rst : tx.seg.header.flags.rst = false)
    (ht_now : tx.t = row.now.val)
    (hack_val : tx.seg.header.flags.ack = true →
      tx.seg.header.ack = UInt32.ofNat row.recv.next.val ∧
      row'.incarnation.last_ack_sent = row.incarnation.recv.next)
    (hno_ack_las : tx.seg.header.flags.ack = false →
      row'.incarnation.last_ack_sent = row.incarnation.last_ack_sent)
    (hedge_span : row'.recv.edge.val - row'.last_ack_sent.val ≤ 1073741824)
    (hts_bytes_ok : row.agreed.stamps = .On →
      row'.send_cold.ts_bytes.val < 2147483648 ∧
      (0 < tx.seg.data.length →
        (row.send_cold.ts_bytes_at.val < row.now.val →
          row'.send_cold.ts_bytes_at = row.now ∧
          tx.seg.data.length ≤ row'.send_cold.ts_bytes.val) ∧
        (row.now.val ≤ row.send_cold.ts_bytes_at.val →
          row'.send_cold.ts_bytes_at = row.send_cold.ts_bytes_at ∧
          row.send_cold.ts_bytes.val + tx.seg.data.length ≤ row'.send_cold.ts_bytes.val)) ∧
      (tx.seg.data.length = 0 →
        row'.send_cold.ts_bytes = row.send_cold.ts_bytes ∧
        row'.send_cold.ts_bytes_at = row.send_cold.ts_bytes_at)) :
    let inc2 := Inc.appendOwn inc [.entry (.sent tx more)]
    HasFourTuple row'.state → row'.agreed.stamps = conn.Stamps.On →
      (row'.state ≠ .SynSent → (tsState inc2.agreed inc2.proto).isSome = true) ∧
      row'.send_cold.ts_bytes.val < 2147483648 ∧
      row'.send_cold.ts_bytes_at.val ≤ row'.now.val ∧
      (∀ t, bytesSent inc2.proto t - (if t = 0 then 0 else bytesSent inc2.proto (t - 1)) < 2147483648) ∧
      (bytesSent inc2.proto row'.send_cold.ts_bytes_at.val -
        (if row'.send_cold.ts_bytes_at.val = 0 then 0 else bytesSent inc2.proto (row'.send_cold.ts_bytes_at.val - 1)) ≤
        row'.send_cold.ts_bytes.val) ∧
      (∀ t, row'.send_cold.ts_bytes_at.val < t →
        bytesSent inc2.proto t = (if t = 0 then 0 else bytesSent inc2.proto (t - 1))) ∧
      ∀ tc, tsState inc2.agreed inc2.proto = some tc →
        tc.st.tsRecent = UInt32.ofNat row'.ts_recent.val ∧
        tc.st.lastAckSent = UInt32.ofNat row'.last_ack_sent.val ∧
        tc.lastRecordMs = row'.recv_cold.ts_recent_at.val ∧
        (tc.st.tsRecentValid = false →
          tsIdleLimitMs < row'.now.val - row'.recv_cold.ts_recent_at.val) ∧
        row'.last_ack_sent.val ≤ row'.recv.next.val ∧
        row'.recv.edge.val - row'.last_ack_sent.val ≤ 1073741824 := by
  intro inc2 _ hst'
  have hst0 : row.agreed.stamps = .On := by
    change row'.incarnation.agreed.stamps = .On at hst'; rw [hcore.agreed_eq] at hst'; exact hst'
  have hproto2 : inc2.proto = inc.proto ++ [.sent tx] := by rw [appendOwn_proto]; rfl
  have hag2 : inc2.agreed = inc.agreed := rfl
  obtain ⟨hsome0, htb0, hat_le0, hstep0, hcur0, htail0, htc0⟩ := hrm0.ts_sync hft hst0
  obtain ⟨htb', hpos_tb, hzero_tb⟩ := hts_bytes_ok hst0
  rw [hproto2, hag2]
  have hnow' : row'.now = row.now := hcore.now_eq
  have hrc' : row'.recv_cold = row.recv_cold := hcore.recv_cold_eq
  have htsr' : row'.ts_recent = row.ts_recent := hcore.ts_recent_eq
  have hrn' : row'.recv.next = row.recv.next := hcore.recv_next_eq
  have hstep_snoc : ∀ t,
      bytesSent (inc.proto ++ [.sent tx]) t -
        (if t = 0 then 0 else bytesSent (inc.proto ++ [.sent tx]) (t - 1)) =
      (bytesSent inc.proto t - (if t = 0 then 0 else bytesSent inc.proto (t - 1))) +
        if t = row.now.val then tx.seg.data.length else 0 := by
    intro t
    have hmono : ∀ a b, a ≤ b → bytesSent inc.proto a ≤ bytesSent inc.proto b := by
      intro a b hab; unfold bytesSent
      have : ∀ (xs : List Tx), ((xs.filter (fun x => decide (x.t ≤ a))).map (·.seg.data.length)).sum ≤
          ((xs.filter (fun x => decide (x.t ≤ b))).map (·.seg.data.length)).sum := by
        intro xs; induction xs with
        | nil => simp
        | cons x xs ih =>
          simp only [List.filter_cons]
          by_cases ha : x.t ≤ a
          · have hb : x.t ≤ b := by omega
            simp [ha, hb]; omega
          · by_cases hb : x.t ≤ b <;> simp [ha, hb] <;> omega
      exact this (txs inc.proto)
    rw [bytesSent_snoc_sent, ht_now]
    cases t with
    | zero =>
      simp only [↓reduceIte, Nat.sub_zero, Nat.le_zero]
      by_cases h0 : row.now.val = 0 <;> simp [h0, eq_comm]
    | succ t =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_eq_add_one, Nat.add_sub_cancel]
      rw [bytesSent_snoc_sent, ht_now]
      have hm := hmono t (t + 1) (by omega)
      by_cases h1 : row.now.val ≤ t
      · have h2 : row.now.val ≤ t + 1 := by omega
        have h3 : t + 1 ≠ row.now.val := by omega
        simp [h1, h2, h3]; omega
      · by_cases h2 : row.now.val ≤ t + 1
        · have h3 : t + 1 = row.now.val := by omega
          have hm' : bytesSent inc.proto t ≤ bytesSent inc.proto row.now.val := by rw [← h3]; exact hm
          simp [h1, h2, h3]; omega
        · have h3 : t + 1 ≠ row.now.val := by omega
          simp [h1, h2, h3]
  have hzero_at_gt : ∀ t, row.send_cold.ts_bytes_at.val < t →
      bytesSent inc.proto t - (if t = 0 then 0 else bytesSent inc.proto (t - 1)) = 0 := by
    intro t hgt; rw [htail0 t hgt]; exact Nat.sub_self _
  have hcur_and_tail : row'.send_cold.ts_bytes_at.val ≤ row'.now.val ∧
      (∀ t, bytesSent (inc.proto ++ [.sent tx]) t -
        (if t = 0 then 0 else bytesSent (inc.proto ++ [.sent tx]) (t - 1)) < 2147483648) ∧
      (bytesSent (inc.proto ++ [.sent tx]) row'.send_cold.ts_bytes_at.val -
        (if row'.send_cold.ts_bytes_at.val = 0 then 0
          else bytesSent (inc.proto ++ [.sent tx]) (row'.send_cold.ts_bytes_at.val - 1)) ≤
        row'.send_cold.ts_bytes.val) ∧
      (∀ t, row'.send_cold.ts_bytes_at.val < t →
        bytesSent (inc.proto ++ [.sent tx]) t =
          (if t = 0 then 0 else bytesSent (inc.proto ++ [.sent tx]) (t - 1))) := by
    by_cases hd0 : tx.seg.data.length = 0
    · obtain ⟨htb_eq, hat_eq⟩ := hzero_tb hd0
      refine ⟨by rw [hat_eq, hnow']; exact hat_le0, fun t => ?_, ?_, fun t ht => ?_⟩
      · rw [hstep_snoc, hd0]; simp [hstep0 t]
      · rw [hstep_snoc, hd0, hat_eq, htb_eq]; simp [hcur0]
      · rw [hat_eq] at ht
        rw [bytesSent_snoc_sent, hd0, ite_self, Nat.add_zero]
        cases t with
        | zero => simp at ht
        | succ t =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_eq_add_one, Nat.add_sub_cancel]
          rw [bytesSent_snoc_sent, hd0, ite_self, Nat.add_zero]
          simpa using htail0 (t + 1) ht
    · have hdpos : 0 < tx.seg.data.length := Nat.pos_of_ne_zero hd0
      obtain ⟨hadv, hsame⟩ := hpos_tb hdpos
      by_cases hlt : row.send_cold.ts_bytes_at.val < row.now.val
      · obtain ⟨hat', hle'⟩ := hadv hlt
        refine ⟨by rw [hat', hnow'], fun t => ?_, ?_, fun t ht => ?_⟩
        · rw [hstep_snoc]
          by_cases htn : t = row.now.val
          · subst htn; rw [hzero_at_gt _ hlt]; simp only [↓reduceIte, Nat.zero_add]; omega
          · simp [htn, hstep0 t]
        · rw [hstep_snoc, hat', hzero_at_gt _ hlt]; simp only [↓reduceIte, Nat.zero_add]; exact hle'
        · rw [hat'] at ht
          have h1 : row.now.val < t := ht
          rw [bytesSent_snoc_sent, ht_now]
          cases t with
          | zero => omega
          | succ t =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_eq_add_one, Nat.add_sub_cancel]
            rw [bytesSent_snoc_sent, ht_now]
            have hle1 : row.now.val ≤ t := by omega
            have hle2 : row.now.val ≤ t + 1 := by omega
            simp only [hle1, hle2, ↓reduceIte]
            have := htail0 (t + 1) (by omega)
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_eq_add_one, Nat.add_sub_cancel] at this
            rw [this]
      · have hge : row.now.val ≤ row.send_cold.ts_bytes_at.val := by omega
        have heq_at : row.send_cold.ts_bytes_at.val = row.now.val := by omega
        obtain ⟨hat', hle'⟩ := hsame hge
        refine ⟨by rw [hat', hnow']; exact hat_le0, fun t => ?_, ?_, fun t ht => ?_⟩
        · rw [hstep_snoc]
          by_cases htn : t = row.now.val
          · subst htn; rw [← heq_at]; simp only [↓reduceIte]; omega
          · simp [htn, hstep0 t]
        · rw [hstep_snoc, hat', heq_at]; simp only [↓reduceIte]
          rw [← heq_at]; omega
        · rw [hat', heq_at] at ht
          rw [bytesSent_snoc_sent, ht_now]
          cases t with
          | zero => omega
          | succ t =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_eq_add_one, Nat.add_sub_cancel]
            rw [bytesSent_snoc_sent, ht_now]
            have hle1 : row.now.val ≤ t := by omega
            have hle2 : row.now.val ≤ t + 1 := by omega
            simp only [hle1, hle2, ↓reduceIte]
            have := htail0 (t + 1) (by omega)
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_eq_add_one, Nat.add_sub_cancel] at this
            rw [this]
  refine ⟨?_, htb', hcur_and_tail.1, hcur_and_tail.2.1, hcur_and_tail.2.2.1, hcur_and_tail.2.2.2, ?_⟩
  · intro hnss'
    have hnss0 : row.state ≠ .SynSent := by
      intro hss; apply hnss'
      have hss' : row.incarnation.state = .SynSent := hss
      rcases hcore.state_step with e | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
      · exact e.trans hss'
      · rw [hss'] at e; cases e
      · rw [hss'] at e; cases e
      · rw [hss'] at e; cases e
    rw [TcpLayerTopTimersSendRfc.tsState_snoc_sent]
    cases hts : tsState inc.agreed inc.proto with
    | none => have := hsome0 hnss0; rw [hts] at this; cases this
    | some _ => rfl
  · intro tc htc'
    rw [TcpLayerTopTimersSendRfc.tsState_snoc_sent] at htc'
    cases hts0 : tsState inc.agreed inc.proto with
    | none => rw [hts0] at htc'; cases htc'
    | some tc0 =>
      rw [hts0] at htc'
      simp only [Option.map_some, Option.some.injEq] at htc'
      subst htc'
      obtain ⟨htsr0, hlas0, hlrm0, hval0, hlas_le0, _⟩ := htc0 tc0 hts0
      unfold tsAfterSend
      rw [hno_rst, Bool.not_false, Bool.and_true, htsr', hrc', hnow', hrn']
      cases ha : tx.seg.header.flags.ack with
      | true =>
        obtain ⟨hack_eq, hlas'⟩ := hack_val ha
        refine ⟨htsr0, by simp [hack_eq, show row'.last_ack_sent = row.recv.next from hlas'],
          hlrm0, hval0, by show row'.incarnation.last_ack_sent.val ≤ _; rw [hlas'], hedge_span⟩
      | false =>
        have hlas' := hno_ack_las ha
        refine ⟨htsr0, by simp [hlas0, show row'.last_ack_sent = row.last_ack_sent from hlas'],
          hlrm0, hval0, by show row'.incarnation.last_ack_sent.val ≤ _; rw [hlas']; exact hlas_le0,
          hedge_span⟩

end SeqStreamAndTsActiveFields

#print axioms activeClose_snoc_sent
#print axioms state_sync_after_emit
#print axioms phase_eq_after_emit
#print axioms written_eq_after_emit
#print axioms ts_sync_after_emit
end TcpLayerTopTimersRowEmitActive
