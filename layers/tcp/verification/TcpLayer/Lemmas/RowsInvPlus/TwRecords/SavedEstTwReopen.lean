import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Reopen.Rfc.ReopenCarriedTransport
import TcpLayer.Lemmas.Close.Arrive.Spec.ReopenFromTimeWaitFrameSpec
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Rel.SendBufWf
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Rel.TwBranchEnv
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Row.DeferredOrigin.Rx.OfTimeWait
import TcpLayer.Lemmas.Row.IdleProbeFar
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Reads.Frame.OfStates
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Reads.SynUnseenOfSame
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.R1
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Row.Sack.Merge.SackIsLostOfHistory
import TcpLayer.Lemmas.RowsInvPlus.Kit
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.RowsInvPlus.Steps
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Conn.SendColdEmpty

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopRowRecovery TcpLayerTopRowReads TcpLayerTopRowPath TcpLayerTopRowSack
open TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusSteps
open TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseArriveTwClassify

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusClose

section PureLogHelpers

/-! # Row records across the TIME-WAIT stay, reset and reopen (`TcpLayerTopRowsInvPlusTwRecords`)

The records lemmas the TIME-WAIT finishers (`TcpLayerTopCloseArriveTimeWait`,
`TcpLayerTopCloseArriveReopen`) conclude with, below those finishers so they can
name the records step of the witness they prove the arrival at:

1. pure log helpers for idle and closing transitions;
2. **TIME-WAIT stay** (`TwStayRel`): `rowRecovery_tw_stay`, `rowReads_tw_stay`,
   `rowRecords_tw_stay`, `lastRecords_tw_stay`, `recordsInv_tw_stay`;
3. **TIME-WAIT reset** (`TwResetRel`): `lastRecords_tw_reset`, `recordsInv_tw_reset`;
4. **TIME-WAIT reopen -> SYN-RECEIVED**: `rowRecords_tw_reopen`, `lastRecords_tw_reopen`,
   `recordsInv_tw_reopen` and their pieces.

They stay in the namespace `TcpLayerTopRowsInvPlusClose`.
-/

/-! ## Shared pure log helpers for idle / closing transitions -/

theorem closeEntries_snoc_entry {M : Type} (xs : List (Ev M)) (e : Entry M) :
    entries (xs ++ [.entry e]) = entries xs ++ [e] := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    cases x <;> simp only [List.cons_append, entries, ih]

/-- `rtoStep` modifies `.estimate` only on `.rtt` or `.rttCleared`. -/
theorem rtoStep_estimate_other {M : Type} (p : RtoProfile) (a : Agreed) (st : RtoState)
    (pre : List (Entry M)) (e : Entry M)
    (hrtt : ∀ t r, e ≠ .rtt t r) (hclr : ∀ t, e ≠ .rttCleared t) :
    (rtoStep p a st (pre, e)).estimate = st.estimate := by
  unfold rtoStep
  cases e with
  | rtt t r => exact absurd rfl (hrtt t r)
  | rttCleared t => exact absurd rfl (hclr t)
  | timerExpired _ =>
    dsimp only
    split <;> (try split) <;> (try split) <;> rfl
  | _ =>
    dsimp only
    split <;> rfl

/-- Appending any entry other than `.rtt` and `.rttCleared` preserves `(rtoAfter p a tr).estimate`. -/
theorem rtoAfter_estimate_snoc {M : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (e : Entry M)
    (hrtt : ∀ t r, e ≠ .rtt t r) (hclr : ∀ t, e ≠ .rttCleared t) :
    (rtoAfter p a (tr ++ [e])).estimate = (rtoAfter p a tr).estimate := by
  unfold rtoAfter
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact rtoStep_estimate_other p a _ tr e hrtt hclr

/-- Appending a list of entries containing neither `.rtt` nor `.rttCleared` keeps `.estimate`. -/
theorem rtoAfter_estimate_append {M : Type} (p : RtoProfile) (a : Agreed)
    (tr es : List (Entry M))
    (h : ∀ e ∈ es, (∀ t r, e ≠ .rtt t r) ∧ (∀ t, e ≠ .rttCleared t)) :
    (rtoAfter p a (tr ++ es)).estimate = (rtoAfter p a tr).estimate := by
  induction es generalizing tr with
  | nil => simp
  | cons e rest ih =>
    have he := h e List.mem_cons_self
    rw [show tr ++ e :: rest = (tr ++ [e]) ++ rest by simp,
      ih (tr ++ [e]) (fun e' hm => h e' (List.mem_cons_of_mem e hm)),
      rtoAfter_estimate_snoc p a tr e he.1 he.2]

/-- With `SND.UNA` unchanged across `.received x`, `acksNew` is `false`. -/
theorem acksNew_false_of_una_eq (a : Agreed) (p : List Event) (x : Rx)
    (huna : (sndState a (p ++ [.received x])).una = (sndState a p).una) :
    acksNew a p x = false := by
  unfold acksNew
  rw [huna, TcpLayerArrive.lt32_nat]
  simp

/-- With nothing outstanding (`una = nxt`), `isDuplicateAck` is `false`. -/
theorem isDuplicateAck_false_of_idle (a : Agreed) (p : List Event) (x : Rx)
    (hidle : (sndState a p).una = (sndState a p).nxt) :
    isDuplicateAck a p x = false := by
  unfold isDuplicateAck
  simp [hidle]

/-- When `una = nxt`, `earliestOutstanding` is `none`. -/
theorem earliestOutstanding_none_of_idle (a : Agreed) (p : List Event)
    (hidle : (sndState a p).una = (sndState a p).nxt) :
    earliestOutstanding a p = none := by
  unfold earliestOutstanding
  cases h : (sndState a p).iss with
  | none => simp [h]
  | some _ => simp [h, hidle]

/-- With nothing outstanding before `.received x m` and `deferredRtoOrigin = none`,
`deferredRtoOrigin` remains `none`. -/
theorem deferredRtoOrigin_snoc_received_none (a : Agreed) (tr : List (Entry Msg))
    (x : Rx) (m : RecvMore)
    (hbefore : earliestOutstanding a (proj tr) = none)
    (hnone : deferredRtoOrigin a tr = none) :
    deferredRtoOrigin a (tr ++ [.received x m]) = none := by
  unfold deferredRtoOrigin at hnone ⊢
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil, hnone]
  dsimp only
  simp [hbefore]

/-- With nothing outstanding before `.received x m`, `dupAcks` does not grow. -/
theorem dupAcks_snoc_received_idle (a : Agreed) (tr : List (Entry Msg))
    (x : Rx) (m : RecvMore)
    (hidle : (sndState a (proj tr)).una = (sndState a (proj tr)).nxt)
    (huna : (sndState a (proj tr ++ [.received x])).una = (sndState a (proj tr)).una) :
    dupAcks a (tr ++ [.received x m]) = dupAcks a tr := by
  have hno_ack := acksNew_false_of_una_eq a (proj tr) x huna
  have hno_dup := isDuplicateAck_false_of_idle a (proj tr) x hidle
  unfold dupAcks
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  simp [hno_ack, hno_dup]

/-- Appending `.sent tx more` keeps `deferredRtoOrigin` unchanged. -/
theorem deferredRtoOrigin_snoc_sent (a : Agreed) (tr : List (Entry Msg))
    (tx : Tx) (more : SendMore) :
    deferredRtoOrigin a (tr ++ [.sent tx more]) = deferredRtoOrigin a tr := by
  unfold deferredRtoOrigin
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Appending `.sent tx more` keeps `dupAcks` unchanged. -/
theorem dupAcks_snoc_sent (a : Agreed) (tr : List (Entry Msg))
    (tx : Tx) (more : SendMore) :
    dupAcks a (tr ++ [.sent tx more]) = dupAcks a tr := by
  unfold dupAcks
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Appending an empty-payload `.sent tx more` (such as `<RST>`) keeps `limitedSent` unchanged. -/
theorem limitedSent_snoc_sent_empty (a : Agreed) (tr : List (Entry Msg))
    (tx : Tx) (more : SendMore)
    (hdata : tx.seg.data = []) :
    limitedSent a (tr ++ [.sent tx more]) = limitedSent a tr := by
  have doct : newOctets a (proj tr) tx.seg = 0 := by
    unfold newOctets
    rw [hdata]
    split <;> rfl
  unfold limitedSent
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  split <;> omega

/-- Appending `.sent tx more` keeps `(lossEpisode a tr).1` unchanged. -/
theorem lossEpisode_fst_snoc_sent (a : Agreed) (tr : List (Entry Msg))
    (tx : Tx) (more : SendMore) :
    (lossEpisode a (tr ++ [.sent tx more])).1 = (lossEpisode a tr).1 := by
  unfold lossEpisode
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  split <;> (try split) <;> (try split) <;> simp_all

/-- Appending `.sent tx more` keeps `rtoRecoveryPoint` unchanged. -/
theorem rtoRecoveryPoint_snoc_sent (a : Agreed) (tr : List (Entry Msg))
    (tx : Tx) (more : SendMore) :
    rtoRecoveryPoint a (tr ++ [.sent tx more]) = rtoRecoveryPoint a tr := by
  unfold rtoRecoveryPoint
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Appending `.received x` keeps `effProbeAny` unchanged. -/
theorem effProbeAny_snoc_received (a : Agreed) (p : List Event) (x : Rx) :
    effProbeAny a (p ++ [.received x]) = effProbeAny a p := by
  unfold effProbeAny
  have hw : withPrefix (p ++ [.received x]) = withPrefix p ++ [(p, Event.received x)] := by
    simpa [withPrefix, withPrefixAux] using
      TcpProtoSpec.Progress.withPrefixAux_append_list [] p [.received x]
  rw [hw, List.any_append]
  simp

/-- Appending `.sent tx` with `isEffProbe a p tx.seg = false` keeps `effProbeAny` unchanged. -/
theorem effProbeAny_snoc_sent_nonProbe (a : Agreed) (p : List Event) (tx : Tx)
    (hnp : isEffProbe a p tx.seg = false) :
    effProbeAny a (p ++ [.sent tx]) = effProbeAny a p := by
  unfold effProbeAny
  have hw : withPrefix (p ++ [.sent tx]) = withPrefix p ++ [(p, Event.sent tx)] := by
    simpa [withPrefix, withPrefixAux] using
      TcpProtoSpec.Progress.withPrefixAux_append_list [] p [.sent tx]
  rw [hw, List.any_append]
  simp [hnp]

/-- An empty-payload segment (such as `<RST>`) is never an effective zero-window probe. -/
theorem isEffProbe_false_of_empty (a : Agreed) (p : List Event) (seg : Segment)
    (hdata : seg.data = []) :
    isEffProbe a p seg = false := by
  unfold isEffProbe
  rw [hdata]
  rfl

/-- Appending `.received x m` keeps `lastTextSendAt` unchanged. -/
theorem lastTextSendAt_snoc_received (tr : List (Entry Msg)) (x : Rx) (m : RecvMore) :
    lastTextSendAt (tr ++ [.received x m]) = lastTextSendAt tr := by
  unfold lastTextSendAt
  rw [proj_snoc_received]
  have htx : txs (proj tr ++ [.received x]) = txs (proj tr) := by
    simp [txs, List.filterMap_append, Event.tx?]
  rw [htx]

/-- Appending `.sent tx more` with `tx.seg.data = []` keeps `lastTextSendAt` unchanged. -/
theorem lastTextSendAt_snoc_sent_empty (tr : List (Entry Msg)) (tx : Tx) (more : SendMore)
    (hdata : tx.seg.data = []) :
    lastTextSendAt (tr ++ [.sent tx more]) = lastTextSendAt tr := by
  unfold lastTextSendAt
  rw [proj_snoc_sent]
  have htx : txs (proj tr ++ [.sent tx]) = txs (proj tr) ++ [tx] := by
    simp [txs, List.filterMap_append, Event.tx?]
  rw [htx, List.filter_append]
  simp [hdata]

/-- Appending `.received x` keeps `ourSyns` unchanged. -/
theorem ourSyns_snoc_received (p : List Event) (x : Rx) :
    ourSyns (p ++ [.received x]) = ourSyns p := by
  simp [ourSyns, txs, List.filterMap_append, Event.tx?]

/-- `SackBoardInv` (`RunsInv`) with equal bounds forces `len.val = 0`. -/
theorem runs_len_zero_of_eq {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {r : assemble.Runs E} {u : Nat}
    (h : TcpLayerSackInv.RunsInv lwE r u u) : r.len.val = 0 := by
  obtain ⟨hlen_le, hapart, hwithin⟩ := h
  cases hb : TcpLayerSackInv.boardOf (lwE.view r.rows) r.len with
  | nil =>
    have hblen : (TcpLayerSackInv.boardOf (lwE.view r.rows) r.len).length = r.len.val := by
      simp only [TcpLayerSackInv.boardOf, List.length_map, List.length_take]
      exact Nat.min_eq_left hlen_le
    rw [hb] at hblen
    exact hblen.symm
  | cons x rest =>
    exfalso
    rw [hb] at hapart
    have hx := hwithin x (by rw [hb]; exact List.mem_cons_self)
    cases rest with
    | nil =>
      have hlt : x.1 < x.2 := hapart
      omega
    | cons _ _ =>
      have hlt : x.1 < x.2 := hapart.1
      omega

end PureLogHelpers

section TwStay
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-- `RowReads` preserved across `TwStayRel` onto `extendLast inc (.entry (.received x m))`. -/
theorem rowReads_tw_stay {row c' : conn.Conn Bf Rn} {now1 : U64}
    {inc : Inc Msg} {x : Rx} {m : RecvMore}
    (old : RowReads row inc)
    (htw : row.state = .TimeWait)
    (stay : TwStayRel row c' now1 inc x)
    (hnow_le : row.now.val ≤ now1.val)
    (hmay : TcpProtoSpec.ecnMayMark inc.proto = true →
      TcpProtoSpec.ecnMayMark (inc.proto ++ [.received x]) = true)
    (hchal : c'.challenge = row.challenge ∨
      (c'.challenge.window_ms.val ≤ c'.now.val ∧
        ∀ (rb : Usize) (k : Std.Array U8 32#usize), c'.challenge.count.val ≤
          TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb k) inc.agreed
            (entries inc.log ++ [.received x m]) c'.challenge.window_ms.val))
    (huna_max : row.send.una = row.send.max)
    (notTimeout : row.congestion.recovery ≠ .Timeout) :
    RowReads c' (TcpLayerTopRecoverable.extendLast inc (.entry (.received x m))) := by
  let inc' := TcpLayerTopRecoverable.extendLast inc (.entry (.received x m))
  have hag : inc'.agreed = inc.agreed := rfl
  have hent : entries inc'.log = entries inc.log ++ [.received x m] := by
    show entries (inc.carried ++ (inc.own ++ [.entry (.received x m)])) =
      entries (inc.carried ++ inc.own) ++ [.received x m]
    rw [← List.append_assoc, closeEntries_snoc_entry]
  have hproto : inc'.proto = inc.proto ++ [.received x] := by
    change proj (entries inc'.log) = proj (entries inc.log) ++ [.received x]
    rw [hent, proj_snoc_received]
  have hprobes0 : c'.probes_unanswered = 0#u8 := by
    rcases stay.alive with ⟨_, _, hz, _, _, _⟩ | ⟨_, hsame, _, _, _⟩
    · exact hz
    · rw [hsame]; exact old.tw_probes_zero htw
  have hst_eq : c'.state = row.state := stay.state.trans htw.symm
  -- A row staying in TIME-WAIT: only the clauses TIME-WAIT leaves to prove.
  refine RowReads.of_states [.TimeWait] (state_mem_single (hst_eq.trans htw)) ?_
  states_rest
  case fin_past_iss =>
    exact finPastIss_of_same old.fin_past_iss (fun _ => four_of_timeWait htw) stay.send_fin
      stay.send_iss stay.send_max
  case cwnd_le_largest =>
    exact cwndLeLargest_of_same old.cwnd_le_largest hst_eq stay.congestion
  case cwnd_floor =>
    exact TcpLayerTopRowReads.cwndFloor_of_same old.cwnd_floor hst_eq stay.congestion
      stay.send_una stay.send_iss (by rw [stay.retrans])
  case mss_pos =>
    exact mssPos_of_same old.mss_pos hst_eq stay.congestion
  case fast_recover_lt_ru =>
    exact fastRecoverLtRu_of_same old.fast_recover_lt_ru hst_eq stay.agreed stay.congestion
      stay.ecn_red
  case timer_resend_cursor =>
    exact timeoutResendCursor_of_not_timeout (by rw [stay.congestion]; exact notTimeout)
  case fast_una_le =>
    exact fastUnaLe_of_kept old.fast_una_le hst_eq (by rw [stay.congestion])
      (by rw [stay.congestion]) (by rw [stay.send_una])
  case ka_off_probes =>
    exact kaOffProbes_of_zero hprobes0
  case tw_probes_zero =>
    exact twProbesZero_of_zero hprobes0
  case ecn_off_quiet =>
    exact fun _ off => by
      rw [stay.agreed] at off
      rw [stay.ece_off off]
      exact old.ecn_off_quiet (four_of_timeWait htw) off
  case ecn_may_mark =>
    exact ecnMayMark_of_mono old.ecn_may_mark hst_eq
      (by rw [stay.agreed])
      (fun _ => ecnMayMarkReady_of_not_synRecv (by rw [htw]; exact conn.State.noConfusion))
      (fun hm => by rw [hproto]; exact hmay hm)
  case tw_no_handoff =>
    exact twNoHandoff_of_same old.tw_no_handoff hst_eq
      (by rw [stay.retrans])
  case challenge_sync =>
      rw [hag, hent]
      rcases hchal with hsame | hexact
      · exact challengeSync_of_append old.challenge_sync hst_eq (stay.now ▸ hnow_le) hsame
      · intro _; exact hexact
  case probe_sync =>
    exact probeSync_of_same old.probe_sync hst_eq
      (by rw [stay.retrans]) stay.probe_answered
      (by rw [hag, hproto, effProbeAny_snoc_received])
  case shift_off =>
    exact shiftOff_of_same old.shift_off (stay.state.trans htw.symm)
      (by rw [stay.agreed]) (by rw [stay.agreed])
  case rto_armed =>
    exact rtoArmed_of_una_eq_max (by rw [stay.send_una, stay.send_max]; exact huna_max)
  case closing_tw_early =>
    exact fun _ => by rw [stay.early]; exact old.closing_tw_early (Or.inr htw)

end TwStay

section TwTick
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}

/-! ## TIME-WAIT tick that logs nothing (`TwPreserved`)

The arrival tick on a live TIME-WAIT row whose deadline is not reached (the calm
`Conn::tick` branch or no timer due) keeps every field the records read
(`TwPreserved`), but for the clock, which only moves forward, and the unanswered
probes, which can only drop from TIME-WAIT's zero. The log is unchanged. -/

/-- `RowRecords` across a TIME-WAIT tick that keeps `TwPreserved`, against the same record. -/
theorem rowRecords_tw_preserved
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row r1 : conn.Conn Bf Rn} {inc : Inc Msg} {now1 : U64}
    (old : RowRecords lwE row inc)
    (htw : row.state = .TimeWait)
    (keeps : TwPreserved row r1 now1)
    (hle : row.now.val ≤ now1.val)
    (huna_max : row.send.una = row.send.max) :
    RowRecords lwE r1 inc := by
  have h4t : HasFourTuple row.state := four_of_timeWait htw
  have hst : r1.state = row.state := keeps.state.trans htw.symm
  have notSynRecv : r1.state ≠ .SynReceived := by rw [keeps.state]; exact conn.State.noConfusion
  have hfh : row.retrans.first_handoff = .None :=
    (old.1.deferred_origin h4t).non_live_no_handoff (Or.inr (Or.inr htw))
  have hprobes : r1.probes_unanswered = row.probes_unanswered := by
    have zero : row.incarnation.probes_unanswered = 0#u8 := old.2.1.tw_probes_zero htw
    have bound := keeps.probes_le
    change r1.incarnation.probes_unanswered.val ≤ row.incarnation.probes_unanswered.val at bound
    change r1.incarnation.probes_unanswered = row.incarnation.probes_unanswered
    rw [zero] at bound ⊢
    apply UScalar.eq_of_val_eq
    exact Nat.eq_zero_of_le_zero bound
  exact rowRecords_of_append_finAckOwed (iwRow := fun _ => TcpLayerTopRowIwCount.IwCount.of_tw keeps.state)
    (ltRow := fun _ => TcpLayerTopRowIwCount.LtCredit.of_tw keeps.state)
    (inc' := inc) (es := [])
    (advisedKept := fun run => by
      rcases run with lt | held
      · rw [keeps.send, huna_max] at lt; exact absurd lt (Nat.lt_irrefl _)
      · rw [keeps.retrans, hfh] at held; cases held)
    (rxtEq := by rw [keeps.send_cold]) (fsaEq := by rw [keeps.send_cold]) (earlyEq := keeps.early)
    (resendEq := keeps.resend) (creditEq := by rw [keeps.send_cold]) (limitedEq := fun h => by rw [keeps.cold_limited]; exact h) (budgetEq := by rw [keeps.send_cold])
    (sentEq := by rw [keeps.send_cold]) (partialEq := by rw [keeps.send_cold])
    (isnDue := fun _ => isnDuePassive_of_tw keeps.state)
    (fastRu := fun o => fastRecoverLtRu_of_same o hst keeps.agreed keeps.congestion keeps.ecn_red)
    (synRecvIsn := fun h => absurd h notSynRecv)
    (unheld := fun _ => synRecvUnheld_of_state notSynRecv)
    (synTimers := fun _ => synTimersQuiet_of_state ⟨by rw [keeps.state]; exact conn.State.noConfusion,
      notSynRecv⟩)
    (cursor := fun _ => timeoutResendCursor_of_not_timeout (by
      rw [keeps.congestion]
      exact old.1.resent_sync.not_timeout h4t (Nat.le_of_eq (congrArg UScalar.val huna_max.symm))))
    old hst keeps.send keeps.congestion
    keeps.retrans (SendColdKept.of_eq keeps.send_cold) keeps.agreed keeps.ends keeps.keep_alive_ms
    hprobes keeps.ecn_ece (by rw [keeps.now]; exact hle) keeps.challenge
    (fun hss => absurd hss (by rw [keeps.state]; exact conn.State.noConfusion))
    (by rw [keeps.retrans]) keeps.probe_answered rfl
    (fun _ => crossingTaken_of_not_synRecv notSynRecv)
    (fun _ => crossingAwaited_of_not_synRecv notSynRecv)
    (fun before _ => by
      rw [show r1.agreed = row.agreed from keeps.agreed, show r1.karn = row.karn from keeps.karn,
        show r1.send = row.send from keeps.send]
      exact before h4t)
    (fun est => rtoEst_of_same est (fun _ => h4t) keeps.rtt rfl)
    keeps.last_send (by rw [keeps.sacked]) rfl (List.append_nil _).symm
    (fun _ he => by simp at he) (fun _ he => by simp at he) id
    (by rw [keeps.recv]) (by rw [keeps.recv]) (by rw [keeps.recv]) (by rw [keeps.reopen])
    (fun _ => finAckOwed_of_tw keeps.state) keeps.last_ack_sent
    (by simp only [TcpLayerUser.connSynTimestampOffer, conn.Conn.offer_timestamps, keeps.send_cold,
      keeps.settings])
    (by rw [keeps.send_cold]) (by rw [keeps.send_cold])
    (fun _ => closingNoText_of_not_closing (by rw [keeps.state]; exact conn.State.noConfusion))
    (fun origin => DeferredOriginRowInv.of_timeWait keeps.state (by rw [keeps.retrans]; exact hfh)
      origin.syn_prefix_sync
      (origin.idle_probe_far.of_send (fun _ => h4t) keeps.send (by rw [keeps.retrans])
        (by rw [keeps.retrans])))
    (fun _ _ hcase _ => by
      exfalso
      rcases hcase with hlt | hd
      · rw [keeps.send, huna_max] at hlt
        exact Nat.lt_irrefl _ hlt
      · rw [keeps.retrans, hfh] at hd
        cases hd)
    (fun _ => synAckAck_of_tw keeps.state) (fun _ => seatReads_of_tw keeps.state)
    (fun _ => rtoArmed_of_una_eq_max (by rw [keeps.send]; exact huna_max))
    (fun _ => issGuard_of_tw keeps.state)
    (by rw [keeps.recv_cold]) (by rw [keeps.recv])

/-- `LastRecords` across a TIME-WAIT tick that keeps `TwPreserved`, against the same records. -/
theorem lastRecords_tw_preserved
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row r1 : conn.Conn Bf Rn} {L : List (Inc Msg)} {now1 : U64}
    (old : LastRecords lwE row L)
    (htw : row.state = .TimeWait)
    (keeps : TwPreserved row r1 now1)
    (hle : row.now.val ≤ now1.val)
    (huna_max : row.send.una = row.send.max) :
    LastRecords lwE r1 L :=
  ⟨fun inc hlast => rowRecords_tw_preserved (old.last inc hlast) htw keeps hle huna_max,
    SavedEst.of_not_synReceived (by rw [keeps.state]; exact conn.State.noConfusion),
    .of_noClosingTimer (Or.inl (by rw [keeps.state]; exact conn.State.noConfusion))⟩

/-- `RecordsInv` across a single-slot TIME-WAIT tick that keeps `TwPreserved`; the records
`cs` are unchanged. -/
theorem recordsInv_tw_preserved {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {at_ : Usize} {row r1 : conn.Conn Bf Rn} {now1 : U64}
    (hold : RecordsInv laws s cs)
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hslot : SlotSome mem s at_ row)
    (at_row : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some r1))
    (htw : row.state = .TimeWait)
    (keeps : TwPreserved row r1 now1)
    (hle : row.now.val ≤ now1.val)
    (huna_max : row.send.una = row.send.max) :
    RecordsInv laws s' cs := by
  have hid : slotRecordId at_ r1 = slotRecordId at_ row :=
    recordId_of_generation keeps.generation
  refine recordsInv_step hold count other (fun _ _ => rfl) hslot at_row (fun last => ?_)
  rw [hid]
  exact lastRecords_tw_preserved last htw keeps hle huna_max

end TwTick

section TwReset
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-! ## TIME-WAIT reset (`TwResetRel`) -/

/-- `TwResetRel` leaves the row `Closed`, so `LastRecords` holds vacuously against any log. -/
theorem lastRecords_tw_reset
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row c' : conn.Conn Bf Rn} {now1 : U64} (L : List (Inc Msg))
    (hreset : TwResetRel row c' now1) :
    LastRecords lwE c' L :=
  LastRecords.of_not_four (by rw [hreset.state]; exact id)

/-- `RecordsInv` preserved across exact-seq `<RST>` in `TIME-WAIT` (`TwResetRel`, `c'.state = .Closed`). -/
theorem recordsInv_tw_reset {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {at_ : Usize} {row c' : conn.Conn Bf Rn} {now1 : U64}
    (hold : RecordsInv laws s cs)
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hslot : SlotSome mem s at_ row)
    (at_row : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some c'))
    (hreset : TwResetRel row c' now1)
    (cs'_other : ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) :
    RecordsInv laws s' cs' :=
  recordsInv_gone hold count other hslot at_row (by rw [hreset.state]; exact id) cs'_other

end TwReset

section TwReopen
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Exercises `LastRecords.saved` / `savedEst_of_reopen_extendLast`**: the TIME-WAIT RTT
estimator saved into `c'.reopen.saved` on `reopen_from_time_wait` contains the spec's
estimate at the end of the closed TIME-WAIT incarnation
(`pre ++ [extendLast inc (.entry (.received x_reop m)), cNew]`). -/
theorem savedEst_tw_reopen
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {row live c' : conn.Conn Bf Rn} {now1 : U64}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {ends : conn.Ends}
    {pre : List (Inc Msg)} {inc cNew : Inc Msg} {x_reop : Rx} {m : RecvMore}
    (old : RowRecords lwE row inc)
    (htw : row.state = .TimeWait)
    (hunaMax : row.send.una = row.send.max)
    (hnow : row.now.val ≤ now1.val)
    (hls : live.incarnation.last_send = row.incarnation.last_send)
    (pres : TwPreserved row live now1)
    (facts : ReopenNativeFacts lwB live c' decoded seg ends now1) :
    SavedEst c' (pre ++ [TcpLayerTopRecoverable.extendLast inc (.entry (.received x_reop m)), cNew]) := by
  refine savedEst_of_reopen_extendLast old.1.rto_est_sync (four_of_timeWait htw) ?_ ?_
  · intro sv hsv
    rw [facts.reopen] at hsv
    obtain rfl := Option.some.inj hsv.symm
    exact pres.rtt
  · intro sv hsv
    rw [facts.reopen] at hsv
    obtain rfl := Option.some.inj hsv.symm
    have saved := savedTwRecords_of_reopen (e := .entry (.received x_reop m)) old htw hunaMax hnow
    exact
      { probes_zero := by
          apply UScalar.eq_of_val_eq
          have bound := pres.probes_le
          change live.incarnation.probes_unanswered.val ≤ row.incarnation.probes_unanswered.val at bound
          rw [saved.probes_zero] at bound
          exact Nat.eq_zero_of_le_zero bound
        no_handoff := by change live.retrans.first_handoff = _; rw [pres.retrans]; exact saved.no_handoff
        deferred_none := saved.deferred_none
        ecn_off_quiet := by
          change live.agreed.ecn = .Off → live.ecn.ece_owed = false
          rw [pres.agreed, pres.ecn_ece]; exact saved.ecn_off_quiet
        ecn_may_mark := by change live.agreed.ecn = .On → _; rw [pres.agreed]; exact saved.ecn_may_mark
        challenge_window := by
          change live.challenge.window_ms.val ≤ c'.now.val
          rw [pres.challenge, facts.now_eq]; exact saved.challenge_window
        challenge_count := by
          intro rb key
          rw [show live.incarnation.challenge = row.incarnation.challenge from pres.challenge]
          exact saved.challenge_count rb key
        probe_seen := by change (live.retrans.probe_seen = true ↔ _); rw [pres.retrans]; exact saved.probe_seen
        probe_answered := by
          change live.probe_answered = .Yes → live.retrans.probe_seen = true
          rw [pres.probe_answered, pres.retrans]; exact saved.probe_answered
        newreno_sync := by
          rw [show live.incarnation.send = row.incarnation.send from pres.send,
            show live.incarnation.congestion = row.incarnation.congestion from pres.congestion]
          exact saved.newreno_sync
        limited_sync := by change _ → _ → _ → _ ≤ live.send_cold.limited_sent.val; rw [pres.send_cold]; exact saved.limited_sync
        rto_sync := by
          rw [show live.incarnation.send = row.incarnation.send from pres.send,
            show live.incarnation.congestion = row.incarnation.congestion from pres.congestion]
          exact saved.rto_sync
        last_send_sync := by rw [hls]; exact saved.last_send_sync
        syn_prefix := saved.syn_prefix
        shift_off := by
          change live.agreed.scaling = .Off → live.agreed.send_shift.val = 0
          rw [pres.agreed]; exact saved.shift_off
        resent := by
          rw [show live.incarnation.send_cold = row.incarnation.send_cold from pres.send_cold,
            show live.incarnation.send = row.incarnation.send from pres.send,
            show live.incarnation.congestion = row.incarnation.congestion from pres.congestion]
          exact saved.resent
        sack_nil := saved.sack_nil
        r1_advice := by
          rw [show live.incarnation.send = row.incarnation.send from pres.send]
          exact saved.r1_advice
        r1_report := by
          rw [show live.incarnation.send = row.incarnation.send from pres.send]
          exact saved.r1_report
        idle_probe_far := by
          rw [show live.incarnation.send = row.incarnation.send from pres.send,
            show live.incarnation.retrans = row.incarnation.retrans from pres.retrans]
          exact saved.idle_probe_far
        fin_past_iss := by
          rw [show live.incarnation.send = row.incarnation.send from pres.send]
          exact saved.fin_past_iss
        fast_una_le := by
          rw [show live.incarnation.send = row.incarnation.send from pres.send,
            show live.incarnation.congestion = row.incarnation.congestion from pres.congestion]
          exact saved.fast_una_le
        cwnd_le_largest := by
          rw [show live.incarnation.congestion = row.incarnation.congestion from pres.congestion]
          exact saved.cwnd_le_largest
        cwnd_floor := by
          rw [show live.incarnation.congestion = row.incarnation.congestion from pres.congestion,
            show live.incarnation.send = row.incarnation.send from pres.send,
            show live.incarnation.retrans = row.incarnation.retrans from pres.retrans]
          exact saved.cwnd_floor
        mss_pos := by
          rw [show live.incarnation.congestion = row.incarnation.congestion from pres.congestion]
          exact saved.mss_pos
        fast_recover_lt_ru := by
          rw [show live.incarnation.agreed = row.incarnation.agreed from pres.agreed,
            show live.incarnation.congestion = row.incarnation.congestion from pres.congestion,
            show live.incarnation.ecn.reduced_until = row.incarnation.ecn.reduced_until
              from pres.ecn_red]
          exact saved.fast_recover_lt_ru
        dup_zero := saved.dup_zero,
        karn_unsampled := by
          rw [show live.incarnation.agreed = row.incarnation.agreed from pres.agreed,
            show live.incarnation.karn = row.incarnation.karn from pres.karn,
            show live.incarnation.send = row.incarnation.send from pres.send]
          exact saved.karn_unsampled
        fast_gate := by
          rw [show live.incarnation.send = row.incarnation.send from pres.send,
            show live.incarnation.congestion = row.incarnation.congestion from pres.congestion,
            show live.incarnation.agreed = row.incarnation.agreed from pres.agreed]
          refine ⟨saved.fast_gate.1, saved.fast_gate.2.1, fun c h0 => saved.fast_gate.2.2
            (by rw [← show live.incarnation.send_cold = row.incarnation.send_cold from pres.send_cold]
                exact c)
            (pres.cold_limited.symm.trans h0)⟩ }

/-- Protocol projection of `reopenCarried old y_syn m` with `own = []` is `[.received y_syn]`. -/
theorem reopen_cNew_proto (old : List (Ev Msg)) (y_syn : Rx) (m : RecvMore)
    (cNew : Inc Msg)
    (hc : cNew.carried = reopenCarried old y_syn m) (hown : cNew.own = []) :
    entries cNew.log = (entries old).filter Entry.setting ++ [.received y_syn m] ∧
    cNew.proto = [.received y_syn] := by
  have hent : entries cNew.log = (entries old).filter Entry.setting ++ [.received y_syn m] := by
    change entries (cNew.carried ++ cNew.own) = _
    rw [hown, List.append_nil, hc, TcpLayerTopCloseArriveReopenRfc.reopenCarried_entries]
  refine ⟨hent, ?_⟩
  change proj (entries cNew.log) = [.received y_syn]
  rw [hent, proj_snoc_received]
  have hpre : proj ((entries old).filter Entry.setting) = [] := by
    rw [← TcpLayerTopCloseArriveReopenRfc.entries_settingsCarried]
    exact settingsCarried_proj old
  rw [hpre, List.nil_append]

/-- `RowSackCong` for the reopened `SYN-RECEIVED` row: `c'.sacked.len = 0`, and the
new log (the carried settings, then the SYN) has an empty SACK history (it has sent
no SYN, so SACK is not agreed on it). -/
theorem rowSackCong_tw_reopen
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {live c' : conn.Conn Bf Rn} {now1 : U64}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {ends : conn.Ends}
    {old : List (Ev Msg)} {y_syn : Rx} {m : RecvMore} {cNew : Inc Msg}
    (facts : ReopenNativeFacts lwB live c' decoded seg ends now1)
    (hc : cNew.carried = reopenCarried old y_syn m) (hown : cNew.own = []) :
    RowSackCong lwE c' cNew := by
  refine RowSackCong.of_empty (first := TcpLayerTopRowSack.FirstOwed.of_none_out (Nat.le_of_eq (by rw [facts.send_max, facts.send_una]))) (by rw [facts.sacked]; rfl) (fun _ => ?_)
  apply TcpLayerTopRowSackMerge.sackedBlocks_nil_of_not_agreed
  rw [(reopen_cNew_proto old y_syn m cNew hc hown).1, TcpProtoSpec.SendStream.proj_append,
    show proj ((entries old).filter Entry.setting) = [] by
      rw [← TcpLayerTopCloseArriveReopenRfc.entries_settingsCarried]
      exact settingsCarried_proj old,
    List.nil_append]
  rfl

/-- Unconditional `RowPathCong` for the reopened `SYN-RECEIVED` row (`RowPathCong.fresh`). -/
theorem rowPathCong_tw_reopen
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {lwB : PoolProofs.Lawful bR bM}
    {live c' : conn.Conn Bf Rn} {now1 : U64}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {ends : conn.Ends}
    {old : List (Ev Msg)} {y_syn : Rx} {m : RecvMore} {cNew : Inc Msg}
    (facts : ReopenNativeFacts lwB live c' decoded seg ends now1)
    (hc : cNew.carried = reopenCarried old y_syn m) (hown : cNew.own = []) :
    RowPathCong c' cNew := by
  have hfar : c'.send_cold.path_mss = seq.FAR := by
    rw [facts.send_cold]; simp [conn.SendCold.EMPTY_eq]
  have hproto := (reopen_cNew_proto old y_syn m cNew hc hown).2
  exact RowPathCong.fresh hfar (fun cfg => by
    rw [hproto]
    simpa using pathLimit_append_quiet cfg [] [.received y_syn]
      (fun e he _ _ => by simp at he; subst he; exact ⟨nofun, nofun⟩))

/-- The setting calls a reopen carries record no reduction. -/
theorem noRed_entries_settingsCarried :
    ∀ (l : List (Ev Msg)) (x : Entry Msg), x ∈ entries (settingsCarried l) →
      TcpLayerTopRowReads.NoRedEntry x
  | [], x, hx => by simp [settingsCarried, entries] at hx
  | e :: l, x, hx => by
    unfold settingsCarried at hx
    rw [List.filter_cons] at hx
    split at hx
    · rename_i hs
      cases e with
      | entry en =>
        simp only [entries, List.mem_cons] at hx
        rcases hx with rfl | hx
        · cases x <;> simp_all [Ev.setting, Entry.setting, TcpLayerTopRowReads.NoRedEntry]
        · exact noRed_entries_settingsCarried l x hx
      | _ => simp [Ev.setting] at hs
    · exact noRed_entries_settingsCarried l x hx

end TwReopen
end TcpLayerTopRowsInvPlusClose
