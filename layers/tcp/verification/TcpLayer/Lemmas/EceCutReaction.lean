import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Rfc.ActiveCloseOfOurFinSeqSomePeerFinSeqNone
import TcpLayer.Lemmas.Data.General.Go.Adv.Ecn.EnterSackRecoveryHold
import TcpLayer.Lemmas.Data.General.Go.Adv.React.ProcOutOfAdv
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SameAck.Step.SameAckCongestionStep
import TcpLayer.Lemmas.Data.General.Go.React.Inputs.AdvReactionOkOpenAll
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Slice.SameAckEcnSyncLoss
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.ReducedWindowCut
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec

/-! # The ECN-Echo cut's reaction pieces (`TcpLayerTopEceCutReaction`)

The pieces every ECN-Echo cut case shares (RFC 3168 section 6.1.2), stated over the generic row
so that CLOSING / LAST-ACK (close-go), the data-quiet slices and the peer-FIN leaves each call
them:

* the row facts of a cut: ECN on, the segment's ECE bit, `ecnMayMark`, and the window not yet
  reduced (`TcpLayerTopReducedWindowCut.cut_not_reduced`);
* the open-log flags a `cwndReduced` needs after a processed receive;
* `AdvReactionOk` with `emitCwndRed = decide (eceCut c sg)` for an advancing ACK
  (`TcpLayerTopDataGeneralGoReactInputs.adv_reaction_initial_ecn_cut`);
* the same-ACK cut's `ReactionStep`, both the strict cut and the cut at one SMSS (cwnd kept,
  ssthresh lowered): the `cwndReduced` is justified by the ECN-Echo receive itself
  (`CwndReducedOk`'s last clause, `reducedThisWindow = false`), not by a strict drop;
* the same-ACK cut's quiet reaction (`quietReaction`) and the cut arm of
  `same_ack_ecn_sync_open`'s `hcase`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRxBridge (SegRel)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoSameAckFields (eceCut eceBlock eceGuard ece_bit)
open TcpLayerTopDataGeneralGoSameAckCong (quietReaction)
open TcpLayerTopDataGeneralGoReact (ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk)
open TcpLayerTopDataProcBurst (optEntry optCwnd)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopEceCutReaction

/-! ## Row facts of a cut -/

section Row

variable {Bf Rn : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
  {l : List (CallsEv Msg)} {nm : Nat} {row c : conn.Conn Bf Rn} {inc : Inc Msg}
  {sg : arrive.Seg}

/-- A cut runs with ECN on (`eceBlock` reads `ecnOn`). -/
theorem eceCut_ecn_on (hcut : eceCut c sg) : c.agreed.ecn = .On := by
  have hb := hcut.1
  unfold eceBlock at hb
  cases he : c.agreed.ecn with
  | On => rfl
  | Off => simp [ecnOn, he] at hb

/-- A cut answers a segment with ECN-Echo set. -/
theorem eceCut_ece {seg : Segment} (hseg : SegRel sg seg) (hcut : eceCut c sg) :
    seg.header.flags.ece = true := by
  have hb := hcut.1
  unfold eceBlock at hb
  have hbits := (Bool.and_eq_true _ _).mp hb
  rw [hseg.flags, ← ece_bit]
  exact hbits.2

/-- A cut comes on a connection that may mark (`RowReads.ecn_may_mark`). The row `c` the cut
reads is the read row `row` up to the clock (same agreed ECN). -/
theorem eceCut_mayMark (reads : TcpLayerTopRowReads.RowReads deviceMtu row inc)
    (hft : HasFourTuple row.state) (hns : row.state ≠ .SynSent)
    (hready : TcpLayerTopRowReads.EcnMayMarkReady row)
    (hag : c.agreed.ecn = row.agreed.ecn) (hcut : eceCut c sg) :
    ecnMayMark inc.proto = true :=
  reads.ecn_may_mark hft hns hready (by rw [← hag]; exact eceCut_ecn_on hcut)

/-- **The facts a cut's `cwndReduced` reads** from the row: ECN-Echo on the segment, a
connection that may mark, and the window not yet reduced (`cut_not_reduced`; `hsent` from
`sentNew_le_of_una_iss` or `sentNew_le_of_trace`). -/
theorem eceCut_facts {seg : Segment}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (reads : TcpLayerTopRowReads.RowReads deviceMtu row inc)
    (hft : HasFourTuple row.state) (hns : row.state ≠ .SynSent)
    (hready : TcpLayerTopRowReads.EcnMayMarkReady row)
    (hag : c.agreed.ecn = row.agreed.ecn) (hs : c.send = row.send) (he : c.ecn = row.ecn)
    (hsent : sentNew inc.agreed (entries inc.log) ≤ ackedStreamOffset inc.agreed inc.proto +
      ((TcpLayerTier1.eceDataEnd row.send).val - row.send.una.val))
    (hseg : SegRel sg seg) (hcut : eceCut c sg) :
    seg.header.flags.ece = true ∧ ecnMayMark (proj (entries inc.log)) = true ∧
      reducedThisWindow inc.agreed (entries inc.log) = false :=
  ⟨eceCut_ece hseg hcut, eceCut_mayMark reads hft hns hready hag hcut,
    TcpLayerTopReducedWindowCut.cut_not_reduced hm hft hag hs he hsent hcut⟩

/-- The open-log flags of a processed receive on a matched row: not ended, no RST close owed,
no abort pending; `hlast` (not LAST-ACK after the receive with our FIN acknowledged) is the
caller's. -/
theorem canReduce_of_row {x : Rx} (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hact : x.d.action = .process)
    (hlast : lastAck inc.agreed (inc.proto ++ [Event.received x]) = true →
      ourFinAcked inc.agreed (inc.proto ++ [Event.received x]) = false) :
    let p := inc.proto ++ [Event.received x]
    ended p = false ∧ awaitingRstClose p = false ∧ pendingAbort inc.agreed p = false ∧
      (lastAck inc.agreed p = true → ourFinAcked inc.agreed p = false) := by
  refine ⟨?_, ?_, TcpLayerTopHandshakePreEstRxTrace.pendingAbort_snoc_rx _ _ _, hlast⟩
  · rw [TcpLayerTopHandshakePreEstRxTrace.ended_snoc_rx, hm.not_ended]; simp [hact]
  · rw [TcpLayerTopHandshakePreEstRxTrace.awaitingRstClose_snoc_rx, hact]; rfl

/-- LAST-ACK is not reached by a receive while our FIN is unsent (`fin_sent_iff`). -/
theorem lastAck_of_fin_unsent {x : Rx} (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hft : HasFourTuple row.state)
    (hfin : row.send.fin = .None ∨ row.send.fin = .Queued) :
    lastAck inc.agreed (inc.proto ++ [Event.received x]) = false := by
  have hof : ourFinSeq (inc.proto ++ [Event.received x]) = none := by
    rw [TcpLayerTopCloseArriveRfc.ourFinSeq_snoc_received]
    exact (hm.fin_sent_iff hft).2 hfin
  simp [lastAck, hof]

end Row

/-! ## An advancing ACK that cuts -/

section Adv

/-- **`AdvReactionOk` of an advancing ACK with `emitCwndRed = decide (eceCut c sg)`**: from the
same record without the cut (`initial`, whose congestion record is the cut's) and, on a cut,
the open-log flags and the cut's facts (`eceCut_facts`, `canReduce_of_row`):
`adv_reaction_initial_ecn_cut`. -/
theorem adv_reaction_ece_cut {cookie : Bool} {M : Type} {lcfg : LocalConfig} {net : Network}
    {a : Agreed} {tr : List (Entry M)} {x : Rx} {m : RecvMore}
    {optRtt optUrg : Option Nat} {cv : CongestionVars}
    {B E : Type} {c : conn.Conn B E} {sg : arrive.Seg}
    (initial : AdvReactionOk lcfg net a tr x m optRtt optUrg (some cv) false cookie)
    (hcutOk : eceCut c sg →
      (let p := proj tr ++ [Event.received x]
       ended p = false ∧ awaitingRstClose p = false ∧ pendingAbort a p = false ∧
         (lastAck a p = true → ourFinAcked a p = false)) ∧
      x.seg.header.flags.ece = true ∧ ecnMayMark (proj tr) = true ∧
      reducedThisWindow a tr = false) :
    AdvReactionOk lcfg net a tr x m optRtt optUrg (some cv) (decide (eceCut c sg)) cookie := by
  by_cases hc : eceCut c sg
  · rw [decide_eq_true hc]
    obtain ⟨canReduce, ece, mayMark, firstCut⟩ := hcutOk hc
    exact TcpLayerTopDataGeneralGoReactInputs.adv_reaction_initial_ecn_cut initial canReduce ece
      mayMark firstCut
  · rw [decide_eq_false hc]
    exact initial

end Adv

/-! ## A same-ACK cut -/

section SameAck

/-- **The `ReactionStep` of a same-ACK ECN-Echo cut, strict or at one SMSS**: after the receive
of a processed ECN-Echo arrival that leaves SND.UNA (and its optional urgent report), the
record `.congestion x.t c` keeps cwnd at most the last record's (`hle`: the strict cut and the
cut at one SMSS, where cwnd stays and ssthresh drops) and ssthresh at most it (`hss`), and the
`cwndReduced` after it is justified by the receive itself (`CwndReducedOk`'s last clause: a
processed ECN-Echo on a connection that may mark, `hmay`, in a window not yet reduced, `hred`).
The record's step is `congestionStepOk_same_ack`'s (`hthird` on a third duplicate ACK outside
recovery); the open-log flags after the receive are `hopen`. -/
theorem same_ack_ece_cut_step (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    {a : Agreed} {reopened : Bool} {trB : List (Entry Msg)} {x : Rx} {m : RecvMore}
    {optUrg : Option Nat} {pc c : CongestionVars} {reduced : Bool}
    (htime : ∀ y ∈ trB, y.time ≤ x.t)
    (hak : (sndState a (proj trB ++ [.received x])).una = (sndState a (proj trB)).una)
    (hflt : (sndState a (proj trB)).iss.isSome = true →
      ((sndState a (proj trB)).nxt - (sndState a (proj trB)).una).toNat ≤ 2147483648)
    (hpc : congestionNow trB = some pc)
    (hle : c.cwnd ≤ pc.cwnd) (hss : c.ssthresh ≤ pc.ssthresh) (hsmss_prev : c.smss ≤ pc.smss)
    (hthird : isDuplicateAck a (proj trB) x = true → entersFastRecovery a trB x = true →
      dupAcks a (trB ++ [Entry.received x m]) = 3 → inRecovery a trB = false →
      (lossEpisode a trB).1 = none →
      c.ssthresh ≤ lossThresholdFor (cubicOn trB) (flightSize a (proj trB) - limitedSent a trB)
          c.smss ∧
        c.cwnd ≤ c.ssthresh + 3 * c.smss)
    (hsmss :
      let tr := trB ++ Entry.received x m ::
        optEntry optUrg (fun n => Entry.report x.t (.urgent n))
      c.smss ≤ smssCap (TcpProtoSpec.HostCalls.tcpLocalConfigOf rb deviceMtu key) net a tr)
    (hopen : reduced = true →
      let tr := trB ++ Entry.received x m ::
        optEntry optUrg (fun n => Entry.report x.t (.urgent n))
      ended (proj tr) = false ∧ awaitingRstClose (proj tr) = false ∧
      pendingAbort a (proj tr) = false ∧
      (lastAck a (proj tr) = true → ourFinAcked a (proj tr) = false) ∧
      timeWait a (proj tr) = false)
    (hact : x.d.action = .process) (hece : x.seg.header.flags.ece = true)
    (hmay : ecnMayMark (proj trB) = true) (hred : reducedThisWindow a trB = false) :
    ReactionStep deviceMtu rb key net a reopened
      (trB ++ Entry.received x m :: optEntry optUrg (fun n => Entry.report x.t (.urgent n)))
      (Entry.congestion x.t c :: optCwnd reduced x.t) := by
  have hnew : acksNew a (proj trB) x = false := by
    unfold acksNew; rw [hak, TcpProtoSpec.SendStream.lt32_self]
  have hstep := TcpLayerTopDataGeneralGoReactCong.congestionStepOk_same_ack (a := a) (trB := trB)
    (x := x) (m := m) (optUrg := optUrg) (c := c) hpc hnew hss (Or.inl hle) hthird
  intro offer handed cookie
  refine TcpLayerTopDataGeneralGoReactCong.same_ack_congestion_step rb key net htime hak hflt
    hstep hsmss (fun pc' hpc' => ?_) (fun pc' hpc' => ?_) ?_
  · rw [hpc] at hpc'
    obtain rfl := Option.some.inj hpc'
    exact hsmss_prev
  · rw [hpc] at hpc'
    obtain rfl := Option.some.inj hpc'
    omega
  · intro hr
    have hflags := hopen hr
    dsimp only at hflags ⊢
    obtain ⟨h1, h2, h3, h4, h5⟩ := hflags
    have hassoc : (trB ++ Entry.received x m ::
        optEntry optUrg (fun n => Entry.report (Message := Msg) x.t (.urgent n))) ++
          [Entry.congestion x.t c] =
        trB ++ (Entry.received x m ::
          (optEntry optUrg (fun n => Entry.report (Message := Msg) x.t (.urgent n)) ++
            [Entry.congestion x.t c])) := by
      simp
    refine ⟨h1, h2, h3, h4, Or.inl h5, trB.length, ?_, ?_,
      Or.inr (Or.inr (Or.inr ⟨x, m, ?_, hact, hece, ?_, ?_⟩))⟩
    · rw [hassoc]; simp
    · intro k hk hk2 t' heq
      rw [hassoc] at heq
      obtain ⟨d, rfl⟩ : ∃ d, k = trB.length + 1 + d := ⟨k - trB.length - 1, by omega⟩
      rw [List.getElem?_append_right (by omega),
        show trB.length + 1 + d - trB.length = d + 1 by omega, List.getElem?_cons_succ] at heq
      have hmem := List.mem_of_getElem? heq
      cases optUrg <;> simp at hmem
    · rw [hassoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero]
    · rw [hassoc, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
      exact hmay
    · rw [hassoc, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
      exact hred

variable {B E : Type}

/-- A step that moves `reduced_until` records a congestion entry (`quietReaction`). -/
theorem quietReaction_of_ru_ne {c c' : conn.Conn B E} {t : Nat} {r : Bool}
    (h : c'.ecn.reduced_until ≠ c.ecn.reduced_until) :
    quietReaction c c' t r =
      Entry.congestion t
        ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩ ::
        optCwnd r t := by
  unfold quietReaction
  split
  · next h' => exact absurd h'.2.2 h
  · rfl

/-- **The `ReactionStep` of a same-ACK cut's quiet reaction** (`quietReaction c c' t reduced`,
the reaction `established_same_quiet` and the CLOSING / LAST-ACK class D emit): the cut moves
`reduced_until` (`hru`), so the reaction is the processed row's congestion record and the
optional `cwndReduced`; the record keeps cwnd at most the old row's (`hle`: strict or at one
SMSS), ssthresh at most it (`hss`) and the SMSS (`hmss`), the old row's congestion state being
the last record (`hpc`, `cong_sync`): `same_ack_ece_cut_step`. -/
theorem same_ack_quiet_cut_step (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    {a : Agreed} {reopened : Bool} {trB : List (Entry Msg)} {x : Rx} {m : RecvMore}
    {optUrg : Option Nat} {c c' : conn.Conn B E} {reduced : Bool}
    (htime : ∀ y ∈ trB, y.time ≤ x.t)
    (hak : (sndState a (proj trB ++ [.received x])).una = (sndState a (proj trB)).una)
    (hflt : (sndState a (proj trB)).iss.isSome = true →
      ((sndState a (proj trB)).nxt - (sndState a (proj trB)).una).toNat ≤ 2147483648)
    (hru : c'.ecn.reduced_until ≠ c.ecn.reduced_until)
    (hpc : congestionNow trB =
      some ⟨c.congestion.cwnd.val, c.congestion.ssthresh.val, c.congestion.mss.val⟩)
    (hle : c'.congestion.cwnd.val ≤ c.congestion.cwnd.val)
    (hss : c'.congestion.ssthresh.val ≤ c.congestion.ssthresh.val)
    (hmss : c'.congestion.mss.val ≤ c.congestion.mss.val)
    (hthird : isDuplicateAck a (proj trB) x = true → entersFastRecovery a trB x = true →
      dupAcks a (trB ++ [Entry.received x m]) = 3 → inRecovery a trB = false →
      (lossEpisode a trB).1 = none →
      c'.congestion.ssthresh.val ≤ lossThresholdFor (cubicOn trB)
          (flightSize a (proj trB) - limitedSent a trB) c'.congestion.mss.val ∧
        c'.congestion.cwnd.val ≤ c'.congestion.ssthresh.val + 3 * c'.congestion.mss.val)
    (hsmss :
      let tr := trB ++ Entry.received x m ::
        optEntry optUrg (fun n => Entry.report x.t (.urgent n))
      c'.congestion.mss.val ≤ smssCap (TcpProtoSpec.HostCalls.tcpLocalConfigOf rb deviceMtu key) net a tr)
    (hopen : reduced = true →
      let tr := trB ++ Entry.received x m ::
        optEntry optUrg (fun n => Entry.report x.t (.urgent n))
      ended (proj tr) = false ∧ awaitingRstClose (proj tr) = false ∧
      pendingAbort a (proj tr) = false ∧
      (lastAck a (proj tr) = true → ourFinAcked a (proj tr) = false) ∧
      timeWait a (proj tr) = false)
    (hact : x.d.action = .process) (hece : x.seg.header.flags.ece = true)
    (hmay : ecnMayMark (proj trB) = true) (hred : reducedThisWindow a trB = false) :
    ReactionStep deviceMtu rb key net a reopened
      (trB ++ Entry.received x m :: optEntry optUrg (fun n => Entry.report x.t (.urgent n)))
      (quietReaction c c' x.t reduced) := by
  rw [quietReaction_of_ru_ne hru]
  exact same_ack_ece_cut_step rb key net htime hak hflt hpc hle hss hmss hthird hsmss hopen hact
    hece hmay hred

/-- **The cut arm of `same_ack_ecn_sync_open`'s `hcase`**: a cut moves `reduced_until`
(`hru`), so its quiet reaction with `cwndReduced` is the congestion record then `cwndReduced`,
and the receive is a congestion signal (`ece_cut_signal`: a processed ECN-Echo on a connection
that may mark). `hcwr` and `hru_le` are the run's: CWR owed and `reduced_until` at most SND.MAX. -/
theorem quietReaction_cut_case {c c' : conn.Conn B E} {sg : arrive.Seg} {a : Agreed}
    {tr : List (Entry Msg)} {x : Rx} {m : RecvMore} {t : Nat}
    (hflags : x.seg.header.flags = Flags.ofNat sg.flags.val)
    (hact : x.d.action = .process) (hcut : eceCut c sg)
    (hmay : ecnMayMark (proj tr) = true)
    (hru : c'.ecn.reduced_until ≠ c.ecn.reduced_until)
    (hcwr : c'.ecn.cwr_owed = true) (hru_le : c'.ecn.reduced_until.val ≤ c.send.max.val) :
    ∃ rs0 t', quietReaction c c' t true = rs0 ++ [.wire (.cwndReduced t')] ∧
      c'.ecn.cwr_owed = true ∧ c'.ecn.reduced_until.val ≤ c.send.max.val ∧
      congestionSignal a (tr ++ Entry.received x m :: rs0) = true := by
  refine ⟨[Entry.congestion t
      ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩], t, ?_, hcwr,
    hru_le, ?_⟩
  · rw [quietReaction_of_ru_ne hru]; rfl
  · exact TcpLayerTopDataGeneralGoAdvEcn.ece_cut_signal hflags hact
      (fun e he => by
        rw [List.mem_singleton] at he
        exact Or.inr (Or.inr ⟨_, _, he⟩)) hcut hmay

end SameAck

end TcpLayerTopEceCutReaction
