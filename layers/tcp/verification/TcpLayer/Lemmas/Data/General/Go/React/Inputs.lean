import TcpLayer.Lemmas.Data.General.Go.Adv.Cong
import TcpLayer.Lemmas.Data.General.Go.Ack.Inputs
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.RouteFree
/-! # The receive reactions for the Go inputs (`TcpLayerTopDataGeneralGoReactInputs`)

`TcpLayerTopDataGeneralGoAdvReact.goStep_adv` (ESTABLISHED),
`TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs` (CLOSING, LAST-ACK) and
`TcpLayerTopHandshakeSynRecvGoStep.SynRecvGoInputs` (SYN-RECEIVED) all name two
kinds of input that this module produces for the ordinary data arrival (no
retained FIN).

**The old log's ACK deadlines** (`hfresh` in `goStep_adv`; the third conjunct
of `CloseGoInputs`; the "ACK deadlines of the old log" conjunct of
`SynRecvGoInputs`) are in `TcpLayerTopDataGeneralGoAckInputs`
(`old_ack_deadlines`).

**The receive reactions with their RFC justifications** (`optRtt`, `optCong`,
`emitCwndRed`, `AdvReactionOk`, the further reactions `rs` with `Reaction`,
their times and `ReactionStep`).

* `no_further_reactions`: the arrival adds no reaction after its own
  (`rs = []`): `Reaction`, the reaction times, no RTT entry among them, and
  `ReactionStep` (`reactionStep_nil`).
* `adv_reaction_ok_open_all`: `AdvReactionOk` for every queue and urgent
  report (`goStep_adv`'s `hreact` shape) for the advancing ACK outside fast
  recovery: the congestion record `congestion.open_ack` leaves (RFC 5681
  section 3.1), no window cut (`emitCwndRed = false`), through
  `TcpLayerTopDataGeneralGoAdvCong.adv_reaction_ok_open`.
* `go_react_inputs_open`: both kinds together, in the order the three users
  name them.

How the users take them:
* `goStep_adv`: `hfresh := old_ack_deadlines ...`; `hreact :=
  adv_reaction_ok_open_all ...` with `optCong := some ⟨nw.cwnd.val,
  nw.ssthresh.val, nw.mss.val⟩` and `emitCwndRed := false`; `rs := []`, `hrs`,
  `hrs_rtt` and `hstep` from `no_further_reactions`.
* `CloseGoInputs`: the existential's `optCong`, `emitCwndRed` and `rs` are the
  same choices; its deadline, `AdvReactionOk` (at `q = []`, `optUrg = none`),
  `Reaction` and `ReactionStep` conjuncts are the four parts of
  `go_react_inputs_open`.
* `SynRecvGoInputs`: the same, at the decision's queue and urgent report.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataProcBurst (optEntry optCwnd ReceiveRttWitness)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoReactInputs

open TcpLayerTopDataGeneralGo
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep reactionStep_nil)
open TcpLayerTopDataGeneralGoAckInputs (old_ack_deadlines)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk)
open TcpLayerTopDataGeneralGoAdvCong (OpenAck headEs AdvReactionRest adv_reaction_ok_open)

/-! ## SMSS within the cap after the received entry -/

section Cap

/-- An RTT entry keeps the sender's segment size cap: it is not an event, a
user call or a receive. -/
theorem smssCap_snoc_rtt {M : Type} (lcfg : LocalConfig) (net : Network)
    (a : Agreed) (tr : List (Entry M)) (t n : Nat) :
    smssCap lcfg net a (tr ++ [.rtt t n]) = smssCap lcfg net a tr := by
  have hproj : proj (tr ++ [.rtt t n]) = proj tr := by
    simp [proj, List.filterMap_append, Entry.event?]
  have hlast {α : Type} (f : UserCall → Option α) :
      lastCall (tr ++ [.rtt t n]) f = lastCall tr f := by
    simp [lastCall, List.reverse_append]
  have hroutes : returnRoutes (tr ++ [.rtt t n]) = returnRoutes tr := by
    simp [returnRoutes, List.filterMap_append]
  simp only [smssCap, hproj, routeOptionFloor, userRoute, hlast, hroutes]

/-- The receive's own RTT sample and urgent report keep the cap. -/
theorem smssCap_append_headEs {M : Type} (lcfg : LocalConfig) (net : Network)
    (a : Agreed) (tr : List (Entry M)) (t : Nat) (optRtt optUrg : Option Nat) :
    smssCap lcfg net a (tr ++ headEs t optRtt optUrg) = smssCap lcfg net a tr := by
  cases optRtt with
  | none =>
    cases optUrg with
    | none => simp [headEs, optEntry]
    | some n =>
      simp only [headEs, optEntry, List.nil_append]
      exact smssCap_snoc_report lcfg net a tr t (.urgent n)
  | some r =>
    cases optUrg with
    | none =>
      simp only [headEs, optEntry, List.append_nil]
      exact smssCap_snoc_rtt lcfg net a tr t r
    | some n =>
      simp only [headEs, optEntry]
      rw [← List.append_assoc, smssCap_snoc_report, smssCap_snoc_rtt]

/-- **A received segment without SYN and without a return route keeps the
cap** (RFC 5681 section 2, RFC 9293 section 3.7.1 MUST-16): SendMSS and the
Timestamps option in force are fixed by the SYN segments, which this one is
not; the path limit moves only on path-MTU events; and it saves no source
route (RFC 9293 section 3.9.2.1). -/
theorem smssCap_snoc_received {M : Type} (lcfg : LocalConfig) (net : Network)
    (a : Agreed) (tr : List (Entry M)) (x : Rx) (m : RecvMore)
    (hsyn : x.seg.header.flags.syn = false) (hroute : x.arrival.returnRoute = none) :
    smssCap lcfg net a (tr ++ [.received x m]) = smssCap lcfg net a tr := by
  have hproj : proj (tr ++ [.received x m]) = proj tr ++ [.received x] := by
    simp [proj, List.filterMap_append, Entry.event?]
  have hrxs : rxs (proj tr ++ [.received x]) = rxs (proj tr) ++ [x] := by
    simp [rxs, List.filterMap_append, Event.rx?]
  have htxs : txs (proj tr ++ [.received x]) = txs (proj tr) := by
    simp [txs, List.filterMap_append, Event.tx?]
  have hsyn' : x.seg.isSyn = false := by simpa [Segment.isSyn] using hsyn
  have hinit : x.seg.isInitialSyn = false := by simp [Segment.isInitialSyn, hsyn]
  have hsa : x.seg.isSynAck = false := by simp [Segment.isSynAck, hsyn]
  have hps : peerSyn (proj tr ++ [.received x]) = peerSyn (proj tr) := by
    unfold peerSyn
    rw [hrxs, List.find?_append]
    cases (rxs (proj tr)).find? (fun r => r.seg.isSyn && r.d.action == .process) <;> simp [hsyn']
  have hpss : peerSyns (proj tr ++ [.received x]) = peerSyns (proj tr) := by
    unfold peerSyns
    rw [hrxs, TcpProtoSpec.Progress.withPrefix_append, List.find?_append, List.findSome?_append]
    simp [hinit, hsa]
  have hours : ourSyns (proj tr ++ [.received x]) = ourSyns (proj tr) := by
    unfold ourSyns; rw [htxs]
  have hts : tsOkNow a (proj tr ++ [.received x]) = tsOkNow a (proj tr) := by
    unfold tsOkNow handshakeSeen; rw [hps, hpss, hours]
  have hsend : ∀ v, sendMssNow v a (proj tr ++ [.received x]) = sendMssNow v a (proj tr) := by
    intro v; unfold sendMssNow; rw [hps]
  have hpath : ∀ cfg, pathLimit cfg (proj tr ++ [.received x]) = pathLimit cfg (proj tr) := by
    intro cfg
    apply TcpLayerTopRowPath.pathLimit_append_quiet
    intro e he t n
    simp only [List.mem_singleton] at he
    subst he
    refine ⟨?_, ?_⟩ <;> intro h <;> cases h
  have hlast {α : Type} (f : UserCall → Option α) :
      lastCall (tr ++ [.received x m]) f = lastCall tr f := by
    simp [lastCall, List.reverse_append]
  have hroutes : returnRoutes (tr ++ [.received x m]) = returnRoutes tr := by
    simp [returnRoutes, List.filterMap_append, hroute]
  have hfloor : routeOptionFloor net (tr ++ [.received x m]) = routeOptionFloor net tr := by
    simp only [routeOptionFloor, userRoute, hlast, hroutes]
  unfold smssCap
  rw [hproj, hsend, hpath, hts, hfloor]

#print axioms smssCap_snoc_rtt
#print axioms smssCap_append_headEs
#print axioms smssCap_snoc_received

/-- **`hcap` of `adv_reaction_ok_open_all`**: SMSS is within the cap after
the received entry and the receive's own RTT sample and urgent report, for
every queue and urgent report (RFC 5681 section 2: SMSS "is the size of the
largest segment that the sender can transmit"). The old log's cap bounds SMSS
(`TcpLayerTopRowPath.RowPathCong.smss_le_smssCap`, on a log with no source
route), and the arrival, which has no SYN and no return route, and its own
entries leave the cap as it was. -/
theorem hcap_open {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn Bf Rn} {inc : Inc Msg}
    (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    {xOf : List UInt32 → Rx} (m : RecvMore) (optRtt : Option Nat)
    (hm : RowMatchesInc lwB lwE l nm c inc) (hp : TcpLayerTopRowPath.RowPathCong c inc)
    (hroutes : returnRoutes (entries inc.log) = [] ∧ userRoute (entries inc.log) = none)
    (hft : HasFourTuple c.state) (hlive : c.state ≠ .TimeWait) (hss : c.state ≠ .SynSent)
    (hestL : established inc.agreed inc.proto = true) (hnet : network inc.pair = some net)
    (hsyn : ∀ q, (xOf q).seg.header.flags.syn = false)
    (hroute : ∀ q, (xOf q).arrival.returnRoute = none) :
    ∀ q (optUrg : Option Nat), c.congestion.mss.val ≤
      smssCap (tcpLocalConfigOf rb key) net inc.agreed
        (entries inc.log ++ Entry.received (xOf q) m :: headEs (xOf q).t optRtt optUrg) := by
  intro q optUrg
  rw [show entries inc.log ++ Entry.received (xOf q) m :: headEs (xOf q).t optRtt optUrg =
      (entries inc.log ++ [Entry.received (xOf q) m]) ++ headEs (xOf q).t optRtt optUrg by simp,
    smssCap_append_headEs, smssCap_snoc_received _ _ _ _ _ _ (hsyn q) (hroute q)]
  exact TcpLayerTopRowPath.RowPathCong.smss_le_smssCap hm hp hroutes hft hlive hss hestL rb key
    net hnet

#print axioms hcap_open

/-- No connection log of the host carries a source route
(`TcpLayerTopRouteFree.routeFree_of_kept`), for the selected row's last log. -/
theorem routes_of_rel {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {c : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc) :
    returnRoutes (entries inc.log) = [] ∧ userRoute (entries inc.log) = none :=
  TcpLayerTopRouteFree.routeFree_of_kept hrel.kept.below hrel.kept.above hR hmatch0.in_names inc
    (by rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _))

#print axioms routes_of_rel

end Cap

/-! ## The growth budget after a repair (RFC 5681 section 4.3, RFC 6582, RFC 6675) -/

section Repair

open TcpLayerTopDataGeneralGoAdvCong
open TcpLayerTopDataGeneralGoSameAckCong (get_at_arrival get_after_arrival index_split)

/-- The growth budget after a repair over the record `c` itself (the fifth
clause of `AdvReactionOk`) with the exemption of the RFC side
(`TcpLayerTopDataRfcReactTrace.endpointTraceUntimed_snoc_nonWireReact`'s
`hmid_full`, LossRecoveryOk clause 5): a congestion record at or past the
repair's reaction does not lower cwnd. RFC 5681 section 4.3: after the repair
the sender is in congestion avoidance, which grows cwnd by at most SMSS per
round trip. -/
def RecordRepairClause {Message : Type} (a : Agreed) (tr : List (Entry Message))
    (x : Rx) (m : RecvMore) (optRtt optUrg : Option Nat) (c : CongestionVars) : Prop :=
  let tr3 : List (Entry Message) := tr ++ Entry.received x m ::
      (optEntry optRtt (Entry.rtt x.t) ++ optEntry optUrg (fun n => Entry.report x.t (.urgent n)))
  (∀ i j s n x0 m0, i < tr3.length → tr3[i]? = some (.received x0 m0) →
    repairs a (tr3.take i) x0 = true →
    ∀ i', i < i' → i' < j → j < tr3.length → tr3[i']? = some (.sent s n) →
    streamSend a (proj (tr3.take i')) s.seg = true →
    ∀ x' m', tr3[j]? = some (.received x' m') →
    reactionEnd tr3 j = tr3.length →
    (∃ y, occupies s.seg y = true ∧ (∀ k, i' < k → k ≤ j → outstanding (sndState a (proj (tr3.take k))) y = true) ∧
      lt32 y (sndState a (proj (tr3.take (j + 1)))).una = true) →
    (∀ k, i < k → k < tr3.length → ∀ e', tr3[k]? = some e' →
      (match e' with
       | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
       | .congestion _ c' =>
           reactionEnd tr3 i ≤ k →
           ∀ pc', congestionNow (tr3.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
       | _ => True)) →
    (((List.range (tr3.length + 1)).filter (fun k => decide (i' < k ∧ k ≤ tr3.length))).map fun k =>
      match (tr3 ++ [Entry.congestion x.t c])[k]?,
        congestionNow ((tr3 ++ [Entry.congestion x.t c]).take k) with
      | some (Entry.congestion _ c0), some pc =>
        if cubicOn ((tr3 ++ [Entry.congestion x.t c]).take k) = false then c0.cwnd - pc.cwnd else 0
      | _, _ => 0).sum ≤ maxSmssInRange (tr3 ++ [Entry.congestion x.t c]) i' tr3.length)

/-- `rowRepairHistory` for one segment across an advancing ACK outside fast
recovery, for a send of the old log after a repair of the old log, occupying a
position `y` outstanding before the ACK: the growth sum over the new log (the
receive, its RTT sample and urgent report, and the congestion record of the
state `nw` that `congestion.open_ack` leaves) is zero at or past the new
`round_end`, and at most the largest SMSS recorded since the send before it.
After the repair ssthresh is at most cwnd, so either `round_end` is kept and
cwnd with it, or `round_end` moved to SND.MAX past SND.UNA, where the old sum
was zero, and the record grows cwnd by at most SMSS. -/
theorem repair_old_open {Bf Rn : Type} (c : conn.Conn Bf Rn) (inc : Inc Msg)
    (nw : congestion.Congestion) (x : Rx) (m : RecvMore) (t : Nat) (optRtt optUrg : Option Nat)
    (pc : CongestionVars) (hpc : congestionNow (entries inc.log) = some pc)
    (hpcw : pc.cwnd = c.congestion.cwnd.val)
    (hcub : cubicOn (entries inc.log) = false)
    (hopen : AdvShape c.congestion nw c.send.una.val c.send.max.val)
    (rep : rowRepairHistory c inc) (hnotw : c.state ≠ .TimeWait)
    {ir : Nat} {x0 : Rx} {m0 : RecvMore}
    (hir : ir < (entries inc.log).length)
    (hgetr : (entries inc.log)[ir]? = some (.received x0 m0))
    (hrep : repairs inc.agreed ((entries inc.log).take ir) x0 = true)
    (hprem : ∀ k, ir < k → k < (entries inc.log).length → ∀ e', (entries inc.log)[k]? = some e' →
      (match e' with
       | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
       | .congestion _ c' =>
           reactionEnd (entries inc.log) ir ≤ k →
           ∀ pc', congestionNow ((entries inc.log).take k) = some pc' → pc'.cwnd ≤ c'.cwnd
       | _ => True))
    {i : Nat} {s : Tx} {n : SendMore} {y : Nat} (hii : ir < i)
    (hi : i < (entries inc.log).length) (hget : (entries inc.log)[i]? = some (.sent s n))
    (hss : streamSend inc.agreed (proj ((entries inc.log).take i)) s.seg = true)
    (hy1 : c.send.una.val ≤ y) (hy2 : y < c.send.max.val)
    (hocc : occupies s.seg (UInt32.ofNat y) = true)
    (hstay : ∀ k, i < k → k ≤ (entries inc.log).length →
      outstanding (sndState inc.agreed (proj ((entries inc.log).take k))) (UInt32.ofNat y) = true) :
    let tr4 := (entries inc.log ++ Entry.received x m :: headEs t optRtt optUrg) ++
      [Entry.congestion t ⟨nw.cwnd.val, nw.ssthresh.val, nw.mss.val⟩]
    let gSum := (((List.range tr4.length).filter (fun k => i < k ∧ k ≤ tr4.length - 1)).map
      fun k => match tr4[k]?, congestionNow (tr4.take k) with
        | some (.congestion _ c), some pc =>
          if cubicOn (tr4.take k) = false then c.cwnd - pc.cwnd else 0
        | _, _ => 0).sum
    (nw.round_end.val ≤ y → gSum = 0) ∧
      (y < nw.round_end.val → gSum ≤ maxSmssInRange tr4 i (tr4.length - 1)) := by
  dsimp only
  unfold rowRepairHistory at rep
  dsimp only at rep
  set cv : CongestionVars := ⟨nw.cwnd.val, nw.ssthresh.val, nw.mss.val⟩ with hcv
  set tr := entries inc.log with htr
  set hs : List (Entry Msg) := headEs t optRtt optUrg with hhs
  obtain ⟨hssOld, hsum⟩ := rep ir x0 m0 hir hgetr hrep hprem
  have hssC := hssOld hnotw
  have old := hsum i s n hii hi hget hss y hy1 hy2 hocc hstay
  obtain ⟨hms', -, hgrow, hround⟩ := hopen
  have hlen0 : (tr ++ Entry.received x m :: hs).length = tr.length + 1 + hs.length := by
    simp only [List.length_append, List.length_cons]; omega
  have hnow0 : congestionNow (tr ++ Entry.received x m :: hs) = some pc := by
    rw [hhs, congestionNow_head]; exact hpc
  have hcub0 : cubicOn (tr ++ Entry.received x m :: hs) = cubicOn tr := by
    dsimp only [cubicOn, Settings.read]
    rw [lastCall_append_noUser]
    intro e he t' c0 h
    subst h
    rcases List.mem_cons.mp he with h | h
    · cases h
    · rcases (headEs_quiet3 (M := Msg) t optRtt optUrg _ h).1 with
        ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  refine avoid_tail tr.length (tr ++ Entry.received x m :: hs).length _ i y
    c.congestion.round_end.val nw.round_end.val _ _ _ _ (by simp; omega) hi
    (by rw [hlen0]; omega) (fun k hk => ?_) (fun k hk1 hk2 => ?_) old
    (maxSmss_append_le tr (Entry.received x m :: hs ++ [Entry.congestion t cv]) i |>.trans
      (by rw [List.append_assoc])) ?_
  · rw [List.append_assoc, List.getElem?_append_left hk,
      List.take_append_of_le_length (Nat.le_of_lt hk)]
    rfl
  · rw [List.getElem?_append_left hk2]
    rcases index_split hk1 with rfl | ⟨j, rfl⟩
    · rw [get_at_arrival]
    · rw [get_after_arrival]
      rw [hlen0] at hk2
      have hj : j < hs.length := by omega
      obtain ⟨e, he⟩ : ∃ e, hs[j]? = some e := ⟨hs[j], List.getElem?_eq_getElem hj⟩
      rw [he]
      rcases (headEs_quiet3 (M := Msg) t optRtt optUrg _ (List.mem_of_getElem? he)).1 with
        ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, h⟩
      · rfl
      · rfl
      · exact absurd h ((headEs_quiet3 (M := Msg) t optRtt optUrg _
          (List.mem_of_getElem? he)).2 _ _)
  · have hgetL : ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv])[
        (tr ++ Entry.received x m :: hs).length]? = some (Entry.congestion t cv) := by
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    have htakeL : ((tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv]).take
        (tr ++ Entry.received x m :: hs).length = tr ++ Entry.received x m :: hs :=
      List.take_left' rfl
    simp only [hgetL, htakeL, hnow0, hcub0]
    rcases hround with ⟨hre, hca⟩ | ⟨hre, hcw⟩ | ⟨hre, hre0⟩
    · left
      refine ⟨congrArg UScalar.val hre, ?_⟩
      split_ifs
      rw [hpcw, show cv.cwnd = nw.cwnd.val from rfl]
      exact Nat.sub_eq_zero_of_le (hca hssC)
    · refine Or.inr (Or.inr ⟨by rw [hre]; exact hy2, ?_⟩)
      split_ifs
      rw [hpcw, show cv.cwnd = nw.cwnd.val from rfl]
      exact Nat.sub_eq_zero_of_le hcw
    · refine Or.inr (Or.inl ?_)
      refine ⟨by omega, by rw [hre]; exact hy2, ?_⟩
      refine Nat.le_trans ?_ (smss_le_maxSmss_last _ t cv i (by rw [hlen0]; omega))
      split_ifs
      show nw.cwnd.val - pc.cwnd ≤ nw.mss.val
      rw [hpcw, hms']; omega

#print axioms repair_old_open

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **The growth budget after a repair over the record itself** (the fifth
clause of `AdvReactionOk`, with the RFC side's exemption): for a segment sent
after a repair, with no loss, timeout or cwnd cut after the repair's reaction
since, which the advancing ACK newly acknowledges, the cwnd growth recorded
since its send, the new record's included, is at most the largest SMSS
recorded since (RFC 5681 section 4.3). The only receive whose reaction burst
ends at the new record is this ACK, so the send and the repair are the old
log's, and `repair_old_open` bounds the sum from the row's
`rowRepairHistory`. -/
theorem record_repair_open {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {optRtt optUrg : Option Nat} {nw : congestion.Congestion}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true) (hnotw : c.state ≠ .TimeWait)
    (hcub : cubicOn (entries inc.log) = false)
    (hopen : AdvShape c.congestion nw c.send.una.val c.send.max.val)
    (hU : (sndState inc.agreed inc.proto).una = UInt32.ofNat c.send.una.val)
    (hN : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat c.send.max.val)
    (hle : c.send.una.val ≤ c.send.max.val)
    (hspan : c.send.max.val - c.send.una.val < 4294967296) :
    RecordRepairClause inc.agreed (entries inc.log) x m optRtt optUrg
      ⟨nw.cwnd.val, nw.ssthresh.val, nw.mss.val⟩ := by
  unfold RecordRepairClause
  set cv : CongestionVars := ⟨nw.cwnd.val, nw.ssthresh.val, nw.mss.val⟩ with hcv
  intro tr3 i j s n x0 m0 hi hgi hrep i' hii' hi'j hj hgi' hss x' m' hgj hre hy hprem
  set tr := entries inc.log with htr
  have htr3 : tr3 = tr ++ Entry.received x m :: headEs x.t optRtt optUrg := rfl
  -- the receive whose burst ends at the record is this ACK
  have hjL : j = tr.length := by
    rcases Nat.lt_trichotomy j tr.length with h | h | h
    · have := reactionEnd_le_last tr (headEs x.t optRtt optUrg) x m j h
      rw [← htr3, hre] at this
      rw [htr3, List.length_append, List.length_cons] at this
      omega
    · exact h
    · exfalso
      rw [htr3] at hgj
      obtain ⟨k, rfl⟩ : ∃ k, j = tr.length + 1 + k := ⟨j - tr.length - 1, by omega⟩
      rw [get_after_arrival] at hgj
      rcases (headEs_quiet3 (M := Msg) x.t optRtt optUrg _ (List.mem_of_getElem? hgj)).1 with
        ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  subst hjL
  have hi'L : i' < tr.length := hi'j
  have hiL : i < tr.length := by omega
  have htakeJ : tr3.take tr.length = tr := by rw [htr3]; exact List.take_left' rfl
  have hget' : tr[i']? = some (.sent s n) := by
    rw [htr3, List.getElem?_append_left hi'L] at hgi'; exact hgi'
  have hgetr : tr[i]? = some (.received x0 m0) := by
    rw [htr3, List.getElem?_append_left hiL] at hgi; exact hgi
  have hrep' : repairs inc.agreed (tr.take i) x0 = true := by
    rw [htr3, List.take_append_of_le_length (Nat.le_of_lt hiL)] at hrep; exact hrep
  have hss' : streamSend inc.agreed (proj (tr.take i')) s.seg = true := by
    rw [htr3, List.take_append_of_le_length (Nat.le_of_lt hi'L)] at hss; exact hss
  have hprem' : ∀ k, i < k → k < tr.length → ∀ e', tr[k]? = some e' →
      (match e' with
       | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
       | .congestion _ c' =>
           reactionEnd tr i ≤ k →
           ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
       | _ => True) := by
    intro k hk1 hk2 e' he
    have h := hprem k hk1 (by rw [htr3, List.length_append]; simp; omega) e'
      (by rw [htr3, List.getElem?_append_left hk2]; exact he)
    cases e' <;> try exact h
    intro hre' pc' hpc'
    exact h (by rw [htr3, repairHist_reactionEnd_append _ _ _ (by omega)]; exact hre') pc'
      (by rw [htr3, List.take_append_of_le_length (by omega)]; exact hpc')
  obtain ⟨y, hocc, hstay3, -⟩ := hy
  have hstay : ∀ k, i' < k → k ≤ tr.length →
      outstanding (sndState inc.agreed (proj (tr.take k))) y = true := fun k hk1 hk2 => by
    have h := hstay3 k hk1 hk2
    rwa [htr3, List.take_append_of_le_length hk2] at h
  have hout := hstay tr.length hi'L (Nat.le_refl _)
  rw [List.take_of_length_le (Nat.le_refl _)] at hout
  obtain ⟨yN, h1, h2, rfl⟩ := TcpLayerTopDataGeneralGoAckSeq.outstanding_nat _ _ _ y hU hN hle
    hspan hout
  obtain ⟨⟨pc, hpc, hpcw, -, -⟩, -, -, -, -, -, -, -, -, -, -, -, -, rep⟩ :=
    hm.cong_sync hft hestL
  have hA := repair_old_open c inc nw x m x.t optRtt optUrg pc hpc hpcw hcub hopen rep hnotw hiL
    hgetr hrep' hprem' hii' hi'L hget' hss' h1 h2 hocc hstay
  dsimp only at hA
  have hS := le_of_round_cases hA
  rw [List.length_append, List.length_singleton, Nat.add_sub_cancel] at hS
  rw [htr3]
  refine Nat.le_trans (sum_map_le _ _ _ fun k _ => ?_) hS
  generalize congestionNow (((tr ++ Entry.received x m :: headEs x.t optRtt optUrg) ++
    [Entry.congestion x.t cv]).take k) = q
  generalize ((tr ++ Entry.received x m :: headEs x.t optRtt optUrg) ++
    [Entry.congestion x.t cv])[k]? = o
  rcases o with _ | e
  · exact Nat.le_refl _
  · cases e <;> try exact Nat.le_refl _
    rcases q with _ | pc <;> exact Nat.le_refl _

#print axioms record_repair_open

/-- **`AdvReactionRest` for the advancing ACK outside fast recovery** from its
RTT-witness and once-sent conjuncts: the growth budget after a
repair (its second conjunct) is `record_repair_open`. -/
theorem adv_reaction_rest_open {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {optRtt optUrg : Option Nat} {nw : congestion.Congestion}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true) (hnotw : c.state ≠ .TimeWait)
    (hcub : cubicOn (entries inc.log) = false)
    (hopen : OpenAck c.congestion nw c.send.una.val c.send.max.val)
    (hU : (sndState inc.agreed inc.proto).una = UInt32.ofNat c.send.una.val)
    (hN : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat c.send.max.val)
    (hle : c.send.una.val ≤ c.send.max.val)
    (hspan : c.send.max.val - c.send.una.val < 4294967296)
    (hrtt : ∀ r, optRtt = some r → ReceiveRttWitness inc.agreed (entries inc.log) x r)
    (honce : ∀ i s n, i < (entries inc.log).length → (entries inc.log)[i]? = some (.sent s n) →
      streamSend inc.agreed (proj ((entries inc.log).take i)) s.seg = true →
      sentOnce inc.agreed (entries inc.log) i s →
      (∃ y, occupies s.seg y = true ∧ outstanding (sndState inc.agreed (proj (entries inc.log))) y = true ∧
        lt32 y (sndState inc.agreed (proj (entries inc.log) ++ [Event.received x])).una = true) →
      RttSamplingPossible inc.agreed (entries inc.log ++ [.received x m]) i (entries inc.log).length →
      (∃ k t r, i < k ∧ k < (entries inc.log).length ∧ (entries inc.log)[k]? = some (.rtt t r)) ∨
        ∃ r, optRtt = some r) :
    AdvReactionRest inc.agreed (entries inc.log) x m optRtt optUrg
      ⟨nw.cwnd.val, nw.ssthresh.val, nw.mss.val⟩ := by
  exact ⟨hrtt,
    record_repair_open (optRtt := optRtt) (optUrg := optUrg) hm hft hestL hnotw hcub hopen.toShape hU hN hle
      hspan, honce⟩

#print axioms adv_reaction_rest_open


end Repair

/-! ## The receive reactions -/

section Reactions

/-- **No further reaction** after the receive's own: `rs = []` is a list of
reactions at the call's clock, none an RTT sample, and its `ReactionStep`
holds after any log. -/
theorem no_further_reactions (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (a : Agreed) (reopened : Bool) (tr : List (Entry Msg)) (t : Nat) :
    (∀ e ∈ ([] : List (Entry Msg)), Reaction e ∧ e.time = t) ∧
    (∀ e ∈ ([] : List (Entry Msg)), e.isRtt = false) ∧
    ReactionStep rb key net a reopened tr [] :=
  ⟨fun _ he => (nomatch he), fun _ he => (nomatch he), reactionStep_nil rb key net a reopened tr⟩

#print axioms no_further_reactions

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- An advancing ACK at ISS sees a sent but still unacknowledged SYN
in the old log. -/
theorem not_established_of_initial_adv_ack
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn B E} {inc : Inc Msg}
    {ack : U64}
    (matched : RowMatchesInc lwB lwE l nm row inc) (four : HasFourTuple row.state)
    (initial : row.send.una = row.send.iss)
    (advances : row.send.una.val < ack.val) (within : ack.val ≤ row.send.max.val) :
    established inc.agreed inc.proto = false := by
  have sent : row.send.iss.val < row.send.max.val := by
    rw [← initial]
    exact advances.trans_le within
  have synAcked := (matched.snd_sync four sent).2.2.2.1
  unfold established
  rw [synAcked, initial]
  simp

/-- An unestablished log with no pending endpoint obligations has no
`lossDetected` entry. The first loss would require a congestion record in the
old log. -/
theorem noLoss_before_establishment
    {lcfg : LocalConfig} {p : RtoProfile} {net : Network} {cfg : EndpointConfig}
    {a : Agreed} {tr : List (Entry Msg)} {reopened : Bool}
    (records : CongestionRecordsOk lcfg p net a tr)
    (unestablished : established a (proj tr) = false)
    (pending : NoPendingEndpointObligations cfg a tr reopened) :
    ∀ e ∈ tr, ∀ t y, e ≠ Entry.lossDetected t y := by
  classical
  intro e member t y equal
  subst e
  obtain ⟨j, atLoss⟩ := List.mem_iff_getElem?.mp member
  have existsLoss : ∃ i : Nat, ∃ (time : Nat) (position : UInt32),
      tr[i]? = some (Entry.lossDetected time position) := ⟨j, t, y, atLoss⟩
  let i := Nat.find existsLoss
  obtain ⟨time, position, firstLoss⟩ := Nat.find_spec existsLoss
  have noEarlier : ∀ entry ∈ tr.take i, ∀ time position,
      entry ≠ Entry.lossDetected time position := by
    intro entry inPrefix time position equal
    subst entry
    obtain ⟨k, atIndex⟩ := List.mem_iff_getElem?.mp inPrefix
    have earlier : k < i := by
      have bound := (List.getElem?_eq_some_iff.mp atIndex).1
      rw [List.length_take] at bound
      omega
    rw [List.getElem?_take_of_lt earlier] at atIndex
    exact Nat.find_min existsLoss earlier ⟨time, position, atIndex⟩
  have noEpisode : (lossEpisode a (tr.take i)).1 = none :=
    lossEpisode_none_append a [] (tr.take i) rfl noEarlier
  obtain ⟨k, _, _, _, _, atRecord, _⟩ :=
    pending.2.2.2.2.2.2.1 i time position firstLoss noEpisode
  have noRecord := TcpLayerTopHandshakeTickTrace.congestionNow_none_of_not_established
    records unestablished (k + 1)
  rw [List.take_add_one, atRecord] at noRecord
  simp [congestionNow, List.reverse_append] at noRecord

/-- An unestablished log with no pending endpoint obligations has no loss
episode (`noLoss_before_establishment`). -/
theorem lossEpisode_none_before_establishment
    {lcfg : LocalConfig} {p : RtoProfile} {net : Network} {cfg : EndpointConfig}
    {a : Agreed} {tr : List (Entry Msg)} {reopened : Bool}
    (records : CongestionRecordsOk lcfg p net a tr)
    (unestablished : established a (proj tr) = false)
    (pending : NoPendingEndpointObligations cfg a tr reopened) :
    (lossEpisode a tr).1 = none :=
  lossEpisode_none_append a [] tr rfl
    (noLoss_before_establishment records unestablished pending)

/-- The ACK that first establishes the connection has no congestion growth
to charge to preceding transmissions. Its initial congestion record and
Karn witness are the readbacks of the handshake edge. -/
theorem adv_reaction_ok_initial {M : Type} (lcfg : LocalConfig) (net : Network)
    {p : RtoProfile} {a : Agreed} {tr : List (Entry M)} {x : Rx} {m : RecvMore}
    {optRtt optUrg : Option Nat} {cv : CongestionVars}
    (oldRecords : CongestionRecordsOk lcfg p net a tr)
    (notEstablished : established a (proj tr) = false)
    (record : CongestionRecordOk lcfg net a
      (tr ++ Entry.received x m :: headEs x.t optRtt optUrg) cv)
    (notRepair : repairs a tr x = false)
    (rttWitness : ∀ r, optRtt = some r → ReceiveRttWitness a tr x r)
    (rttObligation : ∀ i s n, i < tr.length → tr[i]? = some (.sent s n) →
      streamSend a (proj (tr.take i)) s.seg = true → sentOnce a tr i s →
      (∃ y, occupies s.seg y = true ∧ outstanding (sndState a (proj tr)) y = true ∧
        lt32 y (sndState a (proj tr ++ [Event.received x])).una = true) →
      RttSamplingPossible a (tr ++ [.received x m]) i tr.length →
      (∃ k t r, i < k ∧ k < tr.length ∧ tr[k]? = some (.rtt t r)) ∨ ∃ r, optRtt = some r) :
    AdvReactionOk lcfg net a tr x m optRtt optUrg (some cv) false := by
  have noCong := TcpLayerTopHandshakeTickTrace.congestionNow_none_of_not_established
    oldRecords notEstablished
  let suffix : List (Entry M) := Entry.received x m :: headEs x.t optRtt optUrg
  let tr3 := tr ++ suffix
  have suffixNeutral : ∀ e ∈ suffix, ∀ t c, e ≠ .congestion t c := by
    intro e mem t c eq
    rcases List.mem_cons.mp mem with same | mem
    · rw [same] at eq
      cases eq
    · subst e
      have found : (headEs x.t optRtt optUrg : List (Entry M)).any Entry.isCongestion = true :=
        List.any_eq_true.mpr ⟨.congestion t c, mem, rfl⟩
      rw [TcpLayerTopDataGeneralGoAdvCong.headEs_noCong] at found
      cases found
  have noCongHead (k : Nat) : congestionNow (tr3.take k) = none := by
    by_cases old : k ≤ tr.length
    · rw [show tr3.take k = tr.take k from List.take_append_of_le_length old, noCong]
    · have allOld : tr.take k = tr := List.take_of_length_le (by omega)
      change congestionNow ((tr ++ suffix).take k) = none
      rw [List.take_append, allOld,
        TcpLayerTopDataGeneralGoAdvCong.congestionNow_append_noCong _ _
          (fun e mem => suffixNeutral e (List.mem_of_mem_take mem))
          (fun e mem t c eq => by
            rcases List.mem_cons.mp (List.mem_of_mem_take mem) with same | memH
            · rw [same] at eq; cases eq
            · subst e
              cases optRtt <;> cases optUrg <;>
                simp [headEs, TcpLayerTopDataProcBurst.optEntry] at memH),
        ← List.take_length (l := tr), noCong]
  have noCongNew (k : Nat) (inside : k ≤ tr3.length) :
      congestionNow ((tr3 ++ [Entry.congestion x.t cv]).take k) = none := by
    rw [List.take_append_of_le_length inside, noCongHead]
  refine ⟨?_, ?_, rttWitness, ?_, (fun enabled => by cases enabled), ?_, rttObligation⟩
  · intros
    refine (TcpLayerTopDataGeneralGoAdvCong.sum_map_le _ _ (fun _ => 0) (fun k _ => ?_)).trans (by simp)
    rw [noCong]
    cases tr[k]? <;> simp
  · intros
    refine (TcpLayerTopDataGeneralGoAdvCong.sum_map_le _ _ (fun _ => 0) (fun k _ => ?_)).trans (by simp)
    rw [noCong]
    cases tr[k]? <;> simp
  · intro c eq
    have same : c = cv := (Option.some.inj eq).symm
    subst c
    change CongestionRecordOk lcfg net a tr3 cv ∧ _
    refine ⟨record, ?_, ?_, ?_⟩
    · intros
      refine (TcpLayerTopDataGeneralGoAdvCong.sum_map_le _ _ (fun _ => 0) (fun k mem => ?_)).trans (by simp)
      have bound := List.mem_range.mp (List.mem_filter.mp mem).1
      change k < tr3.length + 1 at bound
      have neutral := noCongNew k (by omega)
      dsimp only [tr3, suffix, headEs] at neutral
      rw [neutral]
      split <;> simp_all
    · intro i x0 m0 hi hget hrepair reactionEndLT cubic hprefix pc prev
      change congestionNow tr3 = some pc at prev
      rw [show congestionNow tr3 = none from by
        rw [← List.take_length (l := tr3)]
        exact noCongHead _] at prev
      cases prev
    · intros
      refine (TcpLayerTopDataGeneralGoAdvCong.sum_map_le _ _ (fun _ => 0) (fun k mem => ?_)).trans (by simp)
      have bound := List.mem_range.mp (List.mem_filter.mp mem).1
      change k < tr3.length + 1 at bound
      have neutral := noCongNew k (by omega)
      dsimp only [tr3, suffix, headEs] at neutral
      rw [neutral]
      split <;> simp_all
  · rw [notRepair]
    intro repair
    cases repair

#print axioms adv_reaction_ok_initial

/-- A receive's reactions may add `cwndReduced` for a fresh processed ECN-Echo: the same
record with `emitCwndRed = true`, the post-arrival state allowing a window-reduction event. -/
theorem adv_reaction_initial_ecn_cut {M : Type} {lcfg : LocalConfig} {net : Network}
    {a : Agreed} {tr : List (Entry M)} {x : Rx} {m : RecvMore}
    {optRtt optUrg : Option Nat} {optCong : Option CongestionVars}
    (initial : AdvReactionOk lcfg net a tr x m optRtt optUrg optCong false)
    (canReduce :
      let p := proj tr ++ [Event.received x]
      ended p = false ∧ awaitingRstClose p = false ∧ pendingAbort a p = false ∧
        (lastAck a p = true → ourFinAcked a p = false))
    (ece : x.seg.header.flags.ece = true)
    (mayMark : ecnMayMark (proj tr) = true)
    (firstCut : reducedThisWindow a tr = false) :
    AdvReactionOk lcfg net a tr x m optRtt optUrg optCong true := by
  obtain ⟨avoidance, repairs, rtt, congestion, _, repairRecord, sample⟩ := initial
  refine ⟨avoidance, repairs, rtt, congestion, fun _ => ?_, repairRecord, sample⟩
  obtain ⟨live, noReset, noAbort, noLastAck⟩ := canReduce
  exact ⟨live, noReset, noAbort, noLastAck, Or.inr ⟨ece, mayMark, firstCut⟩⟩

/-- **`AdvReactionOk` for every queue and urgent report** (the shape of
`goStep_adv`'s `hreact`), for an ACK that advances SND.UNA outside fast
recovery: the congestion record is the state `congestion.open_ack` leaves
(RFC 5681 section 3.1) and there is no window cut. `xOf q` is the decision
with the queue `q`; the premises that read it are taken for every `q` and
urgent report. -/
theorem adv_reaction_ok_open_all {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    (lcfg : LocalConfig) (net : Network)
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {xOf : List UInt32 → Rx} {m : RecvMore} {optRtt : Option Nat} {nw : congestion.Congestion}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hnew : ∀ q, acksNew inc.agreed inc.proto (xOf q) = true)
    (hcubic_off : cubicOn (entries inc.log) = false)
    (hopen : OpenAck c.congestion nw c.send.una.val c.send.max.val)
    (hcap : ∀ q (optUrg : Option Nat), c.congestion.mss.val ≤ smssCap lcfg net inc.agreed
      (entries inc.log ++ Entry.received (xOf q) m :: headEs (xOf q).t optRtt optUrg))
    (hU : (sndState inc.agreed inc.proto).una = UInt32.ofNat c.send.una.val)
    (hN : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat c.send.max.val)
    (hle : c.send.una.val ≤ c.send.max.val)
    (hspan : c.send.max.val - c.send.una.val < 4294967296)
    (hrest : ∀ q (optUrg : Option Nat), AdvReactionRest inc.agreed (entries inc.log) (xOf q) m
      optRtt optUrg ⟨nw.cwnd.val, nw.ssthresh.val, nw.mss.val⟩) :
    ∀ q (optUrg : Option Nat),
      AdvReactionOk lcfg net inc.agreed (entries inc.log) (xOf q) m optRtt optUrg
        (some ⟨nw.cwnd.val, nw.ssthresh.val, nw.mss.val⟩) false :=
  fun q optUrg => adv_reaction_ok_open lcfg net hm hft hestL hnf (hnew q) hcubic_off hopen.toShape
    (hcap q optUrg) hU hN hle hspan (hrest q optUrg)

#print axioms adv_reaction_ok_open_all

/-- **Both kinds of input together** for the ordinary advancing ACK outside
fast recovery, in the order `goStep_adv`, `CloseGoInputs` and
`SynRecvGoInputs` name them: the old log's ACK deadlines (`hfresh`),
`AdvReactionOk` with the `open_ack` record and no window cut, and no further
reaction with its `Reaction` facts and `ReactionStep`. -/
theorem go_react_inputs_open {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} (net : Network)
    {xOf : List UInt32 → Rx} {m : RecvMore} {optRtt : Option Nat} {nw : congestion.Congestion}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c) (hcl : c.state ≠ .Closed)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hnew : ∀ q, acksNew inc.agreed inc.proto (xOf q) = true)
    (hcubic_off : cubicOn (entries inc.log) = false)
    (hopen : OpenAck c.congestion nw c.send.una.val c.send.max.val)
    (hcap : ∀ q (optUrg : Option Nat), c.congestion.mss.val ≤
      smssCap (tcpLocalConfigOf config.receive_bytes key) net inc.agreed
        (entries inc.log ++ Entry.received (xOf q) m :: headEs (xOf q).t optRtt optUrg))
    (hU : (sndState inc.agreed inc.proto).una = UInt32.ofNat c.send.una.val)
    (hN : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat c.send.max.val)
    (hle : c.send.una.val ≤ c.send.max.val)
    (hspan : c.send.max.val - c.send.una.val < 4294967296)
    (hrest : ∀ q (optUrg : Option Nat), AdvReactionRest inc.agreed (entries inc.log) (xOf q) m
      optRtt optUrg ⟨nw.cwnd.val, nw.ssthresh.val, nw.mss.val⟩) :
    ((tcpHostForm config.receive_bytes key).Recoverable l
        ((tcpHostForm config.receive_bytes key).clock l now) →
      ∀ idx r, inc.proto[idx]? = some (.received r) →
        needsAck inc.agreed (inc.proto.take idx) r = true →
        r.t + ackDelayMs ≤ (tcpHostForm config.receive_bytes key).clock l now →
        (∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true) ∨
        AckDeferredBelow l (slotRecordId at_ c) r) ∧
    (∀ q (optUrg : Option Nat),
      AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
        (xOf q) m optRtt optUrg (some ⟨nw.cwnd.val, nw.ssthresh.val, nw.mss.val⟩) false) ∧
    (∀ e ∈ ([] : List (Entry Msg)), Reaction e ∧ e.time = c.now.val) ∧
    (∀ e ∈ ([] : List (Entry Msg)), e.isRtt = false) ∧
    (∀ tr : List (Entry Msg),
      ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened tr []) :=
  ⟨old_ack_deadlines hrel hR hRows hslot hcl hcs_nm hmatch0,
    adv_reaction_ok_open_all (tcpLocalConfigOf config.receive_bytes key) net hmatch0 hft hestL hnf
      hnew hcubic_off hopen hcap hU hN hle hspan hrest,
    (no_further_reactions config.receive_bytes key net inc.agreed inc.start.isReopened [] _).1,
    (no_further_reactions config.receive_bytes key net inc.agreed inc.start.isReopened [] 0).2.1,
    fun tr => reactionStep_nil config.receive_bytes key net inc.agreed inc.start.isReopened tr⟩

#print axioms go_react_inputs_open

end Reactions

end TcpLayerTopDataGeneralGoReactInputs
