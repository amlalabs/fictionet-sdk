import TcpLayerTopStreamClosed
import TcpLayerTopEceCutReaction

/-! # TcpLayerTopStreamClosedRx: an arrival's own closures on an established row

The pieces of `TcpLayerTopStreamClosed.RxClosed` every processed arrival on a synchronized row
shares:

* `eceCut_of_trigger`: an ECN-Echo that triggers `ecn` or `cwndEce` (ECN set up, the window not
  yet reduced, our SYN acknowledged) makes `handle_ece` cut (RFC 3168 section 6.1.2): the
  native guard holding would mean a reduced window (`RowMatchesInc.ecn_sync`, its clause on
  `reduced_until`).
* `rxClosed_noCut`: an arrival that does not cut opens neither ECN closure, and opens no `ack`
  closure: on an established row fast recovery comes with a loss episode
  (`RowMatchesInc.cong_sync`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRxBridge (SegRel)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoSameAckFields (eceCut eceBlock eceGuard ece_bit)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopStreamClosedRx

variable {Bf Rn : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
  {l : List (CallsEv Msg)} {nm : Nat} {row c : conn.Conn Bf Rn} {inc : Inc Msg}
  {sg : arrive.Seg} {seg : Segment}

/-- **An ECN-Echo trigger is a cut.** -/
theorem eceCut_of_trigger (hm : RowMatchesInc lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hag : c.agreed.ecn = row.agreed.ecn) (hs : c.send = row.send) (he : c.ecn = row.ecn)
    (hseg : SegRel sg seg) (hiss : row.send.iss.val < row.send.una.val)
    (hece : seg.header.flags.ece = true) (hmay : ecnMayMark inc.proto = true)
    (hred : reducedThisWindow inc.agreed (entries inc.log) = false) : eceCut c sg := by
  obtain ⟨_, h2, _, _, _, _, h7, _⟩ := hm.ecn_sync hft
  have hon : row.agreed.ecn = .On := h2 hmay
  refine ⟨?_, ?_⟩
  · unfold eceBlock
    have h1 : ecnOn c = true := by unfold ecnOn; rw [hag, hon]
    have h3 : ((sg.flags &&& arrive.ECE) != 0#u8) = true := by
      rw [ece_bit, ← hseg.flags]; exact hece
    rw [h1, h3]; rfl
  · intro hg
    unfold eceGuard at hg
    rw [hs, he] at hg
    rcases hg with h | h | h
    · omega
    · rw [h7 (Or.inl h)] at hred; cases hred
    · rw [h7 (Or.inr h)] at hred; cases hred

/-- **A processed arrival that does not cut closes its own closures**, on a row established
before it with its SYN acknowledged. -/
theorem rxClosed_noCut (hm : RowMatchesInc lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hest : established inc.agreed inc.proto = true)
    (hag : c.agreed.ecn = row.agreed.ecn) (hs : c.send = row.send) (he : c.ecn = row.ecn)
    (hseg : SegRel sg seg) (hiss : row.send.iss.val < row.send.una.val)
    (hnocut : ¬ eceCut c sg) {x : Rx} {m : RecvMore} (hx : x.seg = seg)
    (sfx : List (Entry Msg)) :
    TcpLayerTopStreamClosed.RxClosed inc.agreed (entries inc.log)
      (.received x m :: sfx) 0 (.received x m) := by
  have htake : (entries inc.log ++ Entry.received x m :: sfx).take
      ((entries inc.log).length + 0) = entries inc.log := by simp
  have hp : proj (entries inc.log) = inc.proto := rfl
  refine ⟨x, m, rfl, ?_, ?_, ?_⟩
  · intro _ hrec hlep pc _
    rw [htake] at hrec hlep
    have hsome := (hm.cong_sync hft hest).2.2.2.2.2.2.1 hrec
    revert hsome hlep
    cases (lossEpisode inc.agreed (entries inc.log)).1 <;> simp
  · intro pc _ hece _ _ hmay _ hred
    rw [htake, hp] at hmay
    rw [htake] at hred
    exact absurd (eceCut_of_trigger hm hft hag hs he hseg hiss (by rw [← hx]; exact hece) hmay hred)
      hnocut
  · intro pc _ hece _ _ hmay _ _ _ hred
    rw [htake, hp] at hmay
    rw [htake] at hred
    exact absurd (eceCut_of_trigger hm hft hag hs he hseg hiss (by rw [← hx]; exact hece) hmay hred)
      hnocut

/-! ## Appending an arrival and its reaction -/

open TcpLayerTopStreamClosed (QuietEntry CongClosed RxClosed take_len_add)
open TcpLayerTopDataProcBurst (optEntry optCwnd)

/-- Entries that send nothing keep `ectEver`. -/
theorem ectEver_append_noSend (tr p : List (Entry Msg))
    (h : ∀ e ∈ p, ∀ y, e.event? ≠ some (.sent y)) :
    ectEver (proj (tr ++ p)) = ectEver (proj tr) := by
  unfold ectEver txs proj
  rw [List.filterMap_append, List.filterMap_append, List.any_append]
  have hnil : (p.filterMap Entry.event?).filterMap Event.tx? = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro ev hev
    obtain ⟨e, he, hee⟩ := List.mem_filterMap.mp hev
    cases ev with
    | sent y => exact absurd hee (h e he y)
    | _ => rfl
  rw [hnil]; simp

/-- `ectEver` at any point of an appended suffix that sends nothing is the log's. -/
theorem ectEver_take_noSend (tr sfx : List (Entry Msg)) (j : Nat)
    (h : ∀ e ∈ sfx, ∀ y, e.event? ≠ some (.sent y)) :
    ectEver (proj ((tr ++ sfx).take (tr.length + j))) = ectEver (proj tr) := by
  rw [take_len_add]
  exact ectEver_append_noSend tr _ (fun e he => h e (List.mem_of_mem_take he))

/-- A congestion record with `.cwndReduced` after it closes its `cwndCong` trigger. -/
theorem congClosed_of_cwndReduced {a : Agreed} {tr sfx : List (Entry Msg)} {j k t t' : Nat}
    {c : CongestionVars} (hjk : j < k) (hk : sfx[k]? = some (.wire (.cwndReduced t'))) :
    CongClosed a tr sfx j (.congestion t c) :=
  ⟨t, c, rfl, fun _ _ _ _ _ => ⟨k, t', hjk, hk⟩⟩

/-- A congestion record logged before any ECT closes its `cwndCong` trigger. -/
theorem congClosed_of_noEct {a : Agreed} {tr sfx : List (Entry Msg)} {j t : Nat}
    {c : CongestionVars} (h : ectEver (proj ((tr ++ sfx).take (tr.length + j))) = false) :
    CongClosed a tr sfx j (.congestion t c) :=
  ⟨t, c, rfl, fun _ _ _ _ hect => by rw [h] at hect; cases hect⟩

/-- A congestion record at the end of fast recovery (its deflation) closes its `cwndCong`
trigger. -/
theorem congClosed_of_deflation {a : Agreed} {tr sfx : List (Entry Msg)} {j t : Nat}
    {c : CongestionVars}
    (h : isRecoveryDeflation a ((tr ++ sfx).take (tr.length + j)) = true) :
    CongClosed a tr sfx j (.congestion t c) :=
  ⟨t, c, rfl, fun _ _ _ hd _ => by rw [h] at hd; cases hd⟩

/-- **An arrival that closes its own closures, and a reaction whose entries are quiet or
congestion records that close theirs, keep `StreamClosed`**, on a log not in TIME-WAIT. -/
theorem _root_.TcpLayerTopInv.StreamClosed.rx_append {net? : Option Network} {a : Agreed}
    {tr es : List (Entry Msg)} {x : Rx} {m : RecvMore}
    (h : StreamClosed net? a tr) (htw : twLive a (proj tr) = false)
    (hrx : RxClosed a tr (.received x m :: es) 0 (.received x m))
    (hes : ∀ j e, es[j]? = some e →
      QuietEntry e ∨ CongClosed a tr (.received x m :: es) (j + 1) e) :
    StreamClosed net? a (tr ++ .received x m :: es) := by
  refine h.append_ok ?_ (fun h' => by rw [htw] at h'; cases h')
  intro j e hj
  rcases j with _ | j
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
    subst hj
    exact Or.inr (Or.inr (Or.inr (Or.inl hrx)))
  · simp only [List.getElem?_cons_succ] at hj
    rcases hes j e hj with hq | hc
    · exact Or.inr (Or.inl hq)
    · exact Or.inr (Or.inr (Or.inl hc))

/-- The `ack` closure of a processed arrival on an established row is never open: fast
recovery comes with a loss episode (`RowMatchesInc.cong_sync`). -/
theorem rxAck_closed (hm : RowMatchesInc lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hest : established inc.agreed inc.proto = true) {x : Rx} (sfx : List (Entry Msg)) {j : Nat}
    (hj : (entries inc.log ++ sfx).take ((entries inc.log).length + j) = entries inc.log) :
    acksNew inc.agreed (proj ((entries inc.log ++ sfx).take ((entries inc.log).length + j))) x =
        true →
      inRecovery inc.agreed ((entries inc.log ++ sfx).take ((entries inc.log).length + j)) = true →
      (lossEpisode inc.agreed
        ((entries inc.log ++ sfx).take ((entries inc.log).length + j))).1.isNone = true →
      ∀ pc, congestionNow ((entries inc.log ++ sfx).take ((entries inc.log).length + j)) = some pc →
      ∃ k t c, j < k ∧ sfx[k]? = some (.congestion t c) ∧ c.cwnd ≤ pc.ssthresh := by
  intro _ hrec hlep pc _
  rw [hj] at hrec hlep
  have hsome := (hm.cong_sync hft hest).2.2.2.2.2.2.1 hrec
  revert hsome hlep
  cases (lossEpisode inc.agreed (entries inc.log)).1 <;> simp

/-- **A processed arrival that cuts closes its own closures** when its reaction carries a
congestion record within the RFC 3168 section 6.1.2 bound (`hrec`) and, at cwnd <= SMSS with ECT
sent, a `.cwndReduced` (`hcwr`). -/
theorem rxClosed_cut (hm : RowMatchesInc lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hest : established inc.agreed inc.proto = true)
    {x : Rx} {m : RecvMore} (es : List (Entry Msg))
    (hrec : ∀ pc, congestionNow (entries inc.log) = some pc →
      ∃ (k t : Nat) (c : CongestionVars), es[k]? = some (Entry.congestion t c) ∧
        c.cwnd ≤ (if cubicOn (entries inc.log)
          then max (7 * flightSize inc.agreed inc.proto / 10) c.smss
          else max (pc.cwnd / 2) c.smss) ∧
        c.ssthresh ≤ lossThresholdFor (cubicOn (entries inc.log))
          (flightSize inc.agreed inc.proto) c.smss)
    (hcwr : ∀ pc, congestionNow (entries inc.log) = some pc → pc.cwnd ≤ pc.smss →
      ectEver inc.proto = true →
        ∃ (k t' : Nat), es[k]? = some (Entry.wire (Event.cwndReduced t'))) :
    RxClosed inc.agreed (entries inc.log) (.received x m :: es) 0 (.received x m) := by
  have htake : (entries inc.log ++ Entry.received x m :: es).take
      ((entries inc.log).length + 0) = entries inc.log := by simp
  have hp : proj (entries inc.log) = inc.proto := rfl
  refine ⟨x, m, rfl, rxAck_closed hm hft hest _ htake, ?_, ?_⟩
  · intro pc _ _ _ _ _ hpc _
    rw [htake] at hpc
    obtain ⟨k, t, c, hk, hb⟩ := hrec pc hpc
    refine ⟨k + 1, t, c, by omega, by simpa using hk, ?_⟩
    rw [htake, hp]; exact hb
  · intro pc _ _ _ _ _ hect hpc hle _
    rw [htake] at hpc
    rw [htake, hp] at hect
    obtain ⟨k, t', hk⟩ := hcwr pc hpc hle hect
    exact ⟨k + 1, t', by omega, by simpa using hk⟩

/-- A row not in TIME-WAIT has a log not in TIME-WAIT. -/
theorem twLive_false_of_row (hm : RowMatchesInc lwB lwE l nm row inc)
    (hft : HasFourTuple row.state) (hne : row.state ≠ .TimeWait) :
    twLive inc.agreed (proj (entries inc.log)) = false := by
  have h := (hm.state_sync hft).1
  show (timeWait inc.agreed inc.proto && _) = false
  rw [h]
  cases hs : row.state <;> first | exact absurd hs hne | rfl

/-- With ECN off on the row no ECT was ever sent (`RowMatchesInc.ecn_sync`). -/
theorem ectEver_false_of_off (hm : RowMatchesInc lwB lwE l nm row inc)
    (hft : HasFourTuple row.state) (hoff : row.agreed.ecn = .Off) :
    ectEver inc.proto = false := by
  cases h : ectEver inc.proto
  · rfl
  · rw [(hm.ecn_sync hft).1 h] at hoff; cases hoff

theorem off_of_ecnOn_false {B E : Type} {c : conn.Conn B E} {row : conn.Conn Bf Rn}
    (hag : c.agreed.ecn = row.agreed.ecn) (h : ecnOn c = false) : row.agreed.ecn = .Off := by
  rw [← hag]; unfold ecnOn at h; revert h; cases c.agreed.ecn <;> simp

/-- **An arrival and its loss reaction** (`lossSuffix`: `.lossDetected`, the congestion record,
`.cwndReduced` with ECN on), after an optional urgent report, keep `StreamClosed` when the
arrival closes its own closures: the record is followed by `.cwndReduced`, or ECN is off and no
ECT was sent. -/
theorem sc_rx_lossSuffix (hm : RowMatchesInc lwB lwE l nm row inc)
    (hft : HasFourTuple row.state) (hne : row.state ≠ .TimeWait)
    {B E : Type} {c c' : conn.Conn B E} (hag : c.agreed.ecn = row.agreed.ecn)
    {x : Rx} {m : RecvMore} {t : Nat} (u : Option Nat)
    (hrx : RxClosed inc.agreed (entries inc.log)
      (.received x m :: (optEntry u (fun n => Entry.report t (.urgent n)) ++
        TcpLayerTopDataGeneralGoReact.lossSuffix c c' t (ecnOn c))) 0 (.received x m)) :
    StreamClosed (network inc.pair) inc.agreed (entries inc.log ++ .received x m ::
      (optEntry u (fun n => Entry.report t (.urgent n)) ++
        TcpLayerTopDataGeneralGoReact.lossSuffix c c' t (ecnOn c))) := by
  refine hm.stream_closed.rx_append (twLive_false_of_row hm hft hne) hrx ?_
  have hns : ∀ e ∈ (Entry.received x m :: (optEntry u (fun n => Entry.report t (.urgent n)) ++
      TcpLayerTopDataGeneralGoReact.lossSuffix c c' t (ecnOn c)) : List (Entry Msg)),
      ∀ y, e.event? ≠ some (.sent y) := by
    intro e he y
    cases u <;> cases hr : ecnOn c <;>
      simp only [TcpLayerTopDataGeneralGoReact.lossSuffix, optEntry, 
        TcpLayerTopDataProcBurst.optCwnd, hr, List.mem_cons, List.mem_append, List.mem_singleton,
        List.nil_append, List.cons_append, List.append_nil, List.not_mem_nil, ↓reduceIte,
        Bool.false_eq_true, or_false] at he <;>
      rcases he with rfl | rfl | rfl | rfl | rfl <;> simp [Entry.event?]
  have noEct : ∀ (j t0 : Nat) (cv : CongestionVars), ecnOn c = false →
      CongClosed inc.agreed (entries inc.log)
      (.received x m :: (optEntry u (fun n => Entry.report t (.urgent n)) ++
        TcpLayerTopDataGeneralGoReact.lossSuffix c c' t (ecnOn c))) j (.congestion t0 cv) := by
    intro j t0 cv hr
    apply congClosed_of_noEct
    rw [ectEver_take_noSend _ _ _ hns]
    exact ectEver_false_of_off hm hft (off_of_ecnOn_false hag hr)
  intro j e hj
  cases u <;> cases hr : ecnOn c
  · simp only [TcpLayerTopDataGeneralGoReact.lossSuffix, optEntry, optCwnd, hr,
      List.nil_append, List.cons_append, List.append_nil, ↓reduceIte, Bool.false_eq_true] at hj
    rcases j with _ | _ | j <;> simp at hj <;> subst hj
    · left; trivial
    · right; have h := noEct (0 + 1 + 1) t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩ hr; rw [hr] at h; exact h
  · simp only [TcpLayerTopDataGeneralGoReact.lossSuffix, optEntry, optCwnd, hr,
      List.nil_append, List.cons_append, List.append_nil, ↓reduceIte] at hj
    rcases j with _ | _ | _ | j <;> simp at hj <;> subst hj
    · left; trivial
    · right; refine congClosed_of_cwndReduced (k := 3) (t' := t) (by omega) ?_
      simp [TcpLayerTopDataGeneralGoReact.lossSuffix, optCwnd, optEntry]
    · left; trivial
  · simp only [TcpLayerTopDataGeneralGoReact.lossSuffix, optEntry, optCwnd, hr,
      List.nil_append, List.cons_append, List.append_nil, ↓reduceIte, Bool.false_eq_true] at hj
    rcases j with _ | _ | _ | j <;> simp at hj <;> subst hj
    · left; trivial
    · left; trivial
    · right; have h := noEct (0 + 1 + 1 + 1) t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩ hr; rw [hr] at h; exact h
  · simp only [TcpLayerTopDataGeneralGoReact.lossSuffix, optEntry, optCwnd, hr,
      List.nil_append, List.cons_append, List.append_nil, ↓reduceIte] at hj
    rcases j with _ | _ | _ | _ | j <;> simp at hj <;> subst hj
    · left; trivial
    · left; trivial
    · right; refine congClosed_of_cwndReduced (k := 4) (t' := t) (by omega) ?_
      simp [TcpLayerTopDataGeneralGoReact.lossSuffix, optCwnd, optEntry]
    · left; trivial

end TcpLayerTopStreamClosedRx
