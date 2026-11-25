import TcpLayerTopDataRfc
import TcpSerialEquivalence

/-! # Pure `TcpProtoSpec` snoc preservation lemmas for incoming `<FIN>` arrivals (Phase 3)

100% pure `TcpProtoSpec` + `HostForm` (zero Aeneas/Rust dependence, zero
`TcpLayerTopRecoverable` dependence). Shared by `ArriveOpenFin` (`Established`,
`FinWait1`, `FinWait2`, `CloseWait` with `FIN = true`) and reusable for any
synchronized arrival:

* `isDuplicateAck_fin_false`: any incoming `<FIN>` segment is NEVER a duplicate
  ACK (`isDuplicateAck a p x = false`).
* `dupAcks_snoc_received_fin`, `inRecovery_snoc_received`,
  `lossEpisode_snoc_received`: exact congestion-tracking updates across
  `tr ++ [.received x m]` (and across reaction entries `.rtt`, `.congestion`,
  `.report`, `.wire (.cwndReduced _)`).
* `sndState_snoc_received_process_ack`, `sndState_snoc_received_nonProcess`,
  `acksNew_iff_process_ack`: exact `sndState` transitions.
* `cwrPending_snoc_received`, `ectEver_snoc_received`, `ourSyns_snoc_received`,
  `ourFinSeq_snoc_received`, `activeClose_snoc_received`,
  `sentNew_snoc_received`, `ackedStreamOffset_snoc_received`.
* `congestionNow_snoc_*`, `stalledSince_snoc_received`, and
  `eceOn_snoc_received_open`.
-/

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopDataRfc

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveOpenFinRfc

private theorem withPrefixAux_snoc_of (acc xs : List Event) (e : Event) :
    withPrefixAux acc (xs ++ [e]) = withPrefixAux acc xs ++ [(acc ++ xs, e)] := by
  induction xs generalizing acc with
  | nil => simp [withPrefixAux]
  | cons u v ih =>
    simp only [List.cons_append, withPrefixAux]
    rw [ih (acc ++ [u])]
    simp [List.append_assoc]

theorem withPrefix_snoc_of (p : List Event) (e : Event) :
    withPrefix (p ++ [e]) = withPrefix p ++ [(p, e)] := by
  simpa [withPrefix] using withPrefixAux_snoc_of [] p e

theorem prefixes_snoc_of {M : Type} (tr : List (Entry M)) (e : Entry M) :
    prefixes (tr ++ [e]) = prefixes tr ++ [(tr, e)] :=
  TcpLayerUser.prefixes_snoc tr e

theorem proj_snoc_received {M : Type} (tr : List (Entry M)) (x : Rx) (m : RecvMore) :
    proj (tr ++ [.received x m]) = proj tr ++ [.received x] := by
  rw [proj_append]; rfl

theorem proj_snoc_cwndReduced {M : Type} (tr : List (Entry M)) (t : Nat) :
    proj (tr ++ [.wire (.cwndReduced t)]) = proj tr ++ [.cwndReduced t] := by
  rw [proj_append]; rfl

theorem proj_snoc_rtt {M : Type} (tr : List (Entry M)) (t r : Nat) :
    proj (tr ++ [.rtt t r]) = proj tr :=
  proj_snoc_none tr (.rtt t r) rfl

theorem proj_snoc_congestion {M : Type} (tr : List (Entry M)) (t : Nat) (c : CongestionVars) :
    proj (tr ++ [.congestion t c]) = proj tr :=
  proj_snoc_none tr (.congestion t c) rfl

theorem proj_snoc_report {M : Type} (tr : List (Entry M)) (t : Nat) (rep : Report) :
    proj (tr ++ [.report t rep]) = proj tr :=
  proj_snoc_none tr (.report t rep) rfl

/-! ## Duplicate ACK, `dupAcks`, `inRecovery`, and `lossEpisode` -/

/-- Any incoming segment with `FIN = true` is NEVER a duplicate ACK (RFC 5681 §2). -/
theorem isDuplicateAck_fin_false (a : Agreed) (p : List Event) (x : Rx)
    (hfin : x.seg.header.flags.fin = true) :
    isDuplicateAck a p x = false := by
  unfold isDuplicateAck
  simp [hfin]

theorem dupAcks_snoc_received_fin {M : Type} (a : Agreed) (tr : List (Entry M))
    (x : Rx) (m : RecvMore) (hfin : x.seg.header.flags.fin = true) :
    dupAcks a (tr ++ [.received x m]) =
      if acksNew a (proj tr) x then 0 else dupAcks a tr := by
  unfold dupAcks
  rw [prefixes_snoc_of, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  rw [isDuplicateAck_fin_false a (proj tr) x hfin]
  split <;> simp

theorem dupAcks_snoc_reaction {M : Type} (a : Agreed) (tr : List (Entry M)) (e : Entry M)
    (he : (∃ t r, e = .rtt t r) ∨ (∃ t c, e = .congestion t c) ∨
          (∃ t rep, e = .report t rep) ∨ (∃ t, e = .wire (.cwndReduced t))) :
    dupAcks a (tr ++ [e]) = dupAcks a tr := by
  unfold dupAcks
  rw [prefixes_snoc_of, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rcases he with ⟨t, r, rfl⟩ | ⟨t, c, rfl⟩ | ⟨t, rep, rfl⟩ | ⟨t, rfl⟩ <;> rfl

theorem inRecovery_snoc_received {M : Type} (a : Agreed) (tr : List (Entry M))
    (x : Rx) (m : RecvMore) :
    inRecovery a (tr ++ [.received x m]) =
      if acksNew a (proj tr) x then false else inRecovery a tr := by
  unfold inRecovery
  rw [prefixes_snoc_of, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem inRecovery_snoc_nonCong_reaction {M : Type} (a : Agreed) (tr : List (Entry M)) (e : Entry M)
    (he : (∃ t r, e = .rtt t r) ∨ (∃ t rep, e = .report t rep) ∨ (∃ t, e = .wire (.cwndReduced t))) :
    inRecovery a (tr ++ [e]) = inRecovery a tr := by
  unfold inRecovery
  rw [prefixes_snoc_of, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rcases he with ⟨t, r, rfl⟩ | ⟨t, rep, rfl⟩ | ⟨t, rfl⟩ <;> rfl

theorem inRecovery_snoc_congestion {M : Type} (a : Agreed) (tr : List (Entry M))
    (t : Nat) (c : CongestionVars) :
    inRecovery a (tr ++ [.congestion t c]) = (inRecovery a tr || decide (3 ≤ dupAcks a tr)) := by
  unfold inRecovery
  rw [prefixes_snoc_of, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem lossEpisode_snoc_received {M : Type} (a : Agreed) (tr : List (Entry M))
    (x : Rx) (m : RecvMore) :
    lossEpisode a (tr ++ [.received x m]) =
      let afterSt := sndState a (proj tr ++ [.received x])
      match (lossEpisode a tr).1 with
      | some e =>
        if le32 e.recover afterSt.una && acksNew a (proj tr) x then
          let endEst := afterSt.una + UInt32.ofNat (max e.flight 1)
          let wEnd := if lt32 endEst afterSt.nxt then afterSt.nxt else endEst
          (none, some { start := afterSt.una, windowEnd := wEnd })
        else lossEpisode a tr
      | none =>
        match (lossEpisode a tr).2 with
        | some w =>
          if acksNew a (proj tr) x && le32 w.windowEnd afterSt.una then (none, none)
          else lossEpisode a tr
        | none => lossEpisode a tr := by
  unfold lossEpisode
  rw [prefixes_snoc_of, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp only [proj_snoc_received]
  rfl

theorem lossEpisode_snoc_reaction {M : Type} (a : Agreed) (tr : List (Entry M)) (e : Entry M)
    (he : (∃ t r, e = .rtt t r) ∨ (∃ t c, e = .congestion t c) ∨
          (∃ t rep, e = .report t rep) ∨ (∃ t, e = .wire (.cwndReduced t))) :
    lossEpisode a (tr ++ [e]) = lossEpisode a tr := by
  unfold lossEpisode
  rw [prefixes_snoc_of, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rcases he with ⟨t, r, rfl⟩ | ⟨t, c, rfl⟩ | ⟨t, rep, rfl⟩ | ⟨t, rfl⟩ <;> rfl

/-! ## `sndState` and `acksNew` across `.received x` and `.cwndReduced t` -/

theorem sndState_snoc_received_process_ack (a : Agreed) (p : List Event) (x : Rx)
    (hproc : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hiss : (sndState a p).iss.isSome = true) :
    let st := sndState a p
    let ak := x.seg.header.ack
    let advances := lt32 st.una ak && le32 ak st.nxt
    let w := peerWindow x.seg (sndShiftNow a p)
    let newer : Bool := (!st.synAcked && advances) || match st.wnd with
      | none => true
      | some (wl1, wl2, _) => lt32 wl1 x.seg.header.seq || (wl1 == x.seg.header.seq && le32 wl2 ak)
    let adopt := le32 st.una ak && le32 ak st.nxt && newer
    sndState a (p ++ [.received x]) =
      { st with
        una := if advances then ak else st.una
        synAcked := st.synAcked || (st.iss == some st.una && advances)
        wnd := if adopt then some (x.seg.header.seq, ak, w) else st.wnd
        effWnd := if adopt then w else if advances then st.effWnd - (ak - st.una).toNat else st.effWnd
        maxWnd := max st.maxWnd w } := by
  dsimp only
  conv_lhs => unfold sndState
  rw [withPrefix_snoc_of, List.foldl_append, List.foldl_cons, List.foldl_nil]
  change sndStep a (sndState a p) (p, .received x) = _
  unfold sndStep
  simp only [hproc, beq_self_eq_true, hack, hiss, Bool.true_and, ↓reduceIte]
  rfl

theorem sndState_snoc_received_no_ack (a : Agreed) (p : List Event) (x : Rx)
    (hno : x.d.action ≠ .process ∨ x.seg.header.flags.ack = false)
    (hnsyn : x.seg.isInitialSyn = false ∨ x.d.action ≠ .process) :
    sndState a (p ++ [.received x]) = sndState a p := by
  conv_lhs => unfold sndState
  rw [withPrefix_snoc_of, List.foldl_append, List.foldl_cons, List.foldl_nil]
  change sndStep a (sndState a p) (p, .received x) = _
  unfold sndStep
  have h1 : (x.d.action == .process && x.seg.header.flags.ack && (sndState a p).iss.isSome) = false := by
    rcases hno with hne | hf
    · have : (x.d.action == .process) = false := beq_eq_false_iff_ne.mpr hne
      simp [this]
    · simp [hf]
  have h2 : (x.d.action == .process && x.seg.isInitialSyn && (sndState a p).iss.isSome &&
      (sndState a p).wnd.isNone) = false := by
    rcases hnsyn with hf | hne
    · simp [hf]
    · have : (x.d.action == .process) = false := beq_eq_false_iff_ne.mpr hne
      simp [this]
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]

theorem sndState_snoc_cwndReduced (a : Agreed) (p : List Event) (t : Nat) :
    sndState a (p ++ [.cwndReduced t]) = sndState a p := by
  unfold sndState
  rw [withPrefix_snoc_of, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

theorem acksNew_iff_process_ack (a : Agreed) (p : List Event) (x : Rx)
    (hproc : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hiss : (sndState a p).iss.isSome = true) :
    acksNew a p x = (lt32 (sndState a p).una x.seg.header.ack &&
      le32 x.seg.header.ack (sndState a p).nxt) := by
  unfold acksNew
  rw [sndState_snoc_received_process_ack a p x hproc hack hiss]
  dsimp only
  cases h : (lt32 (sndState a p).una x.seg.header.ack && le32 x.seg.header.ack (sndState a p).nxt)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
    unfold TcpProtoSpec.Before.lt32
    simp [UInt32.sub_self]
  · simp only [↓reduceIte]
    exact (Bool.and_eq_true _ _ |>.mp h).1

theorem acksNew_false_of_no_ack (a : Agreed) (p : List Event) (x : Rx)
    (hno : x.d.action ≠ .process ∨ x.seg.header.flags.ack = false)
    (hnsyn : x.seg.isInitialSyn = false ∨ x.d.action ≠ .process) :
    acksNew a p x = false := by
  unfold acksNew
  rw [sndState_snoc_received_no_ack a p x hno hnsyn]
  rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
  unfold TcpProtoSpec.Before.lt32
  simp [UInt32.sub_self]

/-! ## ECN, SYN, FIN, `sentNew`, `ackedStreamOffset`, `congestionNow`, `stalledSince` -/

theorem cwrPending_snoc_received (a : Agreed) (p : List Event) (x : Rx) :
    cwrPending a (p ++ [.received x]) = cwrPending a p := by
  unfold cwrPending
  rw [withPrefix_snoc_of, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem cwrPending_snoc_cwndReduced (a : Agreed) (p : List Event) (t : Nat) :
    cwrPending a (p ++ [.cwndReduced t]) = true := by
  unfold cwrPending
  rw [withPrefix_snoc_of, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem ectEver_snoc_received (p : List Event) (x : Rx) :
    ectEver (p ++ [.received x]) = ectEver p := by
  unfold ectEver txs
  rw [List.filterMap_append]; simp [Event.tx?]

theorem ectEver_snoc_cwndReduced (p : List Event) (t : Nat) :
    ectEver (p ++ [.cwndReduced t]) = ectEver p := by
  unfold ectEver txs
  rw [List.filterMap_append]; simp [Event.tx?]

theorem eceOn_snoc_received_open (p : List Event) (x : Rx) :
    eceOn (p ++ [.received x]) =
      if x.d.ceHonored then true
      else if x.seg.header.flags.cwr && x.d.action == .process then false
      else eceOn p := by
  unfold eceOn
  have hrxs : rxs (p ++ [.received x]) = rxs p ++ [x] := by
    simp [rxs, List.filterMap_append, Event.rx?]
  rw [hrxs, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem eceOn_snoc_cwndReduced (p : List Event) (t : Nat) :
    eceOn (p ++ [.cwndReduced t]) = eceOn p := by
  unfold eceOn
  have hrxs : rxs (p ++ [.cwndReduced t]) = rxs p := by
    simp [rxs, List.filterMap_append, Event.rx?]
  rw [hrxs]

theorem ourSyns_snoc_received (p : List Event) (x : Rx) :
    ourSyns (p ++ [.received x]) = ourSyns p := by
  unfold ourSyns txs
  rw [List.filterMap_append]; simp [Event.tx?]

theorem ourSyns_snoc_cwndReduced (p : List Event) (t : Nat) :
    ourSyns (p ++ [.cwndReduced t]) = ourSyns p := by
  unfold ourSyns txs
  rw [List.filterMap_append]; simp [Event.tx?]

theorem ourFinSeq_snoc_received_open (p : List Event) (x : Rx) :
    ourFinSeq (p ++ [.received x]) = ourFinSeq p := by
  unfold ourFinSeq txs
  rw [List.filterMap_append]; simp [Event.tx?]

theorem ourFinSeq_snoc_cwndReduced (p : List Event) (t : Nat) :
    ourFinSeq (p ++ [.cwndReduced t]) = ourFinSeq p := by
  unfold ourFinSeq txs
  rw [List.filterMap_append]; simp [Event.tx?]

theorem activeClose_snoc_received_open (a : Agreed) (p : List Event) (x : Rx) :
    activeClose a (p ++ [.received x]) = activeClose a p := by
  unfold activeClose
  rw [withPrefix_snoc_of, List.find?_append]
  cases List.find? (fun pe => match pe.2 with | .sent t => t.seg.header.flags.fin && !t.seg.header.flags.rst | _ => false) (withPrefix p) <;>
    simp

theorem activeClose_snoc_cwndReduced (a : Agreed) (p : List Event) (t : Nat) :
    activeClose a (p ++ [.cwndReduced t]) = activeClose a p := by
  unfold activeClose
  rw [withPrefix_snoc_of, List.find?_append]
  cases List.find? (fun pe => match pe.2 with | .sent t => t.seg.header.flags.fin && !t.seg.header.flags.rst | _ => false) (withPrefix p) <;>
    simp

theorem sentNew_snoc_nonSent {M : Type} (a : Agreed) (tr : List (Entry M)) (e : Entry M)
    (hns : ∀ s m, e ≠ .sent s m) :
    sentNew a (tr ++ [e]) = sentNew a tr := by
  unfold sentNew
  rw [prefixes_snoc_of, List.map_append, List.sum_append]
  cases e <;> first | exact absurd rfl (hns _ _) | simp

theorem ackedStreamOffset_snoc_received (a : Agreed) (p : List Event) (x : Rx) :
    ackedStreamOffset a (p ++ [.received x]) =
      let before := sndState a p
      let after := sndState a (p ++ [.received x])
      if before.iss.isSome && lt32 before.una after.una then
        let delta := (after.una - before.una).toNat
        let synBytes := if !before.synAcked && after.synAcked then 1 else 0
        ackedStreamOffset a p + (delta - synBytes)
      else ackedStreamOffset a p := by
  conv_lhs => unfold ackedStreamOffset
  rw [withPrefix_snoc_of, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hstep : sndStep a (sndState a p) (p, .received x) = sndState a (p ++ [.received x]) := by
    unfold sndState; rw [withPrefix_snoc_of, List.foldl_append, List.foldl_cons, List.foldl_nil]
  change (let before := sndState a p
    let after := sndStep a before (p, .received x)
    if before.iss.isSome && lt32 before.una after.una then
      let delta := (after.una - before.una).toNat
      let synBytes := if !before.synAcked && after.synAcked then 1 else 0
      ackedStreamOffset a p + (delta - synBytes)
    else ackedStreamOffset a p) = _
  dsimp only
  rw [hstep]

theorem ackedStreamOffset_snoc_cwndReduced (a : Agreed) (p : List Event) (t : Nat) :
    ackedStreamOffset a (p ++ [.cwndReduced t]) = ackedStreamOffset a p := by
  unfold ackedStreamOffset
  rw [withPrefix_snoc_of, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only [sndStep]
  have hlt : lt32 (sndState a p).una (sndState a p).una = false := by
    rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
    unfold TcpProtoSpec.Before.lt32; simp [UInt32.sub_self]
  simp [hlt]

theorem congestionNow_snoc_nonCong {M : Type} (tr : List (Entry M)) (e : Entry M)
    (hnc : ∀ t c, e ≠ .congestion t c) :
    congestionNow (tr ++ [e]) = congestionNow tr := by
  unfold congestionNow
  rw [List.reverse_append]
  cases e <;> first | exact absurd rfl (hnc _ _) | rfl

theorem congestionNow_snoc_congestion {M : Type} (tr : List (Entry M))
    (t : Nat) (c : CongestionVars) :
    congestionNow (tr ++ [.congestion t c]) = some c := by
  unfold congestionNow
  rw [List.reverse_append]
  rfl

theorem stalledSince_snoc_received {M : Type} (a : Agreed) (tr : List (Entry M))
    (x : Rx) (m : RecvMore) (y : UInt32) :
    stalledSince a (tr ++ [.received x m]) y =
      let q := proj tr
      let qAfter := proj tr ++ [.received x]
      let stBefore := sndState a q
      let stAfter := sndState a qAfter
      let zeroNow :=
        (match peerAckWindow a q with | some (_, 0) => true | _ => false) ||
        (match peerAckWindow a qAfter with | some (_, 0) => true | _ => false)
      if !outstanding stAfter y then none
      else if stBefore.una != stAfter.una || (x.seg.header.flags.ack && x.d.action == .process && zeroNow) then
        some x.t
      else stalledSince a tr y := by
  conv_lhs => unfold stalledSince
  rw [prefixes_snoc_of, List.foldl_append, List.foldl_cons, List.foldl_nil]
  change (let q := proj tr
    let qAfter := proj (tr ++ [.received x m])
    let stBefore := sndState a q
    let stAfter := sndState a qAfter
    let zeroNow :=
      (match peerAckWindow a q with | some (_, 0) => true | _ => false) ||
      (match peerAckWindow a qAfter with | some (_, 0) => true | _ => false)
    if !outstanding stAfter y then none
    else if stBefore.una != stAfter.una || (x.seg.header.flags.ack && x.d.action == .process && zeroNow) then
      some x.t
    else stalledSince a tr y) = _
  simp only [proj_snoc_received]

theorem stalledSince_snoc_reaction {M : Type} (a : Agreed) (tr : List (Entry M))
    (e : Entry M) (y : UInt32)
    (he : (∃ t r, e = .rtt t r) ∨ (∃ t c, e = .congestion t c) ∨
          (∃ t rep, e = .report t rep) ∨ (∃ t, e = .wire (.cwndReduced t)))
    (hout : outstanding (sndState a (proj tr)) y = true) :
    stalledSince a (tr ++ [e]) y = stalledSince a tr y := by
  unfold stalledSince
  rw [prefixes_snoc_of, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rcases he with ⟨t, r, rfl⟩ | ⟨t, c, rfl⟩ | ⟨t, rep, rfl⟩ | ⟨t, rfl⟩
  · simp [proj_snoc_rtt, hout]
  · simp [proj_snoc_congestion, hout]
  · simp [proj_snoc_report, hout]
  · simp [proj_snoc_cwndReduced, sndState_snoc_cwndReduced, hout]

#print axioms TcpLayerTopCloseArriveOpenFinRfc.isDuplicateAck_fin_false
#print axioms TcpLayerTopCloseArriveOpenFinRfc.dupAcks_snoc_received_fin
#print axioms TcpLayerTopCloseArriveOpenFinRfc.inRecovery_snoc_received
#print axioms TcpLayerTopCloseArriveOpenFinRfc.lossEpisode_snoc_received
#print axioms TcpLayerTopCloseArriveOpenFinRfc.sndState_snoc_received_process_ack
#print axioms TcpLayerTopCloseArriveOpenFinRfc.acksNew_iff_process_ack
#print axioms TcpLayerTopCloseArriveOpenFinRfc.ackedStreamOffset_snoc_received
#print axioms TcpLayerTopCloseArriveOpenFinRfc.stalledSince_snoc_received

end TcpLayerTopCloseArriveOpenFinRfc
