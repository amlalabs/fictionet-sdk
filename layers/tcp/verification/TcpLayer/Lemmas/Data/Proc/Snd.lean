import TcpLayer.Lemmas.Data.Arrive.RfcCore.NonProcess
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Data.Proc.Rfc
import TcpProtoSpec.SendStream
import TcpProtoSpec.Progress

/-! # Phase 2 arrival: open-row `.process` RFC send-side, state-flag, ECN, and observer steps

Pure `TcpProtoSpec` and `EndpointTraceUntimed` step lemmas for appending an accepted
no-SYN, no-RST, no-FIN `.process` arrival (`x.d.action = .process`, `x.d.verdict = .accept`)
on a synchronized open data row (`Established | FinWait1 | FinWait2 | CloseWait`).
-/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx TcpLayerTopDataArriveRfcCore
open TcpLayerTopDataProcPos TcpLayerTopDataProcRfc

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataProcSnd

open TcpLayerArrive (ofNat32 le32_nat lt32_nat)
open TcpLayerTopDataRfcRx (withPrefix_snoc)

private theorem lt32_self_false (u : UInt32) : lt32 u u = false := by
  rw [lt32_nat]
  have hu : u.toNat < 4294967296 := u.toBitVec.isLt
  rw [show u.toNat + 4294967296 - u.toNat = 4294967296 by omega]
  decide

private theorem uint32_add_sub_cancel_left (x y : UInt32) : (x + y) - x = y := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  simp only [UInt32.toBitVec_sub, UInt32.toBitVec_add, BitVec.toNat_sub, BitVec.toNat_add, Nat.reducePow]
  set a := x.toBitVec.toNat
  set b := y.toBitVec.toNat
  have ha : a < 4294967296 := x.toBitVec.isLt
  have hb : b < 4294967296 := y.toBitVec.isLt
  clear_value a b
  by_cases hlt : a + b < 4294967296
  · rw [Nat.mod_eq_of_lt hlt, show 4294967296 - a + (a + b) = 4294967296 + b by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt hb]
  · have hmod : (a + b) % 4294967296 = a + b - 4294967296 := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod, show 4294967296 - a + (a + b - 4294967296) = b by omega, Nat.mod_eq_of_lt hb]

private theorem uint32_add_ofNat_sub_add_ofNat (s : UInt32) {a b : Nat} (hab : a ≤ b) :
    (s + UInt32.ofNat b) - (s + UInt32.ofNat a) = UInt32.ofNat (b - a) := by
  have hb : UInt32.ofNat b = UInt32.ofNat a + UInt32.ofNat (b - a) := by
    rw [ofNat32_add_eq, show a + (b - a) = b by omega]
  have hassoc : s + (UInt32.ofNat a + UInt32.ofNat (b - a)) =
      (s + UInt32.ofNat a) + UInt32.ofNat (b - a) := by
    apply UInt32.eq_of_toBitVec_eq
    simp only [UInt32.toBitVec_add, BitVec.add_assoc]
  rw [hb, hassoc, uint32_add_sub_cancel_left]

/-! ## Send state (`sndState`, `acksNew`, `isDuplicateAck`, `ackedStreamOffset`) -/

theorem sndState_snoc_process_open (a : Agreed) (p : List Event) (x : Rx)
    (hact : x.d.action = .process)
    (hack : x.seg.header.flags.ack = true)
    (hiss : (sndState a p).iss.isSome = true)
    (hsa : (sndState a p).synAcked = true)
    (hshift : sndShiftNow a p = a.sndShift) :
    let st := sndState a p
    let ak := x.seg.header.ack
    let advances := lt32 st.una ak && le32 ak st.nxt
    let w := peerWindow x.seg a.sndShift
    let newer : Bool := match st.wnd with
      | none => initialNewer (peerSyn p) st.iss x.seg.header.seq ak
      | some (wl1, wl2, _) => lt32 wl1 x.seg.header.seq || (wl1 == x.seg.header.seq && le32 wl2 ak)
    let adopt := le32 st.una ak && le32 ak st.nxt && newer
    sndState a (p ++ [.received x]) =
      { st with
        una := if advances then ak else st.una
        synAcked := true
        wnd := if adopt then some (x.seg.header.seq, ak, w) else st.wnd
        effWnd := if adopt then w else if advances then st.effWnd - (ak - st.una).toNat else st.effWnd
        maxWnd := max st.maxWnd w } := by
  unfold sndState
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  change sndStep a (sndState a p) (p, .received x) = _
  unfold sndStep
  simp only [hact, beq_self_eq_true, hack, hiss, Bool.and_self, ↓reduceIte, hsa, Bool.not_true,
    Bool.false_and, Bool.false_or, Bool.true_or, hshift]
  rfl

theorem acksNew_iff_open (a : Agreed) (p : List Event) (x : Rx)
    (hact : x.d.action = .process)
    (hack : x.seg.header.flags.ack = true)
    (hiss : (sndState a p).iss.isSome = true)
    (hsa : (sndState a p).synAcked = true)
    (hshift : sndShiftNow a p = a.sndShift) :
    acksNew a p x = (lt32 (sndState a p).una x.seg.header.ack &&
      le32 x.seg.header.ack (sndState a p).nxt) := by
  unfold acksNew
  rw [sndState_snoc_process_open a p x hact hack hiss hsa hshift]
  dsimp only
  cases hlt : lt32 (sndState a p).una x.seg.header.ack with
  | false => simp [lt32_self_false]
  | true =>
    cases hle : le32 x.seg.header.ack (sndState a p).nxt with
    | false => simp [lt32_self_false]
    | true => simp [hlt]

theorem isDuplicateAck_open (a : Agreed) (p : List Event) (x : Rx)
    (hact : x.d.action = .process)
    (hack : x.seg.header.flags.ack = true)
    (hiss : (sndState a p).iss.isSome = true)
    (hsa : (sndState a p).synAcked = true)
    (hno_syn : x.seg.header.flags.syn = false)
    (hno_fin : x.seg.header.flags.fin = false) :
    isDuplicateAck a p x =
      (((sndState a p).una != (sndState a p).nxt) &&
       x.seg.data.isEmpty &&
       (x.seg.header.ack == (sndState a p).una) &&
       (((rxs p).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)).getLast?.map
           (·.seg.header.window) ==
         some x.seg.header.window)) := by
  unfold isDuplicateAck
  simp only [hact, beq_self_eq_true, hack, hiss, hsa, hno_syn, hno_fin, Bool.not_false,
    Bool.true_and, Bool.and_true]

/-- A duplicate ACK carries no FIN (RFC 5681 section 2). -/
theorem isDuplicateAck_noFin {a : Agreed} {p : List Event} {x : Rx}
    (h : isDuplicateAck a p x = true) : x.seg.header.flags.fin = false := by
  cases hf : x.seg.header.flags.fin
  · rfl
  · unfold isDuplicateAck at h
    simp [hf] at h

theorem ackedStreamOffset_snoc_process_open (a : Agreed) (p : List Event) (x : Rx)
    (hact : x.d.action = .process)
    (hack : x.seg.header.flags.ack = true)
    (hiss : (sndState a p).iss.isSome = true)
    (hsa : (sndState a p).synAcked = true)
    (hshift : sndShiftNow a p = a.sndShift) :
    ackedStreamOffset a (p ++ [.received x]) =
      ackedStreamOffset a p +
        if acksNew a p x then (x.seg.header.ack - (sndState a p).una).toNat else 0 := by
  conv => lhs; unfold ackedStreamOffset
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  have hstep : sndStep a (sndState a p) (p, .received x) = sndState a (p ++ [.received x]) := by
    unfold sndState; rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [hstep]
  have hst' := sndState_snoc_process_open a p x hact hack hiss hsa hshift
  have han_eq := acksNew_iff_open a p x hact hack hiss hsa hshift
  rw [hst']
  dsimp only
  cases hadv : (lt32 (sndState a p).una x.seg.header.ack && le32 x.seg.header.ack (sndState a p).nxt) with
  | false =>
    have han : acksNew a p x = false := by rw [han_eq, hadv]
    simp only [hiss, Bool.false_eq_true, ↓reduceIte, lt32_self_false, Bool.and_false,
      han, Nat.add_zero]
    rfl
  | true =>
    have hlt : lt32 (sndState a p).una x.seg.header.ack = true := (Bool.and_eq_true _ _).mp hadv |>.1
    have han : acksNew a p x = true := by rw [han_eq, hadv]
    simp only [hiss, hlt, hsa, han, ↓reduceIte, Bool.and_self, Bool.not_true, Bool.false_and,
      Bool.false_eq_true, Nat.sub_zero]
    rfl

/-! ## Non-SYN, non-RST, non-FIN protocol observers (`phase`, `established`, `state_flags`, `AgreedOk`) -/

theorem nonSyn_observers_snoc_rx (a : Agreed) (p : List Event) (x : Rx)
    (hno_syn : x.seg.header.flags.syn = false) :
    peerSyn (p ++ [.received x]) = peerSyn p ∧
    peerSyns (p ++ [.received x]) = peerSyns p ∧
    crossingSyns (p ++ [.received x]) = crossingSyns p ∧
    ourSyns (p ++ [.received x]) = ourSyns p ∧
    ourFinSeq (p ++ [.received x]) = ourFinSeq p ∧
    activeClose a (p ++ [.received x]) = activeClose a p := by
  have his_init : x.seg.isInitialSyn = false := by unfold Segment.isInitialSyn; simp [hno_syn]
  have his_syn : x.seg.isSyn = false := by unfold Segment.isSyn; simp [hno_syn]
  have his_synack : x.seg.isSynAck = false := by unfold Segment.isSynAck; simp [hno_syn]
  have hps : peerSyn (p ++ [.received x]) = peerSyn p := by
    unfold peerSyn
    rw [rxs_snoc_received, List.find?_append]
    cases (rxs p).find? (fun r => r.seg.isSyn && r.d.action == .process) with
    | some _ => rfl
    | none => simp [his_syn]
  have hpss : peerSyns (p ++ [.received x]) = peerSyns p := by
    unfold peerSyns
    rw [rxs_snoc_received, List.find?_append, withPrefix_snoc, List.findSome?_append]
    simp only [List.find?_cons, List.find?_nil, List.findSome?_cons, List.findSome?_nil,
      his_init, his_synack, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.or_none]
  have hcs : crossingSyns (p ++ [.received x]) = crossingSyns p := by
    unfold crossingSyns
    rw [ourSyns_snoc_received, rxs_snoc_received, List.any_append]
    simp [his_init]
  have hos : ourSyns (p ++ [.received x]) = ourSyns p := ourSyns_snoc_received p x
  have hof : ourFinSeq (p ++ [.received x]) = ourFinSeq p := ourFinSeq_snoc_rx p x
  have hac : activeClose a (p ++ [.received x]) = activeClose a p := by
    unfold activeClose
    rw [withPrefix_snoc, List.find?_append]
    simp only [List.find?_cons, List.find?_nil, Option.or_none]
  exact ⟨hps, hpss, hcs, hos, hof, hac⟩

theorem crossingAckSeen_mono_snoc_rx (p : List Event) (x : Rx)
    (h : crossingAckSeen p = true) :
    crossingAckSeen (p ++ [.received x]) = true :=
  TcpProtoSpec.Progress.crossingAckSeen_mono_snoc p _ h

theorem agreedOk_snoc_process_open (v : IpVersion) (r : Nat) (p : List Event) (x : Rx) (a : Agreed)
    (hno_syn : x.seg.header.flags.syn = false)
    (hsettled : crossingSyns p = true → crossingOptionsSettled p = true)
    (hag : AgreedOk v r p a) :
    AgreedOk v r (p ++ [.received x]) a ∧
    (crossingSyns (p ++ [.received x]) = true → crossingOptionsSettled (p ++ [.received x]) = true) := by
  obtain ⟨hps, hpss, hcs, hos, -, -⟩ := nonSyn_observers_snoc_rx a p x hno_syn
  have hhs : handshakeSeen (p ++ [.received x]) = handshakeSeen p := by
    unfold handshakeSeen; rw [hps, hos]
  have hws : windowScaleSeen (p ++ [.received x]) = windowScaleSeen p := by
    unfold windowScaleSeen; rw [hos, hpss]
  have hco_mono : crossingOptionsSettled p = true → crossingOptionsSettled (p ++ [.received x]) = true := by
    intro hs
    unfold crossingOptionsSettled at hs ⊢
    rw [hos, hpss]
    rcases Bool.or_eq_true_iff.mp hs with h1 | h2
    · exact Bool.or_eq_true_iff.mpr (Or.inl (crossingAckSeen_mono_snoc_rx p x h1))
    · exact Bool.or_eq_true_iff.mpr (Or.inr h2)
  have hsettled' : crossingSyns (p ++ [.received x]) = true → crossingOptionsSettled (p ++ [.received x]) = true := by
    intro hc; rw [hcs] at hc; exact hco_mono (hsettled hc)
  refine ⟨?_, hsettled'⟩
  unfold AgreedOk at hag ⊢
  rw [hps, hhs, hpss, hos, hcs, hws]
  cases hcr : crossingSyns p with
  | false =>
    simp only [hcr, Bool.false_eq_true, ↓reduceIte] at hag ⊢
    exact hag
  | true =>
    have hs0 : crossingOptionsSettled p = true := hsettled hcr
    have hs1 : crossingOptionsSettled (p ++ [.received x]) = true := hco_mono hs0
    simp only [hcr, hs0, hs1, ↓reduceIte] at hag ⊢
    exact hag

theorem established_and_phase_snoc_process_open (a : Agreed) (p : List Event) (x : Rx)
    (hact : x.d.action = .process)
    (hack : x.seg.header.flags.ack = true)
    (hno_syn : x.seg.header.flags.syn = false)
    (hiss : (sndState a p).iss.isSome = true)
    (hest : established a p = true)
    (hshift : sndShiftNow a p = a.sndShift) :
    established a (p ++ [.received x]) = true ∧
    phase a (p ++ [.received x]) = .synchronized := by
  have hps_some : (peerSyn p).isSome = true := (Bool.and_eq_true _ _).mp hest |>.1
  have hsa : (sndState a p).synAcked = true := (Bool.and_eq_true _ _).mp hest |>.2
  have hps := (nonSyn_observers_snoc_rx a p x hno_syn).1
  have hst' := sndState_snoc_process_open a p x hact hack hiss hsa hshift
  have hest' : established a (p ++ [.received x]) = true := by
    unfold established; rw [hps, hst']; simp [hps_some]
  refine ⟨hest', ?_⟩
  unfold phase; simp [hest']

theorem ended_and_owed_snoc_process_open (a : Agreed) (p : List Event) (x : Rx)
    (hact : x.d.action = .process)
    (hverd : x.d.verdict = .accept)
    (hph : phase a p = .synchronized)
    (hnot_ended : ended p = false) :
    ended (p ++ [.received x]) = false ∧
    awaitingRstClose (p ++ [.received x]) = false ∧
    pendingAbort a (p ++ [.received x]) = false ∧
    owedReplies a (p ++ [.received x]) = owedReplies a p := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold ended at hnot_ended ⊢
    rw [withPrefix_snoc, List.any_append, List.any_cons, List.any_nil]
    simp [hnot_ended, hact]
  · unfold awaitingRstClose lastRxTx
    rw [List.filter_append]
    simp [hact]
  · exact pendingAbort_snoc_rx a p x
  · unfold owedReplies
    rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change TcpProtoSpec.owedStep a (owedReplies a p) (p, .received x) = owedReplies a p
    unfold TcpProtoSpec.owedStep demandedReply
    simp [hact, hph, hverd, settleOwed_of_phase]

/-- A processed segment outside the window on a synchronized log (the
zero-window allowance of RFC 9293 section 3.10.7.4 first check: the ACK is
processed, the text and FIN are not taken) owes the ACK of section 3.8.6.1
(`demandedReply`): the owed replies gain `.ack RCV.NXT`, after the ones
already owed. -/
theorem ended_and_owed_snoc_process_outside (a : Agreed) (p : List Event) (x : Rx)
    (hact : x.d.action = .process)
    (hverd : x.d.verdict = .outsideWindow)
    (hph : phase a p = .synchronized)
    (hnot_ended : ended p = false) :
    ended (p ++ [.received x]) = false ∧
    awaitingRstClose (p ++ [.received x]) = false ∧
    pendingAbort a (p ++ [.received x]) = false ∧
    owedReplies a (p ++ [.received x]) = owedReplies a p ++ [.ack x.d.rcvNxt] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold ended at hnot_ended ⊢
    rw [withPrefix_snoc, List.any_append, List.any_cons, List.any_nil]
    simp [hnot_ended, hact]
  · unfold awaitingRstClose lastRxTx
    rw [List.filter_append]
    simp [hact]
  · exact pendingAbort_snoc_rx a p x
  · unfold owedReplies
    rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change TcpProtoSpec.owedStep a (owedReplies a p) (p, .received x) =
      owedReplies a p ++ [.ack x.d.rcvNxt]
    unfold TcpProtoSpec.owedStep demandedReply
    simp [hact, hph, hverd, settleOwed_of_phase]

theorem state_flags_snoc_process_open_nofin (a : Agreed) (p : List Event) (x : Rx)
    (hno_syn : x.seg.header.flags.syn = false)
    (hpfin_eq : peerFinSeq a (p ++ [.received x]) = peerFinSeq a p) :
    ourFinAcked a (p ++ [.received x]) =
      (match ourFinSeq p with
       | some fs => lt32 fs (sndState a (p ++ [.received x])).una
       | none => false) ∧
    lastAck a (p ++ [.received x]) = lastAck a p ∧
    timeWait a (p ++ [.received x]) =
      (activeClose a p && ourFinAcked a (p ++ [.received x]) && (peerFinSeq a p).isSome) ∧
    closing a (p ++ [.received x]) =
      (activeClose a p && (peerFinSeq a p).isSome && !ourFinAcked a (p ++ [.received x])) := by
  obtain ⟨-, -, -, -, hof, hac⟩ := nonSyn_observers_snoc_rx a p x hno_syn
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold ourFinAcked; rw [hof]
    rfl
  · unfold lastAck; rw [hac, hof, hpfin_eq]
  · unfold timeWait; rw [hac, hpfin_eq]
  · unfold closing; rw [hac, hpfin_eq]

/-! ## ECN observers on `.process` arrival -/

theorem ecn_observers_snoc_process_open (a : Agreed) (p : List Event) (x : Rx)
    (hact : x.d.action = .process)
    (hno_syn : x.seg.header.flags.syn = false) :
    ectEver (p ++ [.received x]) = ectEver p ∧
    ecnMayMark (p ++ [.received x]) = ecnMayMark p ∧
    cwrPending a (p ++ [.received x]) = cwrPending a p ∧
    eceOn (p ++ [.received x]) =
      (if x.d.ceHonored then true else if x.seg.header.flags.cwr then false else eceOn p) := by
  have hpss := (nonSyn_observers_snoc_rx a p x hno_syn).2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold ectEver; rw [txs_snoc_received]
  · unfold ecnMayMark; rw [txs_snoc_received, hpss]
  · unfold cwrPending; rw [withPrefix_snoc, List.foldl_append]; rfl
  · unfold eceOn
    rw [rxs_snoc_received, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp [hact]

/-! ## `sentBefore` preservation across an advancing `.process` ACK -/

theorem sentOctets_snoc_receive (a : Agreed) (p : List Event) (x : Rx) :
    sentOctets a (p ++ [.received x]) =
      if lt32 (sndState a p).una (sndState a (p ++ [.received x])).una then
        (sentOctets a p).filter (fun h => !le32 h.keepUntil (sndState a (p ++ [.received x])).una)
      else sentOctets a p := by
  unfold sentOctets
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem sentBefore_snoc_process_open (a : Agreed) (p : List Event) (x : Rx)
    (V : Nat → UInt8 → Prop) (s : UInt32) (N U : Nat)
    (hiss : TcpProtoSpec.SendStream.HasIss V a p s N U)
    (una0 ack : Nat)
    (huna0_eq : (sndState a p).una = UInt32.ofNat una0)
    (hack_eq : (sndState a (p ++ [.received x])).una = UInt32.ofNat ack)
    (huna_le : una0 ≤ ack)
    (y : Nat) (hy_lo : ack ≤ y) (hy_hi : y < una0 + 2147483648) :
    sentBefore a (p ++ [.received x]) (UInt32.ofNat y) = sentBefore a p (UInt32.ofNat y) := by
  unfold sentBefore
  rw [sentOctets_snoc_receive]
  split
  · cases hsb : (sentOctets a p).any (fun h => h.seq == UInt32.ofNat y) with
    | false =>
      rw [List.any_eq_false] at hsb ⊢
      intro h hh
      exact hsb h (List.mem_of_mem_filter hh)
    | true =>
      rw [List.any_eq_true] at hsb ⊢
      obtain ⟨h, hh_mem, hh_seq⟩ := hsb
      have hseq_eq : h.seq = UInt32.ofNat y := beq_iff_eq.mp hh_seq
      refine ⟨h, List.mem_filter.mpr ⟨hh_mem, ?_⟩, hh_seq⟩
      obtain ⟨m, kU, hms, hmN, hku, hmk, hkuN, hUk, hku_bd, -⟩ := hiss.octets h hh_mem
      rw [hack_eq]
      have hku_una : (h.keepUntil - UInt32.ofNat una0).toNat = kU - U := by
        rw [hku, ← huna0_eq, hiss.una, uint32_add_ofNat_sub_add_ofNat s (by omega),
            ofNat32, Nat.mod_eq_of_lt (by have := hiss.span; omega)]
      have hku_eq_y : h.keepUntil = UInt32.ofNat (y + (kU - (1 + m))) := by
        have hadd : h.seq + UInt32.ofNat (kU - (1 + m)) = h.keepUntil := by
          rw [hms, hku]
          have h1 : UInt32.ofNat (1 + m) + UInt32.ofNat (kU - (1 + m)) = UInt32.ofNat kU := by
            rw [ofNat32_add_eq, show 1 + m + (kU - (1 + m)) = kU by omega]
          have hassoc : (s + UInt32.ofNat (1 + m)) + UInt32.ofNat (kU - (1 + m)) =
              s + (UInt32.ofNat (1 + m) + UInt32.ofNat (kU - (1 + m))) := by
            apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
            simp only [UInt32.toBitVec_add, BitVec.toNat_add, Nat.reducePow]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                Nat.add_mod s.toBitVec.toNat, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
          rw [hassoc, h1]
        rw [← hadd, hseq_eq, ofNat32_add_eq]
      have hku_nat : y + (kU - (1 + m)) - una0 = kU - U := by
        have hsub_u := ofNat32_sub_toNat (a := una0) (b := y + (kU - (1 + m))) (by omega) (by omega)
        rw [← hku_eq_y, hku_una] at hsub_u
        exact hsub_u.symm
      have hspan_ku : y + (kU - (1 + m)) - ack ≤ 2147483648 := by have := hiss.span; omega
      have hkeep_ne : le32 h.keepUntil (UInt32.ofNat ack) = false := by
        rw [hku_eq_y]
        exact le32_ofNat_false (a := y + (kU - (1 + m))) (b := ack) (by omega) hspan_ku
      simp [hkeep_ne]
  · rfl

/-- After an advancing ACK, positions in the newly exposed part of the
serial half-range have no retained occurrence. The checked send-stream span
also excludes an older occurrence aliasing one of those positions. -/
theorem sentBefore_false_beyond_half {V : Nat → UInt8 → Prop}
    {a : Agreed} {p : List Event} {s : UInt32} {N U una y : Nat}
    (stream : TcpProtoSpec.SendStream.HasIss V a p s N U)
    (wire : (sndState a p).una = UInt32.ofNat una)
    (far : una + 2147483648 ≤ y) (limit : y - una + 65535 < 4294967296) :
    sentBefore a p (UInt32.ofNat y) = false := by
  unfold sentBefore
  rw [List.any_eq_false]
  intro octet present equal
  have same := beq_iff_eq.mp equal
  obtain ⟨m, endAt, sequence, _, _, beforeEnd, endBound, live, maxSpan, _⟩ :=
    stream.octets octet present
  have origin : UInt32.ofNat una = s + UInt32.ofNat U := wire.symm.trans stream.una
  have bounds := stream.span
  change 1 + N ≤ U + 1073741824 + 65536 at bounds
  by_cases forward : U ≤ 1 + m
  · have distance : (UInt32.ofNat y - UInt32.ofNat una).toNat = 1 + m - U := by
      rw [← same, sequence, origin, uint32_add_ofNat_sub_add_ofNat s forward, ofNat32]
      exact Nat.mod_eq_of_lt (by omega)
    rw [ofNat32_sub_toNat (by omega) (by omega)] at distance
    omega
  · have delta : 0 < U - (1 + m) := by omega
    have restore : octet.seq + UInt32.ofNat (U - (1 + m)) = UInt32.ofNat una := by
      rw [sequence, origin, UInt32.add_assoc, ofNat32_add_eq]
      congr 2
      omega
    rw [same, ofNat32_add_eq] at restore
    have distance := ofNat32_sub_toNat
      (a := una) (b := y + (U - (1 + m))) (by omega) (by omega)
    rw [restore] at distance
    have empty : (UInt32.ofNat una - UInt32.ofNat una).toNat = 0 := by simp
    omega

theorem sentBefore_snoc_process_open_new_range
    (a : Agreed) (p : List Event) (x : Rx)
    (V : Nat → UInt8 → Prop) (s : UInt32) (N U : Nat)
    (hiss : TcpProtoSpec.SendStream.HasIss V a p s N U)
    (una ack : Nat)
    (before : (sndState a p).una = UInt32.ofNat una)
    (after : (sndState a (p ++ [.received x])).una = UInt32.ofNat ack)
    (advance : una ≤ ack) (flight : ack - una ≤ 1073741826)
    (y : Nat) (low : ack ≤ y) (high : y < ack + 2147483648) :
    sentBefore a (p ++ [.received x]) (UInt32.ofNat y) = sentBefore a p (UInt32.ofNat y) := by
  by_cases old : y < una + 2147483648
  · exact sentBefore_snoc_process_open a p x V s N U hiss una ack before after advance y low old
  · have noneFound := sentBefore_false_beyond_half hiss before (y := y) (by omega) (by omega)
    unfold sentBefore at noneFound ⊢
    rw [sentOctets_snoc_receive]
    split
    · rw [noneFound, List.any_eq_false]
      rw [List.any_eq_false] at noneFound
      intro octet present
      exact noneFound octet (List.mem_of_mem_filter present)
    · rfl

#print axioms sentBefore_snoc_process_open_new_range

/-! ## Endpoint-level observer step lemmas for `tr ++ [.received x m]` -/

theorem dupAcks_snoc_rx {Message : Type} (a : Agreed) (tr : List (Entry Message))
    (x : Rx) (m : RecvMore) :
    dupAcks a (tr ++ [.received x m]) =
      if acksNew a (proj tr) x then 0
      else if isDuplicateAck a (proj tr) x then dupAcks a tr + 1
      else dupAcks a tr := by
  unfold dupAcks
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem inRecovery_snoc_rx {Message : Type} (a : Agreed) (tr : List (Entry Message))
    (x : Rx) (m : RecvMore) :
    inRecovery a (tr ++ [.received x m]) =
      if acksNew a (proj tr) x then false else inRecovery a tr := by
  unfold inRecovery
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem lossEpisode_snoc_rx {Message : Type} (a : Agreed) (tr : List (Entry Message))
    (x : Rx) (m : RecvMore) :
    let acc := lossEpisode a tr
    let afterSt := sndState a (proj tr ++ [.received x])
    lossEpisode a (tr ++ [.received x m]) =
      match acc.1 with
      | some e =>
        if le32 e.recover afterSt.una && acksNew a (proj tr) x then
          if afterSt.una == afterSt.nxt then (none, none)
          else
            let endEst := afterSt.una + UInt32.ofNat (max e.flight 1)
            let wEnd := if lt32 endEst afterSt.nxt then afterSt.nxt else endEst
            (none, some { start := afterSt.una, windowEnd := wEnd })
        else acc
      | none =>
        match acc.2 with
        | some w =>
          if acksNew a (proj tr) x && (le32 w.windowEnd afterSt.una || afterSt.una == afterSt.nxt) then (none, none) else acc
        | none => acc := by
  unfold lossEpisode
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp only [proj_snoc_received]
  rfl

theorem congestionNow_snoc_rx {Message : Type} (tr : List (Entry Message))
    (x : Rx) (m : RecvMore) :
    congestionNow (tr ++ [.received x m]) = congestionNow tr := by
  unfold congestionNow; simp

theorem settings_observers_snoc_process_open {Message : Type} (a : Agreed) (cfg : EndpointConfig)
    (tr : List (Entry Message)) (x : Rx) (m : RecvMore)
    (hact : x.d.action = .process)
    (hno_syn : x.seg.header.flags.syn = false)
    (hnot_ended : ended (proj tr) = false) :
    nagleOn cfg (tr ++ [Entry.received x m]) = nagleOn cfg tr ∧
    cubicOn (tr ++ [Entry.received x m]) = cubicOn tr ∧
    r2Now cfg (tr ++ [Entry.received x m]) = r2Now cfg tr ∧
    userTimeoutNow (tr ++ [Entry.received x m]) = userTimeoutNow tr ∧
    keepAliveNow cfg (tr ++ [Entry.received x m]) = keepAliveNow cfg tr ∧
    reportsOn cfg (tr ++ [Entry.received x m]) = reportsOn cfg tr ∧
    diffservNow cfg (tr ++ [Entry.received x m]) = diffservNow cfg tr ∧
    ttlNow cfg (tr ++ [Entry.received x m]) = ttlNow cfg tr ∧
    openedPassively (tr ++ [Entry.received x m]) = openedPassively tr ∧
    listening (tr ++ [Entry.received x m]) = listening tr ∧
    (tr ++ [Entry.received x m]).any Entry.closeCall = tr.any Entry.closeCall ∧
    (tr ++ [Entry.received x m]).any Entry.abortCall = tr.any Entry.abortCall := by
  have hlc : ∀ {α : Type} (f : UserCall → Option α),
      lastCall (tr ++ [Entry.received x m]) f = lastCall tr f := by
    intro α f; unfold lastCall; simp
  have settingsEq (base : Settings) :
      Settings.read base (tr ++ [Entry.received x m]) = Settings.read base tr := by
    rw [Settings.read_append]
    rfl
  have hend' : ended (proj tr ++ [.received x]) = false := by
    unfold ended at hnot_ended ⊢
    rw [withPrefix_snoc, List.any_append, List.any_cons, List.any_nil]
    simp [hnot_ended, hact]
  have hps := (nonSyn_observers_snoc_rx a (proj tr) x hno_syn).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact congrArg Settings.nagle (settingsEq _)
  · exact congrArg Settings.cubic (settingsEq _)
  · exact congrArg Settings.r2 (settingsEq _)
  · exact congrArg Settings.userTimeout (settingsEq _)
  · exact congrArg Settings.keepAlive (settingsEq _)
  · exact congrArg Settings.reports (settingsEq _)
  · exact congrArg Settings.diffserv (settingsEq _)
  · exact congrArg Settings.ttl (settingsEq _)
  · unfold openedPassively; rw [hlc]
  · unfold listening
    rw [hlc, proj_snoc_received, hnot_ended, hend', hps, ourSyns_snoc_received]
  · rw [List.any_append]; simp [Entry.closeCall]
  · rw [List.any_append]; simp [Entry.abortCall]

theorem connectionLive_snoc_process_open {Message : Type} (a : Agreed)
    (tr : List (Entry Message)) (x : Rx) (m : RecvMore) (reopened : Bool)
    (hact : x.d.action = .process)
    (hph : phase a (proj tr) = .synchronized)
    (hph' : phase a (proj tr ++ [.received x]) = .synchronized)
    (hnot_ended : ended (proj tr) = false) :
    connectionLive a (tr ++ [.received x m]) reopened = connectionLive a tr reopened := by
  have hend' : ended (proj tr ++ [.received x]) = false := by
    unfold ended at hnot_ended ⊢
    rw [withPrefix_snoc, List.any_append, List.any_cons, List.any_nil]
    simp [hnot_ended, hact]
  unfold connectionLive
  rw [List.any_append, proj_snoc_received, hph, hph', hnot_ended, hend']
  simp [Entry.openCall]

#print axioms sndState_snoc_process_open
#print axioms acksNew_iff_open
#print axioms isDuplicateAck_open
#print axioms ackedStreamOffset_snoc_process_open
#print axioms nonSyn_observers_snoc_rx
#print axioms agreedOk_snoc_process_open
#print axioms established_and_phase_snoc_process_open
#print axioms ended_and_owed_snoc_process_open
#print axioms ended_and_owed_snoc_process_outside
#print axioms state_flags_snoc_process_open_nofin
#print axioms ecn_observers_snoc_process_open
#print axioms sentBefore_snoc_process_open
#print axioms dupAcks_snoc_rx
#print axioms inRecovery_snoc_rx
#print axioms lossEpisode_snoc_rx
#print axioms congestionNow_snoc_rx
#print axioms settings_observers_snoc_process_open
#print axioms connectionLive_snoc_process_open

end TcpLayerTopDataProcSnd
