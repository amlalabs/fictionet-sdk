import TcpProtoSpec.SendStream
import TcpProtoSpec.Progress
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Lists.RecvOctetsHeldSubsetQueued
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx TcpLayerTopDataArriveRfcCore
open TcpLayerTopDataProcPos

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataProcSnd

open TcpLayerArrive (ofNat32 le32_nat lt32_nat)
open TcpLayerTopDataRfcRx (withPrefix_snoc)

/-! # Phase 2 arrival: open-row `.process` RFC send-side, state-flag, ECN, and observer steps

Pure `TcpProtoSpec` and `EndpointTraceUntimed` step lemmas for appending an accepted
no-SYN, no-RST, no-FIN `.process` arrival (`x.d.action = .process`, `x.d.verdict = .accept`)
on a synchronized open data row (`Established | FinWait1 | FinWait2 | CloseWait`).
-/

private theorem lt32_self_false (u : UInt32) : lt32 u u = false := by
  rw [lt32_nat]
  have hu : u.toNat < 4294967296 := u.toBitVec.isLt
  rw [show u.toNat + 4294967296 - u.toNat = 4294967296 by omega]
  decide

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

#print axioms sndState_snoc_process_open
#print axioms acksNew_iff_open
#print axioms ackedStreamOffset_snoc_process_open
#print axioms established_and_phase_snoc_process_open
#print axioms ecn_observers_snoc_process_open
end TcpLayerTopDataProcSnd
