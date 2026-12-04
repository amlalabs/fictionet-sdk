import TcpProtoSpec.ResetProgress
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Data.AgreedIndep
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Event.Common
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing

/-! # Two `Agreed` values that read a log the same (`Same`)

A connection log is read with one `Agreed` value, but the values a crossed
handshake ends with (RFC 7323 sections 2.2 and 3.2) may be fixed only by the
peer's `<SYN,ACK>`, after segments were processed. Every rule of the log reads
the `Agreed` value through what is in force at a prefix: SendMSS
(`sendMssNow`), the window shifts once both sides offered scaling
(`rcvShiftNow`, `sndShiftNow`), Snd.TS.OK once both sides offered Timestamps
(`tsOkNow`), and the local PAWS policy. `Same a a' p` says that on `p` these
agree: the same SendMSS and PAWS policy, the same Snd.TS.OK unless no SYN of
the peer in `p` carried a TSopt, the same shifts unless no SYN of the peer in
`p` carried a Window Scale option.

* `Same`, closed under taking a prefix (`same_append_left`).
* `sendMssNow`, `rcvShiftNow`, `sndShiftNow`, `tsOkNow` read the same
  (`*_same`).
* The folds over the log: `sndState`, `sentAcks`, `receiveState`, `tsState`.
-/

open TcpProtoSpec

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopAgreedSameBase

/-- `a` and `a'` read `p` the same. -/
structure Same (a a' : Agreed) (p : List Event) : Prop where
  mss : a.sendMss = a'.sendMss
  paws : a.pawsEnabled = a'.pawsEnabled
  ts : a.tsOk = a'.tsOk ∨ (peerSyns p).any (fun s => !s.tsValues.isEmpty) = false
  ws : (a.rcvShift = a'.rcvShift ∧ a.sndShift = a'.sndShift) ∨
    (peerSyns p).any (fun s => !s.wsValues.isEmpty) = false

theorem any_false_of_append {p q : List Event} {f : Segment → Bool}
    (h : (peerSyns (p ++ q)).any f = false) : (peerSyns p).any f = false := by
  cases hp : (peerSyns p).any f with
  | false => rfl
  | true => rw [TcpLayerTopRowReads.peerSyns_any_append p q f hp] at h; cases h

theorem same_append_left {a a' : Agreed} {p q : List Event} (h : Same a a' (p ++ q)) :
    Same a a' p :=
  ⟨h.mss, h.paws, h.ts.imp id any_false_of_append, h.ws.imp id any_false_of_append⟩

theorem same_symm {a a' : Agreed} {p : List Event} (h : Same a a' p) : Same a' a p :=
  ⟨h.mss.symm, h.paws.symm, h.ts.imp Eq.symm id,
    h.ws.imp (fun h => ⟨h.1.symm, h.2.symm⟩) id⟩

theorem same_refl (a : Agreed) (p : List Event) : Same a a p :=
  ⟨rfl, rfl, Or.inl rfl, Or.inl ⟨rfl, rfl⟩⟩

variable {a a' : Agreed}

theorem same_take_base {tr : List Event} (hp : Same a a' tr) (n : Nat) : Same a a' (tr.take n) := by
  rw [← List.take_append_drop n tr] at hp
  exact same_append_left hp

theorem same_dropLast_base {tr : List Event} (hp : Same a a' tr) : Same a a' tr.dropLast := by
  rw [List.dropLast_eq_take]; exact same_take_base hp _

theorem same_of_mem_withPrefix_base {tr : List Event} (hp : Same a a' tr)
    {pe : List Event × Event} (h : pe ∈ withPrefix tr) : Same a a' (pe.1 ++ [pe.2]) := by
  obtain ⟨rest, hr⟩ := TcpLayerTopHandshakeSynSentAgreedEventCommon.mem_withPrefix_split h
  rw [hr, show pe.1 ++ pe.2 :: rest = (pe.1 ++ [pe.2]) ++ rest by simp] at hp
  exact same_append_left hp

theorem same_fst_of_mem_withPrefix_base {tr : List Event} (hp : Same a a' tr)
    {pe : List Event × Event} (h : pe ∈ withPrefix tr) : Same a a' pe.1 :=
  same_append_left (same_of_mem_withPrefix_base hp h)

/-- The congruence every log fold uses: the steps agree on each entry of a log
`a` and `a'` read the same. -/
theorem foldl_withPrefix_congr_base {β : Type} {tr : List Event} (hp : Same a a' tr)
    {f g : β → List Event × Event → β}
    (h : ∀ b pe, Same a a' (pe.1 ++ [pe.2]) → f b pe = g b pe) (init : β) :
    (withPrefix tr).foldl f init = (withPrefix tr).foldl g init :=
  TcpLayerTopHandshakeSynSentAgreedEventCommon.foldl_congr_mem _
    (fun b pe hm => h b pe (same_of_mem_withPrefix_base hp hm)) init

/-! ## What is in force -/

theorem windowScaleSeen_false {p : List Event}
    (h0 : (peerSyns p).any (fun s => !s.wsValues.isEmpty) = false) : windowScaleSeen p = false := by
  unfold windowScaleSeen; rw [h0, Bool.and_false]

theorem rcvShiftNow_same (a a' : Agreed) {p : List Event} (h : Same a a' p) :
    rcvShiftNow a p = rcvShiftNow a' p := by
  unfold rcvShiftNow
  rcases h.ws with ⟨h1, -⟩ | h0
  · rw [h1]
  · simp [windowScaleSeen_false h0]

theorem sndShiftNow_same (a a' : Agreed) {p : List Event} (h : Same a a' p) :
    sndShiftNow a p = sndShiftNow a' p := by
  unfold sndShiftNow
  rcases h.ws with ⟨-, h1⟩ | h0
  · rw [h1]
  · simp [windowScaleSeen_false h0]

theorem tsOkNow_same (a a' : Agreed) {p : List Event} (h : Same a a' p) :
    tsOkNow a p = tsOkNow a' p := by
  unfold tsOkNow
  rcases h.ts with h1 | h0
  · rw [h1]
  · rw [h0]; simp

theorem sendMssNow_same (v : IpVersion) (a a' : Agreed) {p : List Event} (h : Same a a' p) :
    sendMssNow v a p = sendMssNow v a' p := by
  unfold sendMssNow; rw [h.mss]

/-! ## The send state -/

theorem sndStep_base {q : List Event} {e : Event} (h : Same a a' q) (st : SndState) :
    sndStep a st (q, e) = sndStep a' st (q, e) := by
  cases e <;> simp only [sndStep, sndShiftNow_same a a' h]

theorem sndState_agreed_same (a a' : Agreed) (p : List Event) (h : Same a a' p) :
    sndState a p = sndState a' p := by
  unfold sndState
  refine foldl_withPrefix_congr_base h (fun st pe hpe => ?_) _
  obtain ⟨q, e⟩ := pe
  exact sndStep_base (same_append_left hpe) st

/-- The zero-window regime reads the send state only. -/
theorem zeroWindowRegime_agreed_same (a a' : Agreed) {p : List Event} (h : Same a a' p) :
    zeroWindowRegime a p = zeroWindowRegime a' p := by
  simp only [zeroWindowRegime, adoptedZero, effectiveWindow, sndState_agreed_same a a' p h]

/-! ## The announced windows and the receive state -/

theorem sentAcks_agreed_same (a a' : Agreed) (p : List Event) (h : Same a a' p) :
    sentAcks a p = sentAcks a' p := by
  unfold sentAcks
  refine foldl_withPrefix_congr_base h (fun w pe hpe => ?_) []
  simp only [rcvShiftNow_same a a' (same_append_left hpe)]

theorem receivePositions_agreed_same (a a' : Agreed) {p : List Event} (h : Same a a' p) (r : Rx) :
    receivePositions a p r = receivePositions a' p r := by
  unfold receivePositions; simp only [sentAcks_agreed_same a a' p h]

theorem receiveArrival_agreed_same (a a' : Agreed) {p : List Event} (h : Same a a' p)
    (st : Option ReceiveState) (r : Rx) :
    receiveArrival a p st r = receiveArrival a' p st r := by
  unfold receiveArrival
  simp only [receivePositions_agreed_same a a' h,
    TcpLayerTopDataAgreedIndep.established_agreed_indep a a' (p ++ [.received r])]

theorem receiveStep_base {q : List Event} {e : Event} (h : Same a a' q) (st : Option ReceiveState) :
    receiveStep a st (q, e) = receiveStep a' st (q, e) := by
  cases e <;> simp only [receiveStep, receiveArrival_agreed_same a a' h]

theorem receiveState_agreed_same (a a' : Agreed) (p : List Event) (h : Same a a' p) :
    receiveState a p = receiveState a' p := by
  unfold receiveState
  refine foldl_withPrefix_congr_base h (fun st pe hpe => ?_) _
  obtain ⟨q, e⟩ := pe
  exact receiveStep_base (same_append_left hpe) st

/-! ## The timestamp state -/

theorem rxEffect_agreed_same (a a' : Agreed) {p : List Event} {x : Rx}
    (h : Same a a' (p ++ [.received x])) (c : Option TsConn) :
    rxEffect a c p x = rxEffect a' c p x := by
  have h1 := same_append_left h
  unfold rxEffect
  simp only [tsOkNow_same a a' h, tsOkNow_same a a' h1, h.paws]

theorem tsStep_base {q : List Event} {e : Event} (h : Same a a' (q ++ [e])) (c : Option TsConn) :
    tsStep a c (q, e) = tsStep a' c (q, e) := by
  cases e with
  | received x =>
    show (rxEffect a c q x).2 = (rxEffect a' c q x).2
    rw [rxEffect_agreed_same a a' h c]
  | _ => rfl

theorem tsState_agreed_same (a a' : Agreed) (p : List Event) (h : Same a a' p) :
    tsState a p = tsState a' p := by
  unfold tsState
  refine foldl_withPrefix_congr_base h (fun c pe hpe => ?_) _
  obtain ⟨q, e⟩ := pe
  exact tsStep_base hpe c

end TcpLayerTopAgreedSameBase
