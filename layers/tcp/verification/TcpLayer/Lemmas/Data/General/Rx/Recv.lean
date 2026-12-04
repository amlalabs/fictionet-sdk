import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Scoreboard

/-! # `RecvOk` of the open-row decision (`TcpLayerTopDataGeneralRxRecv`)

`recvOk_open`: the decision `openRx` on a row in a synchronized state other
than TIME-WAIT meets `RecvOk`, given the parts that depend on what was done
with the segment (`ActionOk`, `ReceiveQueueOk`, `RttmOk`, the CE rules) and the
facts of the log the row stands for: the synchronized phase, the timestamp
agreement and state (`TsSync`), RCV.NXT, the windows announced (`InWindowOk`)
and the receive-window bound.

`pawsTsInput_open`, `invalidateOk_open`, `rcvNxtOk_open`,
`receiveQueueOk_unprocessed` and `rttmOk_none` are the parts that hold
whatever the action.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostCalls
open TcpLayerTopDataGeneralRx

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralRxRecv

variable {B E : Type}

theorem optionChoice_head {α : Type} (l : List α) : OptionChoice l l.head? := by
  cases l with
  | nil => rfl
  | cons v vs => exact List.mem_cons_self ..

theorem pawsTsInput_open (a : Agreed) (p : List Event) (c : conn.Conn B E) (s : Segment)
    (hts_now : tsOkNow a p = rxTsOn c) :
    PawsTsInput (tsOkNow a p) s (rxTsVal c s) := by
  unfold PawsTsInput rxTsVal
  rw [hts_now]
  cases rxTsOn c
  · rfl
  · exact optionChoice_head _

theorem invalidateOk_open (a : Agreed) (p : List Event) (c : conn.Conn B E) (x : Rx)
    (hts_now : tsOkNow a p = rxTsOn c)
    (hts_some : rxTsOn c = true → (tsState a p).isSome = true)
    (hts_sync : rxTsOn c = true → ∀ tc, tsState a p = some tc → TsSync c tc)
    (hlr_le : ∀ tc, tsState a p = some tc → tc.lastRecordMs ≤ tc.lastSegmentMs)
    (hpaws : a.pawsEnabled = true)
    (ht : x.t = c.now.val) (htv : x.d.tsVal = rxTsVal c x.seg)
    (hinv : x.d.invalidate = rxInv c x.seg) :
    InvalidateOk a p x := by
  unfold InvalidateOk
  cases htc : tsState a p with
  | none =>
    rw [hinv]
    cases hon : rxTsOn c
    · simp [rxInv, hon]
    · have h := hts_some hon; rw [htc] at h; cases h
  | some tc =>
    dsimp only
    rw [hpaws, hts_now, Bool.true_and]
    cases hon : rxTsOn c with
    | false =>
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [hinv]; simp [rxInv, hon]
    | true =>
      obtain ⟨-, -, hlr, -⟩ := hts_sync hon tc htc
      have hle := hlr_le tc htc
      cases hrst : x.seg.header.flags.rst with
      | true =>
        simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        rw [hinv]; simp [rxInv, hrst]
      | false =>
        simp only [Bool.not_false, Bool.and_self, ↓reduceIte]
        refine ⟨fun ⟨hidle, v, hv, _⟩ => ?_, fun hi => ?_⟩
        · rw [hinv]
          have hne : x.seg.tsValues ≠ [] := by
            intro h0; rw [htv] at hv; simp [rxTsVal, hon, h0] at hv
          simp only [rxInv, hon, hrst, rxIdle, Bool.true_and, Bool.not_false,
            Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff]
          refine ⟨hne, ?_⟩
          rw [← hlr, ← ht]; omega
        · rw [hinv] at hi
          simp only [rxInv, rxIdle, Bool.and_eq_true, decide_eq_true_eq] at hi
          rw [hlr, ht]; exact hi.2

theorem rcvNxtOk_open (a : Agreed) (p : List Event) (c : conn.Conn B E) (rs : ReceiveState)
    (hrs : receiveState a p = some rs) (hnext : rs.next = rxRcvNxt c) :
    RcvNxtOk a p (rxRcvNxt c) := by
  unfold RcvNxtOk; rw [hrs]; exact hnext.symm

/-- A segment that is not processed keeps the out-of-order queue as it was. -/
theorem receiveQueueOk_unprocessed (a : Agreed) (p : List Event) (x : Rx) (rs : ReceiveState)
    (hrs : receiveState a p = some rs) (hact : x.d.action ≠ .process) (hq : x.d.queued = rs.queued) :
    ReceiveQueueOk a p x := by
  unfold ReceiveQueueOk receiveArrival
  have htk : x.taken = false := by
    unfold Rx.taken
    have : (x.d.action == .process) = false := by simpa using hact
    rw [this, Bool.and_false]
  rw [htk, hrs]
  simp only [Bool.not_false, ↓reduceIte]
  intro y hy; rw [hq] at hy; exact hy

theorem rttmOk_none (net : Network) (cfg : LocalConfig) (a : Agreed) (p : List Event) (x : Rx)
    (h : x.d.rttSampleTicks = none) : RttmOk net cfg a p x := by
  unfold RttmOk; rw [h]; trivial

/-- `RecvOk` of the decision on an open row. -/
theorem recvOk_open_with_throttle (net : Network) (rb : Usize) (key : Std.Array U8 32#usize)
    (a : Agreed) (p : List Event) (c : conn.Conn B E)
    (t : Nat) (bts : Bytes) (arv : Arrival) (act : RxAction) (ceHon : Bool)
    (q : List UInt32) (samp : Option UInt32) (throttled : Bool) (rs : ReceiveState)
    (hrecv : Received net bts (.accept arv.segment))
    (hph : phase a p = .synchronized)
    (hps : (peerSyn p).isSome = true) (hpaws : a.pawsEnabled = true)
    (hts_now : tsOkNow a p = rxTsOn c)
    (hts_some : rxTsOn c = true → (tsState a p).isSome = true)
    (hts_sync : rxTsOn c = true → ∀ tc, tsState a p = some tc → TsSync c tc)
    (hlr_le : ∀ tc, tsState a p = some tc → tc.lastRecordMs ≤ tc.lastSegmentMs)
    (ht : t = c.now.val)
    (hrs : receiveState a p = some rs) (hnext : rs.next = rxRcvNxt c)
    (hinw : InWindowOk { rcvNxt := rxRcvNxt c, rcvWnd := rxRcvWnd c, sentAcks := sentAcks a p }
      arv.segment (rxInWin c arv.segment))
    (hwnd : rxRcvWnd c < 65536 * 2 ^ rcvShiftNow a p)
    (hhs : isHandshakeSyn p (openRxWithThrottle c t bts arv act ceHon q samp throttled) = false)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hverd : rxMissing c arv.segment = true → missingTs a p (openRxWithThrottle c t bts arv act ceHon q samp throttled) = true)
    (hact : ActionOk (tcpLocalConfigOf rb key) a p (openRxWithThrottle c t bts arv act ceHon q samp throttled))
    (hrq : ReceiveQueueOk a p (openRxWithThrottle c t bts arv act ceHon q samp throttled))
    (hrttm : RttmOk net (tcpLocalConfigOf rb key) a p (openRxWithThrottle c t bts arv act ceHon q samp throttled))
    (hce1 : ceHon = true → arv.ce = true ∧ arv.segment.header.flags.rst = false)
    (hce2 : arv.ce = true → rxVerd c arv.segment = .accept → act = .process →
      arv.segment.data ≠ [] → ecnRequired p = true → ceHon = true) :
    RecvOk net (tcpLocalConfigOf rb key) a p (openRxWithThrottle c t bts arv act ceHon q samp throttled) := by
  set x := openRxWithThrottle c t bts arv act ceHon q samp throttled with hx
  have hsy : synced a p = true := by unfold synced; rw [hph]
  have hseg : x.seg = arv.segment := rfl
  unfold RecvOk
  simp only [hsy, hhs, Bool.false_eq_true, ↓reduceIte, true_implies, false_implies]
  rw [show (discardsSyn x.arrival || (x.seg.header.flags.syn && net.localGroup)) = false from hdisc]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨hrecv, ?_, pawsTsInput_open a p c arv.segment hts_now, ?_,
    invalidateOk_open a p c x hts_now hts_some hts_sync hlr_le hpaws ht rfl rfl,
    hrq, hrttm, hact, fun h => ⟨(hce1 h).1, trivial, (hce1 h).2⟩, fun h => absurd h (by decide), hinw,
    rcvNxtOk_open a p c rs hrs hnext, hwnd, fun h1 h2 h3 h4 h5 => hce2 h1 h2 h3 h4 h5⟩
  · show (if arv.segment.header.flags.rst then OptionChoice (arv.segment.tsValues.map (·.2))
        (rxRstEcho arv.segment) else rxRstEcho arv.segment = none)
    unfold rxRstEcho
    cases arv.segment.header.flags.rst
    · rfl
    · exact optionChoice_head _
  · show rxVerd c arv.segment = (rxEffect a (tsState a p) p x).1 ∨
      (rxVerd c arv.segment = .dropMissingTs ∧ missingTs a p x = true)
    cases hm : rxMissing c arv.segment with
    | true =>
      right
      exact ⟨by simp [rxVerd, hm], hverd hm⟩
    | false =>
      left
      exact (rxEffect_open_verdict a p c x hps hpaws hts_now hts_some hts_sync rfl rfl rfl hm).symm

/-- `RecvOk` of the decision on an open row. -/
theorem recvOk_open (net : Network) (rb : Usize) (key : Std.Array U8 32#usize)
    (a : Agreed) (p : List Event) (c : conn.Conn B E)
    (t : Nat) (bts : Bytes) (arv : Arrival) (act : RxAction) (ceHon : Bool)
    (q : List UInt32) (samp : Option UInt32) (rs : ReceiveState)
    (hrecv : Received net bts (.accept arv.segment))
    (hph : phase a p = .synchronized)
    (hps : (peerSyn p).isSome = true) (hpaws : a.pawsEnabled = true)
    (hts_now : tsOkNow a p = rxTsOn c)
    (hts_some : rxTsOn c = true → (tsState a p).isSome = true)
    (hts_sync : rxTsOn c = true → ∀ tc, tsState a p = some tc → TsSync c tc)
    (hlr_le : ∀ tc, tsState a p = some tc → tc.lastRecordMs ≤ tc.lastSegmentMs)
    (ht : t = c.now.val)
    (hrs : receiveState a p = some rs) (hnext : rs.next = rxRcvNxt c)
    (hinw : InWindowOk { rcvNxt := rxRcvNxt c, rcvWnd := rxRcvWnd c, sentAcks := sentAcks a p }
      arv.segment (rxInWin c arv.segment))
    (hwnd : rxRcvWnd c < 65536 * 2 ^ rcvShiftNow a p)
    (hhs : isHandshakeSyn p (openRx c t bts arv act ceHon q samp) = false)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hverd : rxMissing c arv.segment = true → missingTs a p (openRx c t bts arv act ceHon q samp) = true)
    (hact : ActionOk (tcpLocalConfigOf rb key) a p (openRx c t bts arv act ceHon q samp))
    (hrq : ReceiveQueueOk a p (openRx c t bts arv act ceHon q samp))
    (hrttm : RttmOk net (tcpLocalConfigOf rb key) a p (openRx c t bts arv act ceHon q samp))
    (hce1 : ceHon = true → arv.ce = true ∧ arv.segment.header.flags.rst = false)
    (hce2 : arv.ce = true → rxVerd c arv.segment = .accept → act = .process →
      arv.segment.data ≠ [] → ecnRequired p = true → ceHon = true) :
    RecvOk net (tcpLocalConfigOf rb key) a p (openRx c t bts arv act ceHon q samp) :=
  recvOk_open_with_throttle net rb key a p c t bts arv act ceHon q samp false rs
    hrecv hph hps hpaws hts_now hts_some hts_sync hlr_le ht hrs hnext hinw hwnd hhs
    hdisc hverd hact hrq hrttm hce1 hce2

end TcpLayerTopDataGeneralRxRecv
