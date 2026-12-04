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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.Proc.RecvOk.RttmOkOpen
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Data.Reclaim.Core.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerAcceptable (inRange32_eq)
open TcpLayerArrive (ofNat32 le32_nat lt32_nat paws_accept_gen)
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx TcpLayerTopDataProcSnd

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataProcRecvOk

private theorem le32_self_true (x : UInt32) : le32 x x = true := by
  rw [le32_nat]
  have hx : x.toNat < 4294967296 := x.toBitVec.isLt
  rw [show x.toNat + 4294967296 - x.toNat = 4294967296 by omega]
  decide

theorem sentAcks_inRange_of_remainingWindow_le (a : Agreed) (p : List Event)
    (n : UInt32) (W : Nat)
    (hrem : ∀ sa ∈ sentAcks a p, ∀ r, remainingWindow n sa = some r →
      r.1 = n ∧ r.2 ≤ W) :
    ∀ w ∈ sentAcks a p, ∀ y, le32 n y = true → inRange32 w.1 w.2 y = true →
      inRange32 n W y = true := by
  intro w hw y hny hwy
  have hle_wn : le32 w.1 n = true := by
    cases hle : le32 w.1 n with
    | true => rfl
    | false =>
      have hrw : remainingWindow n w = some w := by simp [remainingWindow, hle]
      obtain ⟨hw1, _⟩ := hrem w hw w hrw
      rw [hw1, le32_self_true] at hle
      cases hle
  have hwn_lt : (n - w.1).toNat < 2147483648 := by
    rw [le32_nat, decide_eq_true_eq] at hle_wn
    rw [UInt32.toNat_sub]
    simp only [Nat.reducePow]
    have hw1 : w.1.toNat < 4294967296 := w.1.toBitVec.isLt
    have hn : n.toNat < 4294967296 := n.toBitVec.isLt
    have heq : (4294967296 - w.1.toNat + n.toNat) % 4294967296 =
        (n.toNat + 4294967296 - w.1.toNat) % 4294967296 := by congr 1; omega
    omega
  have hny_lt : (y - n).toNat < 2147483648 := by
    rw [le32_nat, decide_eq_true_eq] at hny
    rw [UInt32.toNat_sub]
    simp only [Nat.reducePow]
    have hy : y.toNat < 4294967296 := y.toBitVec.isLt
    have hn : n.toNat < 4294967296 := n.toBitVec.isLt
    have heq : (4294967296 - n.toNat + y.toNat) % 4294967296 =
        (y.toNat + 4294967296 - n.toNat) % 4294967296 := by congr 1; omega
    omega
  have hwy_lt : (y - w.1).toNat < w.2 := by
    rw [inRange32_eq, decide_eq_true_eq] at hwy
    rw [UInt32.toNat_sub]
    simp only [Nat.reducePow]
    have hw1 : w.1.toNat < 4294967296 := w.1.toBitVec.isLt
    have hy : y.toNat < 4294967296 := y.toBitVec.isLt
    have heq : (4294967296 - w.1.toNat + y.toNat) % 4294967296 =
        (y.toNat + 4294967296 - w.1.toNat) % 4294967296 := by congr 1; omega
    omega
  have hadd_eq : (y - w.1).toNat = (n - w.1).toNat + (y - n).toNat := by
    have hbv : y - w.1 = (n - w.1) + (y - n) := by
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      simp only [UInt32.toBitVec_sub, UInt32.toBitVec_add, BitVec.toNat_sub, BitVec.toNat_add, Nat.reducePow]
      have hw1 : w.1.toBitVec.toNat < 4294967296 := w.1.toBitVec.isLt
      have hn : n.toBitVec.toNat < 4294967296 := n.toBitVec.isLt
      have hy : y.toBitVec.toNat < 4294967296 := y.toBitVec.isLt
      omega
    rw [hbv, UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hused_lt : (n - w.1).toNat < w.2 := by omega
  have hrw : remainingWindow n w = some (n, w.2 - (n - w.1).toNat) := by
    simp [remainingWindow, hle_wn, hused_lt]
  obtain ⟨_, hrem_le⟩ := hrem w hw (n, w.2 - (n - w.1).toNat) hrw
  rw [inRange32_eq, decide_eq_true_eq]
  have hy_sub : (y.toNat + 4294967296 - n.toNat) % 4294967296 = (y - n).toNat := by
    rw [UInt32.toNat_sub]; simp only [Nat.reducePow]
    have hy : y.toNat < 4294967296 := y.toBitVec.isLt
    have hn : n.toNat < 4294967296 := n.toBitVec.isLt
    congr 1; omega
  omega

/-! ## PAWS / `PawsTsInput` / `InvalidateOk` / `rxEffect` / `tsState` step -/

theorem pawsTsInput_head (neg : Bool) (s : Segment) :
    PawsTsInput neg s (if neg then s.tsValues.head?.map (·.1) else none) := by
  unfold PawsTsInput
  cases neg with
  | false => rfl
  | true =>
    simp only [↓reduceIte]
    cases h : s.tsValues with
    | nil => simp [OptionChoice]
    | cons hd tl => simp [OptionChoice]

theorem invalidateOk_of_sync (a : Agreed) (p : List Event) (x : Rx)
    (htimes : TimesOk p)
    (hinv : x.d.invalidate =
      match tsState a p with
      | some c =>
        if a.pawsEnabled && tsOkNow a p && !x.seg.header.flags.rst then
          decide (tsIdleLimitMs < x.t - c.lastRecordMs)
        else false
      | none => false) :
    InvalidateOk a p x := by
  unfold InvalidateOk
  cases hts : tsState a p with
  | none =>
    simp only [hts] at hinv
    exact hinv
  | some c =>
    simp only [hts] at hinv
    by_cases hcond : (a.pawsEnabled && tsOkNow a p && !x.seg.header.flags.rst) = true
    · simp only [hcond, ↓reduceIte] at hinv ⊢
      have hrec_le := (tsState_lastRecord_le_lastSegment a p htimes c hts).1
      refine ⟨fun ⟨hidle, _⟩ => ?_, fun h => ?_⟩
      · rw [hinv, decide_eq_true_eq]; omega
      · rw [hinv, decide_eq_true_eq] at h; exact h
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hinv ⊢
      exact hinv

theorem rxEffect_and_tsState_snoc_sync_tsOff (a : Agreed) (p : List Event) (x : Rx)
    (hpeer : (peerSyn p).isSome = true)
    (htsOff : tsOkNow a p = false)
    (hno_syn : x.seg.header.flags.syn = false) :
    (rxEffect a (tsState a p) p x).1 = (if x.d.inWindow then .accept else .outsideWindow) ∧
    tsState a (p ++ [.received x]) =
      (tsState a p).map (fun c => { c with lastSegmentMs := x.t }) := by
  have hps_none : (peerSyn p).isNone = false := by
    cases h : peerSyn p <;> simp [h] at hpeer ⊢
  have hhs_false : isHandshakeSyn p x = false := by
    unfold isHandshakeSyn Segment.isInitialSyn Segment.isSynAck
    simp [hno_syn]
  have hstep : tsState a (p ++ [.received x]) = (rxEffect a (tsState a p) p x).2 := by
    unfold tsState
    rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rfl
  rw [hstep]
  unfold rxEffect
  simp only [hps_none, Bool.false_eq_true, ↓reduceIte]
  cases tsState a p with
  | none => simp [hhs_false]
  | some c => simp [htsOff]

/-! ## `ActionOk`, `RttmOk`, `RecvOk`, and `ValidTraceUntimed` for open `.process` arrivals -/

theorem actionOk_process_open_nofin (cfg : LocalConfig) (a : Agreed) (p : List Event) (x : Rx)
    (hph : phase a p = .synchronized)
    (hno_rst : x.seg.header.flags.rst = false)
    (hno_syn : x.seg.header.flags.syn = false)
    (hack : x.seg.header.flags.ack = true)
    (hverd : x.d.verdict = .accept)
    (hin : x.d.inWindow = true)
    (hact : x.d.action = .process)
    (hack_ok : ackAction cfg.rfc5961Ack false (sndState a p).una (sndState a p).nxt
      (cfg.maxSndWndCap.getD (sndState a p).maxWnd) x.seg.header.ack = .process) :
    ActionOk cfg a p x := by
  have hne_sr : (Phase.synchronized == Phase.synReceived) = false := rfl
  unfold ActionOk
  simp only [hph, hno_rst, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  right
  simp only [hverd, hin, ↓reduceIte, Bool.false_eq_true, false_and, reduceCtorEq]
  unfold SyncedActionOk
  simp only [hph, hne_sr, hno_rst, hno_syn, hack, Bool.false_eq_true, Bool.true_eq_false,
    ↓reduceIte, Bool.false_and, false_and]
  rw [hact, hack_ok]

theorem actionOk_process_zeroWnd_open (cfg : LocalConfig) (a : Agreed) (p : List Event) (x : Rx)
    (hph : phase a p = .synchronized)
    (hno_rst : x.seg.header.flags.rst = false)
    (hno_syn : x.seg.header.flags.syn = false)
    (hack : x.seg.header.flags.ack = true)
    (hverd : x.d.verdict = .outsideWindow)
    (hin : x.d.inWindow = false)
    (hwnd0 : x.d.rcvWnd = 0)
    (hseq : x.seg.header.seq = x.d.rcvNxt)
    (hact : x.d.action = .process)
    (hack_ok : ackAction cfg.rfc5961Ack false (sndState a p).una (sndState a p).nxt
      (cfg.maxSndWndCap.getD (sndState a p).maxWnd) x.seg.header.ack = .process) :
    ActionOk cfg a p x := by
  have hne_sr : (Phase.synchronized == Phase.synReceived) = false := rfl
  have hsync : SyncedActionOk cfg a p x x.d.action := by
    unfold SyncedActionOk
    simp only [hph, hne_sr, hno_rst, hno_syn, hack, Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte, Bool.false_and, false_and]
    rw [hact, hack_ok]
  unfold ActionOk
  simp only [hph, hno_rst, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  right
  simp only [hverd, hin, hwnd0, hno_rst, hno_syn, hseq, Bool.false_eq_true, ↓reduceIte,
    false_and, true_and, false_or, reduceCtorEq]
  by_cases hurg : x.seg.header.flags.urg = true
  · simp only [hurg, ↓reduceIte]; exact hsync
  · simp only [hurg, ↓reduceIte]
    exact Or.inr ⟨Or.inl trivial, hsync⟩

theorem recvOk_process_open_nofin (net : Network) (cfg : LocalConfig) (a : Agreed)
    (p : List Event) (x : Rx) (rs : ReceiveState)
    (hph : phase a p = .synchronized)
    (hno_rst : x.seg.header.flags.rst = false)
    (hno_syn : x.seg.header.flags.syn = false)
    (hdec : Received net x.bytes (.accept x.seg))
    (hrst_echo : x.d.rstEcho = none)
    (hts_in : PawsTsInput (tsOkNow a p) x.seg x.d.tsVal)
    (hverd_eq : x.d.verdict = (rxEffect a (tsState a p) p x).1)
    (hinv : InvalidateOk a p x)
    (hrq : ReceiveQueueOk a p x)
    (hrttm : RttmOk net cfg a p x)
    (hact_ok : ActionOk cfg a p x)
    (hce_only : x.d.ceHonored = true → x.ce = true)
    (hce_req : x.ce = true → x.d.verdict = .accept → x.seg.data ≠ [] →
      ecnRequired p = true → x.d.ceHonored = true)
    (hrs : receiveState a p = some rs)
    (hrn : x.d.rcvNxt = rs.next)
    (hin_ok : InWindowOk { rcvNxt := x.d.rcvNxt, rcvWnd := x.d.rcvWnd, sentAcks := sentAcks a p }
      x.seg x.d.inWindow)
    (hwnd_lt : x.d.rcvWnd < 65536 * 2 ^ rcvShiftNow a p) :
    RecvOk net cfg a p x := by
  have hsy : synced a p = true := by unfold synced; rw [hph]
  have hhs_false : isHandshakeSyn p x = false := by
    unfold isHandshakeSyn Segment.isInitialSyn Segment.isSynAck
    simp [hno_syn]
  have hdisc_false : (discardsSyn x.arrival || (x.seg.header.flags.syn && net.localGroup)) = false := by
    unfold discardsSyn; simp [hno_syn]
  unfold RecvOk
  simp only [hsy, hno_rst, hhs_false, hdisc_false, Bool.false_eq_true, Bool.true_eq_false,
    ↓reduceIte, true_implies, false_implies]
  refine ⟨hdec, hrst_echo, hts_in, Or.inl hverd_eq, hinv, hrq, hrttm, hact_ok,
    fun hce => ⟨hce_only hce, trivial, trivial⟩,
    trivial,
    hin_ok,
    by unfold RcvNxtOk; rw [hrs]; exact hrn,
    hwnd_lt,
    fun hce hv _ hne hecn => hce_req hce hv hne hecn⟩

theorem validTraceUntimed_snoc_process_open {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {a : Agreed} {p : List Event} {x : Rx}
    (hvalid : ValidTraceUntimed cfgOf secret net tolPpm a p)
    (hend : ended p = false)
    (hnar : awaitingRstClose p = false)
    (hnpa : pendingAbort a p = false)
    (hnla : lastAck a p = false)
    (hntw : timeWait a p = false)
    (hports : ConnectionPortsOk (p ++ [.received x]))
    (hcap_none : (cfgOf secret).maxSndWndCap = none)
    (htime : ∀ last, p.getLast? = some last → last.time ≤ x.t)
    (hno_syn : x.seg.header.flags.syn = false)
    (hsettled : crossingSyns p = true → crossingOptionsSettled p = true)
    (hrecv : RecvOk net (cfgOf secret) a p x) :
    ValidTraceUntimed cfgOf secret net tolPpm a (p ++ [.received x]) := by
  have hag0 : AgreedOk net.version (cfgOf secret).rcvShiftWanted p a :=
    TcpLayerTopDataReclaimCore.agreedOk_of_validUntimed hvalid
  have hag1 := (agreedOk_snoc_process_open net.version (cfgOf secret).rcvShiftWanted p x a
    hno_syn hsettled hag0).1
  have hev : EventOk net (cfgOf secret) a (p, .received x) :=
    ⟨hag1,
     hend,
     (fun h => by rw [hnar] at h; cases h),
     (fun h => by rw [hnpa] at h; cases h),
     (fun h => by rw [hnla] at h; cases h),
     (fun h => by rw [hntw] at h; cases h),
     hrecv⟩
  exact validTraceUntimed_snoc_received hvalid hports
    (fun cap hc => by rw [hcap_none] at hc; cases hc) htime hev

#print axioms sentAcks_inRange_of_remainingWindow_le
#print axioms pawsTsInput_head
#print axioms invalidateOk_of_sync
#print axioms rxEffect_and_tsState_snoc_sync_tsOff
#print axioms actionOk_process_open_nofin
#print axioms actionOk_process_zeroWnd_open
#print axioms recvOk_process_open_nofin
#print axioms validTraceUntimed_snoc_process_open

end TcpLayerTopDataProcRecvOk
