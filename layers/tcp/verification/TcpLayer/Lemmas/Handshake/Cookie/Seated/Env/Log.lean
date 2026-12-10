import TcpLayer.Lemmas.Handshake.Cookie.Seated.Proto
import TcpLayer.Lemmas.Data.Proc.RecvOk.RttmOkOpen

/-!
# More of the seated log `[.received r, .sent s]`

What the SYN-RECEIVED classifier and the go lemmas read of the log of a
seated cookie connection (RFC 4987 §3.6) beyond `Proto.lean`: the rebuilt
<SYN> and <SYN,ACK> under P4's `Shape`.

* `maxWnd_rs`: MAX.SND.WND is the rebuilt <SYN>'s window, unscaled (RFC 9293
  §3.10.7.4 fifth check; RFC 7323 §2.2), counted when our SYN answered it.
* `invalidAckAt_rs`: no invalid-ACK pacing attempt yet (the <SYN> came
  before SYN-RECEIVED).
* `relistens_rs`: a passive open with no CLOSE goes back to LISTEN
  (§3.10.7.4).
* `tsOkNow_rs`, `sndShiftNow_zero`, `rcvShiftNow_zero`: no Timestamps and no
  window shift in force when the agreement has none.
* `tsState_rs_le`: the timestamp state, if any, recorded no later than the
  last segment.
* `acksRx_rs`: the <SYN,ACK> acknowledges the <SYN> (SEG.ACK = SEG.SEQ+1 of
  the <SYN>, RCV.NXT after it).
-/

set_option autoImplicit false

namespace TcpLayerCookieSeatedPremises

open TcpProtoSpec TcpLayerCookieTrace

variable {r : Rx} {s : Tx} {y : Rx}

/-- MAX.SND.WND after the <SYN,ACK>: the <SYN>'s window, unscaled. -/
theorem maxWnd_rs (a : Agreed) (sh : Shape r s y) :
    (sndState a [.received r, .sent s]).maxWnd = r.seg.header.window.toNat := by
  rw [show [Event.received r, .sent s] = [.received r] ++ [.sent s] from rfl, sndState_snoc',
    sndState_r]
  have hp := peerSyn_r sh
  unfold sndStep
  simp [SndState.init, keepAliveForm, sh.s_flags, Cookie.synAckOnly, Segment.isSyn, hp,
    peerWindow]

/-- No invalid-ACK pacing attempt: the <SYN> arrived before SYN-RECEIVED. -/
theorem invalidAckAt_rs (cfg : LocalConfig) (a : Agreed) :
    invalidAckAt cfg a [.received r, .sent s] = none := by
  have elig : invalidAckPaceEligible cfg a [] r = false := by
    unfold invalidAckPaceEligible
    simp [phase_nil]
  unfold invalidAckAt
  split
  · rfl
  · rw [withPrefix_rs]
    simp [invalidAckAtStep, elig]

/-- A passive open with no CLOSE goes back to LISTEN. -/
theorem relistens_rs (a : Agreed) (sh : Shape r s y) (passive : r.d.activeOpen = false) :
    relistens a [.received r, .sent s] = true := by
  simp [relistens, phase_rs a sh, passiveOpen_rs sh passive, closeRequestedIn]

/-- No Timestamps in force when the agreement has none. -/
theorem tsOkNow_rs (a : Agreed) (ts : a.tsOk = false) :
    tsOkNow a [.received r, .sent s] = false := by
  simp [tsOkNow, ts]

/-- No send window shift in force when the agreement has none. -/
theorem sndShiftNow_zero (a : Agreed) (p : List Event) (h : a.sndShift = 0) : sndShiftNow a p = 0 := by
  unfold sndShiftNow
  split
  · exact h
  · rfl

/-- No receive window shift in force when the agreement has none. -/
theorem rcvShiftNow_zero (a : Agreed) (p : List Event) (h : a.rcvShift = 0) : rcvShiftNow a p = 0 := by
  unfold rcvShiftNow
  split
  · exact h
  · rfl

/-- The timestamp state, if any, recorded no later than the last segment. -/
theorem tsState_rs_le (a : Agreed) (times : r.t = s.t) :
    ∀ tc, tsState a [.received r, .sent s] = some tc → tc.lastRecordMs ≤ tc.lastSegmentMs := by
  have ht : TimesOk [Event.received r, .sent s] := by
    simp only [TimesOk, and_true]
    show r.t ≤ s.t
    omega
  intro tc htc
  exact (TcpLayerTopDataProcRecvOk.tsState_lastRecord_le_lastSegment a _ ht tc htc).1

/-- The <SYN> moves RCV.NXT to SEG.SEQ+1. -/
theorem receiveArrival_r (a : Agreed) (sh : Shape r s y) (accepted : r.d.verdict = .accept)
    (queued : r.d.queued = []) :
    ∃ q, receiveArrival a [] (receiveState a []) r = some q ∧ q.next = r.seg.header.seq + 1 := by
  have h1 := TcpLayerTopHandshakeListenSynTrace.receiveState_listen_syn a r sh.r_taken accepted queued
    (by rw [sh.r_flags]; rfl) (by rw [sh.r_flags]; rfl) (by rw [sh.r_flags]; rfl)
    (by rw [sh.r_data]; decide)
  change Option.map _ (receiveArrival a [] (receiveState a []) r) = _ at h1
  cases h : receiveArrival a [] (receiveState a []) r with
  | none => rw [h] at h1; cases h1
  | some q =>
    rw [h] at h1
    refine ⟨q, rfl, ?_⟩
    have := congrArg (fun o => o.map ReceiveState.next) h1
    simpa using this

/-- The <SYN,ACK> acknowledges the <SYN>. -/
theorem acksRx_rs (a : Agreed) (sh : Shape r s y) (accepted : r.d.verdict = .accept)
    (queued : r.d.queued = []) (hack : s.seg.header.ack = r.seg.header.seq + 1) :
    acksRx a [] r s = true := by
  obtain ⟨q, hq, hn⟩ := receiveArrival_r a sh accepted queued
  unfold acksRx
  rw [hq]
  simp [sh.s_flags, Cookie.synAckOnly, hn, hack, le32_self']

end TcpLayerCookieSeatedPremises
