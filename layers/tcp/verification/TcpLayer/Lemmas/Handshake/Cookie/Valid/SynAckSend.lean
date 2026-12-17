import TcpLayer.Lemmas.Handshake.Cookie.TraceFacts
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.AcceptSynShiftOn

/-!
# The rebuilt <SYN,ACK> meets the sending rules

RFC 4987 §3.6: a record in LISTEN that a cookie <ACK> confirms logs the
<SYN,ACK> the cookie stood for, rebuilt after the rebuilt <SYN>
(`Cookie.rebuiltSynAck`): `<SEQ=SEG.ACK-1><ACK=SEG.SEQ><CTL=SYN,ACK>`,
window 0, this side's MSS only, no text. After the <SYN> alone the log is in
SYN-RECEIVED with the <SYN,ACK> owed (RFC 9293 §3.10.7.2), no ISS chosen yet
and RCV.NXT one past the peer's ISN, so the segment meets `SendOk` as the
answer to the <SYN>.

`sendOk_synAck`: that, for a log `[r]` and a send `s` of the cookie shape
(`Shape`), from the facts of the segment and its send record: SEG.ACK is
SEG.SEQ+1 of `r`, its MSS fits MMS_R (`v + 20 ≤ tcpDeviceMms .v4 mtu`,
`mmsR` of `tcpLocalConfigOf` at the device MTU), no window scale, no SACK,
window 0 with nothing offered and nothing held, no ECT, no path probe, no
Timestamps agreed, and octets that encode it in at most 24 octets (the header
and the MSS option), which every device MTU the host can be put on (0, or 68
to 65535 octets) carries.
-/

open Aeneas Aeneas.Std
open TcpProtoSpec
open TcpProtoSpec.HostCalls (tcpLocalConfigOf tcpDeviceMms)
open TcpLayerCookieTrace

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieValid

variable {r : Rx} {s : Tx} {y : Rx}

/-- **The rebuilt <SYN,ACK> meets `SendOk` after the rebuilt <SYN>.** -/
theorem sendOk_synAck (rb : Usize) (key : Std.Array U8 32#usize) (net : Network) (a : Agreed)
    (sh : Shape r s y) (hacc : r.d.verdict = .accept) (hq : r.d.queued = [])
    (hr_len : r.seg.data.length < 65536)
    (hack : s.seg.header.ack = r.seg.header.seq + 1)
    (range : deviceMtu = 0#u32 ∨ (68 ≤ deviceMtu.val ∧ deviceMtu.val ≤ 65535))
    (hmss : ∀ v ∈ s.seg.mssValues, v + 20 ≤ tcpDeviceMms .v4 deviceMtu.val)
    (hws : s.seg.wsValues = []) (hsack : s.seg.sackValues = [])
    (hwin : s.seg.header.window = 0)
    (hloc : s.loc = { rcvWnd := 0, ipOptionSize := 0, sndUp := none, held := fun _ => false })
    (hect : s.ect = false) (hprobe : s.pathProbeLimit = none) (hts : a.tsOk = false)
    (henc : Encodes net s.seg s.bytes) (hlen : s.bytes.length ≤ 24) :
    SendOk net (tcpLocalConfigOf rb deviceMtu key) a [.received r] s := by
  have hf := sh.s_flags
  have hd := sh.s_data
  have hst : sndState a [.received r] = SndState.init := sndState_r a r
  have hka : keepAliveForm SndState.init s.seg = false := by
    simp [keepAliveForm, SndState.init]
  have hrs := TcpLayerTopHandshakeListenSynTrace.receiveState_listen_syn a r sh.r_taken hacc hq
    (by rw [sh.r_flags]; rfl) (by rw [sh.r_flags]; rfl) (by rw [sh.r_flags]; rfl) hr_len
  have hpeer := peerSyn_r sh
  have hphase := phase_r a sh
  have howed : owedReplies a [.received r] = [.synAck] := by
    have hphase0 : phase a ([] : List Event) = .start := phase_nil a
    have hdem : demandedReply a [] r = some .synAck := by
      simp [demandedReply, sh.r_taken, hphase0]
    have hsettle : settleOwed a [] r [] = [] := by simp [settleOwed]
    unfold owedReplies
    rw [withPrefix_r]
    simp only [List.foldl_cons, List.foldl_nil]
    unfold TcpProtoSpec.owedStep
    simp [sh.r_taken, hdem, hsettle, queueDemand]
  have htsNow : ∀ p, tsOkNow a p = false := by intro p; simp [tsOkNow, hts]
  refine ⟨henc, ?rules, ?pmtu, ?maxLen, ?mmsS, ?segSize⟩
  case rules =>
    unfold SendRules
    simp only [hst]
    refine ⟨?seqOk, ?rst, ?owed, ?synIss, ?synPhase, ?synAck, ?nonSyn, ?mss, ?ws, ?window,
      ?tsSynAck, ?tsOn, ?tsVals, ?sackPermitted, ?sackBlocks, ?held, ?urgFlag, ?urgPointer,
      ?dataWindow, ?ecnSetup, ?ect, ?cwrProbe, ?cwrPending, ?cwrOff, ?ece, ?offeredEdge⟩
    case seqOk =>
      unfold SendSequenceOk
      rw [hst]
      simp [hka, hf, hd, Cookie.synAckOnly]
    case rst => simp [hf, Cookie.synAckOnly]
    case owed =>
      rw [howed]
      left
      simp [ReplyOk, hf, Cookie.synAckOnly]
    case synIss => intro _ i hi; simp [SndState.init] at hi
    case synPhase => simp [hf, Cookie.synAckOnly]
    case synAck =>
      intro _ _
      refine ⟨by rw [hpeer]; rfl, rfl, ?_⟩
      unfold RcvNxtOk
      rw [hrs, hack]
    case nonSyn => simp [hf, Cookie.synAckOnly]
    case mss =>
      intro v hv
      exact ⟨by rw [hf]; rfl, hmss v hv⟩
    case ws => intro c hc; rw [hws] at hc; cases hc
    case window => simp [hf, Cookie.synAckOnly, hwin, hloc]
    case tsSynAck => intro _ h; exact absurd sh.s_ts h
    case tsOn => intro h; rw [htsNow] at h; cases h
    case tsVals => intro q hq'; rw [sh.s_ts] at hq'; cases hq'
    case sackPermitted => intro _; rw [hf]; rfl
    case sackBlocks => intro bs hb; rw [hsack] at hb; cases hb
    case held => intro z hz; rw [hloc] at hz; cases hz
    case urgFlag => intro _; simp [hf, Cookie.synAckOnly, hloc]
    case urgPointer => intro up hup; rw [hloc] at hup; cases hup
    case dataWindow =>
      unfold DataWindowOk
      rw [hst]
      simp [hka, hd, hf, Cookie.synAckOnly]
    case ecnSetup => intro h; simp [Segment.isEcnSetupSynAck, hf, Cookie.synAckOnly] at h
    case ect => intro h; rw [hect] at h; cases h
    case cwrProbe => intro h; rw [hf] at h; cases h
    case cwrPending => intro _ _ h; rw [hf] at h; cases h
    case cwrOff => intro _ h; rw [hf] at h; cases h
    case ece => intro h; rw [hf] at h; cases h
    case offeredEdge =>
      unfold OfferedEdgeOk
      rw [hst]
      simp only [hka, Bool.false_eq_true, ↓reduceIte]
      intro _
      split
      · trivial
      · refine ⟨fun i hi => ?_, fun fin => ?_⟩
        · rw [hd] at hi; cases hi
        · rw [hf] at fin; cases fin
  case pmtu =>
    intro _ h; rw [htsNow] at h; cases h
  case maxLen =>
    rw [hloc]
    cases net <;> simp [maxSegmentLen] <;> omega
  case mmsS =>
    have carries : ∀ v, 24 ≤ tcpDeviceMms v deviceMtu.val := by
      intro v
      rcases range with rfl | ⟨lo, -⟩
      · cases v <;> simp [tcpDeviceMms]
      · have : deviceMtu.val ≠ 0 := by omega
        cases v <;> simp only [tcpDeviceMms, this, ↓reduceIte] <;> omega
    rw [hloc]
    simp only [mmsSFor, hprobe]
    cases net <;> simp [pathLimit, LocalConfig.pathVersion, Network.version, tcpLocalConfigOf] <;>
      first | omega | (have := carries .v4; omega) | (have := carries .v6; omega)
  case segSize =>
    unfold SegmentSizeOk
    rw [hd]
    exact Nat.zero_le _

#print axioms sendOk_synAck

end TcpLayerCookieValid
