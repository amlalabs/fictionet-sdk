import TcpLayer.Lemmas.Handshake.Cookie.Seated.Proto

/-!
# The cookie connection's agreement against its protocol log

RFC 4987 §3.6: the connection a cookie <ACK> confirms agrees the cookie's
MSS, no window scale and no Timestamps (the rebuilt <SYN> carries only the
MSS option, so neither option was offered: RFC 7323 §2.2, §3.2). Its
protocol log is the rebuilt <SYN> `r`, the rebuilt <SYN,ACK> `s` and the
<ACK> `y`; no SYNs cross, and the peer's one SYN is `r`.

* `agreedOk_of_one_syn`: `AgreedOk` of a log whose SYNs do not cross and
  whose peer SYN is a segment with neither option, for an agreement with
  both shifts 0 and no Timestamps, given the send MSS rule of that SYN;
* `agreedOk_rs`, `agreedOk_rsy`: that, after `[r, s]` and `[r, s, y]`.
-/

open TcpProtoSpec

set_option autoImplicit false

namespace TcpLayerCookieValid

open TcpLayerCookieTrace TcpLayerCookieSeatedPremises

variable {r : Rx} {s : Tx} {y : Rx}

/-- `AgreedOk` with one peer SYN and no crossing SYNs, no option offered. -/
theorem agreedOk_of_one_syn (v : IpVersion) (rw : Nat) (tr : List Event) (a : Agreed) (ps : Rx)
    (hps : peerSyn tr = some ps) (hmss : SendMss v ps.seg a.sendMss)
    (hcross : crossingSyns tr = false) (hthe : peerSyns tr = [ps.seg])
    (hws : ps.seg.wsValues = []) (hts : ps.seg.tsValues = [])
    (hrcv : a.rcvShift = 0) (hsnd : a.sndShift = 0) (htsOk : a.tsOk = false) :
    AgreedOk v rw tr a := by
  refine ⟨fun ps' h => ?_, fun _ => ?_⟩
  · rw [hps] at h
    cases h
    exact hmss
  · simp only [hcross, hthe, Bool.false_eq_true, ↓reduceIte, List.any_cons, List.any_nil,
      hws, hts, List.isEmpty_nil, Bool.or_false, hrcv, hsnd, htsOk, true_or, and_self]

theorem peerSyns_rsy (sh : Shape r s y) :
    peerSyns [Event.received r, .sent s, .received y] = [r.seg] := by
  simp [peerSyns, rxs, Event.rx?, withPrefix_rsy, sh.r_taken, Segment.isSynAck,
    Segment.isInitialSyn, sh.r_flags, Cookie.synOnly, sh.y_syn]

theorem crossingSyns_rsy (sh : Shape r s y) :
    crossingSyns [Event.received r, .sent s, .received y] = false := by
  have htxs : txs [Event.received r, .sent s, .received y] = [s] := rfl
  have h : ourSyns [Event.received r, .sent s, .received y] = [s.seg] := by
    simp [ourSyns, htxs, Segment.isSyn, sh.s_flags, Cookie.synAckOnly]
  simp [crossingSyns, h, s_isInitialSyn sh]

/-- The agreement after the rebuilt <SYN> and <SYN,ACK>. -/
theorem agreedOk_rs (v : IpVersion) (rw : Nat) (a : Agreed) (sh : Shape r s y)
    (hmss : SendMss v r.seg a.sendMss) (hws : r.seg.wsValues = [])
    (hrcv : a.rcvShift = 0) (hsnd : a.sndShift = 0) (htsOk : a.tsOk = false) :
    AgreedOk v rw [.received r, .sent s] a :=
  agreedOk_of_one_syn v rw _ a r (peerSyn_rs sh) hmss (crossingSyns_rs sh) (peerSyns_rs sh)
    hws sh.r_ts hrcv hsnd htsOk

/-- The agreement after the <ACK>. -/
theorem agreedOk_rsy (v : IpVersion) (rw : Nat) (a : Agreed) (sh : Shape r s y)
    (hmss : SendMss v r.seg a.sendMss) (hws : r.seg.wsValues = [])
    (hrcv : a.rcvShift = 0) (hsnd : a.sndShift = 0) (htsOk : a.tsOk = false) :
    AgreedOk v rw [.received r, .sent s, .received y] a :=
  agreedOk_of_one_syn v rw _ a r (peerSyn_rsy sh) hmss (crossingSyns_rsy sh) (peerSyns_rsy sh)
    hws sh.r_ts hrcv hsnd htsOk

#print axioms agreedOk_rsy

end TcpLayerCookieValid
