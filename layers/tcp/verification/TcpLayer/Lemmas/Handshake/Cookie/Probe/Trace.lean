import TcpLayer.Lemmas.Handshake.Cookie.Confirms
import TcpProtoSpec.CookieProbe

/-!
# A seated window probe, on the record's side

`cookie_of` answers the ISN SEG.SEQ when the cookie validates only there (a
window probe, `CookieOfRun.probed`). `open_cookie_listener` then seats the
connection with IRS = SEG.SEQ, and the probe itself lies outside the seated
row's window: RCV.NXT = SEG.SEQ+1 and the cookie <SYN,ACK> offered window 0.
RFC 9293 §3.10.7.4 answers such a segment with an <ACK> (or drops it), and the
connection stays SYN-RECEIVED (`TcpProtoSpec.Cookie.cookie_probe_trace`).

* `probe_seq`: the probe's SEG.SEQ, read as the spec reads it, is the ISN the
  cookie answered.
* `probe_record_trace`: the record's log of a seated probe (the rebuilt <SYN>
  and <SYN,ACK> at that ISN, then the probe): the probe is answered with an
  <ACK> or dropped, the connection is SYN-RECEIVED, and it owes the <ACK> of
  IRS+1 when it answered.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec

set_option autoImplicit false

namespace TcpLayerCookieProbe

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- A probe's SEG.SEQ, read as the spec reads it, is the ISN `cookie_of`
answered. -/
theorem probe_seq {sg : arrive.Seg} {isn : U32} (x : Segment) (probe : isn = sg.seq)
    (hseq : x.header.seq = UInt32.ofNat sg.seq.val) :
    x.header.seq = UInt32.ofBitVec isn.bv := by
  rw [probe]; exact TcpLayerCookieTag.seq_ofNat x sg.seq hseq

/-- **The record's log of a seated window probe.** A `cookie_of` on a host
keyed with `codec` that answers the MSS `peerMss` at the probe's own SEG.SEQ,
the rebuilt <SYN> and <SYN,ACK> at that ISN, and the probe `y` (its segment
`sg`, read as `y.seg`) arriving on the window-0 row the seat left: the
probe is answered with an <ACK> or dropped, the connection is SYN-RECEIVED,
and the <ACK> of IRS+1 is owed when it answered. -/
theorem probe_record_trace {s : Tcp M Bf Rn Rw Ow} {ends : conn.Ends} {sg : arrive.Seg}
    {now : U64} {peerMss : U16} {isn : U32} {codec : cookie.CookieCodec}
    {cfg : LocalConfig} {a : Agreed} {localMss : Nat} {r : Rx} {sx : Tx} {y : Rx}
    (key : s.cookies = some codec)
    (cookie : cookie.Tcp.cookie_of mem s ends sg now = ok (some (peerMss, isn)))
    (probe : isn = sg.seq)
    (hsrc : y.seg.header.srcPort = UInt16.ofNat ends.remote_port.val)
    (hdst : y.seg.header.dstPort = UInt16.ofNat ends.local_port.val)
    (hseq : y.seg.header.seq = UInt32.ofNat sg.seq.val)
    (hack : y.seg.header.ack = UInt32.ofNat sg.ack.val)
    (hfl : y.seg.header.flags = Flags.ofNat sg.flags.val)
    (hat : y.t = now.val)
    (closed : y.seg.segLen = 0 ∨ y.d.rcvWnd = 0)
    (synSeg : r.seg = Cookie.rebuiltSyn (TcpSegmentRfc.netOf ends.network) y.seg
      (UInt32.ofBitVec isn.bv) peerMss.val)
    (synAckSeg : sx.seg = Cookie.rebuiltSynAck (TcpSegmentRfc.netOf ends.network) y.seg
      (UInt32.ofBitVec isn.bv) localMss)
    (synTaken : r.d.action = .process) (synAccepted : r.d.verdict = .accept)
    (event : EventOk (TcpSegmentRfc.netOf ends.network) cfg a
      ([.received r, .sent sx], .received y)) :
    (y.d.action = .replyAck ∨ y.d.action = .dropSilent) ∧
    phase a [.received r, .sent sx, .received y] = .synReceived ∧
    owedReplies a [.received r, .sent sx, .received y] =
      (if y.d.action = .replyAck then [.ack (UInt32.ofBitVec isn.bv + 1)] else []) := by
  have conf := TcpLayerCookieConfirms.confirms_of_cookie_of mem y.seg key cookie hsrc hdst hseq
    hack hfl
  rw [← hat] at conf
  exact Cookie.cookie_probe_trace conf (probe_seq y.seg probe hseq) closed synSeg synAckSeg
    synTaken synAccepted event

end TcpLayerCookieProbe
