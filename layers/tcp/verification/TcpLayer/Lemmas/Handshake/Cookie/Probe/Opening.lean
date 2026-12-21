import TcpLayer.Lemmas.Handshake.Cookie.Seated.Opening
import TcpLayer.Lemmas.Handshake.Cookie.Compose.Choice

/-!
# The record's side of a seated window probe

RFC 4987 §3.6 with RFC 9293 §3.10.7.4: when `cookie_of` validated the cookie
only at ISN SEG.SEQ (a window probe, `CookieOfRun.probed`), the record `nm` in
LISTEN logs the rebuilt <SYN> and <SYN,ACK> at that ISN, as for a confirming
<ACK> (`Seating`), and then the probe `y`, which lies outside the seated
row's window (RCV.NXT = SEG.SEQ+1, RCV.WND = 0) and is answered with an
<ACK>.

* `ProbeOpening`: `Seating`, the probe's ISN, and the record's answer.
* `probeRx`: the record's decision on the probe, read off the seated row as
  `openRx` reads a segment the row does not process.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopDataGeneralRx
open TcpLayerCookieSeatedPremises

set_option autoImplicit false

namespace TcpLayerCookieProbe

variable {M Bf Rn Rw Ow : Type}

/-- `Seating` for a window probe: the cookie validated only at ISN SEG.SEQ
(`cookie_of`'s `probed` answer), and the record answered the probe with an
<ACK>. -/
structure ProbeOpening (deviceMtu : Aeneas.Std.U32) {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize)
    (l : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg)
    (eff : U64) (sg : arrive.Seg) (ends : conn.Ends) (peerMss : U16) (peerIsn : U32)
    (net : Network) (tag : Cookie.Tag) (localMss : Nat) (p : Pair Address) (a : Agreed)
    (r : Rx) (rm : RecvMore) (s : Tx) (sm : SendMore) (y : Rx) : Prop
    extends Seating deviceMtu laws config key l nm row inc eff sg ends peerMss peerIsn net tag localMss p a r rm s
      sm y where
  /-- The cookie validated only at ISN SEG.SEQ: a window probe. -/
  probe : peerIsn = sg.seq
  /-- The record answered the probe with an <ACK> (RFC 9293 §3.10.7.4). -/
  answered : y.d.action = .replyAck

/-- The record's decision on the probe `x` (IP's facts `si`) at `t` on the
seated row `c`: not processed, answered with an <ACK>, no CE honored, the
row's queue `q`. -/
def probeRx {B E : Type} (c : conn.Conn B E) (t : Nat) (si : SegmentIn) (x : Segment)
    (q : List UInt32) : Rx :=
  openRx c t si.bytes (TcpLayerCookieCompose.ackArrival x si) .replyAck false q none

theorem probeRx_input {B E : Type} (c : conn.Conn B E) (t : Nat) (si : SegmentIn) (x : Segment)
    (q : List UInt32) : (probeRx c t si x q).input si.ip = si := rfl

theorem probeRx_seg {B E : Type} (c : conn.Conn B E) (t : Nat) (si : SegmentIn) (x : Segment)
    (q : List UInt32) : (probeRx c t si x q).seg = x := rfl

theorem probeRx_action {B E : Type} (c : conn.Conn B E) (t : Nat) (si : SegmentIn) (x : Segment)
    (q : List UInt32) : (probeRx c t si x q).d.action = .replyAck := rfl

end TcpLayerCookieProbe
