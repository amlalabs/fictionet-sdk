import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core

/-! # Row emit: the size clauses of `SendOk` for the segment a row emits

The three size conjuncts of `TcpProtoSpec.SendOk` (RFC 9293 section 3.7.1, MUST-16; RFC 1122
section 3.3.3) for the transmission `tx` a row emits:

* `total`: the octets sent plus the IP options fit `maxSegmentLen`;
* `mmsS`: they fit `mmsSFor` (the path limit, since no probe is authorized);
* `segSize`: `SegmentSizeOk` for the segment's data. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec

namespace TcpLayerTopEmitSendSizes

/-- The total size clause (`maxSegmentLen`). The encoding `Encodes net seg bs` decodes `bs`
(`TcpProtoSpec.decode`), and decoding refuses a segment longer than `maxSegmentLen net`
(`tooLong`). The emitted `loc.ipOptionSize` is `0` (`emitSendLocal`). -/
theorem total_le_maxSegmentLen (net : Network) (x : Tx)
    (henc : Encodes net x.seg x.bytes) (hip : x.loc.ipOptionSize = 0) :
    x.bytes.length + x.loc.ipOptionSize ≤ maxSegmentLen net := by
  obtain ⟨hdec, -, -⟩ := henc
  rw [hip, Nat.add_zero]
  unfold decode at hdec
  by_contra hlt
  have hlt' : maxSegmentLen net < x.bytes.length := Nat.lt_of_not_le hlt
  split at hdec <;> cases hdec

end TcpLayerTopEmitSendSizes
