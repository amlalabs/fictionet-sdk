import TcpLayer.Lemmas.Handshake.Cookie.Seated.Env.Base
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Env.Log

/-!
# The seated row's sequence numbers against the rebuilt segments

The seated row (RFC 4987 §3.6) and the record's rebuilt segments name the
same numbers: IRS is SEG.SEQ-1 of the rebuilt <SYN> (`seq_irs`), RCV.NXT
one past it (`seq_next`), the <SYN,ACK>'s SEG.SEQ is ISS = SEG.ACK-1 of the
confirmation (`synAck_seq`) and its SEG.ACK is RCV.NXT (`synAck_ack`), all
read modulo 2^32 from the lifted native values.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieSeatedPremises

variable {M Bf Rn Rw Ow : Type}
  {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : memory.Config}
  {key : Std.Array U8 32#usize} {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn}
  {inc : Inc Msg} {eff : U64} {sg : arrive.Seg} {ends : conn.Ends} {peerMss : U16} {net : Network}
  {tag : Cookie.Tag} {localMss : Nat} {p : Pair Address} {a : Agreed} {r : Rx} {rm : RecvMore}
  {s : Tx} {sm : SendMore} {y : Rx} {accepted : conn.Conn Bf Rn}

private theorem one32 : (1 : UInt32).toNat = 1 := rfl
private theorem pow32 : (2 : Nat) ^ 32 = 4294967296 := by decide

/-- The <SYN,ACK> acknowledges SEG.SEQ+1 of the rebuilt <SYN>. -/
theorem Opening.synAckAck
    (op : Opening deviceMtu laws config key l nm row inc eff sg ends peerMss net tag localMss p a r rm s sm y) :
    s.seg.header.ack = r.seg.header.seq + 1 := by
  rw [op.synAckSeg, op.synSeg]
  show y.seg.header.seq = y.seg.header.seq - 1 + 1
  simp

/-- The rebuilt <SYN>'s SEG.SEQ is IRS. -/
theorem Opening.seq_irs
    (op : Opening deviceMtu laws config key l nm row inc eff sg ends peerMss net tag localMss p a r rm s sm y)
    (acc : Accepted laws config row accepted eff sg ends peerMss deviceMtu) :
    r.seg.header.seq = UInt32.ofNat accepted.recv.irs.val := by
  rw [op.synSeg]
  show y.seg.header.seq - 1 = _
  rw [op.ackSeg.seq]
  have hb : sg.seq.val < 4294967296 := sg.seq.hBounds
  have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_sub, UInt32.toNat_ofNat', UInt32.toNat_ofNat', acc.irs, one32, pow32]
  omega

/-- RCV.NXT is SEG.SEQ+1 of the rebuilt <SYN>. -/
theorem Opening.seq_next
    (op : Opening deviceMtu laws config key l nm row inc eff sg ends peerMss net tag localMss p a r rm s sm y)
    (acc : Accepted laws config row accepted eff sg ends peerMss deviceMtu) :
    r.seg.header.seq + 1 = UInt32.ofNat accepted.recv.next.val := by
  rw [op.seq_irs acc, acc.rnext, UInt32.ofNat_add, UInt32.ofNat_one]

/-- The <SYN,ACK>'s SEG.SEQ is ISS, SEG.ACK-1 of the confirmation. -/
theorem Opening.synAck_seq
    (op : Opening deviceMtu laws config key l nm row inc eff sg ends peerMss net tag localMss p a r rm s sm y)
    {start : U64} (hstart : start.val = seq.CYCLE.val + (sg.ack.val + 4294967296 - 1) % 4294967296) :
    s.seg.header.seq = UInt32.ofNat start.val := by
  rw [op.synAckSeg]
  show y.seg.header.ack - 1 = _
  rw [op.ackSeg.ack]
  have hb : sg.ack.val < 4294967296 := sg.ack.hBounds
  have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_sub, UInt32.toNat_ofNat', UInt32.toNat_ofNat', hstart, one32, pow32]
  omega

end TcpLayerCookieSeatedPremises
