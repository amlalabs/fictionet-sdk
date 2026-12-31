import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.Progress
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Tcp.RowWouldOweReset

/-! # A bad ACK on a SYN-RECEIVED row is a row that would owe a reset

`TcpEffect.takeGeneral` checks `row_would_owe_reset` before the row takes the
segment: with the reset ring full and the answer `true` the segment is not
taken (`Untaken`). For a SYN-RECEIVED row the check is the RFC 9293
§3.10.7.4 fifth-check range for a reset (<ACK> on, <RST> off, SEG.ACK lifted
in `[SND.UNA - MAX.SND.WND, SND.UNA]`), the same range the classifier's
`replyRst` outcome carries (`Outcome.replyRst`'s `hrange`). So when the row
answers `replyRst`, the check answered `true`, and a taken segment found room
in the ring:

* `row_would_owe_reset_synRecv_true`: `row_would_owe_reset` answers `true`
  for a SYN-RECEIVED row and a segment in the reset range.
* `room_of_replyRst`: in `take_spec`'s taken branch, a `replyRst` segment
  leaves the reset ring with room.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynRecvArmRstRoom

variable {M Bf Rn Rw Ow : Type}

/-- `row_would_owe_reset` answers `true` for a SYN-RECEIVED row and a
segment with <ACK> on, <RST> off and SEG.ACK in `[SND.UNA - MAX.SND.WND, SND.UNA]`. -/
theorem row_would_owe_reset_synRecv_true
    (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (at_ : Usize)
    (c : conn.Conn Bf Rn) (sg : arrive.Seg)
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some c))
    (hst : c.state = .SynReceived)
    (hrst : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hack : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true)
    (hrange : ∃ ack : U64, seq.lift_seq c.send.una sg.ack = ok ack ∧
      c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.una.val) :
    Tcp.row_would_owe_reset mem s at_ sg = ok true := by
  obtain ⟨ack, liftRun, lower, upper⟩ := hrange
  obtain ⟨low, lowRun, lowVal⟩ := ok_of_spec (TcpLayerAcceptable.sub0_spec c.send.una c.send.max_window)
  have lower' : low ≤ ack := by
    change low.val ≤ ack.val
    rwa [lowVal]
  have upper' : ack ≤ c.send.una := upper
  rw [TcpLayerRowWouldOweReset.of_run mem (.synReceived hrow (by rw [TcpLayerArrive.has_rst, hrst]) hst
    (by rw [TcpLayerArrive.has_ack, hack]) liftRun lowRun)]
  simp only [TcpLayerRowWouldOweReset.synReceivedAcceptable, lower', upper', decide_true, Bool.and_self]

/-- In `take_spec`'s taken branch (not: ring full and the row would owe a
reset), a segment the SYN-RECEIVED row answers with a reset finds room in the
reset ring. -/
theorem room_of_replyRst {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (s2 : Tcp M Bf Rn Rw Ow) (at_ : Usize)
    (c : conn.Conn Bf Rn) (sg : arrive.Seg) (wr : Bool)
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows at_ = ok (some c))
    (hst : c.state = .SynReceived)
    (hrst : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hack : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true)
    (hrange : ∃ ack : U64, seq.lift_seq c.send.una sg.ack = ok ack ∧
      c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.una.val)
    (hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr)
    (hnot : ¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true))
    (hle : s2.owed_len.val ≤ ((owedLaw laws).view s2.owed).length) :
    s2.owed_len.val < ((owedLaw laws).view s2.owed).length := by
  rcases Nat.lt_or_ge s2.owed_len.val ((owedLaw laws).view s2.owed).length with hlt | hge
  · exact hlt
  · exfalso
    have hfull : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) := by
      apply UScalar.eq_of_val_eq
      rw [Slice.len_val]
      omega
    have htrue := row_would_owe_reset_synRecv_true mem s2 at_ c sg hrow hst hrst hack hrange
    rw [hrw hfull] at htrue
    exact hnot ⟨hfull, TcpLayerArrive.ok_inj htrue⟩

end TcpLayerTopHandshakeSynRecvArmRstRoom
