import TcpLayer.Lemmas.Handshake.Cookie.SeatedRow
import TcpLayer.Effect.Tcp.RowWouldOweReset
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Inv.TopInv.TaggedList

/-!
# The reset gate on the row a cookie confirmation seats

After `open_cookie_listener` seats the connection, `take_general` reads the
reset gate `row_would_owe_reset` on the seated row before it takes the
confirmation (only when the owed ring is full).

* `lifted_after_iss`: SEG.ACK lifted against ISS = SEG.ACK-1 is ISS+1.
* `seated_no_owed_reset_with_mtu` (any device MTU), `seated_no_owed_reset`: the seated row would owe no reset for the
  confirmation (RFC 9293 §3.10.7.4: SEG.ACK = SND.NXT is past SND.UNA, not the
  unacceptable ACK that is answered with a reset), so a full owed ring does
  not refuse it.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerCookieSeatedAck

variable {M Bf Rn Rw Ow : Type}

/-- SEG.ACK lifted against ISS = SEG.ACK-1 (one cycle up) is ISS+1. -/
theorem lifted_after_iss (k : Nat) (hk : k < 4294967296) :
    TcpLayerAcceptable.lifted (4294967296 + (k + 4294967296 - 1) % 4294967296) k =
      4294967296 + (k + 4294967296 - 1) % 4294967296 + 1 := by
  unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist
  split <;> omega

/-- The seated row would owe no reset for the confirmation: SEG.ACK lifts to
ISS+1, past SND.UNA = ISS. At any device MTU `mtu` of the seat. -/
theorem seated_no_owed_reset_with_mtu {mem : memory.Memory M Bf Rn Rw Ow}
    (buf : PoolProofs.Lawful mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    {listener accepted seatedRow : conn.Conn Bf Rn} {sg : arrive.Seg} {ends : conn.Ends}
    {now free sent : U64} {peerMss : U16} {peerIsn : U32} {mtu : U32}
    (listening : listener.incarnation.state = .Listen)
    (acceptSyn : user.Conn.accept_syn_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst listener (some peerMss) none
      fictionet_proto_tcp.segment.Permitted.No (TcpEffect.rebuiltSynSeg sg peerIsn) ends now mtu = ok accepted)
    (seatIss : user.Conn.seat_iss mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      (TcpEffect.cookieAnnounced accepted (TcpEffect.cookieAckOwed accepted free))
      (core.num.U32.wrapping_sub sg.ack 1#u32) = ok seatedRow)
    (synAckEnd : seatedRow.incarnation.send.iss + 1#u64 = ok sent)
    (bits : TcpEffect.confirmBits sg.flags = arrive.ACK)
    {s : Tcp M Bf Rn Rw Ow} {at_ : Usize}
    (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ =
      ok (some (TcpEffect.cookieSynAckSent seatedRow sent now))) :
    Tcp.row_would_owe_reset mem s at_ sg = ok false := by
  obtain ⟨st0, -, -, -, -, -, -, -, -, -, hiss0, hui0, -⟩ :=
    TcpLayerCookieSeated.seated_row_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst buf listening acceptSyn seatIss synAckEnd
  generalize TcpEffect.cookieSynAckSent seatedRow sent now = c at st0 hiss0 hui0 slot
  obtain ⟨fAck, -, fRst⟩ := TcpLayerCookieTag.ack_only_flags sg.flags bits
  have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  have hak : sg.ack.val < 4294967296 := by have := sg.ack.hBounds; simpa using this
  have hissv : c.incarnation.send.iss.val = 4294967296 + (sg.ack.val + 4294967296 - 1) % 4294967296 := by
    rw [hiss0, hcyc]
  have unaLt : c.incarnation.send.una.val < 2 ^ 62 := by
    rw [hui0, hissv]; omega
  obtain ⟨ack, hack, hackv⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.incarnation.send.una sg.ack unaLt)
  obtain ⟨low, hlow, -⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.sub0_spec c.incarnation.send.una c.incarnation.send.max_window)
  have ackv : ack.val = c.incarnation.send.una.val + 1 := by
    rw [hackv, hui0, hissv]
    exact lifted_after_iss sg.ack.val hak
  have run := TcpLayerRowWouldOweReset.of_run mem (.synReceived slot
    (by rw [TcpLayerArrive.has_rst, fRst]) st0 (by rw [TcpLayerArrive.has_ack, fAck]) hack hlow)
  rw [run]
  unfold TcpLayerRowWouldOweReset.synReceivedAcceptable
  have past : ¬ (ack ≤ c.incarnation.send.una) := by
    intro h
    have : ack.val ≤ c.incarnation.send.una.val := h
    omega
  simp [past]

/-- `seated_no_owed_reset_with_mtu`, under the name the cookie path uses. -/
theorem seated_no_owed_reset_with {mem : memory.Memory M Bf Rn Rw Ow}
    (buf : PoolProofs.Lawful mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    {listener accepted seatedRow : conn.Conn Bf Rn} {sg : arrive.Seg} {ends : conn.Ends}
    {now free sent : U64} {peerMss : U16} {peerIsn : U32} {mtu : U32}
    (listening : listener.incarnation.state = .Listen)
    (acceptSyn : user.Conn.accept_syn_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst listener (some peerMss) none
      fictionet_proto_tcp.segment.Permitted.No (TcpEffect.rebuiltSynSeg sg peerIsn) ends now mtu = ok accepted)
    (seatIss : user.Conn.seat_iss mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      (TcpEffect.cookieAnnounced accepted (TcpEffect.cookieAckOwed accepted free))
      (core.num.U32.wrapping_sub sg.ack 1#u32) = ok seatedRow)
    (synAckEnd : seatedRow.incarnation.send.iss + 1#u64 = ok sent)
    (bits : TcpEffect.confirmBits sg.flags = arrive.ACK)
    {s : Tcp M Bf Rn Rw Ow} {at_ : Usize}
    (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ =
      ok (some (TcpEffect.cookieSynAckSent seatedRow sent now))) :
    Tcp.row_would_owe_reset mem s at_ sg = ok false :=
  seated_no_owed_reset_with_mtu buf listening acceptSyn seatIss synAckEnd bits slot

/-- `seated_no_owed_reset_with` at the buffer law of `laws`. -/
theorem seated_no_owed_reset {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    {listener accepted seatedRow : conn.Conn Bf Rn} {sg : arrive.Seg} {ends : conn.Ends}
    {now free sent : U64} {peerMss : U16} {peerIsn : U32} {mtu : U32}
    (listening : listener.incarnation.state = .Listen)
    (acceptSyn : user.Conn.accept_syn_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst listener (some peerMss) none
      fictionet_proto_tcp.segment.Permitted.No (TcpEffect.rebuiltSynSeg sg peerIsn) ends now mtu = ok accepted)
    (seatIss : user.Conn.seat_iss mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      (TcpEffect.cookieAnnounced accepted (TcpEffect.cookieAckOwed accepted free))
      (core.num.U32.wrapping_sub sg.ack 1#u32) = ok seatedRow)
    (synAckEnd : seatedRow.incarnation.send.iss + 1#u64 = ok sent)
    (bits : TcpEffect.confirmBits sg.flags = arrive.ACK)
    {s : Tcp M Bf Rn Rw Ow} {at_ : Usize}
    (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ =
      ok (some (TcpEffect.cookieSynAckSent seatedRow sent now))) :
    Tcp.row_would_owe_reset mem s at_ sg = ok false :=
  seated_no_owed_reset_with (bufLaw laws) listening acceptSyn seatIss synAckEnd bits slot

end TcpLayerCookieSeatedAck
