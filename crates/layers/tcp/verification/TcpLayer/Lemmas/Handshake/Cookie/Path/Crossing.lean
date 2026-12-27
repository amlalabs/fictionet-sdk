import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynFullSpec
import TcpLayer.Effect.User.SeatIss
import TcpLayer.Effect.Conn.SendColdEmpty
import TcpLayer.Effect.Cookie.OpenCookieListener
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList

/-!
# The seated row awaits no crossing <SYN,ACK>

`seated_crossing`: the row `open_cookie_listener` seats starts with the empty
cold send state (`accept_syn`), which the seat keeps, so it awaits no
crossing <SYN,ACK> and its `arrive_open_with` is `arrive_open_general_with`.
The seated row's arrivals (the <ACK>, `Path/OpenNone.lean`; the window probe,
`Probe/Arrival.lean`) read it.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv (TcpStorageLaws bufLaw)

set_option autoImplicit false

namespace TcpLayerCookieSeatedAck

variable {M Bf Rn Rw Ow : Type}

/-- The seated row awaits no crossing <SYN,ACK>: `accept_syn` starts it with
the empty cold send state, and the seat keeps it. -/
theorem seated_crossing {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    {listener accepted seatedRow : conn.Conn Bf Rn} {sg : arrive.Seg} {ends : conn.Ends}
    {now free sent : U64} {peerMss : U16} {peerIsn : U32} {mtu : U32}
    (acceptSyn : user.Conn.accept_syn_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst listener (some peerMss) none
      fictionet_proto_tcp.segment.Permitted.No (TcpEffect.rebuiltSynSeg sg peerIsn) ends now mtu = ok accepted)
    (seatIss : user.Conn.seat_iss mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      (TcpEffect.cookieAnnounced accepted (TcpEffect.cookieAckOwed accepted free))
      (core.num.U32.wrapping_sub sg.ack 1#u32) = ok seatedRow) :
    (TcpEffect.cookieSynAckSent seatedRow sent now).incarnation.send_cold.crossing = .Settled := by
  obtain ⟨a1, ⟨run1, -⟩, -, cold, -⟩ :=
    TcpLayerTopHandshakeConnOps.accept_syn_with_mtu_full_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) listener (some peerMss) none
      fictionet_proto_tcp.segment.Permitted.No (TcpEffect.rebuiltSynSeg sg peerIsn) ends now mtu
  obtain rfl := Library.ok_inj (run1.symm.trans acceptSyn)
  have empty : a1.incarnation.send_cold.crossing = .Settled := by
    have h := congrArg conn.SendCold.crossing cold
    rw [conn.SendCold.EMPTY_eq] at h
    exact h
  cases (TcpEffect.seat_iss_effect mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst _ _ _).mp seatIss with
  | quiet _ _ => exact empty
  | urgent _ _ _ => exact empty

end TcpLayerCookieSeatedAck
