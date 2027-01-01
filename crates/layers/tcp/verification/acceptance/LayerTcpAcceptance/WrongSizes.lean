import LayerTcpAcceptance.SettleAnswers
import LayerTcpAcceptance.StackCallsMutants
import TcpProtoSpec.TcpSpecFinalWitnesses

/-! # Wrong uses of a place's memory

A host that gives the place of an open connection other memory, and one that takes a connection's window from the buffer
of another. The window that a connection opens again is the free room of its own receive buffer
(`window_tells_buffer`), so one log does not fit two sizes of it (`one_buffer`). -/

open Aeneas Aeneas.Std fictionet_layer_tcp
open Machines TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopJoin

set_option autoImplicit false

namespace TcpLayerAcceptance

/-- While the place 0 has an open connection, a settlement of it is answered `false`, also one that brings memory. -/
theorem memory_for_an_open_place_refused (sizes : Option RowPlaces) (ring : Nat) :
    ¬ (true = true ↔
      (¬ Unsettled (fun _ => [itsLog]) true ring [.base (.host (.conn 2 anOpen))] 0 ∨
        sizes.isSome ∧ PlaceWaits (fun _ => [itsLog]) [.base (.host (.conn 2 anOpen))] 0) ∧ BuffersFit sizes) := by
  have holds : (recordAt (fun _ => [itsLog]) [HostEv.conn 2 anOpen] 2).tcbs.isEmpty = false := by decide +kernel
  refine fun answered => (answered.mp rfl).1.elim (fun settled => settled (.open_ ⟨2, by decide +kernel, by decide, fun none_ => ?_⟩))
    fun ⟨_, _, named, _, _, _, now, _, _, gone⟩ => ?_
  case refine_2 =>
    obtain rfl := List.mem_singleton.mp named
    cases now
    exact nomatch gone
  change recordAt (fun _ => [itsLog]) [HostEv.conn 2 anOpen] 2 = _ at none_
  rw [none_] at holds
  cases holds

section Windows

open TcpAuditR3Witnesses TcpSpecFinalWitnesses.ReceiverSws

/-- The connection 1 has a receive buffer of 20 octets, every other one of 21. -/
def twoSizes : NamedConfig := ⟨exWireConfig, fun nm => ⟨if nm = 1 then 20 else 21, exWireConfig.rcvShiftWanted⟩⟩

/-- With 7 octets unread a window of 14 is right for the connection 2, and refused for the connection 1. -/
theorem window_of_another_row_refused :
    ReceiverSwsOk (twoSizes.of 2) ecfg net agreed (rcvTrace 12 14) ∧
      ¬ ReceiverSwsOk (twoSizes.of 1) ecfg net agreed (rcvTrace 12 14) := by
  refine ⟨fun pe member => ?_, rfc9293_3_8_6_2_2_update_size_rejected⟩
  simp only [rcvTrace, rcvBase, prefixes, prefixesAux, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | trivial | (dsimp only; decide +kernel)

end Windows

section Reopened

variable {Message : Type} {lcfg other : LocalConfig} {cfg : EndpointConfig} {net : Network} {a : Agreed}
  {tr before : List (Entry Message)} {x last : Tx} {m : SendMore}

/-- `x`, sent after `before`, is an ACK that moves the right edge of the window past that of the ACK `last` before it,
by more than the rounding of a scaled window (RFC 9293 3.8.6.2.2, RFC 7323 2.4). -/
structure Reopens (a : Agreed) (before : List (Entry Message)) (x last : Tx) : Prop where
  ack : x.seg.header.flags.ack = true
  noSyn : x.seg.header.flags.syn = false
  noRst : x.seg.header.flags.rst = false
  previous : ((txs (proj before)).filter fun t =>
    t.seg.header.flags.ack && !t.seg.header.flags.syn && !t.seg.header.flags.rst).getLast? = some last
  past : lt32 (last.seg.header.ack + UInt32.ofNat last.loc.rcvWnd) (x.seg.header.ack + UInt32.ofNat x.loc.rcvWnd) = true
  more : x.loc.rcvWnd ≠ windowUp (rcvShiftNow a (proj before))
    (last.seg.header.ack + UInt32.ofNat last.loc.rcvWnd - x.seg.header.ack).toNat
  open_ : 0 < x.loc.rcvWnd

/-- What `ReceiverSwsOk` says of the size of the buffer: a window that opens again, with the octets not read yet, is all
of the receive buffer. -/
theorem window_tells_buffer (ok : ReceiverSwsOk lcfg cfg net a tr) (sent : (before, .sent x m) ∈ prefixes tr)
    (reopens : Reopens a before x last) : lcfg.rcvBuff = x.loc.rcvWnd + rcvUserNow a before := by
  have room := reopens.open_
  rcases ok _ sent reopens.ack reopens.noSyn reopens.noRst last reopens.previous reopens.past with ⟨same, -⟩ | ⟨-, all⟩
  · exact (reopens.more same).elim
  · change _ = lcfg.rcvBuff - rcvUserNow a before at all
    omega

/-- Two receive buffers that both fit a log in which the window opens again have one size. -/
theorem one_buffer (ok : ReceiverSwsOk lcfg cfg net a tr) (too : ReceiverSwsOk other cfg net a tr)
    (sent : (before, .sent x m) ∈ prefixes tr) (reopens : Reopens a before x last) : lcfg.rcvBuff = other.rcvBuff :=
  (window_tells_buffer ok sent reopens).trans (window_tells_buffer too sent reopens).symm

end Reopened

end TcpLayerAcceptance
