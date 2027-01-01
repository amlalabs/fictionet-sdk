import TcpLayer.Lemmas.Timers.Tick.Close.End
import TcpLayer.Effect.Arrive.Reset
import TcpLayer.Lemmas.Data.User.Helpers.RetransRtoSnocDataUser

/-! # What a reset row says of its connection's end

`rowEnd_of_reset` gives `RowEnd` for a row the peer's reset closed (`Conn::reset`): the log
ends with the reset, and the row records that the connection was reset, or refused while our
SYN was not acknowledged. `unread_none` is what an open row holds before the peer's SYN. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersTickCloseEnd

set_option autoImplicit false

namespace TcpLayerTopCloseRowEnd

/-- What a taken reset adds to the ends of a live log. -/
theorem endsWith_reset {a : Agreed} {p : List Event} {x : Rx} (e : CallError)
    (live : ended p = false) (action : x.d.action = .reset) :
    endsWith a (p ++ [.received x]) e =
      (e == .connectionReset || (e == .connectionRefused && !(sndState a p).synAcked)) := by
  have before := endsWith_of_live (a := a) e live
  unfold endsWith at before ⊢
  rw [withPrefix_snoc_inv, List.any_append, before, Bool.false_or]
  simp [action]

section

variable {Bf Rn : Type} {deviceMtu : U32}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
  {l : List (CallsEv Msg)} {nm : Nat}
  {row row' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc inc' : Inc Msg}
  {es : List (Entry Msg)}

/-- Before the peer's SYN a row holds nothing unread, as its log has it. -/
theorem unread_none (received : ReceiveDataOk inc.agreed (entries inc.log))
    (silent : rcvdData inc.agreed inc.proto = 0)
    (noFin : peerFinSeq inc.agreed inc.proto = none)
    (len : row.recv_buffer.len = 0#usize) (fin : row.recv.fin = false) :
    Unread lwB row inc := by
  have given := TcpLayerTopDataUserHelpers.receivedStream_le_rcvdData_of_trace received
  change _ ≤ rcvdData inc.agreed inc.proto at given
  have zero : row.recv_buffer.len.val = 0 := by rw [len]; rfl
  exact ⟨by omega, fun _ k lt => by omega, by rw [noFin, fin]; rfl⟩

/-- The peer's reset closed the row. -/
theorem rowEnd_of_reset (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (open_ : row.state ≠ .Closed)
    (held : Unread lwB row inc) (buffer : row'.recv_buffer = row.recv_buffer)
    (fin : row'.incarnation.recv.fin = row.incarnation.recv.fin)
    (orphaned : row'.orphaned = row.orphaned) {x : Rx}
    (ended' : row'.incarnation.ended = some (TcpLayerReset.endReason row))
    (same : SameReceived inc inc') (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ es)
    (proto : inc'.proto = inc.proto ++ [.received x]) (action : x.d.action = .reset)
    (last : LastEvent es) (quiet : es.any Entry.discards = false)
    (untold : ∀ t d e, Entry.refused t (.receive d) e ∈ entries inc'.log → e.isEnd = false)
    (acked : (sndState inc.agreed inc.proto).synAcked = decide (row.send.iss.val < row.send.una.val))
    (numbered : row'.generation ≠ 0#u64) (start : inc'.start = inc.start := by rfl) :
    RowEnd lwB row' (init ++ [inc']) := by
  refine .of_closing (begun_of_match hm open_) (released_of_match hm) held same buffer fin orphaned ?_ log hm.not_ended proto last quiet
    untold ?_ ?_ ?_
    numbered start
  · rw [proto]
    unfold ended
    rw [withPrefix_snoc_inv]
    simp [action]
  · rw [ended']
    unfold TcpLayerReset.endReason
    by_cases synced : row.incarnation.send.una > row.incarnation.send.iss
    · simp only [synced, ↓reduceIte]
      refine ⟨.connectionReset, rfl, ?_⟩
      rw [agreed, proto, endsWith_reset _ hm.not_ended action]
      rfl
    · simp only [synced, ↓reduceIte]
      refine ⟨.connectionRefused, rfl, ?_⟩
      rw [agreed, proto, endsWith_reset _ hm.not_ended action,
        acked, decide_eq_false (p := row.send.iss.val < row.send.una.val) synced]
      rfl
  · intro is
    rw [agreed, proto]
    refine SendStream.sndState_synAcked_append _ _ _ (acked.trans (decide_eq_true ?_))
    by_contra low
    rw [ended', TcpLayerReset.endReason,
      ite_eq_right (show ¬ row.incarnation.send.una > row.incarnation.send.iss from low)] at is
    cases is
  · have last : inc'.toConn.proto.getLast? = some (.received x) := by
      show inc'.proto.getLast? = _
      rw [proto]
      simp
    unfold nextStart
    rw [last]
    simp [action]

end

#print axioms rowEnd_of_reset
end TcpLayerTopCloseRowEnd
