import StackProofs.Top.Glue.PollPublicUdpLifecycleCloseOutcome
import StackProofs.Top.Glue.PollRowsReadInjective
import FictionetLayerUdp

/-! # The public UDP close against the layer's own `Close` -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- The layer's `Close` from the same state runs, and differs from the public
close in one read at most: the closed row's deferral, which the public close
clears when the queue is empty. -/
theorem UdpCloseOutcome.layer_call
    {udp : sockets.UdpMemory UM UE U P Rows Addr} (rows : RowsLawful (udpRowsOf udp))
    {before after : UdpSocks} {h : sockets.UdpHandle} {slot : Usize} {entries : Slice sockets.UdpEntry}
    {entry : sockets.UdpEntry} {row : Option (Socket U P)}
    (closed : UdpCloseOutcome udp before after h slot entries entry row) (now : U64) (out : Slice U8) :
    ∃ layer, Udp.call (udpMemOf udp) before.udp now (.Close slot) out = ok (some (.Closed slot), layer, out) ∧
      after.udp = { layer with rows := after.udp.rows } ∧
      (udpRowsOf udp).count after.udp.rows = (udpRowsOf udp).count layer.rows ∧
      ∀ i, (udpRowsOf udp).row layer.rows i =
        if i = slot then ok (row.map UdpQueue.closed) else (udpRowsOf udp).row after.udp.rows i := by
  obtain ⟨seen, back, read, mutRead⟩ := rows.1 before.udp.rows slot
  obtain rfl := Library.ok_inj (read.symm.trans closed.priorRow)
  have returned := congrArg (fun us : UdpSocks => us.udp) closed.fields
  have written : (udpRowsOf udp).count (back (seen.map UdpQueue.closed)) =
        (udpRowsOf udp).count before.udp.rows ∧
      ∀ i, (udpRowsOf udp).row (back (seen.map UdpQueue.closed)) i =
        if i = slot then ok (seen.map UdpQueue.closed) else (udpRowsOf udp).row before.udp.rows i := by
    cases seen with
    | none =>
        change (udpRowsOf udp).count (back none) = _ ∧ ∀ i, (udpRowsOf udp).row (back none) i = _
        rw [rows.2.2.2 before.udp.rows slot back mutRead]
        refine ⟨rfl, fun i => ?_⟩
        by_cases same : i = slot
        · rw [ite_eq_left same, same]
          exact read
        · rw [ite_eq_right same]
    | some sock => exact rows.2.1 before.udp.rows slot sock back mutRead (UdpQueue.closed sock)
  refine ⟨{ before.udp with rows := back (seen.map UdpQueue.closed) }, ?_, returned,
    closed.rowCount.trans written.1.symm, fun i => ?_⟩
  · unfold Udp.call
    simp only [mutRead, Std.bind_ok, uncurry_apply_pair]
    cases seen with
    | none => rfl
    | some sock =>
        simp only [UdpQueue.close_eq, Std.bind_ok]
        rfl
  · rw [written.2]
    by_cases same : i = slot
    · rw [ite_eq_left same, ite_eq_left same]
    · rw [ite_eq_right same, ite_eq_right same, closed.rows, ite_eq_right same]

/-- On storage determined by its reads, the public close returns the layer's
own state, with datagrams queued or not, unless the row is empty and deferred. -/
theorem UdpCloseOutcome.layer_call_exact
    {udp : sockets.UdpMemory UM UE U P Rows Addr} (rows : RowsLawful (udpRowsOf udp))
    (injective : RowsReadInjective (udpRowsOf udp))
    {before after : UdpSocks} {h : sockets.UdpHandle} {slot : Usize} {entries : Slice sockets.UdpEntry}
    {entry : sockets.UdpEntry} {row : Option (Socket U P)}
    (closed : UdpCloseOutcome udp before after h slot entries entry row)
    (settled : ∀ sock, row = some sock → sock.tx.len = 0#usize → sock.deferred = false)
    (now : U64) (out : Slice U8) :
    Udp.call (udpMemOf udp) before.udp now (.Close slot) out = ok (some (.Closed slot), after.udp, out) := by
  obtain ⟨layer, call, fields, count, reads⟩ := closed.layer_call rows now out
  have same : after.udp.rows = layer.rows := injective _ _ count fun i => by
    rw [reads]
    by_cases chosen : i = slot
    · rw [ite_eq_left chosen, closed.rows, ite_eq_left chosen]
      cases row with
      | none => rfl
      | some sock =>
          change ok (some (udpRowAfterClose sock)) = ok (some (UdpQueue.closed sock))
          unfold udpRowAfterClose
          split
          · next empty =>
            have kept : (UdpQueue.closed sock).deferred = false := settled sock rfl empty
            generalize UdpQueue.closed sock = shut at kept
            cases shut
            cases kept
            rfl
          · rfl
    · rw [ite_eq_right chosen]
  rw [call, fields, same]

#print axioms UdpCloseOutcome.layer_call
#print axioms UdpCloseOutcome.layer_call_exact

end StackGlue.Poll
