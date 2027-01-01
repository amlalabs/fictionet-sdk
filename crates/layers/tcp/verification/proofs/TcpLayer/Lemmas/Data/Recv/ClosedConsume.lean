import TcpLayer.Lemmas.Data.User.TcpHostReceiveSpec
import TcpLayer.Lemmas.Data.User.Closed.Slot

/-! # What `Conn::consume` writes on a CLOSED row

`consume_closed`: the receive buffer, the cold part of the receive state and its mask. No
window update is owed, since only an open connection offers a window. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopDataUser
open TcpLayerTopDataUserClosed (closedRead)

set_option autoImplicit false

namespace TcpLayerTopDataRecv

variable {B E : Type} {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

private theorem remember_owes {row out : conn.Conn B E} {trimmed : ring.Ring B}
    (run : TcpEffect.consumeRemember bR bM eR eM row trimmed = ok out)
    (small : trimmed.len.val ≤ Usize.max / 2) :
    out.owes = row.owes ∧ out.incarnation.ack_owed = row.incarnation.ack_owed ∧
      out.incarnation.state = row.incarnation.state := by
  unfold TcpEffect.consumeRemember at run
  simp only [lift, bind_ok] at run
  split at run
  · obtain ⟨c1, cold, is, _⟩ := user_consume_cold_spec bR bM eR eM
      { row with recv_buffer := trimmed } small
    rw [cold] at run
    obtain rfl := Library.ok_inj run
    rw [is]
    exact ⟨rfl, rfl, rfl⟩
  · obtain rfl := Library.ok_inj run
    exact ⟨rfl, rfl, rfl⟩

/-- `Conn::consume` in CLOSED. -/
theorem consume_closed (lw : PoolProofs.Lawful bR bM) (row : conn.Conn B E) (count : Usize)
    (closed : row.incarnation.state = .Closed) (wf : RingWf lw row.recv_buffer)
    (window : row.incarnation.recv.edge.val - row.incarnation.recv.next.val ≤ 1073741824) :
    ∃ buffer cold mask, user.Conn.consume bR bM eR eM row count =
        ok (closedRead row row.now buffer cold mask) ∧
      RingWf lw buffer ∧ buffer.storage = row.recv_buffer.storage ∧
      buffer.len.val = row.recv_buffer.len.val - min count.val row.recv_buffer.len.val ∧
      ringBytes lw buffer =
        (ringBytes lw row.recv_buffer).drop (min count.val row.recv_buffer.len.val) ∧
      mask.val &&& conn.COLD_DEFERRED.val =
        row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val := by
  have notOpen (state : row.incarnation.state = .Established ∨
      row.incarnation.state = .FinWait1 ∨ row.incarnation.state = .FinWait2) : False := by
    rw [closed] at state
    rcases state with h | h | h <;> cases h
  obtain ⟨out, run, shape, ring, storage, len, bytes, deferred, -⟩ :=
    user_consume_spec eR eM lw row count wf window (fun state => (notOpen state).elim)
      (fun state => (notOpen state).elim)
  have owes : out.owes = row.owes ∧ out.incarnation.ack_owed = row.incarnation.ack_owed := by
    cases (TcpEffect.conn_consume_effect bR bM eR eM row count out).mp run with
    | @consumed trimmed remembered _ _ _ trim remember _ _ update =>
      have small : trimmed.len.val ≤ Usize.max / 2 := by
        have outLen : trimmed.len.val ≤ row.recv_buffer.len.val := by
          unfold TcpEffect.consumeTrim at trim
          split at trim
          · obtain ⟨r, cleared, _, _, zero, _⟩ := ring_clear_spec lw row.recv_buffer wf
            rw [cleared] at trim
            obtain rfl := Library.ok_inj trim
            rw [zero]
            exact Nat.zero_le _
          · obtain ⟨r, consumed, _, _, left, _⟩ := ring_consume_spec lw row.recv_buffer count wf
            rw [consumed] at trim
            obtain rfl := Library.ok_inj trim
            omega
        have := wf.sized.1
        have := wf.sized.2.1
        omega
      obtain ⟨o, a, state⟩ := remember_owes eR eM remember small
      unfold TcpEffect.consumeWindowUpdate at update
      rw [state, closed] at update
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at update
      obtain rfl := Library.ok_inj update
      exact ⟨o, a⟩
  refine ⟨out.recv_buffer, out.incarnation.recv_cold, out.incarnation.cold_mask, ?_, ring, storage,
    len, bytes, deferred⟩
  rw [run]
  congr 1
  rw [shape, owes.1, owes.2]
  rfl

#print axioms consume_closed
end TcpLayerTopDataRecv
