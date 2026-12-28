import FictionetLayerTcp.Groups.settle_taken_syn
import Library
import TcpLayer.Effect.User.SynUnsent
import TcpLayer.Lemmas.Row.StateRead

/-! # `settle_taken_syn`, the one place proofs read it

After a row took a segment, `settle_taken_syn` records the floor that a
TIME-WAIT row hands over to a row now in SYN-RECEIVED (`handedOver`). A row
that listened before the segment and whose SYN,ACK is not sent yet then gets
its initial sequence number (`seat_syn_iss`).

`settle_taken_syn_eq` is the only proof that unfolds the call. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {row out : conn.Conn B E} {before : conn.State} {floor : Option U64} {key : Array U8 32#usize} {micros now : U64}

variable (iR iM eR eM) in
/-- The row with the `send.max` that a TIME-WAIT row handed over, when it is in SYN-RECEIVED. -/
def handedOver (row : conn.Conn B E) : Option U64 → Result (conn.Conn B E)
  | none => ok row
  | some previousMax =>
    if TcpLayerStateRead.synReceived row.incarnation.state then
      conn.Conn.refresh_cold_mask iR iM eR eM { row with reopen := { from_tw := true, prev_max := previousMax } }
    else ok row

theorem settle_taken_syn_eq (row : conn.Conn B E) (before : conn.State) (floor : Option U64)
    (key : Array U8 32#usize) (micros now : U64) :
    settle_taken_syn iR iM eR eM row before floor key micros now = (do
      let kept ← handedOver iR iM eR eM row floor
      match (generalizing := false) before with
      | .Listen => if synUnsent kept then seat_syn_iss iR iM eR eM kept key micros now else ok kept
      | _ => ok kept) := by
  have handed : (match floor with
      | none => ok row
      | some previousMax => do
        let (s, b) ← (ok (row.incarnation.state, TcpLayerStateRead.synReceived row.incarnation.state) :
          Result (conn.State × Bool))
        if b then
          conn.Conn.refresh_cold_mask iR iM eR eM { row with
            incarnation := { row.incarnation with state := s }, reopen := { from_tw := true, prev_max := previousMax } }
        else ok { row with incarnation := { row.incarnation with state := s } }) = handedOver iR iM eR eM row floor := by
    cases floor
    · rfl
    · simp only [bind_ok]; rfl
  rw [← handed]
  simp only [← TcpLayerStateRead.state_read row]
  unfold settle_taken_syn
  refine congrArg (Std.bind _) (funext fun kept => ?_)
  cases before <;> simp [syn_unsent_eq]

/-- A segment that no listener took, with nothing handed over, leaves the row. -/
theorem settle_taken_syn_same (old : before ≠ .Listen ∨ synUnsent row = false) :
    settle_taken_syn iR iM eR eM row before none key micros now = ok row := by
  rw [settle_taken_syn_eq]
  cases before <;> simp_all [handedOver]

/-- A listener that took a SYN gets its number. -/
theorem settle_taken_syn_listener (unsent : synUnsent row = true) :
    settle_taken_syn iR iM eR eM row .Listen none key micros now = seat_syn_iss iR iM eR eM row key micros now := by
  simp [settle_taken_syn_eq, handedOver, unsent]

/-- What a run did: the floor, then perhaps the number. -/
theorem settle_taken_syn_run (run : settle_taken_syn iR iM eR eM row before floor key micros now = ok out) :
    ∃ kept, handedOver iR iM eR eM row floor = ok kept ∧
      (out = kept ∨ before = .Listen ∧ synUnsent kept = true ∧ seat_syn_iss iR iM eR eM kept key micros now = ok out) := by
  rw [settle_taken_syn_eq] at run
  obtain ⟨kept, handed, run⟩ := Library.bind_ok_inv run
  refine ⟨kept, handed, ?_⟩
  cases before
  case Listen =>
    by_cases unsent : synUnsent kept
    · exact .inr ⟨rfl, unsent, by simpa only [unsent, ↓reduceIte] using run⟩
    · exact .inl (Library.ok_inj (by simpa only [unsent, Bool.false_eq_true, ↓reduceIte] using run)).symm
  all_goals exact .inl (Library.ok_inj run).symm

end TcpEffect
