import StackWork.Tcp.ArriveRow
import StackWork.Tcp.Facts.Tables
import TcpWork.Hosts.ArriveRowWork
import TcpWork.Calls.ArriveConnAdvanceUna
import TcpWork.Calls.UserConnAcceptSynWithMtu
import TcpWork.Calls.UserConnSeatIss
import TcpWork.Keeps.OutputConnTick
import TcpWork.Keeps.ConnConnEndTimeWait
import TcpWork.Keeps.UserConnAcceptSynWithMtu
import TcpWork.Keeps.UserConnSeatIss
import TcpWork.Keeps.ArriveConnAckOfSyn

/-! # The row-level steps of an arrival, on rows within their places

An arrival's row-level steps (`Counted.ArriveRowWork`) read a row's early
runs, scoreboard and flight table: on a row holding at most `E`, `R` and `F`
of them (`ArriveSized`) and a segment of at most `L` octets, each takes at
most `arriveRowStepsBound` steps. The steps an arrival runs on a row before
those (the tick, the end of TIME-WAIT, a cookie's accept and seat, the ACK of
our SYN) grow none of the three tables (their `keeps`), so they keep
`ArriveSized`. Under the invariant every seated row is `ArriveSized` at its
tables' places (`row_tables`). -/

open Aeneas Aeneas.Std Result Counted fictionet_layer_tcp TcpLayerTopInv TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace StackWork.Tcp

open Lean Meta Elab Tactic in
/-- Write each `f.K` and `f.cost` in the goal as its definition, down to numerals
and the sizes. -/
elab "k_norm" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  let tgt' ← deltaExpand tgt fun n => match n with
    | .str _ "K" => true
    | .str _ "cost" => true
    | _ => false
  replaceMainGoal [← g.replaceTargetDefEq tgt'.headBeta]

/-- A row with at most `E` early runs, `R` scoreboard runs and `F` flight groups. -/
def ArriveSized {B E' : Type} (E R F : Nat) (row : conn.Conn B E') : Prop :=
  row.early.len.val ≤ E ∧ row.sacked.len.val ≤ R ∧ row.flight.len.val ≤ F

theorem ArriveSized.of_grows {B E' : Type} {E R F : Nat} {row out : conn.Conn B E'}
    (g : Counted.Grows row out 0 0 0) (h : ArriveSized E R F row) : ArriveSized E R F out := by
  unfold Counted.Grows at g
  unfold ArriveSized at h ⊢
  omega

theorem advance_una_K_le (R F : Nat) :
    fictionet_layer_tcp.Counted.arrive.Conn.advance_una.K 0 R F 0 ≤ advanceUnaBound R F := by
  unfold advanceUnaBound
  k_norm
  scalar_tac

variable {M Bf Rn Rw Ow : Type}

/-- The row-level steps of an arrival on rows within `E`, `R`, `F` places, for a
segment of at most `L` octets. -/
theorem arrive_row_work (mem : memory.Memory M Bf Rn Rw Ow) (R E F S V L : Nat) :
    Counted.ArriveRowWork mem (ArriveSized E R F) F (arriveRowStepsBound R E F S V L) L where
  flight_le _ h := h.2.2
  parts _ _ _ _ he hs hf h := by
    unfold ArriveSized at h ⊢
    rw [he, hs, hf]
    exact h
  row row key decoded seg bytes network sp dp ce tw now h hL :=
    (arrive_row_with_bounded _ _ _ _ row key decoded seg bytes network sp dp ce tw now
      (S := S) (V := V) h.1 h.2.1 h.2.2 hL).mono (by unfold arriveRowStepsBound; omega)
  row_mtu row key decoded seg bytes network sp dp ce tw now mtu h hL :=
    (arrive_row_with_mtu_bounded _ _ _ _ row key decoded seg bytes network sp dp ce tw now mtu
      (S := S) (V := V) h.1 h.2.1 h.2.2 hL).mono (by unfold arriveRowStepsBound; omega)
  una row ack stamps h :=
    (fictionet_layer_tcp.Counted.arrive.Conn.advance_una.work _ _ _ _ row ack stamps 0 R F 0
      (by have := h.2.1; omega) (by have := h.2.2; omega)).mono
      (by have := advance_una_K_le R F; unfold arriveRowStepsBound; omega)
  accept row mss ws sp seg ends now mtu _ :=
    (fictionet_layer_tcp.Counted.user.Conn.accept_syn_with_mtu.work _ _ _ _ row mss ws sp seg
      ends now mtu 0 0 0 0).mono (by unfold arriveRowStepsBound; k_norm; scalar_tac)
  seat row iss _ :=
    (fictionet_layer_tcp.Counted.user.Conn.seat_iss.work _ _ _ _ row iss).mono
      (by unfold arriveRowStepsBound; k_norm; scalar_tac)
  tick_keeps row now row' h hr := by
    obtain ⟨c, hc⟩ := (fictionet_layer_tcp.Counted.output.Conn.tick.erase _ _ _ _ row now row').mp hr
    exact h.of_grows (fictionet_layer_tcp.Counted.output.Conn.tick.keeps _ _ _ _ row now row' c hc)
  end_keeps row row' h hr := by
    obtain ⟨c, hc⟩ := (fictionet_layer_tcp.Counted.conn.Conn.end_time_wait.erase _ _ _ _ row row').mp hr
    exact h.of_grows (fictionet_layer_tcp.Counted.conn.Conn.end_time_wait.keeps _ _ _ _ row row' c hc)
  accept_keeps row mss ws sp seg ends now mtu row' h hr := by
    obtain ⟨c, hc⟩ := (fictionet_layer_tcp.Counted.user.Conn.accept_syn_with_mtu.erase _ _ _ _ row
      mss ws sp seg ends now mtu row').mp hr
    exact h.of_grows (fictionet_layer_tcp.Counted.user.Conn.accept_syn_with_mtu.keeps _ _ _ _ row
      mss ws sp seg ends now mtu row' c hc)
  seat_keeps row iss row' h hr := by
    obtain ⟨c, hc⟩ := (fictionet_layer_tcp.Counted.user.Conn.seat_iss.erase _ _ _ _ row iss row').mp hr
    exact h.of_grows (fictionet_layer_tcp.Counted.user.Conn.seat_iss.keeps _ _ _ _ row iss row' c hc)
  ack_keeps row seq window ack row' h hr := by
    obtain ⟨c, hc⟩ := (fictionet_layer_tcp.Counted.arrive.Conn.ack_of_syn.erase _ _ _ _ row seq window
      ack row').mp hr
    exact h.of_grows (fictionet_layer_tcp.Counted.arrive.Conn.ack_of_syn.keeps _ _ _ _ row seq window
      ack row' c hc)

/-- Under the invariant each seated row is within its tables' places. -/
theorem arrive_sized_of_inv {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {s : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow} {l : _} {h : _}
    (inv : TcpTopInvPlus mem laws config key cookieKey s l h) {R E F : Nat}
    (hR : ∀ i row, SlotSome mem s i row → ((runsLaw laws).view row.sacked.rows).length ≤ R)
    (hE : ∀ i row, SlotSome mem s i row → ((runsLaw laws).view row.early.rows).length ≤ E)
    (hF : ∀ i row, SlotSome mem s i row → flightPlaces (runsLaw laws) row.flight ≤ F) :
    ∀ i row, SlotSome mem s i row → ArriveSized E R F row := by
  intro i row slot
  obtain ⟨hs, he, hf, -, -⟩ := row_tables inv slot
  exact ⟨Nat.le_trans he (hE i row slot), Nat.le_trans hs (hR i row slot),
    Nat.le_trans hf (hF i row slot)⟩

end StackWork.Tcp
