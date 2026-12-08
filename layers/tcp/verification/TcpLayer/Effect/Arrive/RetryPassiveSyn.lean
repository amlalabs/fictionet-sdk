import FictionetLayerTcp.Groups.arrive_Conn_retry_passive_syn
import TcpLayer.Effect.Arrive.ReturnsToListen
import TcpLayer.Effect.Conn.InvalidAckPaced
import TcpLayer.Lemmas.Row.StateRead

/-! The passive duplicate SYN read and its effect on the row. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The passive retry's guards and the row left by the shared pacing step. -/
theorem retry_passive_syn_eq (row : conn.Conn B E) (seg : arrive.Seg)
    (lifted : U64) (paws unsent : Bool) :
    arrive.Conn.retry_passive_syn iR iM eR eM row seg lifted paws unsent =
      (if paws = false ∧ seg.flags &&& ~~~(arrive.ECE ||| arrive.CWR) = arrive.SYN ∧
          seg.text = 0#usize ∧ lifted = row.incarnation.recv.irs ∧
          TcpLayerStateRead.synReceived row.incarnation.state = true then do
        let passive ← arrive.Conn.returns_to_listen iR iM eR eM row
        if passive then
          if unsent then ok (true, row)
          else
            let (paced, checked) ← conn.Conn.invalid_ack_paced iR iM eR eM row 0#u64
            ok (true, if paced then checked else
              { checked with owes := true, incarnation.send.next := checked.incarnation.send.iss })
        else ok (false, row)
      else ok (false, row)) := by
  unfold arrive.Conn.retry_passive_syn
  cases paws with
  | true => simp
  | false =>
    by_cases flags : seg.flags &&& ~~~(arrive.ECE ||| arrive.CWR) = arrive.SYN
    · by_cases empty : seg.text = 0#usize
      · by_cases atIrs : lifted = row.incarnation.recv.irs
        · cases state : row.incarnation.state <;>
            simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok, flags, empty, atIrs,
              TcpLayerStateRead.synReceived, uncurry_apply_pair, true_and] <;> rw [TcpLayerStateRead.with_state state]
          apply congrArg (fun k => Std.bind _ k)
          funext passive
          cases passive <;> cases unsent <;> simp only [Bool.false_eq_true, ↓reduceIte]
          apply congrArg (fun k => Std.bind _ k)
          funext pacedRow
          obtain ⟨paced, checked⟩ := pacedRow
          cases paced <;> rfl
        · simp [lift, flags, empty, atIrs]
      · simp [lift, flags, empty]
    · simp [lift, flags]

theorem retry_passive_syn_total (row : conn.Conn B E) (seg : arrive.Seg)
    (lifted : U64) (paws unsent : Bool) :
    ∃ handled out, arrive.Conn.retry_passive_syn iR iM eR eM row seg lifted paws unsent =
      ok (handled, out) := by
  rw [retry_passive_syn_eq]
  split
  · rw [TcpLayerReturnsToListen.returns_to_listen_eq, bind_ok]
    split
    · split
      · exact ⟨_, _, rfl⟩
      · rw [invalid_ack_paced_eq, bind_ok]
        obtain ⟨paced, checked⟩ := invalidAckPacedRow row 0#u64
        exact ⟨true, if paced then checked else
          { checked with owes := true, incarnation.send.next := checked.incarnation.send.iss }, rfl⟩
    · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

theorem retry_passive_syn_of_other_state (row : conn.Conn B E) (seg : arrive.Seg)
    (lifted : U64) (paws unsent : Bool)
    (different : row.incarnation.state ≠ .SynReceived) :
    arrive.Conn.retry_passive_syn iR iM eR eM row seg lifted paws unsent = ok (false, row) := by
  rw [retry_passive_syn_eq]
  exact ite_eq_right (fun guard => different (TcpLayerStateRead.synReceived_of guard.2.2.2.2))

/-- A handled retry found the passive SYN and kept it past PAWS. -/
theorem retry_passive_syn_guard {row out : conn.Conn B E} {seg : arrive.Seg}
    {lifted : U64} {paws unsent : Bool}
    (run : arrive.Conn.retry_passive_syn iR iM eR eM row seg lifted paws unsent =
      ok (true, out)) :
    paws = false ∧ seg.flags &&& ~~~(arrive.ECE ||| arrive.CWR) = arrive.SYN ∧
      seg.text = 0#usize ∧ lifted = row.incarnation.recv.irs ∧
      row.incarnation.state = .SynReceived ∧
      arrive.Conn.returns_to_listen iR iM eR eM row = ok true := by
  rw [retry_passive_syn_eq] at run
  split at run
  · rename_i guard
    obtain ⟨passive, readPassive, run⟩ := Library.bind_ok_inv run
    cases passive
    · exact Bool.noConfusion (Library.ok_pair_inj run).1
    · exact ⟨guard.1, guard.2.1, guard.2.2.1, guard.2.2.2.1,
        TcpLayerStateRead.synReceived_of guard.2.2.2.2, readPassive⟩
  · exact Bool.noConfusion (Library.ok_pair_inj run).1

/-- Before the first SYN,ACK, a duplicate SYN leaves the pending send intact. -/
theorem retry_passive_syn_unsent {row out : conn.Conn B E} {seg : arrive.Seg}
    {lifted : U64} {paws : Bool}
    (run : arrive.Conn.retry_passive_syn iR iM eR eM row seg lifted paws true =
      ok (true, out)) : out = row := by
  obtain ⟨clear, flags, noText, atIrs, state, passive⟩ := retry_passive_syn_guard iR iM eR eM run
  have syn : TcpLayerStateRead.synReceived row.incarnation.state = true := by
    rw [state]
    rfl
  rw [retry_passive_syn_eq, ite_eq_left ⟨clear, flags, noText, atIrs, syn⟩, passive] at run
  simp only [bind_ok, ↓reduceIte] at run
  exact (Library.ok_pair_inj run).2.symm

/-- The native row committed by an unpaced duplicate SYN after the first SYN,ACK. -/
def passiveSynRetryRow (row : conn.Conn B E) : conn.Conn B E :=
  { row with
    owes := true
    incarnation.recv_cold.invalid_ack_at := row.now
    incarnation.send.next := row.incarnation.send.iss }

/-- A retry after the first SYN,ACK keeps the row while paced. Otherwise it
records the arrival clock, rewinds SND.NXT to ISS, and raises the output flag. -/
theorem retry_passive_syn_sent {row out : conn.Conn B E} {seg : arrive.Seg}
    {lifted : U64} {paws : Bool}
    (run : arrive.Conn.retry_passive_syn iR iM eR eM row seg lifted paws false =
      ok (true, out)) :
    out = if invalidAckWithinPace row then row else passiveSynRetryRow row := by
  obtain ⟨clear, flags, noText, atIrs, state, passive⟩ :=
    retry_passive_syn_guard iR iM eR eM run
  have syn : TcpLayerStateRead.synReceived row.incarnation.state = true := by
    rw [state]
    rfl
  rw [retry_passive_syn_eq, ite_eq_left ⟨clear, flags, noText, atIrs, syn⟩, passive] at run
  simp only [Bool.false_eq_true, ↓reduceIte] at run
  cases paced : invalidAckWithinPace row
  · rw [invalid_ack_paced_eq, invalidAckPacedRow_zero_unpaced row paced] at run
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at run
    exact (Library.ok_pair_inj run).2.symm
  · rw [invalid_ack_paced_eq, invalidAckPacedRow_zero_paced row paced] at run
    simp only [bind_ok, uncurry_apply_pair, ↓reduceIte] at run
    exact (Library.ok_pair_inj run).2.symm

/-- A retry that declines the segment leaves the input row intact. -/
theorem retry_passive_syn_declined {row out : conn.Conn B E} {seg : arrive.Seg}
    {lifted : U64} {paws unsent : Bool}
    (run : arrive.Conn.retry_passive_syn iR iM eR eM row seg lifted paws unsent =
      ok (false, out)) : out = row := by
  rw [retry_passive_syn_eq] at run
  split at run
  · obtain ⟨passive, _, run⟩ := Library.bind_ok_inv run
    cases passive <;> simp only [Bool.false_eq_true, ↓reduceIte] at run
    · exact (Library.ok_pair_inj run).2.symm
    · cases unsent <;> simp only [Bool.false_eq_true, ↓reduceIte] at run
      · obtain ⟨⟨paced, _⟩, _, run⟩ := Library.bind_ok_inv run
        cases paced <;> simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at run <;>
          exact Bool.noConfusion (Library.ok_pair_inj run).1
      · exact Bool.noConfusion (Library.ok_pair_inj run).1
  · exact (Library.ok_pair_inj run).2.symm

end TcpEffect
