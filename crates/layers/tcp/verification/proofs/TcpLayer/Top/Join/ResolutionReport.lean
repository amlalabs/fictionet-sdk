import TcpLayer.Effect.Tcp.Report
import TcpLayer.Effect.Icmp.Waiter
import TcpLayer.Lemmas.Late.ClosedRow
import TcpLayer.Top.Join.ArriveSteps

/-! # The rows over an ICMP arrival

An ICMP error can report or end a connection and update its path. One row takes it (`ArriveSteps.reported`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

theorem ArriveSteps.report {alone : Prop} {key : Array U8 32#usize} {micros now : U64}
    {Ready Taken : Usize → conn.Conn Bf Rn → conn.Conn Bf Rn → Prop}
    {At : Usize → Prop} {opens : conn.Ends → Prop} (steps : ArriveSteps mem alone key micros now Ready Taken At opens)
        (laws : TcpStorageLaws mem) {origin before after : Tcp M Bf Rn Rw Ow}
    {error : fictionet_interface_datagrams.Errored (Slice U8)} (held : RowsRel mem Ready origin before)
    (run : Tcp.report mem before error = ok after) : RowsRel mem Taken origin after := by
  rw [TcpEffect.Tcp.report_eq] at run
  have unchanged (same : ok {before with too_big := none} = ok after) :
      RowsRel mem Taken origin after := by
    obtain rfl := Library.ok_inj same
    exact SegmentSteps.taken_rows (steps.none_taken held) rfl
  split at run
  · exact unchanged run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  dsimp only at run
  split at run
  · exact unchanged run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · exact unchanged run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · exact unchanged run
  simp only [lift, bind_ok] at run
  split at run
  · exact unchanged run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  -- Read two ports and the quoted sequence before the row lookup.
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨matched, _, run⟩ := Library.bind_ok_inv run
  cases matched with
  | none => exact unchanged run
  | some i =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨entry, back⟩, read, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    cases entry with
    | none =>
      obtain rfl := Library.ok_inj run
      exact SegmentSteps.taken_rows (steps.none_taken held) (laws.keep_vacant_row before.rows i back read)
    | some row =>
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨effect, described⟩, icmp, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain ⟨_, flag, run⟩ := Library.bind_ok_inv run
      obtain ⟨reported, closed, run⟩ := Library.bind_ok_inv run
      have same : TcpEffect.Keeps reported row ∧ (effect ≠ .Abort → reported = described) ∧
          (effect = .Abort → reported.incarnation.state = .Closed ∨ reported.incarnation.state = .Listen) := by
        have prior := TcpEffect.icmp_error_with_quote_waiter icmp
        cases effect with
        | Kept | Advise =>
          obtain rfl := Library.ok_inj flag
          exact ⟨Library.ok_inj closed ▸ prior, fun _ => (Library.ok_inj closed).symm, nofun⟩
        | Abort =>
          obtain rfl := Library.ok_inj flag
          exact ⟨(TcpEffect.hard_icmp_close_waiter closed (TcpEffect.icmp_abort_opening icmp)).trans prior, (absurd rfl ·),
            fun _ => TcpLayerLate.hard_closed closed⟩
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run <;> obtain rfl := Library.ok_inj run <;>
        exact steps.write laws held read rfl (steps.reported (.of_waiter same.1) icmp same.2.1 same.2.2)

end TcpLayerTopJoin
