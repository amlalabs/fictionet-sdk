import TcpLayer.Top.Join.RowsKeptHost
import TcpLayer.Effect.Tcp.Report
import TcpLayer.Effect.Icmp.Waiter

/-! An ICMP arrival can report or retire a connection and update its path.
Its row writeback preserves the local resolution marker. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

theorem RowsKept.of_report
    {laws : TcpStorageLaws mem} {before after : Tcp M Bf Rn Rw Ow}
    {origin : Tcp M Bf Rn Rw Ow} {error : fictionet_interface_datagrams.Errored (Slice U8)}
    (held : RowsKept mem origin before)
    (run : Tcp.report mem before error = ok after) :
    RowsKept mem origin after := by
  rw [TcpEffect.Tcp.report_eq] at run
  have unchanged (same : ok {before with too_big := none} = ok after) :
      RowsKept mem origin after := by
    obtain rfl := Library.ok_inj same
    exact held.of_same_rows rfl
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
      exact held.of_same_rows (laws.keep_vacant_row before.rows i back read)
    | some row =>
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨effect, described⟩, icmp, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain ⟨_, flag, run⟩ := Library.bind_ok_inv run
      obtain ⟨reported, closed, run⟩ := Library.bind_ok_inv run
      have same : TcpEffect.Keeps reported row := by
        have prior := TcpEffect.icmp_error_with_quote_waiter icmp
        split at closed
        · rename_i aborts
          have abort : effect = .Abort := by
            cases effect with
            | Abort => rfl
            | Kept => rw [aborts] at flag; cases Library.ok_inj flag
          subst abort
          exact (TcpEffect.hard_icmp_close_waiter closed (TcpEffect.icmp_abort_opening icmp)).trans prior
        · obtain rfl := Library.ok_inj closed
          exact prior
      split at run <;> obtain rfl := Library.ok_inj run <;>
        exact held.of_row_write laws read rfl (.of_waiter same)

#print axioms RowsKept.of_report

end TcpLayerTopJoin
