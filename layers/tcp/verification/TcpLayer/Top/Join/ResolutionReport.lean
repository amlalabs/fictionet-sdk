import TcpLayer.Top.Join.ResolutionTrace
import TcpLayer.Effect.Tcp.Report
import TcpLayer.Effect.Icmp.Waiter

/-! An ICMP arrival can report or retire a connection and update its path.
Its row writeback preserves the local resolution marker. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

theorem WaitersAccounted.of_report
    {laws : TcpStorageLaws mem} {before after : Tcp M Bf Rn Rw Ow}
    {waits : Nat → Option Nat} {error : fictionet_interface_datagrams.Errored (Slice U8)}
    (accounted : WaitersAccounted (mem := mem) before waits)
    (run : Tcp.report mem before error = ok after) :
    WaitersAccounted (mem := mem) after waits := by
  rw [TcpEffect.Tcp.report_eq] at run
  have unchanged (same : ok {before with too_big := none} = ok after) :
      WaitersAccounted (mem := mem) after waits := by
    obtain rfl := Library.ok_inj same
    exact accounted.of_same_rows rfl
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
      exact accounted.of_same_rows (laws.keep_vacant_row before.rows i back read)
    | some row =>
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨_, described⟩, icmp, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨reported, closed, run⟩ := Library.bind_ok_inv run
      have same : TcpEffect.waiter reported = TcpEffect.waiter row := by
        have prior := TcpEffect.icmp_error_with_quote_waiter icmp
        split at closed
        · exact (TcpEffect.hard_icmp_close_waiter closed).trans prior
        · obtain rfl := Library.ok_inj closed
          exact prior
      split at run <;> obtain rfl := Library.ok_inj run <;>
        exact accounted.of_row_write (laws := laws) read rfl (Or.inr same)

#print axioms WaitersAccounted.of_report

end TcpLayerTopJoin
