import FictionetLayerTcp
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Tcp.OweWithTs
import TcpLayer.Effect.Tcp.QueueOwed
import TcpLayer.Effect.Tcp.FlushRowReset
import TcpLayer.Effect.Tcp.HostAbort
import TcpLayer.Effect.Tcp.HostSet

/-! # Host calls that keep the host's generation

Only an OPEN gives a name, so only `host_open_active` and `host_open_passive`
move `Tcp.generation`. The helpers an OPEN runs before it keep it:

* `owe_with_ts_generation`: queuing a reset on the host's ring.
* `flush_row_reset_generation`: moving a row's owed reset to the ring.

`host_abort_only`: an ABORT writes the rows and whether a report is owed, so it gives no name either.
`host_set_only`: a setting writes the rows.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerGeneration

open TcpLayerScoreboard (ok_inj bind_ok_inv)

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

theorem owe_with_ts_generation
    {s s' : Tcp M Bf Rn Rw Ow} {ends : conn.Ends} {reply : arrive.Reply}
    {tos : U8} {hop : Option U8} {tp : Bool} {tv te : U32}
    (howe : Tcp.owe_with_ts mem s ends reply tos hop tp tv te = ok s') :
    s'.generation = s.generation := by
  obtain ⟨_, _, _, rfl⟩ := TcpEffect.owe_with_ts_frame mem howe
  rfl

theorem flush_row_reset_generation {s s' : Tcp M Bf Rn Rw Ow} {at_ : Usize}
    (h : Tcp.flush_row_reset mem s at_ = ok s') : s'.generation = s.generation := by
  simp only [TcpEffect.Tcp.flush_row_reset_eq] at h
  obtain ⟨⟨o, back⟩, -, h⟩ := bind_ok_inv h
  cases o with
  | none => rw [← ok_inj h]
  | some row =>
    simp only [uncurry_apply_pair] at h
    split at h
    · rw [← ok_inj h]
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      rw [owe_with_ts_generation h]

theorem host_abort_only {s s' : Tcp M Bf Rn Rw Ow} {now : U64} {nm answer}
    (h : Tcp.host_abort mem s now nm = ok (answer, s')) : ∃ rows reports_owed, s' = { s with rows, reports_owed } := by
  rw [TcpEffect.Tcp.host_abort_eq] at h
  obtain ⟨⟨o, _⟩, -, h⟩ := bind_ok_inv h
  cases o with
  | none => exact ⟨_, _, (Prod.mk.inj (ok_inj h)).2.symm⟩
  | some row =>
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    split at h
    · iterate 3 obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨⟨res, _⟩, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      cases res with
      | Ok _ => exact ⟨_, _, (Prod.mk.inj (ok_inj h)).2.symm⟩
      | Err _ =>
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        exact ⟨_, _, (Prod.mk.inj (ok_inj h)).2.symm⟩
    · exact ⟨_, _, (Prod.mk.inj (ok_inj h)).2.symm⟩

theorem host_set_only {s s' : Tcp M Bf Rn Rw Ow} {now : U64} {nm setting answer}
    (h : Tcp.host_set mem s now nm setting = ok (answer, s')) : ∃ rows, s' = { s with rows } := by
  rw [TcpEffect.Tcp.host_set_eq] at h
  obtain ⟨⟨o, _⟩, -, h⟩ := bind_ok_inv h
  cases o with
  | none => exact ⟨_, (Prod.mk.inj (ok_inj h)).2.symm⟩
  | some row =>
    iterate 2 obtain ⟨_, -, h⟩ := bind_ok_inv h
    split at h
    · exact ⟨_, (Prod.mk.inj (ok_inj h)).2.symm⟩
    · iterate 3 obtain ⟨_, -, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨_, -, h⟩ := bind_ok_inv h
        exact ⟨_, (Prod.mk.inj (ok_inj h)).2.symm⟩
      · exact ⟨_, (Prod.mk.inj (ok_inj h)).2.symm⟩

#print axioms owe_with_ts_generation
#print axioms flush_row_reset_generation

end TcpLayerGeneration
