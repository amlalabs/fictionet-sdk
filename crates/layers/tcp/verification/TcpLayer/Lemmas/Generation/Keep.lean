import FictionetLayerTcp
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Tcp.OweWithTs
import TcpLayer.Effect.Tcp.QueueOwed
import TcpLayer.Effect.Tcp.FlushRowReset
import TcpLayer.Effect.Tcp.HostAbort

/-! # Host calls that keep the host's generation

Only an OPEN gives a name, so only `host_open_active` and `host_open_passive`
move `Tcp.generation`. The helpers an OPEN runs before it keep it:

* `owe_with_ts_generation`: queuing a reset on the host's ring.
* `flush_row_reset_generation`: moving a row's owed reset to the ring.

`host_abort_generation`: an ABORT gives no name either.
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

theorem host_abort_generation {s s' : Tcp M Bf Rn Rw Ow} {now : U64} {nm answer}
    (h : Tcp.host_abort mem s now nm = ok (answer, s')) : s'.generation = s.generation := by
  rw [TcpEffect.Tcp.host_abort_eq] at h
  obtain ⟨⟨o, _⟩, -, h⟩ := bind_ok_inv h
  cases o with
  | none => rw [← (Prod.mk.inj (ok_inj h)).2]
  | some row =>
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    split at h
    · iterate 3 obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨⟨res, _⟩, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      cases res with
      | Ok _ => rw [← (Prod.mk.inj (ok_inj h)).2]
      | Err _ =>
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        rw [← (Prod.mk.inj (ok_inj h)).2]
    · rw [← (Prod.mk.inj (ok_inj h)).2]

#print axioms owe_with_ts_generation
#print axioms flush_row_reset_generation
#print axioms host_abort_generation

end TcpLayerGeneration
