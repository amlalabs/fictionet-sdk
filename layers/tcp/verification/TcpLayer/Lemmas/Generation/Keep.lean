import FictionetLayerTcp
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Tcp.OweWithTs
import TcpLayer.Effect.Tcp.FlushRowReset

/-! # Host calls that keep the host's generation

Only an OPEN gives a name, so only `host_open_active` and `host_open_passive`
move `Tcp.generation`. The helpers an OPEN runs before it keep it:

* `owe_with_ts_generation`: queuing a reset on the host's ring.
* `flush_row_reset_generation`: moving a row's owed reset to the ring.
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
  cases advises : TcpEffect.Tcp.replyAdvises reply
  case true =>
    rw [TcpEffect.Tcp.replyAdvises_true advises, TcpEffect.Tcp.owe_with_ts_advise] at howe
    rw [← ok_inj howe]
  simp only [TcpEffect.Tcp.owe_with_ts_eq, advises, Bool.false_eq_true, ↓reduceIte] at howe
  obtain ⟨⟨places, back⟩, -, howe⟩ := bind_ok_inv howe
  change (if s.owed_len >= Slice.len places then _ else _) = ok s' at howe
  split at howe
  · rw [← ok_inj howe]
  · cases reply with
    | None => rw [← ok_inj howe]
    | Advise => rw [← ok_inj howe]
    | Reset sq =>
      obtain ⟨_, _, howe⟩ := bind_ok_inv howe
      obtain ⟨_, _, howe⟩ := bind_ok_inv howe
      obtain ⟨_, _, howe⟩ := bind_ok_inv howe
      obtain ⟨_, _, howe⟩ := bind_ok_inv howe
      rw [← ok_inj howe]
    | ResetAck ak =>
      simp only [lift, bind_ok] at howe
      obtain ⟨_, _, howe⟩ := bind_ok_inv howe
      obtain ⟨_, _, howe⟩ := bind_ok_inv howe
      obtain ⟨_, _, howe⟩ := bind_ok_inv howe
      obtain ⟨_, _, howe⟩ := bind_ok_inv howe
      rw [← ok_inj howe]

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

#print axioms owe_with_ts_generation
#print axioms flush_row_reset_generation

end TcpLayerGeneration
