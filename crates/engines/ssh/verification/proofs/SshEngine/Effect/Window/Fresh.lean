import SshEngine.Effect.Window.Find
import SshEngine.Window.Tie

/-! # Storage for a new channel, and storage given back -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh
open ReceiveBufferProofs (bind_ok_inv)
open SshEngine.StrictRun (pair_ok)

set_option autoImplicit false

namespace SshEngine.Window

variable {B W A N M : Type} {s next : engine.Server B W A N M} {buf : world.Bytes B}
  {w : world.World W B N M} {a : world.Accounts A B} {read : B → Slice U8}
  {done now ins outs : List (types.Msg B N)} {acc : Account}

/-- The account does not change when storage is taken. The storage is empty and
as large as a window. -/
theorem Tie.storage {storage : engine.Spare B} (h : Tie read done now ins outs s acc)
    (run : connection.Server.channel_storage buf w a s = ok (storage, next)) :
    (∃ spare, next = { s with spare }) ∧ Tie read done now ins outs next acc ∧
      storage.unread.len.val = 0 ∧ Storage.room storage.unread = acc.size.val := by
  rw [connection.Server.channel_storage] at run
  obtain ⟨o, rest, pop, run⟩ := pair_ok run
  obtain ⟨kept, items, -⟩ := Queue.pop h.spare pop
  have after : Tie read done now ins outs { s with spare := rest } acc :=
    { h with spare := kept, empty := fun x held => h.empty x (by simp [items, held]) }
  cases o with
  | some one =>
    cases Result.ok.injEq.mp run
    exact ⟨⟨_, rfl⟩, after, h.empty _ (by simp [items])⟩
  | none =>
    simp only [lift, bind_ok] at run
    obtain ⟨_, zeros, run⟩ := bind_ok_inv run
    obtain ⟨_, ring, run⟩ := bind_ok_inv run
    obtain ⟨_, -, run⟩ := bind_ok_inv run
    obtain ⟨_, -, run⟩ := bind_ok_inv run
    cases Result.ok.injEq.mp run
    exact ⟨⟨_, rfl⟩, after, Storage.zeros zeros ring |>.imp_right (·.trans (by simp [h.size]))⟩

/-- A new channel as the account shows it. -/
theorem Tie.channel {o : engine.Opening B} {peer window most : U32} {ch : engine.Channel B}
    (h : Tie read done now ins outs s acc)
    (run : connection.Server.new_channel buf w a s o peer window most = ok (ch, next)) :
    (∃ spare, next = { s with spare }) ∧ Tie read done now ins outs next acc ∧
      chan ch = .fresh acc.size o.id peer o.peer.isNone := by
  rw [connection.Server.new_channel] at run
  obtain ⟨storage, _, taken, done⟩ := pair_ok run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.injEq.mp done)
  obtain ⟨change, after, empty, room⟩ := h.storage taken
  simp [change, after, chan, empty, room, after.size, core.option.Option.is_none]

/-- The account does not change when a channel's storage is given back. -/
theorem Tie.recycle {ch : engine.Channel B} (h : Tie read done now ins outs s acc)
    (room : Storage.room ch.unread = acc.size.val)
    (run : connection.Server.recycle buf w a s ch = ok next) :
    Tie read done now ins outs next acc := by
  rw [connection.Server.recycle] at run
  obtain ⟨_, keep, run⟩ := bind_ok_inv run
  obtain ⟨_, -, run⟩ := bind_ok_inv run
  obtain ⟨_, -, run⟩ := bind_ok_inv run
  obtain ⟨_, _, push, run⟩ := pair_ok run
  cases Result.ok.injEq.mp run
  obtain ⟨kept, items⟩ := Queue.push h.spare push
  have keep := Storage.keep keep
  refine { h with spare := kept, empty := fun x held => ?_ }
  rcases List.mem_append.mp (items.subset held) with old | new
  · exact h.empty x old
  · cases List.mem_singleton.mp new
    exact ⟨by simpa using keep.2, keep.1.trans room⟩

end SshEngine.Window
