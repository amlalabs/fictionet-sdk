import FictionetEngineSsh.Groups.connection_Server_next_adjust_loop
import FictionetEngineSsh.Groups.step_Server_adjust_window
import FictionetEngineSsh.Groups.step_Server_recv
import SshEngine.Effect.Window.Fresh
import SshEngine.Effect.Window.QuietConnection
import SshEngine.Window.Steps

/-! # Data that arrives, data that is read, and more window for the client -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh
open ReceiveBufferProofs (bind_ok_inv)
open SshEngine.StrictRun (pair_ok)

set_option autoImplicit false

namespace SshEngine.Window

variable {B W A N M : Type} {s next : engine.Server B W A N M} {buf : world.Bytes B}
  {w : world.World W B N M} {a : world.Accounts A B} {read : B → Slice U8}
  {done now ins outs : List (types.Msg B N)} {acc : Account} {n p : U32} {k : Usize}
  {ch : engine.Channel B}

/-- The account of a channel, and of the table after the channel changed. -/
theorem Tie.mutate {back : Option (engine.Channel B) → ring.Slab (engine.Channel B)}
    (h : Tie read done now ins outs s acc) (place : k.val = n.val)
    (run : ring.Slab.get_mut s.channels k = ok (some ch, back)) :
    acc.chans n.val = some (chan ch) ∧ ∀ new,
      Listed (back (some new)) s.settings.channels.val ∧
        ∀ j, put acc.chans n.val (some (chan new)) j = (item (back (some new)) j).map chan := by
  obtain ⟨held, after⟩ := Table.get_mut h.channels run
  rw [place] at held after
  refine ⟨by rw [h.chans, ← held]; rfl, fun new => ⟨(after _).1, ?_⟩⟩
  rw [(after _).2]
  exact put_view h.chans _ (some new)

/-- What the server owes is the window less what waits and what it still counts. -/
theorem owed_window {bytes : U32} (small : ch.unread.len.val ≤ U32.max) (more : bytes > 0#u32)
    (run : connection.Server.owed_window buf w a s ch = ok bytes) :
    ¬ ch.closing ∧
      ch.unread.len.val + ch.receive_window.val + bytes.val = s.settings.window_bytes.val := by
  rw [connection.Server.owed_window] at run
  split at run
  · cases Result.ok.injEq.mp run; exact absurd more (by decide)
  rename_i open_
  refine ⟨open_, ?_⟩
  iterate 2
    split at run
    · cases Result.ok.injEq.mp run; exact absurd more (by decide)
  simp only [fictionet_core.byte_ring.ByteRing.impl.len, lift, bind_ok] at run
  obtain ⟨_, one, run⟩ := bind_ok_inv run
  obtain ⟨owed, two, run⟩ := bind_ok_inv run
  obtain ⟨_, -, run⟩ := bind_ok_inv run
  have one := Counted.uscalar_sub_ok one
  have two := Counted.uscalar_sub_ok two
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)] at one
  suffices owed = bytes by subst this; omega
  split at run
  · exact Result.ok.injEq.mp run
  obtain ⟨_, -, run⟩ := bind_ok_inv run
  split at run
  · exact Result.ok.injEq.mp run
  · cases Result.ok.injEq.mp run; exact absurd more (by decide)

/-- The channel at this place is owed this much window. -/
private def Owes (buf : world.Bytes B) (w : world.World W B N M) (a : world.Accounts A B)
    (s : engine.Server B W A N M) : Option (Usize × U32) → Prop
  | some (key, bytes) => bytes > 0#u32 ∧
      ∃ ch, item s.channels key.val = some ch ∧ connection.Server.owed_window buf w a s ch = ok bytes
  | none => True

private theorem next_adjust : ∀ start o,
    connection.Server.next_adjust_loop buf w a s start = ok o → Owes buf w a s o := by
  apply connection.Server.next_adjust_loop.fixpoint_induct buf w a s
    (motive := fun f => ∀ start o, f start = ok o → Owes buf w a s o)
  · exact Loop.answers_admissible1 (fun _ => Owes buf w a s)
  intro f ih start o run
  dsimp only at run
  local_frame run
  all_goals grind [Owes, → Table.get]

theorem steady_adjust_window {more : Bool} (h : Steady read now ins outs s)
    (run : step.Server.adjust_window buf w a s = ok (more, next)) : Steady read now ins outs next := by
  obtain ⟨done, acc, sound, h⟩ := h
  rw [step.Server.adjust_window] at run
  obtain ⟨_, -, run⟩ := bind_ok_inv run
  split at run
  case isFalse => cases Result.ok.injEq.mp run; exact ⟨done, acc, sound, h⟩
  obtain ⟨found, find, run⟩ := bind_ok_inv run
  split at run
  · cases Result.ok.injEq.mp run; exact ⟨done, acc, sound, h⟩
  rename_i pair
  obtain ⟨key, bytes⟩ := pair
  obtain ⟨more, ch, held, owed⟩ := next_adjust _ _ find
  obtain ⟨o, back, get, run⟩ := pair_ok run
  have same := (Table.get_mut h.channels get).1
  rw [held] at same
  subst same
  obtain ⟨_, add, run⟩ := bind_ok_inv run
  obtain ⟨_, _, push, run⟩ := pair_ok run
  cases Result.ok.injEq.mp run
  have number : ch.id.val = key.val := sound.chan_id key.val (chan ch) (by rw [h.chans, held]; rfl)
  obtain ⟨account, change⟩ := h.mutate number.symm get
  have fits := (sound.stored _ _ account).2
  obtain ⟨open_, sum⟩ := owed_window (by simp only [chan] at fits; scalar_tac) more owed
  obtain ⟨kept, said, confirms⟩ := h.waits push
  obtain ⟨listed, chans⟩ := change { ch with receive_window := _ }
  exact ⟨done, _, sound.grant (b := bytes.val) account open_ (by simp [chan, h.size, sum]), { h with
    channels := listed, ready := kept, said
    chans := by simpa [chan, Counted.uscalar_add_ok add] using chans
    confirms := by simpa [readyMark, List.filterMap_cons] using confirms }⟩

theorem steady_recv {out rest answer} (h : Steady read now ins outs s)
    (run : step.Server.recv buf w a s n out = ok (answer, next, rest)) :
    Steady read now ins outs next := by
  have h₀ := h
  obtain ⟨done, acc, sound, h⟩ := h
  rw [step.Server.recv] at run
  obtain ⟨found, find, run⟩ := bind_ok_inv run
  split at run
  · cases Result.ok.injEq.mp run; exact h₀
  rename_i key
  obtain ⟨o, back, get, run⟩ := pair_ok run
  cases o with
  | none =>
    cases Result.ok.injEq.mp run
    exact Quiet.steady (by constructor <;> grind) h₀
  | some ch =>
    obtain ⟨account, change⟩ := h.mutate (find_channel find) get
    have taken {count after} (take : fictionet_core.byte_ring.ByteRing.read
        (alloc.vec.Vec.Insts.CoreConvertAsRefSlice U8) (alloc.vec.Vec.Insts.CoreConvertAsMutSlice U8)
        ch.unread out = ok (count, after)) :
        Steady read now ins outs { s with channels := back (some { ch with unread := after.1 }) } := by
      obtain ⟨room, less⟩ := Storage.read take
      obtain ⟨listed, chans⟩ := change { ch with unread := after.1 }
      exact ⟨done, _, sound.read account less, { h with
        channels := listed, chans := by simpa [chan, room] using chans }⟩
    obtain ⟨_, -, run⟩ := bind_ok_inv run
    split at run
    · iterate 2
        split at run
        · cases Result.ok.injEq.mp run
          exact Quiet.steady (by constructor <;> grind) h₀
      obtain ⟨_, _, take, run⟩ := pair_ok run
      cases Result.ok.injEq.mp run
      exact taken take
    · obtain ⟨_, _, take, run⟩ := pair_ok run
      cases Result.ok.injEq.mp run
      exact taken take

theorem Tie.receive_data {data : B} {keep : Bool} {m : types.Msg B N}
    (h : Tie read done [m] ins outs s acc) (sound : acc.Sound) (place : k.val = n.val)
    (view : buf.coreconvertAsRefSelfSliceU8Inst.as_ref data = ok (read data))
    (heard : hear read m = some (.octets n (read data).length)) (plain : takes m = none)
    (ready : ∀ c, acc.chans n.val = some c → c.confirmed)
    (run : connection.Server.receive_data buf w a s k keep data = ok next) :
    Steady read [] ins outs next := by
  rw [connection.Server.receive_data] at run
  obtain ⟨o, back, get, run⟩ := pair_ok run
  have quiet (quiet : Quiet s next) : Steady read [] ins outs next :=
    (quiet.steady ⟨done, acc, sound, h⟩).skip
  cases o with
  | none =>
    cases Result.ok.injEq.mp run
    exact quiet (by constructor <;> grind)
  | some ch =>
    obtain ⟨account, change⟩ := h.mutate place get
    obtain ⟨_, bytes, run⟩ := bind_ok_inv run
    cases Result.ok.injEq.mp (bytes.symm.trans view)
    dsimp only at run
    split at run
    · exact quiet (by constructor <;> grind)
    split at run
    · exact quiet (by constructor <;> grind)
    simp only [lift, bind_ok] at run
    split at run
    · exact quiet (by constructor <;> grind)
    obtain ⟨taken, least, run⟩ := bind_ok_inv run
    have least : taken.val = min (read data).length ch.receive_window.val := by
      have wide : (UScalar.cast .Usize ch.receive_window).val = ch.receive_window.val := place_val
      split at least <;> cases Result.ok.injEq.mp least <;> scalar_tac
    obtain ⟨left, sub, run⟩ := bind_ok_inv run
    have sub := Counted.uscalar_sub_ok sub
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by
      have := ch.receive_window.hBounds; rw [least]; omega)] at sub
    have now_ {unread d} (same : Storage.room unread = Storage.room ch.unread)
        (more : unread.len.val = ch.unread.len.val + d) (short : d ≤ taken.val) :
        Steady read [] ins outs
          { s with channels := back (some { ch with receive_window := left, unread }) } := by
      obtain ⟨listed, chans⟩ := change { ch with receive_window := left, unread }
      obtain ⟨one, two, less⟩ := h.processed
      refine ⟨_, _, sound.data (b := (read data).length) (d := d) account (ready _ account) ‹_› (least ▸ short),
        { h with
          channels := listed, chans := ?_, less
          heard := by simpa [heard] using one, taken := by simpa [plain] using two }⟩
      have rest : left.val = ch.receive_window.val - min (read data).length ch.receive_window.val := by omega
      simpa [chan, same, more, rest] using chans
    split at run
    case isFalse =>
      cases Result.ok.injEq.mp run
      exact now_ (d := 0) rfl rfl (Nat.zero_le _)
    split at run
    · cases Result.ok.injEq.mp run
      exact now_ (d := 0) rfl rfl (Nat.zero_le _)
    obtain ⟨_, -, run⟩ := bind_ok_inv run
    obtain ⟨part, cut, run⟩ := bind_ok_inv run
    obtain ⟨_, unread, push, run⟩ := pair_ok run
    have length : part.length = taken.val := (Counted.len_index_range_to cut).1
    obtain ⟨room, fits⟩ := sound.stored _ _ account
    simp only [chan] at room fits
    obtain ⟨-, same, more⟩ := Storage.push push (by omega)
    have after := now_ same (length ▸ more) le_rfl
    split at run
    · exact (quiet_announce (buf := buf) (w := w) (a := a) run).steady after
    · cases Result.ok.injEq.mp run
      exact after

end SshEngine.Window
