import SshEngine.Top.Window
import SshEngine.Effect.Window.Call
import SshEngine.Effect.Window.Start

/-! # The window of a channel, over every run -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh
open fictionet_core.byte_ring (ByteRing.push)

set_option autoImplicit false

namespace SshEngine.Window

local notation "ref" => alloc.vec.Vec.Insts.CoreConvertAsRefSlice U8
local notation "mut" => alloc.vec.Vec.Insts.CoreConvertAsMutSlice U8

variable {B W A N M : Type} {s : engine.Server B W A N M} {buf : world.Bytes B}
  {w : world.World W B N M} {a : world.Accounts A B} {read : B → Slice U8}
  {done now ins outs : List (types.Msg B N)} {acc : Account}

theorem steady_run (view : ∀ b, buf.coreconvertAsRefSelfSliceU8Inst.as_ref b = ok (read b))
    {chosen} (run : StrictRun.Calls buf w a chosen s ins outs) : Steady read [] ins outs s := by
  induction run with
  | new call => exact steady_new call
  | takeBelow _ _ _ input call h => exact (moves_take_below input call).steady h
  | giveBelow _ call h => exact h.give_below call
  | takeAbove _ call h => exact steady_take_above h call
  | giveAbove _ call h => exact (quiet_give_above call).steady h
  | recv _ call h => exact steady_recv h call
  | advance _ call h => exact steady_step h view call
  | processAll _ call h => exact steady_process_all h view call
  | roomBelow _ _ h | roomAbove _ _ h | wake _ _ h => exact h

theorem Tie.covers (h : Tie read done now ins outs s acc) : acc.Covers read done ins outs where
  said := by
    refine .trans ?_ h.said
    simp [given, List.filterMap_append, List.filterMap_filterMap, funext say_mark]
  opened := by
    refine .trans ?_ h.opened
    simp [given, List.filterMap_append, List.filterMap_filterMap, funext opening_mark]
  less := by
    refine .trans ?_ h.less
    simp [List.append_assoc]
  heard := h.heard
  taken := h.taken

/-- A sum with one place that counts. -/
private theorem sum_one {T : Type} {f : T → Nat} : ∀ {xs : List T} {k : Nat},
    (∀ i x, xs[i]? = some x → i ≠ k → f x = 0) → (xs.map f).sum = (xs[k]?.map f).getD 0
  | [], _, _ => rfl
  | x :: xs, 0, others => by
    have : (xs.map f).sum = 0 := List.sum_eq_zero <| by
      rintro _ found
      obtain ⟨y, among, rfl⟩ := List.mem_map.mp found
      obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp among
      exact others (i + 1) y at_ (by simp)
    simp [this]
  | x :: xs, k + 1, others => by
    simp [others 0 x rfl (by simp), sum_one (xs := xs) (k := k) fun i y h apart => others (i + 1) y h (by simpa)]

/-- The channel with a number sits at the place of that number. -/
theorem Tie.waiting (h : Tie read done now ins outs s acc) (sound : acc.Sound) (n : U32) :
    waiting s n = ((acc.chans n.val).map (·.unread)).getD 0 := by
  have own {k} {ch : engine.Channel B} (at_ : s.channels.slots.val[k]? = some (some ch)) : ch.id.val = k :=
    sound.chan_id k (chan ch) (by rw [h.chans, item, at_]; rfl)
  rw [Window.waiting, sum_one (k := n.val), h.chans, item]
  · rcases at_ : s.channels.slots.val[n.val]? with _ | _ | ch
    · rfl
    · rfl
    · simp [UScalar.eq_of_val_eq (own at_), chan]
  · rintro k (_ | ch) at_ apart
    · rfl
    · exact ite_eq_right fun same => apart (by rw [← own at_, same])

theorem Tie.fits (h : Tie read done now ins outs s acc) (sound : acc.Sound)
    {key : Usize} {ch : engine.Channel B} (get : ring.Slab.get s.channels key = ok (some ch)) :
    Storage.room ch.unread = s.settings.window_bytes.val ∧
    ch.unread.len.val + ch.receive_window.val ≤ s.settings.window_bytes.val :=
  h.size ▸ sound.stored key.val (chan ch) (by rw [h.chans, ← Table.get get]; rfl)

/-- What fits the window that the server still counts, fits the storage. -/
theorem push_taken (view : ∀ b, buf.coreconvertAsRefSelfSliceU8Inst.as_ref b = ok (read b))
    {chosen} (run : StrictRun.Calls buf w a chosen s ins outs)
    {key : Usize} {ch : engine.Channel B} (get : ring.Slab.get s.channels key = ok (some ch))
    {data : Slice U8} (fits : data.length ≤ ch.receive_window.val) {taken : Bool} {after}
    (push : ByteRing.push ref mut ch.unread data = ok (taken, after)) : taken = true := by
  obtain ⟨_, _, sound, h⟩ := steady_run view run
  have := h.fits sound get
  exact (Storage.push push (by omega)).1

end SshEngine.Window

namespace SshEngine

theorem window_run : WindowRun := by
  intro B W A N M buf w a read view chosen s ins outs run
  obtain ⟨_, _, sound, h⟩ := Window.steady_run view run
  exact ⟨fun _ _ get => (h.fits sound get).2, h.size ▸ sound.bounded h.covers (h.waiting sound)⟩

end SshEngine
