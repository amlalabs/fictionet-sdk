import SshEngine.Effect.Window.Fresh
import SshEngine.Effect.Window.QuietCommand
import SshEngine.Window.Steps

/-! # Opens, and the answers to them -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh
open ReceiveBufferProofs (bind_ok_inv)
open SshEngine.StrictRun (pair_ok)

set_option autoImplicit false

namespace SshEngine.Window

variable {B W A N M : Type} {s next : engine.Server B W A N M} {buf : world.Bytes B}
  {w : world.World W B N M} {a : world.Accounts A B} {read : B → Slice U8}
  {done now ins outs : List (types.Msg B N)} {acc : Account} {n p : U32} {k : Usize}

namespace Tie

theorem free (h : Tie read done now ins outs s acc)
    (run : connection.Server.peer_free buf w a s p = ok true) : acc.Free p := by
  obtain ⟨chans, asks⟩ := Window.peer_free h.channels h.openings run
  constructor
  · intro k c held
    rw [h.chans, Option.map_eq_some_iff] at held
    obtain ⟨ch, held, rfl⟩ := held
    exact chans k ch held
  · intro k o held
    rw [h.asks, Option.map_eq_some_iff] at held
    obtain ⟨o, held, rfl⟩ := held
    exact asks k o held

/-- An unused number, and its place in the tables. -/
theorem unused (h : Tie read done now ins outs s acc)
    (room : connection.Server.channel_room buf w a s = ok true)
    (run : connection.Server.allocate buf w a s = ok (some n)) :
    acc.chans n.val = none ∧ acc.asks n.val = none ∧ n.val < s.settings.channels.val := by
  obtain ⟨chan, ask, less⟩ := allocate run
  exact ⟨by rw [h.chans, chan]; rfl, by rw [h.asks, ask]; rfl, less.trans_lt (channel_room room)⟩

/-- The table of opens after an open was added. -/
theorem opened_at {o : engine.Opening B} {t : ring.Slab (engine.Opening B)} {fresh : Bool}
    (h : Tie read done now ins outs s acc) (none_ : acc.asks n.val = none)
    (room : n.val < s.settings.channels.val)
    (run : ring.Slab.insert s.openings (UScalar.cast .Usize n) o = ok (fresh, t)) :
    Listed t s.settings.channels.val ∧
      ∀ k, put acc.asks n.val (some (ask o)) k = (item t k).map ask := by
  rw [h.asks, Option.map_eq_none_iff] at none_
  rw [← place_val] at none_ room ⊢
  obtain ⟨listed, items⟩ := Table.insert h.openings none_ room run
  exact ⟨listed, items ▸ put_view h.asks _ (some o)⟩

/-- The table of channels after a channel took the place of an open. -/
theorem channel_at {o : engine.Opening B} {ch : engine.Channel B} {t : ring.Slab (engine.Channel B)}
    {fresh : Bool} (h : Tie read done now ins outs s acc) (sound : acc.Sound) (place : k.val = n.val)
    (held : item s.openings n.val = some o)
    (run : ring.Slab.insert s.channels k ch = ok (fresh, t)) :
    Listed t s.settings.channels.val ∧
      ∀ j, put acc.chans n.val (some (chan ch)) j = (item t j).map chan := by
  rw [← place] at held ⊢
  have none_ : item s.channels k.val = none := by
    have := sound.apart k.val
    rwa [h.asks, held, h.chans, or_iff_left (by simp), Option.map_eq_none_iff] at this
  have room : k.val < s.settings.channels.val := by
    have := h.openings.slots
    grind [item]
  obtain ⟨listed, items⟩ := Table.insert h.channels none_ room run
  exact ⟨listed, items ▸ put_view h.chans _ (some ch)⟩

end Tie

/-- The server refuses the client's open at once. -/
theorem Tie.deny {reason window most kind}
    (h : Tie read done [.ChannelOpen p window most kind] ins outs s acc) (sound : acc.Sound)
    (free : acc.Free p) (run : connection.Server.open_failure buf w a s p reason = ok next) :
    Steady read [] ins outs next := by
  rw [connection.Server.open_failure] at run
  obtain ⟨_, _, push, run⟩ := pair_ok run
  cases Result.ok.injEq.mp run
  obtain ⟨kept, said, confirms⟩ := h.waits push
  obtain ⟨heard, taken, less⟩ := h.processed
  exact ⟨_, _, sound.deny free, { h with
    ready := kept, said
    confirms := by simpa [readyMark, List.filterMap_cons] using confirms
    heard := by simpa [hear] using heard, taken := by simpa [takes] using taken, less }⟩

theorem steady_receive_open {window most kind}
    (h : Steady read [.ChannelOpen p window most kind] ins outs s)
    (run : connection.Server.receive_open buf w a s p window most kind = ok next) :
    Steady read [] ins outs next := by
  have h₀ := h
  obtain ⟨done, acc, sound, h⟩ := h
  rw [connection.Server.receive_open] at run
  obtain ⟨one, free, run⟩ := bind_ok_inv run
  split at run
  case isFalse => exact ((quiet_disconnect run).steady h₀).skip
  subst one
  have free := h.free free
  iterate 3
    obtain ⟨_, -, run⟩ := bind_ok_inv run
    split at run
    case isFalse => exact h.deny sound free run
  obtain ⟨room, enough, run⟩ := bind_ok_inv run
  split at run
  case isFalse => exact h.deny sound free run
  subst room
  obtain ⟨number, new, run⟩ := bind_ok_inv run
  split at run
  · exact h.deny sound free run
  obtain ⟨chan, ask, less⟩ := h.unused enough new
  obtain ⟨mid, quiet, run⟩ := bind_ok_inv run
  have quiet := quiet_spend_x11 quiet
  have h := quiet.tie h
  obtain ⟨_, -, run⟩ := bind_ok_inv run
  obtain ⟨_, _, -, run⟩ := pair_ok run
  simp only [lift, bind_ok] at run
  obtain ⟨_, table, insert, run⟩ := pair_ok run
  cases Result.ok.injEq.mp run
  obtain ⟨listed, asks⟩ := h.opened_at ask (quiet.settings ▸ less) insert
  obtain ⟨heard, taken, less⟩ := h.processed
  exact ⟨_, _, sound.take chan ask free, { h with
    asks, openings := listed
    heard := by simpa [hear] using heard, taken := by simpa [takes] using taken, less }⟩

theorem steady_on_open_local {kind answer} (h : Steady read now ins outs s)
    (room : connection.Server.channel_room buf w a s = ok true)
    (run : step.Server.on_open_local buf w a s kind = ok (answer, next)) :
    Steady read now ins outs next := by
  obtain ⟨done, acc, sound, h⟩ := h
  rw [step.Server.on_open_local] at run
  split at run
  · cases Result.ok.injEq.mp run; exact ⟨done, acc, sound, h⟩
  obtain ⟨active, -, run⟩ := bind_ok_inv run
  split at run
  case isFalse => cases Result.ok.injEq.mp run; exact ⟨done, acc, sound, h⟩
  obtain ⟨number, free, run⟩ := bind_ok_inv run
  split at run
  · cases Result.ok.injEq.mp run; exact ⟨done, acc, sound, h⟩
  rename_i id
  obtain ⟨chan, ask, less⟩ := h.unused room free
  iterate 3
    obtain ⟨_, -, run⟩ := bind_ok_inv run
    split at run
    case isFalse => cases Result.ok.injEq.mp run; exact ⟨done, acc, sound, h⟩
  obtain ⟨mid, quiet, run⟩ := bind_ok_inv run
  have quiet := quiet_spend_x11 quiet
  have same := quiet.settings
  have h := quiet.tie h
  simp only [lift, bind_ok] at run
  obtain ⟨_, -, run⟩ := bind_ok_inv run
  obtain ⟨_, table, insert, run⟩ := pair_ok run
  obtain ⟨_, hold, run⟩ := bind_ok_inv run
  cases Result.ok.injEq.mp run
  rw [engine.Server.hold] at hold
  obtain ⟨_, held, one, hold⟩ := pair_ok hold
  obtain ⟨_, ready, two, hold⟩ := pair_ok hold
  cases Result.ok.injEq.mp hold
  obtain ⟨listed, asks⟩ := h.opened_at ask (same ▸ less) insert
  have one := gains (f := mark) one h.held
  obtain ⟨ready, said, confirms⟩ := h.waits two
  simp only [readyMark, Option.toList_none, List.filterMap_nil, List.append_nil] at said confirms
  exact ⟨_, _, sound.ask chan ask, { h with
    asks, openings := listed, held := one.1, ready, said, confirms
    opens := one.2.subperm.trans (by
      simpa [mark, h.size, same] using (List.subperm_append_right _).mpr h.opens) }⟩

theorem steady_on_answer_open {accepted reason answer} (h : Steady read now ins outs s)
    (run : step.Server.on_answer_open buf w a s n accepted reason = ok (answer, next)) :
    Steady read now ins outs next := by
  obtain ⟨done, acc, sound, h⟩ := h
  rw [step.Server.on_answer_open] at run
  split at run
  · cases Result.ok.injEq.mp run; exact ⟨done, acc, sound, h⟩
  obtain ⟨_, -, run⟩ := bind_ok_inv run
  split at run
  case isFalse => cases Result.ok.injEq.mp run; exact ⟨done, acc, sound, h⟩
  obtain ⟨_, find, run⟩ := bind_ok_inv run
  split at run
  · cases Result.ok.injEq.mp run; exact ⟨done, acc, sound, h⟩
  rename_i key
  obtain ⟨place, o, held, theirs⟩ := remote_open find
  obtain ⟨p, asker⟩ := Option.isSome_iff_exists.mp theirs
  obtain ⟨_, left, remove, run⟩ := pair_ok run
  obtain ⟨listed, rfl, items⟩ := Table.remove h.openings remove
  rw [place] at run items
  simp only [held, asker, Aeneas.Std.uncurry] at run
  have held : acc.asks n.val = some (ask o) := by rw [h.asks, held]; rfl
  have asks : ∀ k, _ = (item left k).map ask := items ▸ put_view h.asks n.val none
  have refuse {r : ring.Ring types.Ready} {taken : Bool}
      (push : ring.Ring.push s.ready (.OpenFailure p reason) = ok (taken, r)) :
      Steady read now ins outs { s with ready := r, openings := left } := by
    obtain ⟨kept, said, confirms⟩ := h.waits push
    exact ⟨_, _, sound.refuse held asker, { h with
      asks, openings := listed, ready := kept, said
      confirms := by simpa [readyMark, List.filterMap_cons] using confirms }⟩
  split at run
  case isFalse =>
    obtain ⟨_, _, push, run⟩ := pair_ok run
    cases Result.ok.injEq.mp run
    exact refuse push
  obtain ⟨_, -, run⟩ := bind_ok_inv run
  split at run
  case isFalse =>
    obtain ⟨_, _, push, run⟩ := pair_ok run
    cases Result.ok.injEq.mp run
    exact refuse push
  obtain ⟨ch, _, make, run⟩ := pair_ok run
  obtain ⟨_, _, insert, run⟩ := pair_ok run
  obtain ⟨_, _, push, run⟩ := pair_ok run
  cases Result.ok.injEq.mp run
  have without : Tie read done now ins outs { s with openings := left }
      { acc with asks := put acc.asks n.val none } := { h with asks, openings := listed }
  obtain ⟨⟨_, rfl⟩, after, shape⟩ := without.channel make
  obtain ⟨table, chans⟩ := h.channel_at sound place (by assumption) insert
  obtain ⟨kept, said, confirms⟩ := after.waits push
  rw [readyMark, Option.toList_some, List.filterMap_cons_none rfl, List.filterMap_nil,
    List.append_nil] at said
  have number : o.id = n := UScalar.eq_of_val_eq (sound.ask_id _ _ held)
  exact ⟨_, _, sound.accept held asker (by simpa [number, asker] using shape), { after with
    chans, channels := table, ready := kept, said, confirms }⟩

theorem steady_receive_open_failure {reason text lang}
    (h : Steady read [.ChannelOpenFailure n reason text lang] ins outs s)
    (run : connection.Server.receive_open_failure buf w a s n reason = ok next) :
    Steady read [] ins outs next := by
  have h₀ := h
  obtain ⟨done, acc, sound, h⟩ := h
  rw [connection.Server.receive_open_failure] at run
  obtain ⟨found, find, run⟩ := bind_ok_inv run
  cases found with
  | none => exact ((quiet_disconnect run).steady h₀).skip
  | some key =>
    obtain ⟨o, held, ours, sent⟩ := sent_local_open find
    obtain ⟨mid, drop, run⟩ := bind_ok_inv run
    rw [connection.Server.drop_openings] at drop
    simp only [lift, bind_ok] at drop
    obtain ⟨_, _, remove, drop⟩ := pair_ok drop
    cases Result.ok.injEq.mp drop
    obtain ⟨_, _, -, run⟩ := pair_ok run
    cases Result.ok.injEq.mp run
    obtain ⟨listed, -, items⟩ := Table.remove h.openings remove
    rw [place_val] at items
    obtain ⟨heard, taken, less⟩ := h.processed
    exact ⟨_, _, sound.fail (o := ask o) (by rw [h.asks, held]; rfl) ours sent, { h with
      asks := items ▸ put_view h.asks n.val none, openings := listed
      heard := by simpa [hear] using heard, taken := by simpa [takes] using taken, less }⟩

theorem steady_receive_confirmation {window most data}
    (h : Steady read [.ChannelOpenConfirmation n p window most data] ins outs s)
    (run : connection.Server.receive_confirmation buf w a s n p window most data = ok next) :
    Steady read [] ins outs next := by
  have h₀ := h
  obtain ⟨done, acc, sound, h⟩ := h
  rw [connection.Server.receive_confirmation] at run
  obtain ⟨found, find, run⟩ := bind_ok_inv run
  cases found with
  | none => exact ((quiet_disconnect run).steady h₀).skip
  | some key =>
    obtain ⟨o, held, ours, sent⟩ := sent_local_open find
    obtain ⟨one, free, run⟩ := bind_ok_inv run
    split at run
    case isFalse => exact ((quiet_disconnect run).steady h₀).skip
    subst one
    have free := h.free free
    obtain ⟨_, -, run⟩ := bind_ok_inv run
    obtain ⟨_, -, run⟩ := bind_ok_inv run
    split at run
    case isFalse => exact ((quiet_disconnect run).steady h₀).skip
    obtain ⟨_, left, remove, run⟩ := pair_ok run
    obtain ⟨listed, rfl, items⟩ := Table.remove h.openings remove
    have place := sent_local_place find
    rw [place] at run items
    simp only [held, Aeneas.Std.uncurry] at run
    obtain ⟨ch, _, make, run⟩ := pair_ok run
    obtain ⟨_, _, insert, run⟩ := pair_ok run
    obtain ⟨_, _, -, run⟩ := pair_ok run
    cases Result.ok.injEq.mp run
    have asked : acc.asks n.val = some (ask o) := by rw [h.asks, held]; rfl
    have number : o.id = n := UScalar.eq_of_val_eq (sound.ask_id _ _ asked)
    have without : Tie read done _ ins outs { s with openings := left }
        { acc with asks := put acc.asks n.val none } :=
      { h with asks := items ▸ put_view h.asks n.val none, openings := listed }
    obtain ⟨⟨_, rfl⟩, after, shape⟩ := without.channel make
    obtain ⟨table, chans⟩ := h.channel_at sound place held insert
    obtain ⟨heard, taken, less⟩ := after.processed
    exact ⟨_, _, sound.join asked ours sent free (by simpa [number, ours] using shape), { after with
      chans, channels := table, heard, taken, less }⟩

end SshEngine.Window
