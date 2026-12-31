import FictionetEngineSsh.Groups.step_Server_on_close_after_exit
import FictionetEngineSsh.Groups.step_Server_on_close_channel
import FictionetEngineSsh.Groups.step_Server_on_retire
import SshEngine.Effect.Window.Data

/-! # The end of a channel -/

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

/-- The replies owed on a closed channel say nothing about its window. -/
private def Settled (ready : ring.Ring types.Ready) (table : ring.Slab (engine.Channel B))
    (after : ring.Ring types.Ready × ring.Slab (engine.Channel B)) : Prop :=
  Same readyMark ready after.1 ∧ Shows chan table after.2

private theorem close_loop : ∀ (ready : ring.Ring types.Ready) (table : ring.Slab (engine.Channel B))
    more after, connection.Server.close_channel_loop ready table k p more = ok after →
    Settled ready table after := by
  apply connection.Server.close_channel_loop.fixpoint_induct k p (motive := fun f =>
    ∀ ready table more after, f ready table more = ok after → Settled ready table after)
  · exact Loop.answers_admissible3 (fun ready table _ => Settled ready table)
  intro f ih ready table more after run
  dsimp only at run
  split at run
  case isFalse => cases Result.ok.injEq.mp run; exact ⟨Same.refl, .refl⟩
  obtain ⟨_, back, get, run⟩ := pair_ok run
  obtain ⟨mid, _, change, run⟩ := pair_ok run
  have same : Shows chan table mid := by
    split at change
    · cases Result.ok.injEq.mp change
      exact hides get none (by simp)
    · obtain ⟨_, _, -, change⟩ := pair_ok change
      cases Result.ok.injEq.mp change
      exact hides get (some _) (by rintro _ _ ⟨⟩ ⟨⟩; rfl)
  simp only [Aeneas.Std.uncurry] at run
  split at run
  · exact (ih _ _ _ _ run).imp_right same.trans
  split at run
  · obtain ⟨_, reply, run⟩ := bind_ok_inv run
    obtain ⟨_, _, push, run⟩ := pair_ok run
    exact (ih _ _ _ _ run).imp (Same.refl.push push (reply_quiet reply)).trans same.trans
  · exact (ih _ _ _ _ run).imp_right same.trans

/-- The server closes a channel, once. -/
theorem Tie.close_channel (h : Tie read done now ins outs s acc) (place : k.val = n.val)
    (run : connection.Server.close_channel buf w a s k = ok next) :
    match acc.chans n.val with
    | none => Quiet s next
    | some c => Tie read done now ins outs next (acc.closed n c) := by
  rw [connection.Server.close_channel] at run
  obtain ⟨o, back, get, run⟩ := pair_ok run
  cases o with
  | none =>
    cases Result.ok.injEq.mp run
    rw [h.chans, ← place, ← (Table.get_mut h.channels get).1]
    exact show Quiet s _ by constructor <;> grind
  | some ch =>
    obtain ⟨account, change⟩ := h.mutate place get
    obtain ⟨listed, chans⟩ := change { ch with closing := true, x11 := none }
    obtain ⟨ready, table, loop, run⟩ := pair_ok run
    obtain ⟨_, _⟩ := close_loop _ _ _ _ loop
    have closing : Tie read done now ins outs
        { s with channels := back (some { ch with closing := true, x11 := none }) }
        { acc with chans := put acc.chans n.val (some { chan ch with closing := true }) } :=
      { h with channels := listed, chans }
    have after : Tie read done now ins outs { s with ready, channels := table } _ :=
      Quiet.tie (by constructor <;> grind) closing
    rw [account]
    split at run
    · rename_i already
      cases Result.ok.injEq.mp run
      simpa [Account.closed, chan, already] using after
    · rename_i open_
      obtain ⟨_, _, push, run⟩ := pair_ok run
      cases Result.ok.injEq.mp run
      obtain ⟨kept, said, confirms⟩ := after.waits push
      exact { after with
        ready := kept, said := by rw [Account.closed, ite_eq_right (show ¬ (chan ch).closing from open_)]; exact said
        confirms := by simpa [Account.closed, readyMark, List.filterMap_cons] using confirms }

theorem Steady.close (h : Steady read now ins outs s) {k : Usize}
    (find : step.Server.open_channel buf w a s n = ok (some k))
    (run : connection.Server.close_channel buf w a s k = ok next) : Steady read now ins outs next := by
  obtain ⟨done, acc, sound, h⟩ := h
  have closed := h.close_channel (open_channel find).1 run
  split at closed
  · exact closed.steady ⟨done, acc, sound, h⟩
  · exact ⟨_, _, sound.close ‹_›, closed⟩

theorem steady_on_close_channel {answer} (h : Steady read now ins outs s)
    (run : step.Server.on_close_channel buf w a s n = ok (answer, next)) :
    Steady read now ins outs next := by
  rw [step.Server.on_close_channel] at run
  split at run
  · cases Result.ok.injEq.mp run; exact h
  obtain ⟨found, find, run⟩ := bind_ok_inv run
  split at run
  · cases Result.ok.injEq.mp run; exact h
  obtain ⟨_, close, run⟩ := bind_ok_inv run
  cases Result.ok.injEq.mp run
  exact h.close find close

theorem steady_on_close_after_exit {answer} (h : Steady read now ins outs s)
    (run : step.Server.on_close_after_exit buf w a s n = ok (answer, next)) :
    Steady read now ins outs next := by
  rw [step.Server.on_close_after_exit] at run
  split at run
  · cases Result.ok.injEq.mp run; exact h
  obtain ⟨found, find, run⟩ := bind_ok_inv run
  split at run
  · cases Result.ok.injEq.mp run; exact h
  obtain ⟨_, -, run⟩ := bind_ok_inv run
  split at run
  case isFalse => cases Result.ok.injEq.mp run; exact h
  obtain ⟨_, close, run⟩ := bind_ok_inv run
  cases Result.ok.injEq.mp run
  exact h.close find close

theorem steady_on_retire {answer} (h : Steady read now ins outs s)
    (run : step.Server.on_retire buf w a s n = ok (answer, next)) :
    Steady read now ins outs next := by
  have h₀ := h
  obtain ⟨done, acc, sound, h⟩ := h
  rw [step.Server.on_retire] at run
  obtain ⟨found, find, run⟩ := bind_ok_inv run
  split at run
  · cases Result.ok.injEq.mp run; exact h₀
  rename_i key
  obtain ⟨_, get, run⟩ := bind_ok_inv run
  split at run
  · cases Result.ok.injEq.mp run; exact h₀
  rename_i ch
  have held := Table.get get
  rw [find_channel find] at held
  have account : acc.chans n.val = some (chan ch) := by rw [h.chans, ← held]; rfl
  obtain ⟨closed, both, run⟩ := bind_ok_inv run
  split at run
  case isFalse => cases Result.ok.injEq.mp run; exact h₀
  have gone : ch.received_close := by grind
  obtain ⟨_, -, run⟩ := bind_ok_inv run
  split at run
  case isFalse => cases Result.ok.injEq.mp run; exact h₀
  obtain ⟨_, table, remove, run⟩ := pair_ok run
  obtain ⟨listed, rfl, items⟩ := Table.remove h.channels remove
  rw [find_channel find] at run items
  simp only [← held] at run
  obtain ⟨_, back, run⟩ := bind_ok_inv run
  obtain ⟨_, _, -, run⟩ := pair_ok run
  cases Result.ok.injEq.mp run
  have without : Tie read done now ins outs { s with channels := table }
      { acc with chans := put acc.chans n.val none } :=
    { h with channels := listed, chans := items ▸ put_view h.chans n.val none }
  exact ⟨_, _, sound.retire account gone,
    { without.recycle (sound.stored _ _ account).1 back with }⟩

/-- The waiting records take a turn: those in `left` still have to, and those in
`passed` did. What is owed to the client on the closed channel may be dropped on
the way. -/
private structure Round (before : ring.Ring (types.Msg B N)) (left passed : List types.Ready)
    (ready : ring.Ring types.Ready) (held : ring.Ring (types.Msg B N)) : Prop where
  records : Kept ready
  packets : Kept held
  waits : ∃ c, items ready = left ++ c ∧
    (c.filterMap readyMark).Sublist (passed.filterMap readyMark)
  fewer : ((items held).filterMap mark).Subperm ((items before).filterMap mark)

private def Turned (s : engine.Server B W A N M) (left : Usize) (t : engine.Server B W A N M) : Prop :=
  ∀ b c, b.length = left.val → Kept s.ready → items s.ready = b ++ c → Kept s.held →
    ∃ ready held, t = { s with ready, held } ∧ Round s.held [] (c ++ b) ready held

private theorem turn_loop : ∀ s left t,
    connection.Server.receive_close_loop buf w a s p left = ok t → Turned s left t := by
  apply connection.Server.receive_close_loop.fixpoint_induct buf w a p
    (motive := fun f => ∀ s left t, f s left = ok t → Turned s left t)
  · exact Loop.answers_admissible2 Turned
  intro f ih s left t run b c count kept parts held
  dsimp only at run
  split at run
  case isFalse =>
    cases Result.ok.injEq.mp run
    obtain rfl := List.length_eq_zero_iff.mp (count.trans (by scalar_tac))
    exact ⟨_, _, rfl, { records := kept, packets := held, waits := ⟨c, parts, by simp⟩, fewer := .refl _ }⟩
  obtain ⟨o, rest, pop, run⟩ := pair_ok run
  obtain ⟨after, first, empty⟩ := Queue.pop kept pop
  obtain _ | ⟨x, b⟩ := b
  · simp at count; scalar_tac
  obtain ⟨rfl, more⟩ : o = some x ∧ items rest = b ++ c := by
    cases o with
    | none => simp [parts] at empty
    | some _ => simp_all
  obtain ⟨mid, change, run⟩ := bind_ok_inv run
  obtain ⟨_, less, run⟩ := bind_ok_inv run
  have less := Counted.uscalar_sub_ok less
  suffices ∃ ready held, mid = { s with ready, held } ∧ Round s.held b (c ++ [x]) ready held by
    obtain ⟨_, _, rfl, one⟩ := this
    obtain ⟨c', parts, passed⟩ := one.waits
    obtain ⟨ready, held, rfl, two⟩ :=
      ih _ _ _ run b c' (by simp at count; scalar_tac) one.records parts one.packets
    obtain ⟨all, same, rest⟩ := two.waits
    refine ⟨_, _, rfl, { two with waits := ⟨all, same, rest.trans ?_⟩, fewer := two.fewer.trans one.fewer }⟩
    simpa only [← List.filterMap_append, List.append_assoc, List.singleton_append]
      using passed.append_right (b.filterMap readyMark)
  have back {ready : ring.Ring types.Ready} {y taken} (push : ring.Ring.push rest y = ok (taken, ready))
      (same : readyMark y = readyMark x) : Kept ready ∧ ∃ c', items ready = b ++ c' ∧
        (c'.filterMap readyMark).Sublist ((c ++ [x]).filterMap readyMark) := by
    obtain ⟨kept, new | old⟩ := Queue.push_or after push
    · exact ⟨kept, c ++ [y], by simp [new, more], by simp [List.filterMap_cons, same]⟩
    · exact ⟨kept, c, old.trans more, by simp⟩
  cases x with
  | Held =>
    obtain ⟨m, fewer, pop, change⟩ := pair_ok change
    obtain ⟨keeps, all, -⟩ := Queue.pop held pop
    have part : ((items fewer).filterMap mark).Subperm ((items s.held).filterMap mark) := by
      simpa [all] using (List.sublist_append_right _ _).subperm
    have dropped : Round s.held b (c ++ [types.Ready.Held]) rest fewer :=
      { records := after, packets := keeps, waits := ⟨c, more, by simp⟩, fewer := part }
    cases m with
    | none => cases Result.ok.injEq.mp change; exact ⟨_, _, rfl, dropped⟩
    | some m =>
      obtain ⟨_, -, change⟩ := bind_ok_inv change
      split at change
      · cases Result.ok.injEq.mp change; exact ⟨_, _, rfl, dropped⟩
      rw [engine.Server.hold] at change
      obtain ⟨_, _, one, change⟩ := pair_ok change
      obtain ⟨_, _, two, change⟩ := pair_ok change
      cases Result.ok.injEq.mp change
      obtain ⟨keeps, again⟩ := Queue.push keeps one
      obtain ⟨records, waits⟩ := back two rfl
      refine ⟨_, _, rfl, { records, packets := keeps, waits, fewer := (again.filterMap mark).subperm.trans ?_ }⟩
      rw [all]
      exact (List.perm_append_comm.filterMap mark).subperm
  | _ =>
    obtain ⟨_, _, push, change⟩ := pair_ok change
    cases Result.ok.injEq.mp change
    obtain ⟨records, waits⟩ := back push rfl
    exact ⟨_, _, rfl, { records, packets := held, waits, fewer := .refl _ }⟩

theorem Tie.receive_close {m : types.Msg B N}
    (h : Tie read done [m] ins outs s acc) (sound : acc.Sound) (place : k.val = n.val)
    (heard : hear read m = some (.ends n)) (plain : takes m = none)
    (fresh : ∀ c, acc.chans n.val = some c → c.confirmed ∧ ¬ c.gone)
    (run : connection.Server.receive_close buf w a s k = ok next) :
    Steady read [] ins outs next := by
  rw [connection.Server.receive_close] at run
  obtain ⟨o, back, get, run⟩ := pair_ok run
  cases o with
  | none =>
    cases Result.ok.injEq.mp run
    exact (Quiet.steady (by constructor <;> grind) ⟨done, acc, sound, h⟩).skip
  | some ch =>
    obtain ⟨account, change⟩ := h.mutate place get
    obtain ⟨listed, chans⟩ := change { ch with received_close := true, x11 := none }
    obtain ⟨_, all, run⟩ := bind_ok_inv run
    cases Result.ok.injEq.mp all
    obtain ⟨_, loop, run⟩ := bind_ok_inv run
    have count : (items s.ready).length = s.ready.len.val := h.ready.count.symm
    obtain ⟨ready, held, rfl, round⟩ := turn_loop _ _ _ loop (items s.ready) []
      count h.ready (by simp) h.held
    obtain ⟨_, rfl, turned⟩ := round.waits
    have after : Tie read done [m] ins outs
        { s with channels := back (some { ch with received_close := true, x11 := none }), ready, held }
        { acc with chans := put acc.chans n.val (some { chan ch with gone := true }) } := { h with
      channels := listed, chans, ready := round.records, held := round.packets
      said := ((List.Sublist.refl _).append (turned.filterMap _)).trans h.said
      confirms := (turned.filterMap _).trans h.confirms, opens := round.fewer.trans h.opens }
    obtain ⟨_, close, run⟩ := bind_ok_inv run
    have after := after.close_channel place close
    simp only [put, ite_true] at after
    have after := (quiet_announce (buf := buf) (w := w) (a := a) run).tie after
    obtain ⟨one, two, less⟩ := after.processed
    obtain ⟨confirmed, open_⟩ := fresh _ account
    refine ⟨_, _, (sound.close account).leave (n := n) (c := { chan ch with closing := true })
      (by simp [Account.closed, put]) confirmed rfl open_, { after with
        less, chans := by simpa [Account.closed, put_put] using after.chans
        heard := by simpa [Account.closed, heard] using one
        taken := by simpa [Account.closed, plain] using two }⟩

end SshEngine.Window
