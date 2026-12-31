import FictionetEngineSsh.Groups.connection_Server_allocate_loop
import FictionetEngineSsh.Groups.connection_Server_channel_room
import FictionetEngineSsh.Groups.connection_Server_peer_free_loop
import FictionetEngineSsh.Groups.connection_Server_sent_local_open
import FictionetEngineSsh.Groups.step_Server_open_channel
import FictionetEngineSsh.Groups.step_Server_remote_open
import CoreProofs.Lemmas.CountedLength
import CoreProofs.Lemmas.Loop.Admissible
import SshEngine.Effect.Frame
import SshEngine.Effect.Window.Table

/-! # Finding channels and opens by number -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh
open ReceiveBufferProofs (bind_ok_inv)
open SshEngine.StrictRun (pair_ok)

set_option autoImplicit false

namespace SshEngine.Window

variable {B W A N M : Type} {s : engine.Server B W A N M} {buf : world.Bytes B}
  {w : world.World W B N M} {a : world.Accounts A B} {id peer : U32} {k : Usize} {cap : Nat}

theorem place_val : (UScalar.cast .Usize id).val = id.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by scalar_tac)

local macro "look " f:ident run:ident : tactic => `(tactic|
  (rw [$f:ident] at $run:ident
   simp only [lift, bind_ok] at $run:ident
   local_frame $run
   all_goals first
     | grind
     | have := Table.get ‹_›
       grind [place_val, core.option.Option.is_none, core.option.Option.is_some,
         Option.isNone_iff_eq_none]))

theorem find_channel (run : engine.Server.find_channel buf w a s id = ok (some k)) :
    k.val = id.val := by
  look engine.Server.find_channel run

theorem no_channel (run : engine.Server.find_channel buf w a s id = ok none) :
    item s.channels id.val = none := by
  look engine.Server.find_channel run

theorem no_opening (run : connection.Server.find_opening buf w a s id = ok none) :
    item s.openings id.val = none := by
  look connection.Server.find_opening run

theorem sent_local_place (run : connection.Server.sent_local_open buf w a s id = ok (some k)) :
    k.val = id.val := by
  look connection.Server.sent_local_open run

/-- The number belongs to an open of the server that the client was sent. -/
theorem sent_local_open (run : connection.Server.sent_local_open buf w a s id = ok (some k)) :
    ∃ o, item s.openings id.val = some o ∧ o.peer = none ∧ o.sent := by
  look connection.Server.sent_local_open run

/-- The number belongs to an open of the client. -/
theorem remote_open (run : step.Server.remote_open buf w a s id = ok (some k)) :
    k.val = id.val ∧ ∃ o, item s.openings id.val = some o ∧ o.peer.isSome := by
  look step.Server.remote_open run

theorem open_channel (run : step.Server.open_channel buf w a s id = ok (some k)) :
    k.val = id.val ∧ ∃ ch, item s.channels id.val = some ch ∧ ¬ ch.closing := by
  rw [step.Server.open_channel] at run
  obtain ⟨o, found, run⟩ := bind_ok_inv run
  local_frame run
  all_goals first
    | grind
    | have := Table.get ‹_›
      have := find_channel found
      grind

/-- Every place of the table's list from `start` on has a number that meets `P`. -/
private def From {T : Type} (t : ring.Slab T) (P : Usize → Prop) (start : Usize) : Prop :=
  ∀ pos key, start.val ≤ pos → (t.order.val.take t.len.val)[pos]? = some key → P key

section
variable {T : Type} {t : ring.Slab T} {P : Usize → Prop} {start : Usize}

private theorem From.last (over : ¬ start < t.len) : From t P start := fun pos key le here => by
  grind

private theorem From.back {next : Usize} (add : start + 1#usize = ok next) (rest : From t P next)
    (here : ∀ key, (t.order.val.take t.len.val)[start.val]? = some key → P key) :
    From t P start := fun pos key le at_ => by
  have add := Counted.uscalar_add_ok add
  rcases Nat.lt_or_eq_of_le le with lt | rfl
  · exact rest pos key (by scalar_tac) at_
  · exact here key at_

private theorem From.all (all : From t P 0#usize) (h : Listed t cap) {k : Nat} (held : (item t k).isSome) :
    ∃ key : Usize, key.val = k ∧ P key := by
  have inside : k < t.slots.val.length := by grind [item]
  let key := UScalar.ofNatCore (ty := .Usize) k (by scalar_tac)
  have value : key.val = k := by simp [key]
  obtain ⟨pos, here⟩ := List.mem_iff_getElem?.mp ((h.places key).mpr (value ▸ held))
  exact ⟨key, value, all pos key (by simp) here⟩
end

/-- A channel the client numbers `peer`, that is not closed both ways. -/
private def Live (s : engine.Server B W A N M) (peer : U32) (key : Usize) : Prop :=
  ∃ ch, item s.channels key.val = some ch ∧ ch.peer = peer ∧ ¬ (ch.sent_close ∧ ch.received_close)

private theorem live_loop : ∀ start o, engine.Server.live_by_peer_loop s peer start = ok o →
    o = none → From s.channels (¬ Live s peer ·) start := by
  apply engine.Server.live_by_peer_loop.fixpoint_induct s peer
    (motive := fun f => ∀ start o, f start = ok o → o = none → From s.channels (¬ Live s peer ·) start)
  · exact Loop.answers_admissible1 (fun start o => o = none → From s.channels (¬ Live s peer ·) start)
  intro f ih start o run
  dsimp only at run
  simp only [ring.Slab.impl.len, bind_ok] at run
  local_frame run
  all_goals grind [Live, From.last, → Table.key_at, → Table.get, → From.back]

theorem no_live (h : Listed s.channels cap)
    (run : engine.Server.live_by_peer buf w a s peer = ok none) {k : Nat} {ch}
    (held : item s.channels k = some ch) (same : ch.peer = peer) :
    ch.sent_close ∧ ch.received_close := by
  obtain ⟨key, rfl, dead⟩ := (live_loop _ _ run rfl).all h (k := k) (by simp [held])
  grind [Live]

/-- An open the client does not number `peer`. -/
private def Free (s : engine.Server B W A N M) (peer : U32) (key : Usize) : Prop :=
  ∀ o, item s.openings key.val = some o → o.peer ≠ some peer

private theorem free_loop : ∀ start o, connection.Server.peer_free_loop s peer start = ok o →
    o = true → From s.openings (Free s peer) start := by
  apply connection.Server.peer_free_loop.fixpoint_induct s peer
    (motive := fun f => ∀ start o, f start = ok o → o = true → From s.openings (Free s peer) start)
  · exact Loop.answers_admissible1 (fun start o => o = true → From s.openings (Free s peer) start)
  intro f ih start o run
  dsimp only at run
  simp only [ring.Slab.impl.len, bind_ok] at run
  local_frame run
  all_goals grind [Free, engine.holds_u32, From.last, → Table.key_at, → Table.get, → From.back]

theorem peer_free (h : Listed s.channels cap) (h' : Listed s.openings cap)
    (run : connection.Server.peer_free buf w a s peer = ok true) :
    (∀ k ch, item s.channels k = some ch → ch.peer = peer → ch.sent_close ∧ ch.received_close) ∧
      ∀ k o, item s.openings k = some o → o.peer ≠ some peer := by
  rw [connection.Server.peer_free] at run
  obtain ⟨o, live, run⟩ := bind_ok_inv run
  cases o with
  | some _ => cases Result.ok.injEq.mp run
  | none =>
    refine ⟨fun k ch held same => no_live h live held same, fun k o held => ?_⟩
    obtain ⟨key, rfl, free⟩ := (free_loop _ _ run rfl).all h' (k := k) (by simp [held])
    exact free o held

private theorem unused (run : connection.Server.number_used buf w a s id = ok false) :
    item s.channels id.val = none ∧ item s.openings id.val = none := by
  rw [connection.Server.number_used] at run
  obtain ⟨o, channel, run⟩ := bind_ok_inv run
  cases o with
  | some _ => cases Result.ok.injEq.mp run
  | none =>
    obtain ⟨o, opening, run⟩ := bind_ok_inv run
    cases o with
    | some _ => cases Result.ok.injEq.mp run
    | none => exact ⟨no_channel channel, no_opening opening⟩

theorem allocate (run : connection.Server.allocate buf w a s = ok (some id)) :
    item s.channels id.val = none ∧ item s.openings id.val = none ∧
      id.val ≤ s.channels.len.val + s.openings.len.val := by
  rw [connection.Server.allocate] at run
  simp only [ring.Slab.impl.len, lift, bind_ok] at run
  obtain ⟨count, sum, run⟩ := bind_ok_inv run
  have sum : count.val = s.channels.len.val + s.openings.len.val := by
    rw [Counted.uscalar_add_ok sum]
    simp
  rw [← sum]
  clear sum
  revert run
  generalize 0#u64 = n
  revert n
  apply connection.Server.allocate_loop.fixpoint_induct (motive := fun f => ∀ n, f n = ok (some id) →
    item s.channels id.val = none ∧ item s.openings id.val = none ∧ id.val ≤ count.val)
  · apply Lean.Order.admissible_pi
    intro n
    exact Lean.Order.admissible_apply (fun _ call => call = ok (some id) → _) n
      (Loop.returns_admissible (some id) _)
  intro f ih n run
  dsimp only at run
  simp only [lift, bind_ok] at run
  split at run
  · split at run
    · obtain ⟨used, check, run⟩ := bind_ok_inv run
      cases used with
      | true =>
        obtain ⟨_, -, run⟩ := bind_ok_inv run
        exact ih _ run
      | false =>
        cases Result.ok.injEq.mp run
        obtain ⟨channel, opening⟩ := unused check
        refine ⟨channel, opening, ?_⟩
        rw [UScalar.cast_val_eq]
        exact (Nat.mod_le _ _).trans (by scalar_tac)
    · obtain ⟨_, -, run⟩ := bind_ok_inv run
      exact ih _ run
  · cases Result.ok.injEq.mp run

theorem channel_room (run : connection.Server.channel_room buf w a s = ok true) :
    s.channels.len.val + s.openings.len.val < s.settings.channels.val := by
  rw [connection.Server.channel_room] at run
  simp only [ring.Slab.impl.len, bind_ok] at run
  split at run
  · cases Result.ok.injEq.mp run
  · obtain ⟨_, less, run⟩ := bind_ok_inv run
    have := Counted.uscalar_sub_ok less
    have := of_decide_eq_true (Result.ok.injEq.mp run)
    scalar_tac

end SshEngine.Window
