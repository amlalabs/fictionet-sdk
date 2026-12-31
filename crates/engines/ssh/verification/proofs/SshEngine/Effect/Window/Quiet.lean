import SshEngine.Effect.Frame
import SshEngine.Window.State

/-! # Calls that leave the channels as they are

Most calls change neither the channels' numbers and counts nor the packets about
them that wait. They may add other packets, and may lose what waits. The proofs
follow the call's branches and let `grind` add up the changes of each queue. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh
open ReceiveBufferProofs (bind_ok_inv)
open SshEngine.StrictRun (pair_ok)

set_option autoImplicit false

namespace SshEngine.Window

variable {B W A N M T U : Type} {s mid next : engine.Server B W A N M}

/-- A call that changes no channel. Of what counts here, it gives the packet
adapter `out`, and lets the packets `new` wait to be processed. -/
@[grind cases] structure Moves (out : List (Turn ⊕ Opened)) (new : List (types.Msg B N))
    (s next : engine.Server B W A N M) : Prop where
  settings : next.settings = s.settings
  spare : next.spare = s.spare
  channels : Shows chan s.channels next.channels
  openings : Shows ask s.openings next.openings
  output : Gains outMark out s.output next.output
  ready : Same readyMark s.ready next.ready
  held : Same mark s.held next.held
  transport : Same mark s.transport_ready next.transport_ready
  inbox : Gains (some ·.message) new s.inbox next.inbox

/-- A call that says nothing about a channel and changes none. -/
abbrev Quiet (s next : engine.Server B W A N M) : Prop := Moves [] [] s next

attribute [grind =] mark outMark readyMark chan ask Hides
attribute [grind .] Shows.refl
attribute [grind →] Shows.trans bind_ok_inv
attribute [grind =] Aeneas.Std.uncurry

section
variable {q q' r : ring.Ring T} {t : T} {o : Option T} {taken : Bool} {f : T → Option U} {new : List U}
grind_pattern Gains.push => ring.Ring.push q' t, (ok (taken, r) : Result (Bool × ring.Ring T)), Gains f new q r
grind_pattern Gains.add => ring.Ring.push q' t, (ok (taken, r) : Result (Bool × ring.Ring T)), Gains f [x] q r
grind_pattern Gains.pop => ring.Ring.pop q', (ok (t, r) : Result (Option T × ring.Ring T)), Gains f new q r
grind_pattern Gains.clear => ring.Ring.clear q', (ok r : Result (ring.Ring T)), Gains f new q r
grind_pattern Same.gains => Gains f new q r
end

@[grind →] theorem hides_channel {table : ring.Slab (engine.Channel B)} {k o back}
    (run : ring.Slab.get_mut table k = ok (o, back)) : Hides chan table o back := hides run

@[grind →] theorem reply_quiet {peer accepted r}
    (run : connection.request_reply peer accepted = ok r) : readyMark r = none := by
  cases accepted <;> cases Result.ok.injEq.mp run <;> rfl

theorem Quiet.refl : Quiet s s := by
  constructor <;> grind

theorem Quiet.trans (one : Quiet s mid) (two : Quiet mid next) : Quiet s next := by
  constructor <;> grind

theorem channel_at {buf : world.Bytes B} {w : world.World W B N M} {a : world.Accounts A B}
    {key : Option Usize} {o : Option (engine.Channel B)}
    {back : Option (engine.Channel B) → engine.Server B W A N M}
    (run : engine.Server.channel_at buf w a s key = ok (o, back)) :
    match key with
    | none => o = none ∧ back = fun _ => s
    | some k => ∃ put, ring.Slab.get_mut s.channels k = ok (o, put) ∧
        back = fun new => { s with channels := put new } := by
  rw [engine.Server.channel_at.eq_def] at run
  cases key with
  | none => obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.injEq.mp run); exact ⟨rfl, rfl⟩
  | some k =>
    obtain ⟨_, put, held, run⟩ := pair_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.injEq.mp run)
    exact ⟨put, held, rfl⟩

/-- `quiet F h` proves `Moves` of a call `h` of `F`. -/
macro "quiet " f:ident h:ident : tactic => `(tactic|
  (rw [$f:ident] at $h:ident; local_frame $h; all_goals (constructor <;> grind)))

end SshEngine.Window
