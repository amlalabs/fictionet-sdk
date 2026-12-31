import SshEngine.Window.Bound
import SshEngine.Effect.Window.Quiet

/-! # An account of the server's state -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

set_option autoImplicit false

namespace SshEngine.Window

variable {B W A N M : Type} {s next : engine.Server B W A N M} {read : B → Slice U8}
  {done now ins outs new : List (types.Msg B N)} {acc : Account}

/-- What was given to the packet adapter says this about the numbers, whether
the adapter took it yet or not. -/
def given (outs : List (types.Msg B N)) (s : engine.Server B W A N M) : List (Turn ⊕ Opened) :=
  outs.filterMap mark ++ (items s.output).filterMap outMark

/-- The account `acc` fits the state after the client sent `ins`, of which the
server has processed `done` and is at work on `now`, and the adapter took
`outs`. What waits may be less than the account holds, since a full queue refuses
packets and the end of the connection drops them. -/
structure Tie (read : B → Slice U8) (done now ins outs : List (types.Msg B N))
    (s : engine.Server B W A N M) (acc : Account) : Prop where
  size : acc.size = s.settings.window_bytes
  chans : ∀ k, acc.chans k = (item s.channels k).map chan
  asks : ∀ k, acc.asks k = (item s.openings k).map ask
  channels : Listed s.channels s.settings.channels.val
  openings : Listed s.openings s.settings.channels.val
  output : Kept s.output
  ready : Kept s.ready
  held : Kept s.held
  transport : Kept s.transport_ready
  inbox : Kept s.inbox
  spare : Kept s.spare
  /-- The storage that waits for new channels is empty and as large as a window. -/
  empty : ∀ x ∈ items s.spare, x.unread.len.val = 0 ∧ Storage.room x.unread = acc.size.val
  said : ((given outs s).filterMap Sum.getLeft? ++
    ((items s.ready).filterMap readyMark).filterMap Sum.getLeft?).Sublist acc.said
  opened : ((given outs s).filterMap Sum.getRight?).Sublist acc.opened
  confirms : (((items s.ready).filterMap readyMark).filterMap Sum.getRight?).Sublist acc.confirms
  opens : ((items s.held).filterMap mark).Subperm (acc.opens.map fun n => .inr ⟨n, none, acc.size⟩)
  plain : (items s.transport_ready).filterMap mark = []
  heard : acc.heard = done.filterMap (hear read)
  taken : acc.taken = done.filterMap takes
  less : (done ++ now ++ (items s.inbox).map (·.message)).Sublist ins

/-- What the call gave the adapter must be in the account already where it is a turn;
the openings among it are new. -/
theorem Moves.tie {out : List (Turn ⊕ Opened)} (move : Moves out new s next)
    (h : Tie read done now ins outs s acc)
    (said : ((given outs s ++ out).filterMap Sum.getLeft? ++
      ((items s.ready).filterMap readyMark).filterMap Sum.getLeft?).Sublist acc.said) :
    Tie read done now (ins ++ new) outs next
      { acc with opened := acc.opened ++ out.filterMap Sum.getRight? } := by
  have settings := move.settings
  have spare := move.spare
  have channels := move.channels _ h.channels
  have openings := move.openings _ h.openings
  have output := move.output h.output
  have ready := move.ready h.ready
  have held := move.held h.held
  have transport := move.transport h.transport
  have inbox := move.inbox h.inbox
  simp only [List.append_nil] at ready held transport
  have out : (given outs next).Sublist (given outs s ++ out) := by
    simpa [given] using (List.Sublist.refl (outs.filterMap mark)).append output.2
  exact {
    size := h.size.trans (by rw [settings])
    chans := fun k => (h.chans k).trans (channels.2 k).symm
    asks := fun k => (h.asks k).trans (openings.2 k).symm
    channels := settings ▸ channels.1
    openings := settings ▸ openings.1
    output := output.1, ready := ready.1, held := held.1, transport := transport.1, inbox := inbox.1
    spare := spare ▸ h.spare
    empty := spare ▸ h.empty
    said := ((out.filterMap _).append (ready.2.filterMap _)).trans said
    opened := (out.filterMap _).trans (by simpa using h.opened)
    confirms := (ready.2.filterMap _).trans h.confirms
    opens := held.2.subperm.trans h.opens
    plain := List.sublist_nil.mp (h.plain ▸ transport.2)
    heard := h.heard, taken := h.taken
    less := by
      have := inbox.2
      simp only [List.filterMap_eq_map'] at this
      exact ((List.Sublist.refl (done ++ now)).append this).trans (by simpa using h.less.append_right new) }

theorem put_put {U : Type} {table : Nat → Option U} {k : Nat} {x y : Option U} :
    put (put table k x) k y = put table k y := by
  grind [put]

/-- What an account needs of a table after one place changed. -/
theorem put_view {T U : Type} {view : T → U} {table : Nat → Option U} {held : Nat → Option T}
    (h : ∀ k, table k = (held k).map view) (n : Nat) (x : Option T) (k : Nat) :
    put table n (x.map view) k = (put held n x k).map view := by
  grind [put]

namespace Tie

variable {x : types.Ready} {taken : Bool} {r : ring.Ring types.Ready}

/-- The server drops the message it was at work on. -/
theorem skip (h : Tie read done now ins outs s acc) : Tie read done [] ins outs s acc :=
  { h with less := List.Sublist.trans (by simp) h.less }

/-- The server is done with the packet it was at work on. -/
theorem processed {m : types.Msg B N} (h : Tie read done [m] ins outs s acc) :
    acc.heard ++ (hear read m).toList = (done ++ [m]).filterMap (hear read) ∧
      acc.taken ++ (takes m).toList = (done ++ [m]).filterMap takes ∧
      (done ++ [m] ++ [] ++ (items s.inbox).map fun (x : engine.Inbound B N) => x.message).Sublist ins := by
  refine ⟨?_, ?_, by simpa using h.less⟩
  · cases eq : hear read m <;> simp [h.heard, eq]
  · cases eq : takes m <;> simp [h.taken, eq]

/-- One more record waits. -/
theorem waits (h : Tie read done now ins outs s acc)
    (push : ring.Ring.push s.ready x = ok (taken, r)) :
    Kept r ∧
      ((given outs s).filterMap Sum.getLeft? ++
        ((items r).filterMap readyMark).filterMap Sum.getLeft?).Sublist
          (acc.said ++ (readyMark x).toList.filterMap Sum.getLeft?) ∧
      (((items r).filterMap readyMark).filterMap Sum.getRight?).Sublist
        (acc.confirms ++ (readyMark x).toList.filterMap Sum.getRight?) := by
  have ⟨kept, more⟩ := gains (f := readyMark) push h.ready
  exact ⟨kept,
    ((List.Sublist.refl _).append (more.filterMap _)).trans (by simpa using h.said.append_right _),
    (more.filterMap _).trans (by simpa using h.confirms)⟩

end Tie

/-- Some account fits the state, with some of the client's packets processed. -/
def Steady (read : B → Slice U8) (now ins outs : List (types.Msg B N))
    (s : engine.Server B W A N M) : Prop :=
  ∃ done acc, acc.Sound ∧ Tie read done now ins outs s acc

theorem Moves.steady (move : Moves [] new s next) :
    Steady read now ins outs s → Steady read now (ins ++ new) outs next
  | ⟨_, acc, sound, h⟩ => ⟨_, acc, sound, by simpa using move.tie h (by simpa using h.said)⟩

theorem Quiet.tie (quiet : Quiet s next) (h : Tie read done now ins outs s acc) :
    Tie read done now ins outs next acc := by
  simpa using Moves.tie quiet h (by simpa using h.said)

theorem Quiet.steady (quiet : Quiet s next) :
    Steady read now ins outs s → Steady read now ins outs next
  | ⟨_, _, sound, h⟩ => ⟨_, _, sound, quiet.tie h⟩

theorem Steady.skip : Steady read now ins outs s → Steady read [] ins outs s
  | ⟨_, _, sound, h⟩ => ⟨_, _, sound, h.skip⟩

end SshEngine.Window
