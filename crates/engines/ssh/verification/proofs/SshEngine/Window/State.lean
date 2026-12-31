import SshEngine.Effect.Window.Queue
import SshEngine.Effect.Window.Storage
import SshEngine.Window.Wire

/-! # What the server's state shows of its channels

An account keeps of the server's state the channels, the opens that wait for an
answer, and what the packets in the queues say about them. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

set_option autoImplicit false

namespace SshEngine.Window

variable {B W A N M T U : Type} {s mid next : engine.Server B W A N M}

/-- What an account keeps of a channel. -/
def chan (ch : engine.Channel B) : Chan where
  id := ch.id
  peer := ch.peer
  room := Storage.room ch.unread
  unread := ch.unread.len.val
  left := ch.receive_window.val
  local_ := ch.local_session
  confirmed := ch.confirmed
  closing := ch.closing
  sentClose := ch.sent_close
  gone := ch.received_close

/-- What an account keeps of an open that waits for its answer. -/
def ask (o : engine.Opening B) : Ask := ⟨o.id, o.peer, o.sent⟩

/-- What a packet of the server says about a number: a turn, or an opening. -/
def mark : types.Msg B N → Option (Turn ⊕ Opened)
  | .ChannelClose n | .ChannelOpenFailure n _ _ _ => some (.inl (.ends n))
  | .ChannelWindowAdjust n bytes => some (.inl (.octets n bytes.val))
  | .ChannelOpen n window _ _ => some (.inr ⟨n, none, window⟩)
  | .ChannelOpenConfirmation peer n window _ _ => some (.inr ⟨n, some peer, window⟩)
  | _ => none

theorem say_mark (m : types.Msg B N) : say m = (mark m).bind Sum.getLeft? := by cases m <;> rfl

theorem opening_mark (m : types.Msg B N) : opening m = (mark m).bind Sum.getRight? := by
  cases m <;> rfl

/-- What an item for the packet adapter says about a number. -/
def outMark : types.TransportOutput B N M → Option (Turn ⊕ Opened)
  | .Packet p => mark p.message
  | _ => none

/-- What a waiting record will say about a number: a turn, or that the client's
open is confirmed. -/
def readyMark : types.Ready → Option (Turn ⊕ (U32 × U32))
  | .Close n | .OpenFailure n _ => some (.inl (.ends n))
  | .WindowAdjust n bytes => some (.inl (.octets n bytes.val))
  | .OpenConfirmation peer n => some (.inr (peer, n))
  | _ => none

/-- The table holds the same, as `view` shows it. -/
def Shows (view : T → U) (t t' : ring.Slab T) : Prop :=
  ∀ cap, Listed t cap → Listed t' cap ∧ ∀ k, (item t' k).map view = (item t k).map view

theorem Shows.refl {view : T → U} {t : ring.Slab T} : Shows view t t := fun _ h => ⟨h, fun _ => rfl⟩

theorem Shows.trans {view : T → U} {t t' t'' : ring.Slab T} (one : Shows view t t')
    (two : Shows view t' t'') : Shows view t t'' := fun cap h =>
  have one := one cap h
  have two := two cap one.1
  ⟨two.1, fun k => (two.2 k).trans (one.2 k)⟩

/-- A change behind this `back` that `view` leaves out does not show. -/
def Hides (view : T → U) (t : ring.Slab T) (o : Option T) (back : Option T → ring.Slab T) : Prop :=
  ∀ new, (∀ x y, o = some x → new = some y → view y = view x) → Shows view t (back new)

theorem hides {view : T → U} {t : ring.Slab T} {k : Usize} {o : Option T}
    {back : Option T → ring.Slab T} (run : ring.Slab.get_mut t k = ok (o, back)) :
    Hides view t o back := fun new same cap h => by
  obtain ⟨rfl, after⟩ := Table.get_mut h run
  refine ⟨(after new).1, fun j => ?_⟩
  rw [(after new).2]
  cases new <;> cases eq : item t k.val <;> grind [put]

end SshEngine.Window
