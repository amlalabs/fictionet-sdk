import SshEngine.Top.StrictRun
import FictionetEngineSsh.Groups.ring_Slab_get

/-! # The window that a client has on a channel

RFC 4254 section 5.2: "The window size specifies how many bytes the other party
can send before it must wait for the window to be adjusted." The server keeps
what a client sent until its program reads it, in storage as large as the
window it opens a channel with. So what waits for the program and what the
client may still send must fit that storage together.

The client knows its window only from the packets it was given: the size that
its channel was opened with, "incremented" by every WINDOW_ADJUST. What it has
sent since is taken from that. All of this is read off the packets here, the
numbers of the channel too. What the server notes about a channel is not asked,
so a server that notes one thing and tells the client another is caught. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

set_option autoImplicit false

namespace SshEngine

variable {B N : Type}

namespace Window

/-- RFC 4254 section 5.1: each side numbers its end of a channel itself, and
says the number in the CHANNEL_OPEN or in the confirmation it sends. This packet
opens the sender's number `n`. -/
def opens (n : U32) : types.Msg B N → Bool
  | .ChannelOpen sender _ _ _ | .ChannelOpenConfirmation _ sender _ _ _ => sender = n
  | _ => false

/-- The packets of one side that open its number `n`, in order. -/
def openings (n : U32) (packets : List (types.Msg B N)) : List (types.Msg B N) :=
  packets.filter (opens n)

/-- RFC 4254 sections 5.1 and 5.3: the other side ends the use of number `n`
with a CLOSE, or by refusing the open. -/
def ends (n : U32) : types.Msg B N → Bool
  | .ChannelClose recipient | .ChannelOpenFailure recipient _ _ _ => recipient = n
  | _ => false

/-- What was sent to number `n` since its use last ended, the newest first. -/
def since (n : U32) (packets : List (types.Msg B N)) : List (types.Msg B N) :=
  packets.reverse.takeWhile (!ends n ·)

/-- RFC 4254 section 5.2: the octets that WINDOW_ADJUST packets gave to the
channel with number `n`. -/
def granted (n : U32) (packets : List (types.Msg B N)) : Nat :=
  ((since n packets).map fun
    | .ChannelWindowAdjust recipient bytes => if recipient = n then bytes.val else 0
    | _ => 0).sum

/-- RFC 4254 section 5.2: "The window size is decremented by the amount of data
sent." The octets of data and extended data sent to the channel with number
`n`, all of them, whether the server kept or ignored them. -/
def used (read : B → Slice U8) (n : U32) (packets : List (types.Msg B N)) : Nat :=
  ((since n packets).map fun
    | .ChannelData recipient data | .ChannelExtendedData recipient _ data =>
      if recipient = n then (read data).length else 0
    | _ => 0).sum

/-- RFC 4254 section 5.1: the server's number `mine` and the client's number
`theirs` are the two ends of one channel, and the server gave it `window` octets
at first. Either the server's newest opening of `mine` confirms the client's
open of `theirs`; or it is an open of its own, and the client answered with a
confirmation from `theirs`. -/
def Joined (mine theirs window : U32) (ins outs : List (types.Msg B N)) : Prop :=
  (∃ most data, (openings mine outs).getLast? =
    some (.ChannelOpenConfirmation theirs mine window most data)) ∨
  ((∃ most kind, (openings mine outs).getLast? = some (.ChannelOpen mine window most kind)) ∧
    ∃ size most data, .ChannelOpenConfirmation mine theirs size most data ∈ since mine ins)

/-- The client was told of the channel and may send on it: the server opened its
number more often than the client ended it, and the client opened its own exactly
once more than the server ended that. -/
structure Open (mine theirs window : U32) (ins outs : List (types.Msg B N)) : Prop where
  joined : Joined mine theirs window ins outs
  unclosed : ins.countP (ends mine) < (openings mine outs).length
  once : (openings theirs ins).length = outs.countP (ends theirs) + 1

/-- What a server owes that took `ins` from the client, gave it `outs`, and
opens every channel with a window of `size` octets: on every channel that is
open, what waits for the program and what the client may still send are at most
`size` together. `waiting` tells how many octets wait on each of the server's
numbers.

A client that keeps section 5.3 meets `Open` from the confirmation to the first
CLOSE, on numbers used again too. For one that doesn't, this can say less:
* a CLOSE or a refusal too many for a number: nothing more on that number;
* data sent after an end and before the next opening: it counts as used by the
  next channel;
* a number used again while the CLOSE for it is still on its way: nothing until
  the client was given that CLOSE, since a WINDOW_ADJUST before it could be for
  either channel.
A client that sends past its window has used more than it was given, and by that
much more may wait here. `WindowRun` says what holds for every client: no more
than `size` octets ever wait. -/
def Bounded (read : B → Slice U8) (size : U32) (waiting : U32 → Nat)
    (ins outs : List (types.Msg B N)) : Prop :=
  ∀ mine theirs window, Open mine theirs window ins outs →
    waiting mine + window.val + granted theirs outs ≤ size.val + used read mine ins

variable {W A M : Type}

/-- The octets that wait for the program on the channels with number `n`,
wherever the server keeps them. -/
def waiting (s : engine.Server B W A N M) (n : U32) : Nat :=
  (s.channels.slots.val.map fun
    | some ch => if ch.id = n then ch.unread.len.val else 0
    | none => 0).sum

end Window

/-- After any public calls on a server that `Builder::build` made, whatever the
client sent and however late the program reads:
* on every channel, the octets that wait for the program and the window that the
  server still counts are at most the window it opens channels with;
* the client was never told more: counted by the packets alone, what waits and
  what the client may still send fit that window too.
The caller's byte view is stable. -/
def WindowRun : Prop :=
  ∀ {B W A N M : Type} (buf : world.Bytes B) (w : world.World W B N M)
    (a : world.Accounts A B) (read : B → Slice U8),
    (∀ b, buf.coreconvertAsRefSelfSliceU8Inst.as_ref b = ok (read b)) →
    ∀ chosen s ins outs, StrictRun.Calls buf w a chosen s ins outs →
    (∀ key ch, ring.Slab.get s.channels key = ok (some ch) →
      ch.unread.len.val + ch.receive_window.val ≤ s.settings.window_bytes.val) ∧
    Window.Bounded read s.settings.window_bytes (Window.waiting s) ins outs

end SshEngine
