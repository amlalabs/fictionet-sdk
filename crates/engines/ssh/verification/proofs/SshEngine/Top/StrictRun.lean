import SshEngine.Effect.Sending
import FictionetEngineSsh.Groups.builder_Builder_build
import FictionetEngineSsh.Groups.step_Server_take_below
import FictionetEngineSsh.Groups.step_Server_give_below
import FictionetEngineSsh.Groups.step_Server_take_above
import FictionetEngineSsh.Groups.step_Server_give_above
import FictionetEngineSsh.Groups.step_Server_recv
import FictionetEngineSsh.Groups.step_Server_step
import FictionetEngineSsh.Groups.step_Server_process_all_loop
import FictionetEngineSsh.Groups.step_Server_room_below
import FictionetEngineSsh.Groups.step_Server_room_above
import FictionetEngineSsh.Groups.step_Server_wake

/-! # The initial exchange at the packet adapter

The histories record decoded packets accepted from the adapter and packets
handed back to it, in call order. Identifications, preambles, close and
reports of transmitted sizes are not SSH packets. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

set_option autoImplicit false

namespace SshEngine

variable {B W A N M : Type}

namespace StrictRun

def received (item : step.Below B N)
    (answer : core.result.Result Unit (step.TakeError (types.Msg B N × B))) :
    List (types.Msg B N) :=
  match item, answer with
  | .Packet msg _, .Ok () => [msg]
  | _, _ => []

def delivered : Option (types.TransportOutput B N M) → List (types.Msg B N)
  | some (.Packet packet) => [packet.message]
  | _ => []

/-- Record the service result at the call that chooses our first lists.
Peer identification may precede this call. A refused command chooses nothing. -/
def identifiedOffer (w : world.World W B N M) (s : engine.Server B W A N M)
    (before : Option (types.KexInit B)) (cmd : step.Command B N)
    (answer : core.result.Result Unit (step.TakeError (step.Command B N))) :
    Option (types.KexInit B) :=
  match before, cmd, answer with
  | none, .Identify, .Ok () =>
    match (w.offer s.world s.send_epoch).match with
    | .ok own => some own
    | _ => none
  | _, _, _ => before

/-- All finite runs from a server that `Builder::build` makes, whatever its settings. A refused
input still advances the run to the state actually returned by that call. -/
inductive Calls (buf : world.Bytes B) (w : world.World W B N M) (a : world.Accounts A B)
    : Option (types.KexInit B) → engine.Server B W A N M →
      List (types.Msg B N) → List (types.Msg B N) → Prop
  | new {setup now s} (call : builder.Builder.build buf w a setup now = ok (.Ok s)) :
      Calls buf w a none s [] []
  | takeBelow {chosen s ins outs now answer next item} {T : Type}
      (convert : core.convert.Into T (step.Below B N)) (arg : T)
      (run : Calls buf w a chosen s ins outs) (input : convert.into arg = ok item)
      (call : step.Server.take_below buf w a convert s now arg = ok (answer, next)) :
      Calls buf w a chosen next (ins ++ received item answer) outs
  | giveBelow {chosen s ins outs output next} (run : Calls buf w a chosen s ins outs)
      (call : step.Server.give_below buf w a s = ok (output, next)) :
      Calls buf w a chosen next ins (outs ++ delivered output)
  | takeAbove {chosen s ins outs now cmd answer next} (run : Calls buf w a chosen s ins outs)
      (call : step.Server.take_above buf w a s now cmd = ok (answer, next)) :
      Calls buf w a (identifiedOffer w s chosen cmd answer) next ins outs
  | giveAbove {chosen s ins outs notice next} (run : Calls buf w a chosen s ins outs)
      (call : step.Server.give_above buf w a s = ok (notice, next)) :
      Calls buf w a chosen next ins outs
  | recv {chosen s ins outs id out answer next back} (run : Calls buf w a chosen s ins outs)
      (call : step.Server.recv buf w a s id out = ok (answer, next, back)) :
      Calls buf w a chosen next ins outs
  | advance {chosen s ins outs now progress next} (run : Calls buf w a chosen s ins outs)
      (call : step.Server.step buf w a s now = ok (progress, next)) :
      Calls buf w a chosen next ins outs
  | processAll {chosen s ins outs count next} (run : Calls buf w a chosen s ins outs)
      (call : step.Server.process_all buf w a s = ok (count, next)) :
      Calls buf w a chosen next ins outs
  | roomBelow {chosen s ins outs room} (run : Calls buf w a chosen s ins outs)
      (call : step.Server.room_below buf w a s = ok room) :
      Calls buf w a chosen s ins outs
  | roomAbove {chosen s ins outs room} (run : Calls buf w a chosen s ins outs)
      (call : step.Server.room_above buf w a s = ok room) :
      Calls buf w a chosen s ins outs
  | wake {chosen s ins outs time} (run : Calls buf w a chosen s ins outs)
      (call : step.Server.wake buf w a s = ok time) :
      Calls buf w a chosen s ins outs

/-- Later exchanges cannot turn strict mode on or off. -/
def firstOffer (msgs : List (types.Msg B N)) : Option (types.KexInit B) :=
  msgs.findSome? fun msg => match msg with
    | .Kexinit offer => some offer
    | _ => none

/-- A finite trace can stop here, or end with a single DISCONNECT. -/
def terminal : List (types.Msg B N) → Prop
  | [] => True
  | [msg@(.Disconnect _ _ _)] => types.Msg.number msg = ok 1#u8
  | _ => False

/-- Only the suffix after the first NEWKEYS is unrestricted. -/
def afterReply : List (types.Msg B N) → Prop
  | msg@(.Newkeys) :: _ => types.Msg.number msg = ok 21#u8
  | tail => terminal tail

/-- Every key exchange method supported by this server uses a fixed group. -/
def afterOffer : List (types.Msg B N) → Prop
  | msg@(.KexdhReply _ _ _) :: tail => types.Msg.number msg = ok 31#u8 ∧ afterReply tail
  | tail => terminal tail

/-- Check both the packet message and its payload tag. An unknown message
with the same number cannot stand in for an exchange packet. -/
def initial : List (types.Msg B N) → Prop
  | msg@(.Kexinit _) :: tail => types.Msg.number msg = ok 20#u8 ∧ afterOffer tail
  | tail => terminal tail

end StrictRun

/-- With strict exchange agreed, every run gives the adapter a prefix of
KEXINIT, KEXDH_REPLY, NEWKEYS, possibly cut short by a terminal disconnect.
Use the first KEXINITs in either arrival order. The offer chosen at identification
also covers a peer that arrives while our own KEXINIT still awaits delivery.
The caller's byte view is stable and cloning a name preserves its octets. -/
def StrictRun : Prop :=
  ∀ {B W A N M : Type} (buf : world.Bytes B) (w : world.World W B N M)
    (a : world.Accounts A B) (read : B → Slice U8),
    (∀ b, buf.coreconvertAsRefSelfSliceU8Inst.as_ref b = ok (read b)) →
    (∀ b copy, buf.corecloneCloneInst.clone b = ok copy → read copy = read b) →
    ∀ chosen s ins outs, StrictRun.Calls buf w a chosen s ins outs →
    ∀ peer own, StrictRun.firstOffer ins = some peer →
    (StrictRun.firstOffer outs = some own ∨ chosen = some own) →
    Ssh.strictOf (algorithms read peer) (algorithms read own) = .on →
    StrictRun.initial outs

end SshEngine
