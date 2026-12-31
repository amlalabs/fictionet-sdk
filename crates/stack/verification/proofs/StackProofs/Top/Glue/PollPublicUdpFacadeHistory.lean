import StackProofs.Acceptance.Datagrams
import StackProofs.Top.Glue.PollPublicRoutedUdpReadyHistory
import StackProofs.Top.Glue.PollUdpColdWildcardAppendReady

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

abbrev PublicUdpQuestion := Sum UdpPullCall Udp.Host.SendRequest
abbrev PublicUdpAnswer := Sum UdpPullAnswer StackAccept.UdpTaken
abbrev PublicUdpHistoryItem :=
  Ev Bl Ab layer.NoUnit Ur Rd Rf PublicUdpQuestion PublicUdpAnswer Nr

private def readFacadeTold : Told Ab PublicUdpAnswer Nr → Option (Told Ab UdpPullAnswer Nr)
  | .record record => some (.record record)
  | .answer (.inl answer) => some (.answer answer)
  | .answer (.inr _) => none
  | .never refusal => some (.never refusal)

/-- Interpret a native UDP layer history through its existing reading. The
public send has its own observed request and accepted source; its full DF mode
is preserved by the typed request. -/
def publicUdpReading :
    Reading (Sum (Udp.Host.FromIp Msg) Udp.Host.ResolutionInput)
      (Sum (Udp.Host.Up Msg) UdpSaid) (Sum Udp.Host.Call UdpAsk) Udp.Host.ToIp
      (Took Bl Nr) (Told Ab PublicUdpAnswer Nr) (Asked layer.NoUnit Ur PublicUdpQuestion)
      (Item Rd Rf) where
  below := udpPullReading.below
  above past
    | .unit rq _ => nomatch rq
    | .request rq => nomatch rq
    | .call (.inl q) => udpPullReading.above (past.filterMap readFacadeTold) (.call q)
    | .call (.inr request) => .inl (.send request)
    | .refusal why => udpPullReading.above (past.filterMap readFacadeTold) (.refusal why)
  up heard model :=
    match heard with
    | .answer (.inr taken) => model = .inl (.taken taken.request taken.source taken.slot.val)
    | other =>
      match readFacadeTold other with
      | some ordinary => udpPullReading.up ordinary model
      | none => False
  down := udpPullReading.down
  deferred := udpPullReading.deferred
  failed := udpPullReading.failed
  waiting := udpPullReading.waiting
  released := udpPullReading.released

private def embedFacadeTold : Told Ab UdpPullAnswer Nr → Told Ab PublicUdpAnswer Nr
  | .record record => .record record
  | .answer answer => .answer (.inl answer)
  | .never refusal => .never refusal

/-- The original UDP events embed in the public reading with no change to
their inputs, answers, or chronological order. -/
def PublicUdpHistoryItem.layerEvent : UdpPullHistoryItem → PublicUdpHistoryItem
  | .below record => .below record
  | .up report => .up (embedFacadeTold report)
  | .above (.call q) => .above (.call (.inl q))
  | .above (.refusal why) => .above (.refusal why)
  | .above (.unit q _) | .above (.request q) => nomatch q
  | .down item => .down item
  | .unsent why => .unsent why
  | .lost report => .lost (embedFacadeTold report)
  | .released => .released
  | .deferred now => .deferred now
  | .waiting token => .waiting token
  | .resolving token => .resolving token
  | .failed token => .failed token
  | .failedUp token => .failedUp token
  | .offered record => .offered record

/-- The model reads precisely the request and result of one public ready
send, taken by the socket `slot`. The native call evidence is carried separately at the facade boundary. -/
def publicUdpReadySendItems (slot : Usize) (packet : Udp.Host.PendingSend) : List PublicUdpHistoryItem :=
  [.above (.call (.inr packet.request)), .up (.answer (.inr ⟨packet.request, packet.reportedSource, slot⟩))]

/-- The exact ready facade event extends the model history for every
native DF choice. The projected SEND is an RFC call. -/
theorem publicUdpReading_keep_ready_send
    {facts : Udp.Host.Facts} {cfg : Cfg} {q next : RunWithConfig}
    {packet : Udp.Host.PendingSend} {events : List RetainedUdpEvent} {history : List PublicUdpHistoryItem}
    (kept : Kept (retainedUdpForm facts cfg) publicUdpReading events history)
    (run : Rfc.Runs (udpConfiguredInit facts) (RetainedUdpEvent.step facts cfg) events q)
    {slot : Usize} (at_ : packet.slot = slot.val)
    (take : RetainedUdpEvent.step facts cfg q (nativeReadyTake facts cfg q packet) next) :
    Kept (retainedUdpForm facts cfg) publicUdpReading
      (events ++ [nativeReadyTake facts cfg q packet]) (history ++ publicUdpReadySendItems slot packet) := by
  constructor
  · exact ⟨next, run.snoc take⟩
  · rw [List.flatMap_append, tookBelow_append, kept.below]
    rfl
  · rw [List.flatMap_append, tookAbove_append, kept.above]
    rfl
  · change List.Forall₂ publicUdpReading.up (ups (history ++ publicUdpReadySendItems slot packet))
      ((events ++ [nativeReadyTake facts cfg q packet]).flatMap (retainedUdpForm facts cfg).up)
    rw [ups_append, List.flatMap_append]
    exact UdpLayerTop.forall₂_append kept.up (.cons (congrArg (fun at_ => (.inl (.taken packet.request packet.reportedSource at_) : Sum (Udp.Host.Up Msg) UdpSaid)) at_) .nil)
  · have nothing : [nativeReadyTake facts cfg q packet].flatMap (retainedUdpForm facts cfg).down = [] := rfl
    rw [downs_append, show downs (publicUdpReadySendItems slot packet) = [] from rfl, List.append_nil]
    change List.Forall₂ publicUdpReading.down (downs history)
      ((events ++ [nativeReadyTake facts cfg q packet]).flatMap (retainedUdpForm facts cfg).down)
    rw [List.flatMap_append, nothing, List.append_nil]
    exact kept.down

/-- The addressed UDP port history comes from the same primitive answers.
The public Taken observation changes no address binding. -/
def publicUdpPortHistory (history : List PublicUdpHistoryItem) : List Up' :=
  ups (projectUdpHistory ((ups history).filterMap readFacadeTold |>.map Ev.up))

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

#print axioms publicUdpReading_keep_ready_send

end StackGlue.Poll
