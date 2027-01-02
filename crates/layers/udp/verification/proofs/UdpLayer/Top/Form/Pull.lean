import RfcFormUdp.ResolutionForm
import RfcFormUdp.ResolutionReading
import UdpLayer.Top.Items

/-! # UDP's form with the call for a report

`udpPullForm` is `rfc/udp`'s form with one event more, the call that takes a report from UDP. It changes nothing: what
UDP delivers with it is an event of `rfc/udp`. `udpPullReading` reads UDP's calls and answers as its events. -/

open Aeneas Aeneas.Std Result fictionet_core UdpLayerSim
open Machines Machines.Calls

set_option autoImplicit false

namespace UdpLayerTop

/-- What UDP is asked beside `rfc/udp`'s calls: a report, or to give the socket `slot` queues of the size `size`, which
may be nothing. -/
inductive UdpAsk where
  | report
  | refit (slot : Nat) (size : Udp.Host.QueueSize)

/-- What `Udp::pull` answers to the first, without pulling from the layers before it, and `Udp::refit` to the second. -/
inductive UdpAskAnswer where
  | pulled (report : layer.Pulled Ab)
  | refitted (done : Bool)

/-- What UDP is called with: a call of its user, or one of the stack. A `Udp::refit` with queues of the size `size` is
the call `.refit slot size` (`udp_meets_rfc_refits`). -/
abbrev UdpPullCall := Sum Qy UdpAsk
abbrev UdpPullAnswer := Sum An UdpAskAnswer

abbrev UdpBaseHistoryItem := Calls.Ev Bl Ab layer.NoUnit Ur Rd Rf Qy An Nr
abbrev UdpPullHistoryItem := Calls.Ev Bl Ab layer.NoUnit Ur Rd Rf UdpPullCall UdpPullAnswer Nr

inductive UdpPullEvent where
  | base (event : Udp.Host.ResolutionEvent Msg)
  | reportPull (empty : Option Bool)

/-- Forget the addressed request and keep the original UDP events. -/
def udpPullLog : List UdpPullEvent → List (Udp.Host.ResolutionEvent Msg) :=
  List.filterMap fun | .base event => some event | .reportPull _ => none

/-- What it says to that: that there is no report, and whether one was taken; or whether the socket has the queues. -/
inductive UdpSaid where
  | noReport (taken : Bool)
  | refitted (done : Bool)

def udpPullForm (facts : Udp.Host.Facts) :
    Rfc UdpPullEvent (Sum (Udp.Host.FromIp Msg) Udp.Host.ResolutionInput)
      (Sum (Udp.Host.Up Msg) UdpSaid) (Sum Udp.Host.Call UdpAsk) Udp.Host.ToIp where
  Allowed log := (Udp.Host.formWithResolution Msg facts).Allowed (udpPullLog log)
  Finished log := (Udp.Host.formWithResolution Msg facts).Finished (udpPullLog log)
  below
    | .base event => event.below
    | .reportPull _ => []
  above
    | .base event => event.above.map Sum.inl
    | .reportPull _ => [.inr .report]
  up
    | .base event => event.up.map Sum.inl
    | .reportPull empty => empty.toList.map (.inr ∘ .noReport)
  down
    | .base event => event.down
    | .reportPull _ => []
  time _ := none

def projectUdpTold : Told Ab UdpPullAnswer Nr → Option (Told Ab An Nr)
  | .record value => some (.record value)
  | .answer (.inl value) => some (.answer value)
  | .answer (.inr (.pulled (.Up value))) => some (.record value)
  | .answer (.inr (.pulled .Taken)) | .answer (.inr (.pulled .Nothing)) | .answer (.inr (.refitted _)) => none
  | .never reason => some (.never reason)

def projectUdpHistoryItem : UdpPullHistoryItem → Option UdpBaseHistoryItem
  | .below value => some (.below value)
  | .offered value => some (.offered value)
  | .unsent reason => some (.unsent reason)
  | .up value => (projectUdpTold value).map Calls.Ev.up
  | .above (.unit rq bytes) => some (.above (.unit rq bytes))
  | .above (.request rq) => some (.above (.request rq))
  | .above (.call (.inl value)) => some (.above (.call value))
  | .above (.call (.inr _)) => none
  | .above (.refusal reason) => some (.above (.refusal reason))
  | .down value => some (.down value)
  | .deferred time => some (.deferred time)
  | .lost value => (projectUdpTold value).map Calls.Ev.lost
  | .released => some .released
  | .failedUp token => some (.failedUp token)
  | .failed token => some (.failed token)
  | .resolving token => some (.resolving token)
  | .waiting token => some (.waiting token)

def projectUdpHistory (history : List UdpPullHistoryItem) : List UdpBaseHistoryItem :=
  history.filterMap projectUdpHistoryItem

def udpPullReading :
    Reading (Sum (Udp.Host.FromIp Msg) Udp.Host.ResolutionInput)
      (Sum (Udp.Host.Up Msg) UdpSaid) (Sum Udp.Host.Call UdpAsk) Udp.Host.ToIp
      (Took Bl Nr) (Told Ab UdpPullAnswer Nr) (Asked layer.NoUnit Ur UdpPullCall) (Item Rd Rf) where
  below := Udp.Host.udpResolutionReading.below
  above past
    | .unit rq _ => nomatch rq
    | .request rq => nomatch rq
    | .call (.inl q) => .inl (Udp.Host.udpResolutionReading.above (past.filterMap projectUdpTold) (.call q))
    | .call (.inr ask) => .inr ask
    | .refusal reason => .inl (Udp.Host.udpResolutionReading.above (past.filterMap projectUdpTold) (.refusal reason))
  up
    | .answer (.inr (.pulled .Nothing)), .inr said => said = .noReport false
    | .answer (.inr (.pulled .Taken)), .inr said => said = .noReport true
    | .answer (.inr (.refitted done)), .inr said => said = .refitted done
    | value, .inl output =>
      match projectUdpTold value with
      | some report => Udp.Host.udpResolutionReading.up report output
      | none => False
    | _, _ => False
  down := Udp.Host.udpResolutionReading.down
  deferred := Udp.Host.udpResolutionReading.deferred
  failed := Udp.Host.udpResolutionReading.failed
  waiting := Udp.Host.udpResolutionReading.waiting

@[simp] theorem udpPullLog_append (log events : List UdpPullEvent) :
    udpPullLog (log ++ events) = udpPullLog log ++ udpPullLog events := List.filterMap_append

@[simp] theorem udpPullLog_map_base (events : List (Udp.Host.ResolutionEvent Msg)) :
    udpPullLog (events.map UdpPullEvent.base) = events := by
  induction events <;> simp_all [udpPullLog]

end UdpLayerTop
