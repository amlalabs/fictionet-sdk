import StackProofs.Top.Accept.MadeAsAsked
import StackProofs.Top.Accept.RunSettingsOne
import StackProofs.Top.Control.AnyStart
import StackProofs.Top.Glue.PollNetTraceStartReached
import StackProofs.Top.Glue.PollNetTraceSteps
import UdpLayer.Top.RowsMade

/-! # The model keeps the start's settings

`Crossed.tcp` and `Crossed.udp` judge the records by the settings of the start. A reached state has them
for the settings its model holds. Here: at every state of every trace of public calls, the model holds
the start's, whichever model step each call is given. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerTop (rowsMade sockets_of_run)

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

variable {p : PublicProfile}

/-- The settings of `s` that the layers' rules read are the ones the model holds. `rfc/udp` begins with a socket
for each row. -/
structure HoldsSettings (s : Settings) (m : PublicModel p) : Prop where
  mtu : s.mtu = m.base.mtu
  medium : s.medium = m.base.medium
  link : s.link = m.base.linkCfg
  linkAnswers : s.linkAnswers = 8
  ip : s.ip = m.base.ipCfg
  messages : ∀ q, m.base.ipStart q → q.ring = s.messages
  tcp : s.tcp = m.base.tcpCfg
  tcpKey : s.tcpKey = m.base.tcpKey
  cookieKey : s.cookieKey = m.base.cookieKey
  udpStart : s.udpStart = m.base.udpCfg
  udpFacts : s.udpFacts = m.base.udpFacts
  udpPlaces : m.base.udpFacts.sockets.length = s.udpPlaces

/-- A row more came only with a socket in it. -/
theorem HoldsSettings.udpRows {s : Settings} {state : p.State} {m : PublicModel p} (holds : HoldsSettings s m)
    (reached : PublicReached p state m) : m.udpRows.val = s.udpPlaces + rowsMade m.udp.ordinary := by
  obtain ⟨_, _, there, _⟩ := reached.udp.aligned
  rw [← there.body.all, sockets_of_run there.run, holds.udpPlaces]

/-- The start of the model's record of IP is one the settings allow. -/
theorem HoldsSettings.ipStart {s : Settings} {m : PublicModel p} (holds : HoldsSettings s m) {st : IpLayerTop.IpEvolvedState}
    (made : IpLayerTop.ipEvolvedStart m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart st) : StackAccept.ipStart s st := by
  unfold StackAccept.ipStart
  rw [holds.ip]
  exact IpLayerTop.ipEvolvedStart_imp holds.messages made

/-- A run of the model's record of IP is one from a start the settings allow. -/
theorem HoldsSettings.control {s : Settings} {m : PublicModel p} (holds : HoldsSettings s m)
    {log : List IpLayerTop.IpNativeRoutedEv} {st : IpLayerTop.IpEvolvedState}
    (run : ControlRun m.base.ipCfg (IpLayerTop.ipEvolvedStart m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart) log st) :
    ControlRun s.ip (StackAccept.ipStart s) log st :=
  holds.ip ▸ run.start_imp fun _ => holds.ipStart

/-- `HoldsSettings` at every state of the trace, from the model `m`: each call has a model step to a
reached state, and it goes on so for every such step. -/
def SettingsKept (s : Settings) : {before after : p.State} → PublicTrace p before after → PublicModel p → Prop
  | _, _, .nil _, m => HoldsSettings s m
  | _, _, @PublicTrace.cons _ _ middle _ call rest, m => HoldsSettings s m ∧
    (∃ next seen, call.Valid p m next seen ∧ PublicReached p middle next) ∧
    ∀ next seen, call.Valid p m next seen → PublicReached p middle next → SettingsKept s rest next

theorem HoldsSettings.of_base {s : Settings} {m next : PublicModel p} (holds : HoldsSettings s m) (same : next.base = m.base) :
    HoldsSettings s next := by
  obtain ⟨mtu, medium, link, answers, ip, messages, tcp, tcpKey, cookieKey, udpStart, udpFacts, udpPlaces⟩ := holds
  constructor <;> first | exact answers | rwa [same]

theorem HoldsSettings.follows {s : Settings} {m next : PublicModel p} {seen : List (PublicObservation p)}
    (holds : HoldsSettings s m) (step : m.Follows seen next) : HoldsSettings s next :=
  holds.of_base step.base

theorem settings_kept_from (s : Settings) {before after : p.State} (calls : PublicTrace p before after) :
    ∀ {m : PublicModel p}, PublicReached p before m → HoldsSettings s m → SettingsKept s calls m := by
  induction calls with
  | nil state => intro m _ holds; exact holds
  | cons call rest ih =>
    intro m reached holds
    exact ⟨holds, public_call_steps call reached, fun _ _ valid there => ih there (holds.follows valid.follows)⟩

/-- The settings a network was made and runs with are the ones its start model holds. -/
theorem HoldsSettings.of_start {initial : p.State} {start : PublicNetStart p initial} {s : Settings}
    (run : MadeAsRun codeOffsets start s) {m : PublicModel p} (made : p.InitialModel start m) :
    HoldsSettings s m := by
  obtain ⟨_, counted, places, -⟩ := run.asked.udpPlaces
  obtain ⟨_, _, _, here⟩ := startSettings_made start made
  have one := run.one here
  exact ⟨congrArg Settings.mtu one, congrArg Settings.medium one, congrArg Settings.link one,
    run.asked.linkAnswers.trans start.linkArenas.owed.property, congrArg Settings.ip one,
    fun q is => by have := made.ring q is; have := run.asked.messages; omega, congrArg Settings.tcp one, congrArg Settings.tcpKey one, congrArg Settings.cookieKey one,
    congrArg Settings.udpStart one, congrArg Settings.udpFacts one, by
      rw [(start_udpFacts made).sockets, UdpLayerTop.socketsMade_length counted, places]⟩

/-- **The settings of the start are the model's at every state of every trace.** `made_as_run` gives such
settings for every start, and `MadeAsRun.one` says there is one. -/
theorem settings_kept_run {initial final : p.State} {start : PublicNetStart p initial} {s : Settings}
    (run : MadeAsRun codeOffsets start s) (calls : PublicTrace p initial final) :
    (∃ m, p.InitialModel start m ∧ PublicReached p initial m) ∧
      ∀ m, p.InitialModel start m → PublicReached p initial m → SettingsKept s calls m :=
  ⟨public_net_constructed_reached start, fun _ made reached =>
    settings_kept_from s calls reached (.of_start run made)⟩

#print axioms settings_kept_run

end StackAcceptJoin
