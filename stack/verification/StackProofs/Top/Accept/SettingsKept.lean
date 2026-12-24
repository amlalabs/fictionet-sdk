import StackProofs.Top.Accept.MadeAsAsked
import StackProofs.Top.Glue.PollNetTraceSteps

/-! # The model keeps the start's settings (row 12 of #865)

`Crossed.tcp` and `Crossed.udp` judge the records by the settings of the start. A reached state has them
for the settings its model holds. Here: at every state of every trace of public calls, the model holds
the start's, whichever model step each call is given. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

variable {p : PublicProfile}

/-- The settings of `s` that the layers' rules read are the ones the model holds. -/
structure HoldsSettings (s : Settings) (m : PublicModel p) : Prop where
  mtu : s.mtu = m.base.mtu
  medium : s.medium = m.base.medium
  link : s.link = m.base.linkCfg
  ip : s.ip = m.base.ipCfg
  tcp : s.tcp = m.base.tcpCfg
  tcpKey : s.tcpKey = m.base.tcpKey
  cookieKey : s.cookieKey = m.base.cookieKey
  udpStart : s.udpStart = m.base.udpCfg
  udpFacts : s.udpFacts = m.base.udpFacts

/-- `HoldsSettings` at every state of the trace, from the model `m`: each call has a model step to a
reached state, and it goes on so for every such step. -/
def SettingsKept (s : Settings) : {before after : p.State} → PublicTrace p before after → PublicModel p → Prop
  | _, _, .nil _, m => HoldsSettings s m
  | _, _, @PublicTrace.cons _ _ middle _ call rest, m => HoldsSettings s m ∧
    (∃ next seen, call.Valid p m next seen ∧ PublicReached p middle next) ∧
    ∀ next seen, call.Valid p m next seen → PublicReached p middle next → SettingsKept s rest next

theorem HoldsSettings.follows {s : Settings} {m next : PublicModel p} {seen : List (PublicObservation p)}
    (holds : HoldsSettings s m) (step : m.Follows seen next) : HoldsSettings s next := by
  obtain ⟨mtu, medium, link, ip, tcp, tcpKey, cookieKey, udpStart, udpFacts⟩ := holds
  constructor <;> rw [step.base] <;> assumption

theorem settings_kept_from (s : Settings) {before after : p.State} (calls : PublicTrace p before after) :
    ∀ {m : PublicModel p}, PublicReached p before m → HoldsSettings s m → SettingsKept s calls m := by
  induction calls with
  | nil state => intro m _ holds; exact holds
  | cons call rest ih =>
    intro m reached holds
    exact ⟨holds, public_call_steps call reached, fun _ _ valid there => ih there (holds.follows valid.follows)⟩

/-- **The settings of the start are the model's at every state of every trace.** -/
theorem settings_kept_run {initial final : p.State} (start : PublicNetStart p initial) {m : PublicModel p}
    (reached : PublicReached p initial m) (tcpPlaces : Nat) (calls : PublicTrace p initial final) :
    SettingsKept (startSettings start m tcpPlaces) calls m :=
  settings_kept_from _ calls reached ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms settings_kept_run

end StackAcceptJoin
