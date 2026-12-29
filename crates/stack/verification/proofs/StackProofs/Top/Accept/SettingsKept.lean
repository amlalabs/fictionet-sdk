import StackProofs.Top.Accept.MadeAsAsked
import StackProofs.Top.Accept.RunSettingsOne
import StackProofs.Top.Glue.PollNetTraceStartReached
import StackProofs.Top.Glue.PollNetTraceSteps
import UdpLayer.Top.RowsMade

/-! # The model keeps the start's settings

`Crossed.tcp` and `Crossed.udp` judge the records by the settings of the start. A reached state has them
for the settings its model holds. Here: at every state of every trace of public calls, the model holds
the start's, whichever model step each call is given. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerTop (rowsMade rowsMade_append slotCount_of_run slotCount_le_count)

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

variable {p : PublicProfile}

/-- The settings of `s` that the layers' rules read are the ones the model holds. The start gave every UDP row a
socket, and a row more came only with a socket in it. -/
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
  udpPlaces : m.base.udpCfg.slotCount = s.udpPlaces
  udpRows : m.udpRows.val = s.udpPlaces + rowsMade m.udp.ordinary

/-- `HoldsSettings` at every state of the trace, from the model `m`: each call has a model step to a
reached state, and it goes on so for every such step. -/
def SettingsKept (s : Settings) : {before after : p.State} → PublicTrace p before after → PublicModel p → Prop
  | _, _, .nil _, m => HoldsSettings s m
  | _, _, @PublicTrace.cons _ _ middle _ call rest, m => HoldsSettings s m ∧
    (∃ next seen, call.Valid p m next seen ∧ PublicReached p middle next) ∧
    ∀ next seen, call.Valid p m next seen → PublicReached p middle next → SettingsKept s rest next

theorem HoldsSettings.follows {s : Settings} {after : p.State} {m next : PublicModel p}
    {seen : List (PublicObservation p)} (holds : HoldsSettings s m) (step : m.Follows seen next)
    (there : PublicReached p after next) : HoldsSettings s next := by
  obtain ⟨mtu, medium, link, ip, tcp, tcpKey, cookieKey, udpStart, udpFacts, udpPlaces, udpRows⟩ := holds
  have rows : next.udpRows.val = s.udpPlaces + rowsMade next.udp.ordinary := by
    obtain ⟨_, _, state, _⟩ := there.udp.aligned
    have least := slotCount_le_count state.body.count
    rw [state.body.slots, slotCount_of_run state.run, step.base, udpPlaces] at least
    have most := step.udpRows.1
    rw [step.udpRun, rowsMade_append] at least ⊢
    omega
  constructor <;> first | exact rows | (rw [step.base]; assumption)

theorem settings_kept_from (s : Settings) {before after : p.State} (calls : PublicTrace p before after) :
    ∀ {m : PublicModel p}, PublicReached p before m → HoldsSettings s m → SettingsKept s calls m := by
  induction calls with
  | nil state => intro m _ holds; exact holds
  | cons call rest ih =>
    intro m reached holds
    exact ⟨holds, public_call_steps call reached, fun _ _ valid there => ih there (holds.follows valid.follows there)⟩

/-- The settings a network was made and runs with are the ones its start model holds. -/
theorem HoldsSettings.of_start {initial : p.State} {start : PublicNetStart p initial} {s : Settings}
    (run : MadeAsRun codeOffsets start s) {m : PublicModel p} (made : p.InitialModel start m) :
    HoldsSettings s m := by
  obtain ⟨_, counted, places, -⟩ := run.asked.udpPlaces
  have rows := (UdpLayerTop.udp_new_rows _ p.storage.udpLayer.rows _ _ _ _ start.udpNew counted).1
  rw [← (socket_set_new_fields start.socketsNew).udpLayerEq] at rows
  obtain rfl := Library.ok_inj (rows.symm.trans made.udpRows)
  obtain ⟨_, _, here⟩ := startSettings_made start made
  obtain rfl := run.one here
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, run.asked.udpRows,
    by rw [made.udpOrdinary]; exact places.symm⟩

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
