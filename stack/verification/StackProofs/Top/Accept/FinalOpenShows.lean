import StackProofs.Top.Accept.FinalStands

/-! # OPEN: the fields of `CallShows` that no theorem gives for one call

NOT PROVED. Each lemma is one field of `CallShows` for one call of a program, from what stands before it;
`inForcePolls` is the field `inForce` for the polls, `pollSays` the field `polled` for every call but the
two questions for the next poll, and `reads` the field `reads` for the readings `readJoined` leaves.
The fields of `SettingsAsked` and of `WakesFor` are in files of their own. Nothing else is in this file. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerHost IpLayerTop UdpLayerTop Machines Machines.Calls

set_option autoImplicit false

namespace StackAccept.FinalOpen

open StackGlue.Poll StackAccept

variable {p : PublicProfile} {s : Settings} {n : Nat} {before after : p.State} {call : PublicCall p before after}
  {m next : PublicModel p} {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)}
  {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program} {r : Records} {step : Step}

/-- The readings whose clause a theorem gives from what the join carries. -/
def readJoined : Reading → Bool
  | .group .. | .anyIp _ | .receiveLimit _ | .addresses _ | .routes _ | .medium _ | .mtu _ | .broadcast ..
  | .hardware _ | .reassemblyTimeout _ | .source _ (some _) => true
  | _ => false

theorem link (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    OnClock (linkRules s) r.linkLog (recordsSeen seen items).linkLog (msOf step.now) ∧
      OnClock (linkDuties s) r.linkLog (recordsSeen seen items).linkLog (msOf step.now) := sorry

theorem ip (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    OnClock (ipRules s) r.ipLog (recordsSeen seen items).ipLog (msOf step.now) ∧
      OnClock (ipDuties s) r.ipLog (recordsSeen seen items).ipLog (msOf step.now) := sorry

theorem tcp (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    OnClock (tcpRules codeOffsets s) r.tcpLog (recordsSeen seen items).tcpLog (if polls step.call then msOf step.now else g.tcpNow) := sorry

theorem cause (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    ∀ len ∈ step.refused, 310 < len →
      g.got.map Prod.snd ++ step.read ≠ [] ∨ g.udpRows ≠ [] ∨ g.leaving ≠ [] ∨ ∃ h, g.gave h ≠ [] := sorry

theorem arp (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    s.medium = .Ethernet → ∀ frame ∈ step.wrote, ∀ a, saysOurs frame = some a →
      a ∈ (heldBy step.addressing false).map Prod.fst := sorry

theorem sources (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    ∀ request wire, .down (.unit request wire) ∈ passedIn (recordsSeen seen items).udpLog → request.initializing = false →
      g.anyIp = true ∨ HoldsNow step.addressing request.source := sorry

theorem stale (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    ∀ n wire, (n, .sent wire) ∈ (recordsSeen seen items).ended → n ∉ g.stale := sorry

theorem messages (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    sends step.call = true → MessagesAnswered s g step := sorry

theorem stations (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    StationsRight s g step := sorry

theorem inForcePolls (c : CallRan codeOffsets s n call m next seen entries calls items g r step) (poll : polls step.call = true) :
    InForce s (r.and (recordsSeen seen items)) step := sorry

theorem pollSays (c : CallRan codeOffsets s n call m next seen entries calls items g r step)
    (notAt : ∀ asked due, step.call ≠ .wakeAt asked due) (notIn : ∀ asked wait, step.call ≠ .wakeIn asked wait) :
    PollSays codeOffsets s (r.and (recordsSeen seen items)) (recordsSeen seen items) g step := sorry

theorem reads (c : CallRan codeOffsets s n call m next seen entries calls items g r step) {what : Reading}
    (said : step.call = .reads what) (rest : readJoined what = false) :
    ReadsTrue codeOffsets s (r.and (recordsSeen seen items)) g step what := sorry

end StackAccept.FinalOpen
