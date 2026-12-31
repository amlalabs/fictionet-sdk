import IpLayer.Top.Runs.LinkMtuTold
import LinkLayer.Top.ParametersTold
import StackProofs.Top.Accept.BelowCrossed
import StackProofs.Top.Accept.HeardInFrames
import StackProofs.Top.Accept.IpHeld
import StackProofs.Top.Accept.LinkRefusal
import StackProofs.Top.Accept.NoticesCrossed
import StackProofs.Top.Accept.UnsentFits
import StackProofs.Top.Control.PublicRecord
import StackProofs.Top.Glue.PollSegmentsPlaced
import StackProofs.Top.Glue.PollNetTraceStepsMade

/-! # Link carries what IP takes to fit

IP takes all that Link tells it of its parameters, so both go by the same MTU (`mtu_crossed`). From a moment at which Link owes IP
nothing until it reads a frame again, Link refuses no SEND of IP as too large (`link_takes`). -/

open Aeneas Aeneas.Std Result fictionet_core
open Machines Machines.Calls
open IpLayerTop LinkLayerForm StackGlue.Poll StackAcceptJoin
open FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {state state' : p.State} {m next : PublicModel p} {seen : List (PublicObservation p)}

/-- **IP goes by the MTU that Link told**, if both went by the same at first. -/
theorem mtu_crossed (reached : PublicReached p state m) :
    linkMtuTold m.base.linkCfg.vars₀.linkMtu (m.ipLog.flatMap (ipNativeRoutedBelow m.base.ipCfg)) =
      toldMtu m.base.linkCfg m.linkLog := by
  rw [toldMtu_eq, linkMtuTold, parameters_crossed reached]

/-! ## A stretch in which Link reads no frame -/

private theorem no_frame_below (before : PublicReached p state m) (after : PublicReached p state' next)
    (follows : m.Follows seen next)
    (unread : PublicObservation.Unread seen) (b : List UInt8) :
    .frame b ∉ (PublicObservation.linkSteps seen).flatMap (linkConfigRfc m.base.linkCfg).below := fun took => by
  have read := frames_le_read before after follows
  rw [show arrivals _ = [] from unread, List.length_nil, Nat.le_zero, List.countP_eq_zero] at read
  exact read _ took rfl

private theorem linked_rest {link more : List PollLinkEv} {ip moreIp : List IpEv} (first : LinkedRecords link ip)
    (all : LinkedRecords (link ++ more) (ip ++ moreIp)) : LinkedRecords more moreIp where
  up := (List.append_right_inj (ups link)).mp (by rw [← ups_append, all.up, came_append, List.map_append, first.up])
  down := (List.append_right_inj (aboves link)).mp (by rw [← aboves_append, all.down, downs_append, List.map_append, first.down])

/-- Link and IP go by the MTU of the device at first, and Link has a place for a report. -/
structure SameMtu (m : PublicModel p) : Prop where
  bound : m.base.linkCfg.configuredMtuBound = true
  first : m.base.linkCfg.vars₀.linkMtu = m.base.mtu.val
  room : m.base.linkCfg.maxOwedUp.any (· ≤ 0) = false

/-- **Link refuses as too large no SEND that IP offers it for a transport**, from a moment at which IP has the link's MTU on, till
Link reads a frame. -/
theorem link_takes (same : SameMtu m) (before : PublicReached p state m) (after : PublicReached p state' next)
    (follows : m.Follows seen next) (unread : PublicObservation.Unread seen) (told : MtuTold m.base.linkCfg m.linkLog)
    (device : ∀ e ∈ PublicObservation.linkSteps seen, ∀ why, .deviceRefused why ∉ (linkConfigRfc m.base.linkCfg).below e)
    {e : IpNativeRoutedEv} (here : e ∈ PublicObservation.ipSteps seen) {request : Whole.SendRequest} {hop : List UInt8}
        {bytes tos : Nat}
    (asked : .request request ∈ ipNativeRoutedAbove m.base.ipCfg e)
    (gave : ipNativeRoutedDown m.base.ipCfg e = [.request hop bytes tos]) :
    ipNativeRoutedBelow m.base.ipCfg e ≠ [.unsent .tooLarge] := by
  intro answer
  have quiet := no_frame_below before after follows unread
  have linkKept := after.crossed.lower.lower
  have ipKept := after.crossed.ip
  have linked := after.crossed.lower.linked
  have linkWas := before.crossed.lower.lower
  rw [follows.base, follows.linkLog, follows.linkEvents, m.base.linkRfc] at linkKept
  rw [follows.base, follows.ipLog, follows.ipEvents] at ipKept
  rw [follows.linkEvents, follows.ipEvents] at linked
  rw [m.base.linkRfc] at linkWas
  obtain ⟨ipBelow, -, -, ipDown⟩ := before.crossed.ip.step ipKept
  obtain ⟨-, linkAbove, linkUp, -⟩ := linkWas.step linkKept
  obtain ⟨_, ipRuns, -⟩ := reached_rules after
  rw [follows.base, follows.ipLog] at ipRuns
  obtain ⟨_, linkRuns⟩ := linkKept.allowed
  obtain ⟨own, there, offered, refused⟩ := link_side (linked_rest before.crossed.lower.linked linked)
    (fun e here => have ⟨_, _, _, _, step⟩ := LinkMtu.runs_mem ipRuns (List.mem_append_right _ here); ⟨_, _, step⟩)
    (fun e here => have ⟨_, _, _, before, step⟩ := LinkMtu.runs_mem linkRuns (List.mem_append_right _ here)
      ⟨_, _, runs_owe_notices before, step⟩)
    ipBelow ipDown linkAbove linkUp here gave answer
  -- Link's side: what it refused is longer than the MTU that it had told
  obtain ⟨past, later, split⟩ := List.append_of_mem there
  rw [split, List.append_cons, ← List.append_assoc, ← List.append_assoc] at linkRuns
  obtain ⟨_, ran, -⟩ := _root_.Link.Calls.Logs.runs_split linkRuns
  obtain ⟨_, ranPast, step⟩ := linkConfigRuns_last ran
  rw [split] at quiet
  have quietPast b : .frame b ∉ past.flatMap (linkConfigRfc m.base.linkCfg).below := fun took =>
    quiet b (by rw [List.flatMap_append]; exact List.mem_append_left _ took)
  have long : hop.length = 4 ∧ m.base.linkCfg.deviceMtu < bytes ∨ hop.length = 16 ∧
      toldMtu m.base.linkCfg (m.linkLog ++ past) < bytes := by
    cases own with
    | normal => exact (told.append same.bound quietPast).takes ranPast (refusable step offered refused (device _ there)).1
    | _ => cases refused
  rw [(told.same same.bound ranPast quietPast).2, m.base.linkMtu] at long
  -- IP's side: it offered no more than that
  obtain ⟨pastIp, laterIp, splitIp⟩ := List.append_of_mem here
  rw [splitIp, List.append_cons, ← List.append_assoc, ← List.append_assoc] at ipRuns
  obtain ⟨_, ranIp, -⟩ := _root_.Link.Calls.Logs.runs_split ipRuns
  obtain ⟨_, ranIp, stepIp⟩ := ipNativeRoutedRuns_snoc_inv ranIp
  have fits := request_fits (rules_four ranIp) stepIp asked (gave ▸ List.mem_singleton_self _)
  have known : linkMtuTold m.base.ipCfg.mtu.val ((m.ipLog ++ pastIp).flatMap (ipNativeRoutedBelow m.base.ipCfg)) =
      toldMtu m.base.linkCfg m.linkLog := by
    rw [List.flatMap_append, linkMtuTold_append, m.base.ipMtu, ← same.first, mtu_crossed before]
    refine linkMtuTold_same fun l took => ?_
    obtain ⟨x, _, is, _, handed, reads⟩ := below_crossed before after follows
      (b := .linkParameters l) (by rw [splitIp, List.flatMap_append]; exact List.mem_append_left _ took)
    rcases x with ((_ | _ | _) | _ | _ | _) | _ <;> try cases is
    subst reads
    exact (told.same same.bound linkKept.allowed.choose_spec (no_frame_below before after follows unread)).1
      (Link.Calls.linkParametersOf _) handed
  rw [RequestFits, linkMtu6_told ranIp, known, m.base.ipMtu] at fits
  omega

#print axioms mtu_crossed
#print axioms link_takes

end StackAccept
