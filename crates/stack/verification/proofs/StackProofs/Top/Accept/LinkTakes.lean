import IpLayer.Top.Runs.LinkMtuTold
import LinkLayer.Top.ParametersTold
import StackProofs.Top.Accept.BelowCrossed
import StackProofs.Top.Accept.HeardInFrames
import StackProofs.Top.Accept.IpHeld
import StackProofs.Top.Accept.LinkRefusal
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

/-! ## The MTU that Link tells -/

private def mtuTook : Machines.Calls.Took (fictionet_interface_packets.ToIp (Slice U8))
    fictionet_interface_datagrams.SendRefusal → Option Nat
  | .record (.Parameters l) => some l.link_mtu.val
  | _ => none

private def mtuToldUp : Machines.Calls.Told (fictionet_interface_packets.ToIp (Slice U8))
    fictionet_interface_packets.LinkAnswer fictionet_interface_datagrams.SendRefusal → Option Nat
  | .record (.Parameters l) => some l.link_mtu.val
  | _ => none

/-- IP leaves no record of the link's parameters. -/
private theorem parameters_taken (reached : PublicReached p state m) {l : fictionet_interface_packets.LinkParameters} :
    .offered (.Parameters l) ∉ m.ipEvents := by
  intro left
  obtain ⟨past, later, split⟩ := List.append_of_mem left
  obtain ⟨_, _, _, _, _, _, at_⟩ := reached.ipRel.1
  obtain ⟨_, _, log, -, -, busy⟩ := at_.passed.left past _ later split
  obtain ⟨_, _, _, no⟩ := busy fun e inside => reached.covered e (log ▸ List.mem_append_left _ inside)
  exact no

/-- Each MTU that Link told, IP took, in the same order. -/
private theorem mtus_crossed (reached : PublicReached p state m) :
    (m.ipLog.flatMap (ipNativeRoutedBelow m.base.ipCfg)).filterMap (fun b => (parametersIn b).map (·.linkMtu)) =
      (m.linkLog.flatMap (linkConfigRfc m.base.linkCfg).up).filterMap mtuUp := by
  have link := reached.crossed.lower.lower
  rw [m.base.linkRfc] at link
  refine (congrArg _ reached.crossed.ip.below).trans ?_
  rw [tookBelow_filterMap (g := mtuTook)
    (by intro _ x; rcases x with (_ | _ | _ | _) | _ <;> first | rfl | (rename_i packet; cases packet <;> rfl))
    (fun _ => ⟨rfl, rfl, rfl⟩) _ _ (fun b left => by cases b <;> first | rfl | exact (parameters_taken reached left).elim)]
  refine Eq.trans ?_ (forall₂_filterMap (f := mtuToldUp) (fun x y read => ?_) link.up)
  · rw [reached.crossed.lower.linked.up, List.filterMap_map]
    exact List.filterMap_congr fun x _ => by rcases x with (_ | _ | _ | _) | _ <;> rfl
  · rcases x with (packet | _ | _ | _) | answer | _ <;> first | (cases read; rfl) | (cases packet <;> cases read <;> rfl) |
      (cases answer <;> cases read <;> rfl)

/-- **IP goes by the MTU that Link told**, if both went by the same at first. -/
theorem mtu_crossed (reached : PublicReached p state m) :
    linkMtuTold m.base.linkCfg.vars₀.linkMtu (m.ipLog.flatMap (ipNativeRoutedBelow m.base.ipCfg)) =
      toldMtu m.base.linkCfg m.linkLog := by
  rw [toldMtu_eq, linkMtuTold, ← mtus_crossed reached, ← List.map_filterMap, List.foldl_map]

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
