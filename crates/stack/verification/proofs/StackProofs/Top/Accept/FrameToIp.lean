import LinkLayer.Top.Ipv4Up
import StackProofs.Top.Accept.CarriedRead
import StackProofs.Top.Accept.HeardInFrames
import StackProofs.Top.Accept.IpRecord
import StackProofs.Top.Accept.MessagesWire
import StackProofs.Top.Accept.RunFrames
import StackProofs.Top.Glue.PollNetTraceLinkBareIp

/-! # A TCP packet that Link takes on bare IP is on IP's record

On bare IP Link leaves no frame alone (`PublicReached.none_offered`) and hands up every IPv4 packet that it takes, and IP leaves
only packets of ICMP alone: `packet_taken`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open FictionetSpec.Ip FictionetSpec.Ip.Host
open RfcFormIpReading (ipWire)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- An input that a layer took is on its record as its rules read it. -/
private theorem input_read {B U W D Bl Ab Rq Rd Rf Ur Q A N : Type}
    {rd : Machines.Reading B U W D (Calls.Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)} {b : Bl} :
    ∀ (done : List (Calls.Ev Bl Ab Rq Ur Rd Rf Q A N)) {h}, .below b ∈ h → ∃ d, rd.below d (.record b) ∈ tookBelow rd done h
  | _, _ :: _, .head _ => ⟨_, List.mem_append_left _ (List.mem_singleton_self _)⟩
  | done, e :: _, .tail _ later => (input_read (done ++ [e]) later).imp fun _ => List.mem_append_right _

variable {p : PublicProfile} {state state' : p.State} {m mid final : PublicModel p} {part rest : List (PublicObservation p)}

/-- On bare IP Link leaves no frame alone. -/
theorem _root_.StackGlue.Poll.PublicReached.none_offered (reached : PublicReached p state m) (bare : m.base.medium = .Ip) {frame} :
    .offered frame ∉ m.linkEvents := fun inside =>
  have ⟨_, _, is⟩ := List.append_of_mem inside
  have ⟨_, _, _, _, _, _, ethernet⟩ := reached.linkLeft _ _ _ is
  nomatch bare.symm.trans ethernet

/-- IP leaves no packet of TCP alone. -/
theorem _root_.StackGlue.Poll.PublicReached.tcp_not_offered (reached : PublicReached p state m)
    (rise : IpLayerTop.TimesRise (IpLayerTop.ipNativeRoutedRfc m.base.ipCfg [] [] [] publicInitialSix) m.ipLog) {packet : Slice U8}
    {cast} (tcp : octet packet.val 9 = 6) : .offered (.Packet (.Ipv4 packet cast)) ∉ m.ipEvents := fun inside => by
  obtain ⟨before, after, is⟩ := List.append_of_mem inside
  obtain ⟨_, _, -, kept, control, -⟩ := reached.ip_left rise _ _ _ is
  obtain ⟨p, runs⟩ := kept.allowed
  obtain ⟨_, _, -, -, -, icmp, -⟩ := control p runs
  rw [v4Protocol, byteAt_ipWire, tcp] at icmp
  cases icmp

/-- **A TCP packet that Link takes on bare IP is on IP's record**, among what came since. -/
theorem packet_taken (before : PublicReached p state mid) (after : PublicReached p state' final) (first : m.Follows part mid)
    (whole : m.Follows (part ++ rest) final) (bare : m.base.medium = .Ip)
    (rise : IpLayerTop.TimesRise (IpLayerTop.ipNativeRoutedRfc final.base.ipCfg [] [] [] publicInitialSix) final.ipLog)
    {frame : fictionet_interface_frames.Wire (Slice U8)} (took : .below frame ∈ PublicObservation.links rest)
    (four : octet frame.bytes.val 0 = 0x45) (tcp : octet frame.bytes.val 9 = 6) :
    ∃ cast, .input (.ipv4 (ipWire frame.bytes.val) cast) ∈
      (PublicObservation.ipSteps rest).flatMap (IpLayerTop.ipNativeRoutedBelow m.base.ipCfg) := by
  have base := whole.base.trans first.base.symm
  have linkLog := whole.linkLog
  have linkEvents := whole.linkEvents
  have ipLog := whole.ipLog
  have ipEvents := whole.ipEvents
  rw [PublicObservation.linkSteps_append, ← List.append_assoc, ← first.linkLog] at linkLog
  rw [PublicObservation.links_append, ← List.append_assoc, ← first.linkEvents] at linkEvents
  rw [PublicObservation.ipSteps_append, ← List.append_assoc, ← first.ipLog] at ipLog
  rw [PublicObservation.ips_append, ← List.append_assoc, ← first.ipEvents] at ipEvents
  have was := before.crossed.lower.lower
  have kept := after.crossed.lower.lower
  rw [base, linkLog, linkEvents] at kept
  rw [mid.base.linkRfc] at was kept
  obtain ⟨taken, -, gave, -⟩ := was.step kept
  -- Link hands the packet up.
  obtain ⟨_, read⟩ := input_read (rd := _root_.Link.Calls.linkReading) mid.linkEvents took
  rw [← taken] at read
  obtain ⟨octets, is⟩ : ∃ octets, frame.bytes.val = octets := ⟨_, rfl⟩
  change _root_.Link.Calls.Below.frame (frame.bytes.val.map _root_.Link.ofWire) ∈ _ at read
  rw [is] at read four
  cases octets with | nil => simp [octet] at four | cons version octets =>
  have up := LinkLayerForm.bare_ipv4_up kept.allowed (by rw [before.bareIp, first.base, bare])
    (first := _root_.Link.ofWire version) (by simp [octet] at four; simp [_root_.Link.ofWire, four]) read
  obtain ⟨told, there, reads⟩ := LinkMtu.forall₂_mem_left gave.flip up
  obtain ⟨packet, cast, rfl, same⟩ : ∃ packet cast, told = .record (.Packet (.Ipv4 packet cast)) ∧ packet.val =
      frame.bytes.val := by
    rcases told with ((packet | _ | _) | _) | _ | _
    case record.Packet.Ipv4 cast =>
      injection reads with inner
      injection inner with same
      exact ⟨packet, cast, rfl, List.map_injective_iff.mpr ofWire_injective
        (same.symm.trans (congrArg (List.map _root_.Link.ofWire) is.symm))⟩
    case record.Packet.Failure failure => cases failure; all_goals cases reads
    case answer answer => cases answer; all_goals cases reads
    all_goals cases reads
  -- It is what IP was given.
  have lower := after.crossed.lower.linked.up
  rw [linkEvents, ipEvents, ups_append, came_append, List.map_append, before.crossed.lower.linked.up] at lower
  rw [List.append_cancel_left lower] at there
  have given : .below (.Packet (.Ipv4 packet cast)) ∈ PublicObservation.ips rest := by
    have left := after.tcp_not_offered rise (cast := cast) (same ▸ tcp)
    rw [ipEvents] at left
    obtain ⟨t, inside, is⟩ := List.mem_map.mp there
    obtain ⟨e, among, is'⟩ := List.mem_filterMap.mp inside
    cases e <;> cases is' <;> cases is
    · exact among
    · exact (left (List.mem_append_right _ among)).elim
  have was := before.crossed.ip
  have kept := after.crossed.ip
  rw [base, ipLog, ipEvents] at kept
  obtain ⟨_, read⟩ := input_read (rd := RfcFormIpReading.ipReading) mid.ipEvents given
  rw [← (was.step kept).1, first.base] at read
  exact ⟨_, by rw [← same]; exact read⟩

/-- **The first frame that a call read** on bare IP, Link took after a part of the call without frames. -/
theorem first_taken {before after : p.State} {call : PublicCall p before after} {entries : List (PublicDeviceEntry p.D)}
    {calls : List (PublicDeviceCall p.D)} {g : Program} {step : Step} (ordered : call.Ordered m final (part ++ rest) entries calls)
    (there : PublicReached p after final) (bare : m.base.medium = .Ip)
    (limit : g.limit = before.ifaceState.stack.link.receive_limit) (ran : RunStepOf call step)
    (none_ : (arrivals (PublicObservation.links part)).length = 0) {frame : List U8} {more : List (List U8)}
    (read : step.read = frame :: more) (fits : frame.length ≤ g.limit.val) :
    ∃ took : fictionet_interface_frames.Wire (Slice U8), .below took ∈ PublicObservation.links rest ∧ took.bytes.val = frame := by
  have follows := ordered.valid.follows
  have among : .came frame ∈ framesPassed (PublicObservation.links (part ++ rest)) := by
    rw [show framesPassed (PublicObservation.links (part ++ rest)) = _ from run_frames ordered limit ran [], read]
    simp [fits]
  obtain ⟨e, inside, is⟩ := List.mem_filterMap.mp among
  have whole : e ∈ final.linkEvents := follows.linkEvents ▸ List.mem_append_right _ inside
  rw [PublicObservation.links_append] at inside
  cases e with
  | below took =>
    refine ⟨took, (List.mem_append.mp inside).resolve_left fun early => ?_, by simpa using is⟩
    exact (List.length_pos_of_mem (List.mem_filterMap.mpr ⟨_, early, rfl⟩ : took ∈ arrivals _)).ne' none_
  | offered => exact absurd whole (there.none_offered (follows.base ▸ bare))
  | down item => cases item <;> cases is
  | _ => cases is

end StackAccept
