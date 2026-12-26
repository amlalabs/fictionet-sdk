import LinkLayer.Effect.HeaderFrame
import RfcFormLinkWorth.Runs
import LinkLayer.Lemmas.NoHangs.SilentArp
import LinkLayer.Lemmas.Progress.OwnTold
import LinkLayer.Top.Form.Agree
import LinkLayer.Top.Mtu.Ipv6Up
import LinkLayer.Top.Form.Rule

/-! # Link hands a packet up only after a frame came

What Link holds back for IP (`owedUp`) are reports, parameters and failed next hops, never a packet: no event
adds one. So a packet goes up in the event that takes its frame. -/

open Machines Machines.Calls Aeneas.Std
open Machines.Rfc (Runs)
open LinkLayerState (ArpEntryHasRow ArpRequestsRecorded)

set_option autoImplicit false

namespace LinkLayerForm

open _root_.Link.Calls

/-- No packet waits for IP. -/
def NoPacketOwed (n : NdState) : Prop := ∀ x, Up.ip x ∉ n.owedUp

variable {c : Config}

/-- No event has a packet wait for IP. -/
theorem step_no_packet_owed {q q' : State} {e : Ev} (step : Step c q e q') (none_ : NoPacketOwed q.nd) :
    NoPacketOwed q'.nd := by
  intro x here
  have owed : Up.ip x ∈ q.nd.owedUp ∨ LinkLayerProgress.Notice q'.nd (.ip x) := by
    by_cases request : ∃ t rq own reports, e = .request t rq own reports
    · obtain ⟨_, _, _, _, rfl⟩ := request
      exact LinkLayerProgress.request_owed step _ here
    · exact (LinkLayerProgress.tells_of_step step fun t rq own reports is => request ⟨t, rq, own, reports, is⟩).owed _ here
  exact owed.elim (none_ x) id

/-- A packet goes up in the event that takes its frame. -/
theorem packet_up_takes_frame {q q' : State} {e : Ev} (step : Step c q e q') (none_ : NoPacketOwed q.nd)
    {x} (up : Up.ip x ∈ (rfc c).up e) : ∃ frame, .frame frame ∈ (rfc c).below e := by
  cases e with
  | station se => cases se <;> simp_all [rfc, Rfc.ofSteps]
  | up u selected =>
    obtain ⟨_, _, owed, -⟩ := step
    obtain rfl := List.mem_singleton.mp up
    exact (none_ x (by simp [owed])).elim
  | _ => simp_all [rfc, Rfc.ofSteps]

private theorem runs_no_packet_owed {log : List LinkConfigEv} {cs : LinkConfigState}
    (run : Machines.Rfc.Runs (fun x => x = linkConfigInit c) (LinkConfigStep c) log cs) : NoPacketOwed cs.state.nd := by
  induction run with
  | nil start => subst start; exact fun _ here => nomatch here
  | @snoc _ _ _ e _ step ih =>
    cases e with
    | normal _ | directAddress4 _ | directRequest6 _ _ _ _ => exact step_no_packet_owed step.1 ih
    | directSetIpv4Broadcasts _ | directSetAddress _ => rw [step]; exact ih
    | directLearn4 _ _ _ => rw [step.2]; exact ih

private theorem frame_came {b : _root_.Link.Bytes} {crossed : LinkMtu.Crossed} : ∀ {done},
    .frame b ∈ tookBelow linkReading done crossed → ∃ w, .below w ∈ crossed := by
  induction crossed with
  | nil => intro _ took; cases took
  | cons e _ ih =>
    intro done took
    rcases List.mem_append.mp took with first | later
    · cases e with
      | below w => exact ⟨w, List.mem_cons_self⟩
      | _ => simp [linkReading] at first
    · obtain ⟨w, inside⟩ := ih later
      exact ⟨w, List.mem_cons_of_mem _ inside⟩

/-- Choose the actual prefix of the returned run and retain the earlier ARP
requests and the origin of each table entry when the suffix takes no ARP frame. -/
private theorem linkConfigRuns_arp_without_receive
    {earlier later : List LinkConfigEv} {out : LinkConfigState}
    (returned : Runs (· = linkConfigInit c) (LinkConfigStep c) (earlier ++ later) out)
    (normal : ∀ ev ∈ later, ∃ ordinary, ev = .normal ordinary)
    (noArp : ∀ raw frame at_ checks packet, .normal (.station (.arp raw frame at_ checks packet)) ∉ later) :
    ∃ prior, Runs (· = linkConfigInit c) (LinkConfigStep c) earlier prior ∧
      out.state.arp.table.Sublist prior.state.arp.table ∧ prior.state.arp.asked ⊆ out.state.arp.asked := by
  induction later using List.reverseRecOn generalizing out with
  | nil =>
    simp only [List.append_nil] at returned
    exact ⟨out, returned, .refl _, fun _ member => member⟩
  | append_singleton prefix_ event ih =>
    obtain ⟨ordinary, rfl⟩ := normal event (List.mem_append_right _ (List.mem_singleton_self _))
    rw [← List.append_assoc] at returned
    obtain ⟨middle, ran, step⟩ := _root_.Link.Calls.Logs.runs_last returned
    obtain ⟨prior, before, table, requests⟩ := ih ran
      (fun e member => normal e (List.mem_append_left _ member))
      (fun raw frame at_ checks packet member => noArp raw frame at_ checks packet (List.mem_append_left _ member))
    obtain ⟨nextTable, nextRequests⟩ := LinkNoHangs.step_arp_record_without_receive
      (c := effectiveConfig c middle) (e := ordinary)
      (fun raw frame at_ checks packet eq => noArp raw frame at_ checks packet
        (List.mem_append_right _ (List.mem_singleton.mpr (congrArg LinkConfigEv.normal eq.symm)))) step.1
    exact ⟨prior, before, nextTable.trans table, fun _ member => nextRequests (requests member)⟩

/-- The exact returned record of a call that took no frame has no new ARP pair
and keeps every earlier request. The caller supplies the unchanged native rows
or their verified transfer across the operation it ran. -/
theorem arp_record_of_no_frame {earlier later : List LinkConfigEv} {crossed tail : LinkMtu.Crossed}
    {before after : LinkLayerState.ArrayLink}
    (kept : Kept (linkConfigRfc c) linkReading earlier crossed)
    (returned : Kept (linkConfigRfc c) linkReading (earlier ++ later) (crossed ++ tail))
    (normal : ∀ ev ∈ later, ∃ ordinary, ev = .normal ordinary)
    (noFrame : ∀ w, .below w ∉ tail)
    (pairs : ∀ prior out, Runs (· = linkConfigInit c) (LinkConfigStep c) earlier prior →
      Runs (· = linkConfigInit c) (LinkConfigStep c) (earlier ++ later) out →
      ∀ entry ∈ out.state.arp.table, entry ∈ prior.state.arp.table →
        ArpEntryHasRow before entry → ArpEntryHasRow after entry)
    (requests : ∀ prior out, Runs (· = linkConfigInit c) (LinkConfigStep c) earlier prior →
      Runs (· = linkConfigInit c) (LinkConfigStep c) (earlier ++ later) out →
      prior.state.arp.asked ⊆ out.state.arp.asked →
      ArpRequestsRecorded before prior.state → ArpRequestsRecorded after out.state)
    (record : LinkArpRecord c before earlier) : LinkArpRecord c after (earlier ++ later) := by
  obtain ⟨out, ran⟩ := returned.allowed
  have noArp raw frame at_ checks packet
      (member : .normal (.station (.arp raw frame at_ checks packet)) ∈ later) : False := by
    have took : .frame raw ∈ tookBelow linkReading crossed tail := by
      rw [← (kept.step returned).1]
      exact List.mem_flatMap_of_mem member (List.mem_cons_self ..)
    obtain ⟨w, seen⟩ := frame_came took
    exact noFrame w seen
  obtain ⟨prior, earlierRun, table, asked⟩ := linkConfigRuns_arp_without_receive ran normal noArp
  exact ⟨⟨out, ran, fun entry member => pairs prior out earlierRun ran entry member (table.subset member)
      (record.1.read earlierRun entry (table.subset member))⟩,
    ⟨out, ran, requests prior out earlierRun ran asked (record.2.read earlierRun)⟩⟩

/-- Every still-unanswered attempt appears in the request record of the same log. -/
theorem linkConfigRuns_arp_unanswered_in_asked {log : List LinkConfigEv} {out : LinkConfigState}
    (ran : Runs (· = linkConfigInit c) (LinkConfigStep c) log out) :
    out.state.arp.unanswered ⊆ out.state.arp.asked := by
  induction ran with
  | nil same => subst same; exact fun _ member => (List.not_mem_nil member).elim
  | @snoc _ _ _ event _ step prior =>
    cases event with
    | normal _ | directAddress4 _ | directRequest6 _ _ _ _ =>
      exact LinkNoHangs.step_arp_unanswered_in_asked prior step.1
    | directSetAddress _ => rw [step]; exact prior
    | directSetIpv4Broadcasts _ =>
      rw [step]
      exact fun _ member => prior (List.mem_filter.mp member).1
    | directLearn4 _ _ _ =>
      rw [step.2]
      exact fun _ member => prior (List.mem_filter.mp member).1

/-- A native pending row's latest positive attempt is recorded with its address and time. -/
theorem arp_record_of_pending_attempt {link : LinkLayerState.ArrayLink} {out : LinkConfigState}
    {physical : _root_.Link.Calls.State} {cfg : _root_.Link.Calls.Config}
    {log : List LinkConfigEv} {row : fictionet_layer_link.Neighbour} {at_ : U64}
    (ran : Runs (· = linkConfigInit c) (LinkConfigStep c) log out)
    (inv : LinkLayerState.StateInv cfg link physical) (sameArp : physical.arp = out.state.arp)
    (member : row ∈ link.neighbours.val) (pending : LinkEffect.isPending row.kept)
    (sent : 0 < row.sent.val) (stamp : row.asked = .At at_) :
    (LinkLayerState.bytes4 row.address, at_.val) ∈ out.state.arp.asked := by
  obtain ⟨last, attempt⟩ := ((inv.nb_arp_attempts row member pending).2 sent).2
  obtain rfl := fictionet_layer_link.When.At.inj (stamp.symm.trans attempt.asked)
  exact linkConfigRuns_arp_unanswered_in_asked ran (sameArp ▸ attempt.on_record)

/-- The ARP record reads just the native rows and the clock at which they are read. -/
theorem LinkArpRecord.of_rows {before after : LinkLayerState.ArrayLink} {log : List LinkConfigEv}
    (record : LinkArpRecord c before log) (rows : after.neighbours = before.neighbours)
    (clock : after.now = before.now) : LinkArpRecord c after log := by
  obtain ⟨⟨old, ran, held⟩, ⟨observed, seen, requests⟩⟩ := record
  exact ⟨⟨old, ran, fun entry member => by simpa only [ArpEntryHasRow, rows, clock] using held entry member⟩,
    ⟨observed, seen, requests.same (congrArg (·.val) rows)⟩⟩

/-- A station change rewrites queued replies but keeps the table and all recorded request times. -/
theorem LinkArpRecord.set_station {before after : LinkLayerState.ArrayLink} {log : List LinkConfigEv}
    (record : LinkArpRecord c before log) (address : LinkStationAddress)
    (rows : after.neighbours = before.neighbours) (clock : after.now = before.now) :
    LinkArpRecord c after (log ++ [.directSetAddress address]) := by
  obtain ⟨⟨old, ran, held⟩, ⟨observed, seen, requests⟩⟩ := record.of_rows rows clock
  exact ⟨⟨{ old with address, state := readdressed address.hw old.state }, .snoc ran rfl, held⟩,
    ⟨{ observed with address, state := readdressed address.hw observed.state }, .snoc seen rfl, requests⟩⟩

theorem linkConfig_latest_set_station {log : List LinkConfigEv} (address : LinkStationAddress) :
    (linkConfigRfc c).latest (log ++ [.directSetAddress address]) = (linkConfigRfc c).latest log := by
  rw [latest_append]
  change max ((linkConfigRfc c).latest log) 0 = _
  exact Nat.max_zero _

/-- A send header reads Link's rows and writes only the lookup hint.
Both ARP facts stay on the actual lookup's returned log. -/
theorem header_arp_record {s out : LinkLayerState.ArrayLink}
    {request : fictionet_interface_packets.Frame U32} {answer}
    {earlier later : List LinkConfigEv} {crossed tail : LinkMtu.Crossed}
    (native : LinkLayerState.linkLayer.header s request = .ok (answer, out))
    (prior : Kept (linkConfigRfc c) linkReading earlier crossed)
    (returned : Kept (linkConfigRfc c) linkReading (earlier ++ later) (crossed ++ tail))
    (normal : ∀ ev ∈ later, ∃ ordinary, ev = .normal ordinary)
    (noFrame : ∀ frame, .below frame ∉ tail)
    (record : LinkArpRecord c s earlier) : LinkArpRecord c out (earlier ++ later) := by
  have physical := LinkEffect.header_frame LinkLayerState.Mem native
  refine arp_record_of_no_frame prior returned normal noFrame ?_ ?_ record
  · intro _ _ _ _ entry _ _ held
    rw [physical]
    exact held
  · intro _ _ _ _ asked known row member at_ stamp
    rw [physical] at member
    exact asked (known row member at_ stamp)

/-- Link handed a packet up, so a frame came. -/
theorem packet_up_frame_came {log : List LinkConfigEv} {crossed : LinkMtu.Crossed}
    (kept : Kept (linkConfigRfc c) linkReading log crossed) {packet}
    (up : .up (.record (.Packet packet)) ∈ crossed) : ∃ w, .below w ∈ crossed := by
  obtain ⟨_, run⟩ := kept.allowed
  obtain ⟨_, made, is⟩ := LinkMtu.forall₂_mem_left kept.up (List.mem_filterMap.mpr ⟨_, up, rfl⟩)
  cases is
  obtain ⟨e, inside, made⟩ := List.mem_flatMap.mp made
  obtain ⟨_, _, _, before, step⟩ := LinkMtu.runs_mem run inside
  cases e with
  | normal e =>
    have made : ∃ x, Up.ip x ∈ (rfc c).up e := by cases packet <;> exact ⟨_, made⟩
    obtain ⟨b, came⟩ := packet_up_takes_frame step.1 (runs_no_packet_owed before) made.choose_spec
    exact frame_came (kept.below ▸ List.mem_flatMap.mpr ⟨_, inside, came⟩)
  | _ => cases made

#print axioms arp_record_of_no_frame
#print axioms arp_record_of_pending_attempt
#print axioms packet_up_frame_came

end LinkLayerForm
