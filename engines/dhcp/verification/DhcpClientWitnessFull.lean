import DhcpClientWitness

/-! # A full output queue: Busy and Blocked (brief witness run 8)

`engine enc smallClient` is the translated client with the spec's example
configuration but an output capacity of 6, the least `ClientConfig.Sound`
allows (RFC 2131 sections 4.1 and 4.4.5: room for an ordinary action's
outputs and the three reserved deadline outputs). `ClientOutputRoom`
then holds only with an empty queue, so one queued DHCPDISCOVER leaves no
room. From the client's start, through the Interface:

1. `command (boot none)`: INIT (`v1`);
2. `tick 1000`: the start timer, SELECTING with the DHCPDISCOVER queued
   (`v2`), no output room;
3. `command networkChanged`: Busy, the client unchanged (the spec's
   `busy`);
4. `receive` of the DHCPOFFER decoded from `offerPayload`: Blocked, the
   client unchanged (the spec's `fullReceive`; the translated
   `Client.step` returns `Blocked (Some m)` with the same message,
   `blocked_owner`);
5. `drain`: the DHCPDISCOVER (`v3`, empty queue);
6. `receive` of the same DHCPOFFER again: consumed, the offer chosen,
   REQUESTING with the DHCPREQUEST queued (`v4`).

Every state is reachable with its named view, each step through `advance`
with an `_only` inversion. -/

set_option maxRecDepth 4096

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

namespace DhcpClient

namespace Witness

open DhcpEngineSpec (ClientState ClientAction ClientObservation ClientTransition ClientPump
  ClientTimer ClientOperation)
open DhcpEngineSpec.Satisfiable (exampleClient exampleEntropy)

/-- The example configuration with an output capacity of 6. -/
def smallClient : DhcpEngineSpec.ClientConfig := { exampleClient with outputCapacity := 6 }

theorem smallClient_sound : smallClient.Sound := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    DhcpEngineSpec.Satisfiable.recommendedBackoff_sound,
    DhcpEngineSpec.Satisfiable.recommendedBackoff_recommended,
    by decide, ?_, ?_, by decide⟩
  · intro id h; cases h
  · intro p h; cases h

theorem smallClient_fits : smallClient.Fits := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, ?_, ?_⟩ <;>
    simp [smallClient, exampleClient, DhcpEngineSpec.Interface.ListFits,
      DhcpEngineSpec.Interface.DurationFits]

/-- The translated client with the capacities of `smallClient`. -/
noncomputable abbrev small (enc : Dhcp.Interface.Encoder) := engine enc smallClient

theorem small_supported (enc : Dhcp.Interface.Encoder) : (small enc).supports smallClient :=
  engine_supports smallClient_sound smallClient_fits

/-- After the boot. -/
def v1 : ClientState := DhcpEngineSpec.bootClient exampleEntropy {} none

/-- After the start timer: SELECTING, the DHCPDISCOVER queued. -/
def v2 : ClientState := DhcpEngineSpec.startClient smallClient exampleEntropy
  { v1 with now := v1.now + 1000 }

theorem small_pump {s t : ClientState} (hk : DhcpEngineSpec.timerKind smallClient s = none)
    (hp : ClientPump smallClient exampleEntropy s t) : t = s :=
  Settled.pump_eq (Or.inl hk) hp

theorem s0_quiet : DhcpEngineSpec.timerKind smallClient {} = none := by decide
theorem s0_room : DhcpEngineSpec.ClientOutputRoom smallClient {} := by decide
theorem v1_quiet : DhcpEngineSpec.timerKind smallClient v1 = none := by decide
theorem v1_due : DhcpEngineSpec.timerKind smallClient { v1 with now := v1.now + 1000 } =
    some .start := by decide
theorem v1_room : DhcpEngineSpec.ClientOutputRoom smallClient { v1 with now := v1.now + 1000 } := by
  decide
theorem v2_quiet : DhcpEngineSpec.timerKind smallClient v2 = none := by decide
theorem v2_full : ¬ DhcpEngineSpec.ClientOutputRoom smallClient v2 := by decide
theorem v2_noroom : ¬ DhcpEngineSpec.ClientRoom smallClient v2 := fun h => v2_full h.1
theorem v2_state : v2.phase = .selecting ∧ ∃ d, v2.outputs = [.send d] ∧
    d.message.msgType = .discover := ⟨by decide, _, rfl, by decide⟩

theorem small_boot_enabled : ClientTransition smallClient exampleEntropy {}
    (.command (.boot none)) .consumed v1 :=
  .step (.boot (.done _ s0_quiet) rfl s0_room) (.done _ v1_quiet)

theorem small_boot_only {o : ClientObservation} {t : ClientState}
    (h : ClientTransition smallClient exampleEntropy {} (.command (.boot none)) o t) :
    o = .consumed ∧ t = v1 := by
  obtain ⟨op, hp⟩ := h
  cases op with
  | boot hp0 _ _ =>
    rw [small_pump s0_quiet hp0] at hp
    exact ⟨rfl, small_pump v1_quiet hp⟩
  | busy hp0 hnr =>
    rw [small_pump s0_quiet hp0] at hnr
    exact absurd s0_room hnr

theorem small_tick_enabled : ClientTransition smallClient exampleEntropy v1 (.tick 1000)
    .consumed v2 :=
  .step (.tick (.current (.step (.start _ v1_due v1_room) (.done _ v2_quiet)))) (.done _ v2_quiet)

theorem small_tick_only {o : ClientObservation} {t : ClientState}
    (h : ClientTransition smallClient exampleEntropy v1 (.tick 1000) o t) :
    o = .consumed ∧ t = v2 := by
  obtain ⟨op, hp⟩ := h
  cases op with
  | tick hadv =>
    obtain ⟨hp0⟩ := hadv
    cases hp0 with
    | done _ hk => rw [v1_due] at hk; cases hk
    | full _ hnr => exact absurd v1_room hnr
    | step ht hp' =>
      rw [(DhcpEngineSpec.Satisfiable.timer_start v1_due v1_room).1 ht] at hp'
      rw [small_pump v2_quiet hp'] at hp
      exact ⟨rfl, small_pump v2_quiet hp⟩

theorem busy_enabled : ClientTransition smallClient exampleEntropy v2
    (.command .networkChanged) .busy v2 :=
  .step (.busy (.done _ v2_quiet) v2_full) (.done _ v2_quiet)

theorem busy_only {o : ClientObservation} {t : ClientState}
    (h : ClientTransition smallClient exampleEntropy v2 (.command .networkChanged) o t) :
    o = .busy ∧ t = v2 := by
  obtain ⟨op, hp⟩ := h
  cases op with
  | changed hp0 hroom =>
    rw [small_pump v2_quiet hp0] at hroom
    exact absurd hroom v2_full
  | busy hp0 _ =>
    obtain rfl := small_pump v2_quiet hp0
    exact ⟨rfl, small_pump v2_quiet hp⟩

theorem blocked_enabled : ClientTransition smallClient exampleEntropy v2
    (.receive offerMessage) .blocked v2 :=
  .step (.fullReceive (.done _ v2_quiet) v2_noroom) (.done _ v2_quiet)

theorem blocked_only {o : ClientObservation} {t : ClientState}
    (h : ClientTransition smallClient exampleEntropy v2 (.receive offerMessage) o t) :
    o = .blocked ∧ t = v2 := by
  obtain ⟨op, hp⟩ := h
  cases op with
  | receive hp0 hroom _ =>
    rw [small_pump v2_quiet hp0] at hroom
    exact absurd hroom v2_noroom
  | fullReceive hp0 _ =>
    obtain rfl := small_pump v2_quiet hp0
    exact ⟨rfl, small_pump v2_quiet hp⟩

/-! ## The retry: drain, then the handed-back DHCPOFFER again -/

/-- After the DHCPDISCOVER is drained: SELECTING, empty queue. -/
def v3 : ClientState := { v2 with outputs := [] }

/-- After the DHCPOFFER is collected. -/
def v4' : ClientState := DhcpEngineSpec.collectOffer smallClient v3 offerMessage

/-- After the choose timer: REQUESTING, the DHCPREQUEST queued. -/
def v4 : ClientState := DhcpEngineSpec.chooseOffer smallClient exampleEntropy v4' offerMessage

theorem v3_quiet : DhcpEngineSpec.timerKind smallClient v3 = none := by decide
theorem v3_room : DhcpEngineSpec.ClientRoom smallClient v3 := by decide
theorem v4'_due : DhcpEngineSpec.timerKind smallClient v4' = some .choose := by decide
theorem v4'_room : DhcpEngineSpec.ClientOutputRoom smallClient v4' := by decide
theorem v4_quiet : DhcpEngineSpec.timerKind smallClient v4 = none := by decide
theorem v4_state : v4.phase = .requesting ∧ v4.chosen = some offerMessage ∧
    ∃ d, v4.outputs = [.send d] ∧ d.message.msgType = .request :=
  ⟨by decide, by decide, _, rfl, by decide⟩

/-- The choose timer, with the one collected offer, is the only timer due. -/
theorem small_choose_only {t : ClientState}
    (h : ClientTimer smallClient exampleEntropy v4' t) : t = v4 := by
  have hk := v4'_due
  have hl : v4'.offers = [offerMessage] := by decide
  have hacc : DhcpEngineSpec.acceptableOffer smallClient offerMessage = true := by decide
  cases h with
  | choose o _ ho _ _ _ =>
    rw [hl, List.mem_singleton] at ho
    rw [ho]
    rfl
  | rejectOffers _ hall _ =>
    have := hall offerMessage (by rw [hl]; exact List.mem_singleton_self _)
    rw [hacc] at this
    cases this
  | _ => simp_all

theorem retry_enabled : ClientTransition smallClient exampleEntropy v3
    (.receive offerMessage) .consumed v4 :=
  .step (.receive (.done _ v3_quiet) v3_room (.offer _ _ (by decide) (by decide)))
    (.step (.choose _ offerMessage v4'_due (by decide) (by decide) (by decide) v4'_room)
      (.done _ v4_quiet))

theorem retry_only {o : ClientObservation} {t : ClientState}
    (h : ClientTransition smallClient exampleEntropy v3 (.receive offerMessage) o t) :
    o = .consumed ∧ t = v4 := by
  obtain ⟨op, hp⟩ := h
  cases op with
  | receive hp0 _ hin =>
    rw [small_pump v3_quiet hp0] at hin
    have hsel : v3.phase = .selecting := by decide
    have hact : DhcpEngineSpec.actionable smallClient v3 offerMessage = true := by decide
    cases hin with
    | discard ha => rw [hact] at ha; cases ha
    | offer =>
      refine ⟨rfl, ?_⟩
      have hk := v4'_due
      cases hp with
      | done _ hk' =>
        rw [show DhcpEngineSpec.collectOffer smallClient v3 offerMessage = v4' from rfl,
          hk] at hk'
        cases hk'
      | full _ hnr => exact absurd v4'_room hnr
      | step ht hp' =>
        rw [small_choose_only ht] at hp'
        exact small_pump v4_quiet hp'
    | inform _ hph => rw [hsel] at hph; cases hph
    | nak _ hph => exact absurd hsel hph
    | ack _ _ hph => exact absurd hsel hph
  | fullReceive hp0 hnr =>
    rw [small_pump v3_quiet hp0] at hnr
    exact absurd v3_room hnr

/-- The Rust call behind a `blocked` receive: the Rust action is
`Action::Receive` of a message, and the translated `Client.step` hands
that same message back (`Blocked (Some m)`, the caller owns it again). -/
theorem blocked_owner {OFFERS OUT : Usize} {c : DhcpEngineSpec.ClientConfig}
    (hs : Supports OFFERS OUT c) {r : DhcpEngineSpec.Entropy}
    {s s' : Client (Slice U8) OFFERS OUT} {a : ClientState} {acts : List ClientAction}
    {os : List ClientObservation} (hr : Reached Examples.readSlice c r s a acts os)
    {m : DhcpEngineSpec.Message}
    (he : rustStep OFFERS OUT r (some s) (.receive m) = (some .blocked, some s')) :
    ∃ mr, rustAction OFFERS OUT s (.receive m) = some (.Receive mr) ∧
      Examples.readSlice mr = m ∧
      Client.step Examples.sliceRef Examples.sliceClone (specEntropy r) s () (.Receive mr) =
        ok (.Blocked (some mr), s') := by
  cases hra : rustAction OFFERS OUT s (.receive m) with
  | none => simp [rustStep, hra] at he
  | some y =>
    obtain ⟨hy, hyd⟩ := rustAction_some hra
    obtain ⟨o, s'', hcall, hback, -, -⟩ := step_spec (inst := Examples.sliceRef)
      (cl := Examples.sliceClone) Examples.slice_bytes Examples.slice_faithful
      (specEntropy_rel r) hs.1 hr.related hr.inv hr.settled y hyd
    simp only [rustStep, hra, valueOf_ok hcall, Prod.mk.injEq, Option.some.injEq] at he
    obtain ⟨hob, rfl⟩ := he
    cases y with
    | Receive mr =>
      simp only [act, DhcpEngineSpec.ClientAction.receive.injEq] at hy
      cases o with
      | Blocked back =>
        rw [hback mr rfl back rfl] at hcall
        exact ⟨mr, rfl, hy, hcall⟩
      | _ => simp [obs] at hob
    | _ => simp [act] at hy

/-- Witness run 8, a full output queue: from the start of the client with
output capacity 6, the boot and the start timer leave the DHCPDISCOVER
queued and no output room. A command is then Busy and a received DHCPOFFER
(decoded from its payload) is Blocked, each with the client standing for
the same state; both are spec transitions (`busy`, `fullReceive`). The
Rust call behind the Blocked observation hands the same message back
(`Blocked (Some m)`). Then the drain returns the DHCPDISCOVER, and the
handed-back DHCPOFFER, received again, is consumed: the offer is chosen
and the client is REQUESTING with its DHCPREQUEST queued. -/
theorem full_queue (enc : Dhcp.Interface.Encoder) :
    ∃ s1 s2 s3 s4 s5 s6 mr d,
      (small enc).step exampleEntropy (small enc).start (.command (.boot none)) =
        (some .consumed, some s1) ∧
      (small enc).view (some s1) = v1 ∧
      (small enc).step exampleEntropy (some s1) (.tick 1000) = (some .consumed, some s2) ∧
      (small enc).Reachable smallClient exampleEntropy (some s2) ∧
      (small enc).view (some s2) = v2 ∧ v2.phase = .selecting ∧
      ¬ DhcpEngineSpec.ClientOutputRoom smallClient v2 ∧
      (small enc).step exampleEntropy (some s2) (.command .networkChanged) =
        (some .busy, some s3) ∧
      (small enc).Reachable smallClient exampleEntropy (some s3) ∧
      (small enc).view (some s3) = v2 ∧
      (small enc).receive offerPayload = some offerMessage ∧
      (small enc).step exampleEntropy (some s3) (.receive offerMessage) =
        (some .blocked, some s4) ∧
      (small enc).Reachable smallClient exampleEntropy (some s4) ∧
      (small enc).view (some s4) = v2 ∧
      rustAction _ _ s3 (.receive offerMessage) = some (.Receive mr) ∧
      Examples.readSlice mr = offerMessage ∧
      Client.step Examples.sliceRef Examples.sliceClone (specEntropy exampleEntropy) s3 ()
        (.Receive mr) = ok (.Blocked (some mr), s4) ∧
      (small enc).step exampleEntropy (some s4) .drain =
        (some (.output (some (.send d))), some s5) ∧
      d.message.msgType = .discover ∧
      (small enc).Reachable smallClient exampleEntropy (some s5) ∧
      (small enc).view (some s5) = v3 ∧
      (small enc).step exampleEntropy (some s5) (.receive offerMessage) =
        (some .consumed, some s6) ∧
      (small enc).Reachable smallClient exampleEntropy (some s6) ∧
      (small enc).view (some s6) = v4 ∧ v4.phase = .requesting ∧
      v4.chosen = some offerMessage := by
  have hs := small_supported enc
  have h0 := DhcpEngineSpec.Interface.Client.Reachable.start (impl := small enc)
    (c := smallClient) (r := exampleEntropy)
  obtain ⟨s0, acts0, os0, hst0, hr0⟩ := reachable_reached enc hs h0
  have hv0 : viewOf _ _ smallClient (some s0) = ({} : ClientState) := by
    have := rust_start (OFFERS := usizeOf smallClient.offerCapacity)
      (OUT := usizeOf smallClient.outputCapacity) (c := smallClient) enc
    rw [← this]
    exact congrArg _ hst0.symm
  rw [hv0] at hr0
  rw [hst0] at h0
  obtain ⟨o1, s1, he1, ht1, hr1, hreach1⟩ := advance hs hr0 h0 (x := .command (.boot none))
    (within_of (by decide)) trivial ⟨_, _, small_boot_enabled⟩
  obtain ⟨rfl, hv1⟩ := small_boot_only ht1
  rw [hv1] at hr1
  obtain ⟨o2, s2, he2, ht2, hr2, hreach2⟩ := advance hs hr1 hreach1 (x := .tick 1000)
    (within_of (by decide)) trivial ⟨_, _, small_tick_enabled⟩
  obtain ⟨rfl, hv2⟩ := small_tick_only ht2
  rw [hv2] at hr2
  obtain ⟨o3, s3, he3, ht3, hr3, hreach3⟩ := advance hs hr2 hreach2
    (x := .command .networkChanged) (within_of (by decide)) trivial ⟨_, _, busy_enabled⟩
  obtain ⟨rfl, hv3⟩ := busy_only ht3
  rw [hv3] at hr3
  obtain ⟨hconf, hwire⟩ := offer_conforms
  have hfit : (ClientAction.receive offerMessage).Fits smallClient :=
    ⟨offerPayload, offerWire, DhcpEngineSpec.Interface.Deliverable.of_conforms hconf, hwire⟩
  obtain ⟨o4, s4, he4, ht4, hr4, hreach4⟩ := advance hs hr3 hreach3 (x := .receive offerMessage)
    (within_of (by decide)) hfit ⟨_, _, blocked_enabled⟩
  obtain ⟨rfl, hv4⟩ := blocked_only ht4
  rw [hv4] at hr4
  obtain ⟨mr, hra, hmr, hcall⟩ := blocked_owner hs hr3 he4
  have hrecv : (small enc).receive offerPayload = some offerMessage := by
    obtain ⟨rd, hrd, -, -⟩ := id hconf
    exact receive_conforming _ _ _ (fits_usize (decode_length hrd).2) hconf hwire
  obtain ⟨d, hd, hdk⟩ := v2_state.2
  have hd5 := drain_gen (c := smallClient) (r := exampleEntropy) hd v3_quiet
  obtain ⟨o5, s5, he5, ht5, hr5, hreach5⟩ := advance hs hr4 hreach4 (x := .drain)
    (within_of (by decide)) trivial ⟨_, _, hd5.1⟩
  obtain ⟨rfl, hv5⟩ := hd5.2 _ _ ht5
  rw [hv5] at hr5
  obtain ⟨o6, s6, he6, ht6, -, hreach6⟩ := advance hs hr5 hreach5 (x := .receive offerMessage)
    (within_of (by decide)) hfit ⟨_, _, retry_enabled⟩
  obtain ⟨rfl, hv6⟩ := retry_only ht6
  rw [hst0]
  exact ⟨s1, s2, s3, s4, s5, s6, mr, d, he1, hv1, he2, hreach2, hv2, v2_state.1, v2_full, he3,
    hreach3, hv3, hrecv, he4, hreach4, hv4, hra, hmr, hcall, he5, hdk, hreach5, hv5, he6,
    hreach6, hv6, v4_state.1, v4_state.2.1⟩

end Witness

end DhcpClient

#print axioms DhcpClient.Witness.full_queue
#print axioms DhcpClient.Witness.blocked_owner
