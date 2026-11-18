import DhcpClientObligations
import DhcpEngineSpec.ClientUniversal

/-! # A witness run of the top theorem's implementation

`engine enc exampleClient` (the translated client with the spec's example
configuration and its 64/64 capacities), with the spec's example entropy
(every word 0x12345678, every bounded draw 0), driven through the
Interface from its start:

1. `command (boot none)`: INIT, the start timer not yet due (`w1`);
2. `tick 1000`: the start timer fires, SELECTING with the DHCPDISCOVER
   queued (`w2`);
3. `drain`: the observation is the DHCPDISCOVER (`.output (some (.send x))`
   with `x` a DHCPDISCOVER), and the queue is empty (`w3`);
4. `receive` of the DHCPOFFER the adapter decodes from `offerPayload`
   (concrete bytes; `offer_conforms`): consumed, and with a collection
   window of 0 the choose timer runs in the same step, so the client is
   REQUESTING with the DHCPREQUEST queued (`w4`).

Every state is `Reachable` (each step admitted and enabled), and its view
is the named spec state. Each step goes through `step_taken`, so the
Rust call is the spec transition. That is `discover_offer`; the runs go on:

* `lease_bound` (brief run 1): drain the DHCPREQUEST, receive the DHCPACK
  from its payload, drain the address check, probe Clear, drain the
  notice and the ARP announcement: BOUND with the lease;
* `release_after_bound` (brief run 7): release, the address kept while
  the DHCPRELEASE is queued, then both drains; the translated
  `Client.addresses` and `release_ahead` at both ends;
* `renew_refused` (brief run 8, one refusal): RenewEarly while STOPPED is
  admitted but has no spec transition: the translated `Client.step` on
  `Command::RenewEarly` answers `Refused`, the Interface step is `none`,
  and the client is unchanged (`step_refused`). -/

set_option maxRecDepth 4096

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

namespace DhcpClient

namespace Witness

open DhcpEngineSpec (ClientState ClientAction ClientObservation ClientTransition ClientPump
  ClientTimer ClientOperation)
open DhcpEngineSpec.Satisfiable (exampleClient exampleEntropy ethernetPayload)

/-! ## The spec states -/

/-- After the boot. -/
def w1 : ClientState := DhcpEngineSpec.bootClient exampleEntropy {} none

/-- After the start timer at 1000 ms: SELECTING, the DHCPDISCOVER queued. -/
def w2 : ClientState := DhcpEngineSpec.startClient exampleClient exampleEntropy
  { w1 with now := w1.now + 1000 }

/-- After the drain. -/
def w3 : ClientState := { w2 with outputs := [] }

/-- The server's DHCPOFFER on the wire: 'op' BOOTREPLY, xid 0x12345678,
chaddr 02:00:00:00:00:01, yiaddr 192.0.2.10, message type 2, server
identifier 192.0.2.1, lease time 3600 s. -/
def offerPayload : Dhcp.Bytes :=
  ethernetPayload 2 false [192, 0, 2, 10] [53, 1, 2, 54, 4, 192, 0, 2, 1, 51, 4, 0, 0, 14, 16, 255]

def offerWire : Dhcp.Message :=
  ((Dhcp.decode offerPayload).toOption.getD ⟨Dhcp.Examples.discoverMessage, [], []⟩).msg

/-- The DHCPOFFER as the engine reads it. -/
def offerMessage : DhcpEngineSpec.Message where
  msgType := .offer
  htype := 1
  hwAddr := [2, 0, 0, 0, 0, 1]
  xid := 0x12345678
  yiaddr := 0xc000020a
  serverId := some 0xc0000201
  leaseTime := some (.seconds 3600)

/-- After the OFFER is collected. -/
def w4' : ClientState := DhcpEngineSpec.collectOffer exampleClient w3 offerMessage

/-- After the choose timer: REQUESTING, the DHCPREQUEST queued. -/
def w4 : ClientState := DhcpEngineSpec.chooseOffer exampleClient exampleEntropy w4' offerMessage

theorem offer_conforms :
    Dhcp.Conforms offerPayload offerWire ∧
    DhcpEngineSpec.Interface.ofWire offerWire = some offerMessage := by
  refine ⟨⟨(Dhcp.decode offerPayload).toOption.getD ⟨Dhcp.Examples.discoverMessage, [], []⟩,
    ?_, rfl, ?_⟩, ?_⟩
  · with_unfolding_all rfl
  · decide +kernel
  · decide +kernel

/-! ## Facts about the spec states -/

theorem w1_quiet : DhcpEngineSpec.timerKind exampleClient w1 = none := by decide
theorem w1_due : DhcpEngineSpec.timerKind exampleClient { w1 with now := w1.now + 1000 } = some .start := by
  decide
theorem w2_quiet : DhcpEngineSpec.timerKind exampleClient w2 = none := by decide
theorem w3_quiet : DhcpEngineSpec.timerKind exampleClient w3 = none := by decide
theorem w4'_due : DhcpEngineSpec.timerKind exampleClient w4' = some .choose := by decide
theorem w4_quiet : DhcpEngineSpec.timerKind exampleClient w4 = none := by decide
theorem w2_outputs : ∃ d, w2.outputs = [.send d] ∧ d.message.msgType = .discover :=
  ⟨_, rfl, by decide⟩
theorem w4_phase : w4.phase = .requesting := by decide
theorem w4_outputs : ∃ d, w4.outputs = [.send d] ∧ d.message.msgType = .request :=
  ⟨_, rfl, by decide⟩

theorem start_room : DhcpEngineSpec.ClientOutputRoom exampleClient {} := by decide
theorem w1_room : DhcpEngineSpec.ClientOutputRoom exampleClient
    { w1 with now := w1.now + 1000 } := by decide
theorem w3_room : DhcpEngineSpec.ClientRoom exampleClient w3 := by decide
theorem w4'_room : DhcpEngineSpec.ClientOutputRoom exampleClient w4' := by decide

/-! ## Each step: the transition exists, and it is the only one -/

/-- A pump from a quiet state stays. -/
theorem pump_quiet {s t : ClientState} (hk : DhcpEngineSpec.timerKind exampleClient s = none)
    (hp : ClientPump exampleClient exampleEntropy s t) : t = s :=
  Settled.pump_eq (Or.inl hk) hp

theorem boot_enabled : ClientTransition exampleClient exampleEntropy {}
    (.command (.boot none)) .consumed w1 :=
  .step (.boot (.done _ (settled_start exampleClient |>.elim id (fun h => absurd start_room h.1)))
    rfl start_room) (.done _ w1_quiet)

theorem boot_only {o : ClientObservation} {t : ClientState}
    (h : ClientTransition exampleClient exampleEntropy {} (.command (.boot none)) o t) :
    o = .consumed ∧ t = w1 := by
  obtain ⟨op, hp⟩ := h
  cases op with
  | boot hp0 _ _ =>
    rw [pump_quiet (by decide) hp0] at hp
    exact ⟨rfl, pump_quiet w1_quiet hp⟩
  | busy hp0 hnr =>
    rw [pump_quiet (by decide) hp0] at hnr
    exact absurd start_room hnr

/-- The start timer is the only timer due at 1000 ms. -/
theorem start_only {t : ClientState}
    (h : ClientTimer exampleClient exampleEntropy { w1 with now := w1.now + 1000 } t) :
    t = w2 := by
  have hk := w1_due
  cases h <;> first | rfl | simp_all

theorem tick_enabled : ClientTransition exampleClient exampleEntropy w1 (.tick 1000) .consumed w2 :=
  .step (.tick (.current (.step (.start _ w1_due w1_room) (.done _ w2_quiet)))) (.done _ w2_quiet)

theorem tick_only {o : ClientObservation} {t : ClientState}
    (h : ClientTransition exampleClient exampleEntropy w1 (.tick 1000) o t) :
    o = .consumed ∧ t = w2 := by
  obtain ⟨op, hp⟩ := h
  cases op with
  | tick hadv =>
    obtain ⟨hp0⟩ := hadv
    cases hp0 with
    | done _ hk => rw [w1_due] at hk; cases hk
    | full _ hnr => exact absurd w1_room hnr
    | step ht hp' =>
      rw [start_only ht] at hp'
      rw [pump_quiet w2_quiet hp'] at hp
      exact ⟨rfl, pump_quiet w2_quiet hp⟩

theorem drain_enabled : ∃ x, w2.outputs = [.send x] ∧ x.message.msgType = .discover ∧
    ClientTransition exampleClient exampleEntropy w2 .drain (.output (some (.send x))) w3 := by
  obtain ⟨d, hd, hk⟩ := w2_outputs
  exact ⟨d, hd, hk, .step (.drain _ _ [] hd) (.done _ w3_quiet)⟩

theorem drain_only {o : ClientObservation} {t : ClientState}
    (h : ClientTransition exampleClient exampleEntropy w2 .drain o t) :
    (∃ x, o = .output (some (.send x)) ∧ x.message.msgType = .discover) ∧ t = w3 := by
  obtain ⟨d, hd, hk⟩ := w2_outputs
  obtain ⟨op, hp⟩ := h
  cases op with
  | drainEmpty he => rw [hd] at he; cases he
  | drain x rest he =>
    rw [hd] at he
    simp only [List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨⟨d, rfl, hk⟩, pump_quiet w3_quiet hp⟩

/-- The choose timer, with the one collected offer, is the only timer due. -/
theorem choose_only {t : ClientState}
    (h : ClientTimer exampleClient exampleEntropy w4' t) : t = w4 := by
  have hk := w4'_due
  have hl : w4'.offers = [offerMessage] := by decide
  have hacc : DhcpEngineSpec.acceptableOffer exampleClient offerMessage = true := by decide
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

theorem receive_enabled : ClientTransition exampleClient exampleEntropy w3
    (.receive offerMessage) .consumed w4 :=
  .step (.receive (.done _ w3_quiet) w3_room (.offer _ _ (by decide) (by decide)))
    (.step (.choose _ offerMessage w4'_due (by decide) (by decide) (by decide) w4'_room)
      (.done _ w4_quiet))

theorem receive_only {o : ClientObservation} {t : ClientState}
    (h : ClientTransition exampleClient exampleEntropy w3 (.receive offerMessage) o t) :
    o = .consumed ∧ t = w4 := by
  obtain ⟨op, hp⟩ := h
  cases op with
  | receive hp0 _ hin =>
    rw [pump_quiet w3_quiet hp0] at hin
    have hsel : w3.phase = .selecting := by decide
    have hact : DhcpEngineSpec.actionable exampleClient w3 offerMessage = true := by decide
    cases hin with
    | discard ha => rw [hact] at ha; cases ha
    | offer =>
      refine ⟨rfl, ?_⟩
      have hk := w4'_due
      cases hp with
      | done _ hk' => rw [show DhcpEngineSpec.collectOffer exampleClient w3 offerMessage = w4' from rfl,
          hk] at hk'; cases hk'
      | full _ hnr => exact absurd w4'_room hnr
      | step ht hp' =>
        rw [choose_only ht] at hp'
        exact pump_quiet w4_quiet hp'
    | inform _ hph => rw [hsel] at hph; cases hph
    | nak _ hph => exact absurd hsel hph
    | ack _ _ hph => exact absurd hsel hph
  | fullReceive hp0 hnr =>
    rw [pump_quiet w3_quiet hp0] at hnr
    exact absurd w3_room hnr

/-! ## The run through the Interface -/

section Run

variable {OFFERS OUT : Usize} {enc : Dhcp.Interface.Encoder} {c : DhcpEngineSpec.ClientConfig}
  {r : DhcpEngineSpec.Entropy}

/-- One admitted, enabled step from a reachable, reached client: the
Interface step is the Rust step, a spec transition, and the new client is
reachable and reached. -/
theorem advance {s : Client (Slice U8) OFFERS OUT}
    {a : ClientState} {acts : List ClientAction} {os : List ClientObservation}
    (hr : Reached Examples.readSlice c r s a acts os)
    (hreach : (rustClient OFFERS OUT enc c).Reachable c r (some s)) {x : ClientAction}
    (hw : SpecWithin a x) (hf : x.Fits c) (hen : ∃ o t, ClientTransition c r a x o t) :
    ∃ ob s', (rustClient OFFERS OUT enc c).step r (some s) x = (some ob, some s') ∧
      ClientTransition c r a x ob (viewOf OFFERS OUT c (some s')) ∧
      Reached Examples.readSlice c r s' (viewOf OFFERS OUT c (some s')) (acts ++ [x])
        (os ++ [ob]) ∧
      (rustClient OFFERS OUT enc c).Reachable c r (some s') := by
  obtain ⟨ob, s', he, ht, hr'⟩ := step_taken_fits hr hw hf hen
  have hstep : (rustClient OFFERS OUT enc c).step r (some s) x = (some ob, some s') := he
  have hv : (rustClient OFFERS OUT enc c).view (some s) = a := viewOf_related hr.related
  have hreach' := DhcpEngineSpec.Interface.Client.Reachable.step hreach (a := x)
    (hv ▸ ⟨hw, hf⟩) (hv ▸ hen)
  rw [hstep] at hreach'
  exact ⟨ob, s', hstep, ht, hr', hreach'⟩

end Run

/-- The implementation of the top theorem for the example configuration. -/
noncomputable abbrev impl (enc : Dhcp.Interface.Encoder) := engine enc exampleClient

theorem within_of {a : ClientState} {x : ClientAction}
    (h : a.now + DhcpEngineSpec.Interface.tickOf x ≤ limit ∧ a.entropyIndex ≤ limit ∧
      a.tries ≤ limit) : SpecWithin a x := h

/-- The actions of `discover_offer`, from the client's start. -/
def offerActs : List ClientAction :=
  [.command (.boot none), .tick 1000, .drain, .receive offerMessage]

/-- The witness run: boot, tick to the start timer, drain the DISCOVER,
receive a concrete OFFER payload. Every state is reachable, with the
named view; the drain returns the DISCOVER and the OFFER is consumed.
The translated client at the end is reached by exactly `offerActs`. -/
theorem discover_offer (enc : Dhcp.Interface.Encoder) :
    ∃ st1 st2 st3 st4 x,
      (impl enc).step exampleEntropy (impl enc).start (.command (.boot none)) = (some .consumed, st1) ∧
      (impl enc).Reachable exampleClient exampleEntropy st1 ∧ (impl enc).view st1 = w1 ∧
      (impl enc).step exampleEntropy st1 (.tick 1000) = (some .consumed, st2) ∧
      (impl enc).Reachable exampleClient exampleEntropy st2 ∧ (impl enc).view st2 = w2 ∧
      (impl enc).step exampleEntropy st2 .drain = (some (.output (some (.send x))), st3) ∧
      x.message.msgType = .discover ∧
      (impl enc).Reachable exampleClient exampleEntropy st3 ∧ (impl enc).view st3 = w3 ∧
      (impl enc).receive offerPayload = some offerMessage ∧
      (impl enc).step exampleEntropy st3 (.receive offerMessage) = (some .consumed, st4) ∧
      (impl enc).Reachable exampleClient exampleEntropy st4 ∧ (impl enc).view st4 = w4 ∧
      ∃ s4 os, st4 = some s4 ∧ Reached Examples.readSlice exampleClient exampleEntropy s4 w4
        offerActs os := by
  have hs := (Examples.example_supported enc).2
  have h0 := DhcpEngineSpec.Interface.Client.Reachable.start (impl := impl enc)
    (c := exampleClient) (r := exampleEntropy)
  obtain ⟨s0, hst0, hr0⟩ := start_reached enc hs
  replace hr0 := hr0 exampleEntropy
  replace hst0 : (impl enc).start = some s0 := hst0
  rw [hst0] at h0
  -- 1. The boot.
  obtain ⟨o1, s1, he1, ht1, hr1, hreach1⟩ := advance hr0 h0 (x := .command (.boot none))
    (within_of (by decide)) trivial ⟨_, _, boot_enabled⟩
  obtain ⟨rfl, hv1⟩ := boot_only ht1
  rw [hv1] at hr1
  -- 2. The tick.
  obtain ⟨o2, s2, he2, ht2, hr2, hreach2⟩ := advance hr1 hreach1 (x := .tick 1000)
    (within_of (by decide)) trivial ⟨_, _, tick_enabled⟩
  obtain ⟨rfl, hv2⟩ := tick_only ht2
  rw [hv2] at hr2
  -- 3. The drain.
  obtain ⟨x, -, -, hd⟩ := drain_enabled
  obtain ⟨o3, s3, he3, ht3, hr3, hreach3⟩ := advance hr2 hreach2 (x := .drain)
    (within_of (by decide)) trivial ⟨_, _, hd⟩
  obtain ⟨⟨x', rfl, hx'⟩, hv3⟩ := drain_only ht3
  rw [hv3] at hr3
  -- 4. The OFFER.
  obtain ⟨hconf, hwire⟩ := offer_conforms
  obtain ⟨o4, s4, he4, ht4, hr4, hreach4⟩ := advance hr3 hreach3 (x := .receive offerMessage)
    (within_of (by decide))
    ⟨offerPayload, offerWire, DhcpEngineSpec.Interface.Deliverable.of_conforms hconf, hwire⟩
    ⟨_, _, receive_enabled⟩
  obtain ⟨rfl, hv4⟩ := receive_only ht4
  have hrecv : (impl enc).receive offerPayload = some offerMessage := by
    obtain ⟨rd, hrd, -, -⟩ := id hconf
    exact receive_conforming _ _ _ (fits_usize (decode_length hrd).2) hconf hwire
  rw [hst0]
  exact ⟨some s1, some s2, some s3, some s4, x', he1, hreach1, hv1, he2, hreach2, hv2, he3, hx',
    hreach3, hv3, hrecv, he4, hreach4, hv4, s4, _, rfl, hv4 ▸ hr4⟩

/-! ## On to BOUND (brief witness run 1)

From `w4`: drain the DHCPREQUEST (`w5`), receive the server's DHCPACK
from concrete payload bytes (`w6`: the candidate lease, its address
check queued), drain the address check (`w7`), probe the address Clear
(`w8`: BOUND, with the lease, a notice and an ARP announcement queued),
and drain both (`w9`, `w10`). -/

section Generic

variable {c : DhcpEngineSpec.ClientConfig} {r : DhcpEngineSpec.Entropy}

/-- A drain from a state whose queue starts with `o`, quiet after it, is
the drain of `o`, and nothing else. -/
theorem drain_gen {s : ClientState} {o : DhcpEngineSpec.ClientOutput}
    {rest : List DhcpEngineSpec.ClientOutput} (hd : s.outputs = o :: rest)
    (hq : DhcpEngineSpec.timerKind c { s with outputs := rest } = none) :
    ClientTransition c r s .drain (.output (some o)) { s with outputs := rest } ∧
    ∀ ob t, ClientTransition c r s .drain ob t →
      ob = .output (some o) ∧ t = { s with outputs := rest } := by
  refine ⟨.step (.drain _ _ _ hd) (.done _ hq), fun ob t h => ?_⟩
  obtain ⟨op, hp⟩ := h
  cases op with
  | drainEmpty he => rw [hd] at he; cases he
  | drain x rest' he =>
    rw [hd] at he
    simp only [List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨rfl, Settled.pump_eq (Or.inl hq) hp⟩

end Generic

/-- The server's DHCPACK on the wire (`Satisfiable.ackPayload`). -/
def ackWire : Dhcp.Message :=
  ((Dhcp.decode DhcpEngineSpec.Satisfiable.ackPayload).toOption.getD
    ⟨Dhcp.Examples.discoverMessage, [], []⟩).msg

theorem ack_conforms :
    Dhcp.Conforms DhcpEngineSpec.Satisfiable.ackPayload ackWire ∧
    DhcpEngineSpec.Interface.ofWire ackWire = some DhcpEngineSpec.Satisfiable.ackMessage := by
  refine ⟨⟨(Dhcp.decode DhcpEngineSpec.Satisfiable.ackPayload).toOption.getD
    ⟨Dhcp.Examples.discoverMessage, [], []⟩, ?_, rfl, ?_⟩, ?_⟩
  · with_unfolding_all rfl
  · decide +kernel
  · decide +kernel

/-- After the DHCPREQUEST is drained. -/
def w5 : ClientState := { w4 with outputs := [] }

/-- The lease the ACK gives. -/
def l6 : DhcpEngineSpec.Lease :=
  (DhcpEngineSpec.leaseFrom w5.requestAt DhcpEngineSpec.Satisfiable.ackMessage).getD
    DhcpEngineSpec.Satisfiable.savedLease

/-- The ACK is taken: the candidate lease, its address check queued. -/
def w6 : ClientState :=
  DhcpEngineSpec.acceptAck exampleClient exampleEntropy w5 DhcpEngineSpec.Satisfiable.ackMessage l6

/-- After the address check is drained. -/
def w7 : ClientState := { w6 with outputs := [] }

/-- The candidate being checked. -/
def x7 : DhcpEngineSpec.Candidate := w7.candidate.getD ⟨l6⟩

/-- The address is clear: BOUND. -/
def w8 : ClientState := DhcpEngineSpec.bindClient exampleClient w7 x7.lease

/-- After the first notice is drained. -/
def w9 : ClientState := { w8 with outputs := w8.outputs.drop 1 }

/-- After the ARP announcement is drained. -/
def w10 : ClientState := { w8 with outputs := [] }

/-- The address the ACK offers, 192.0.2.10. -/
def offered : Dhcp.IPv4 := 0xc000020a

theorem w4_drain : ∃ d, w4.outputs = [.send d] ∧ d.message.msgType = .request ∧
    DhcpEngineSpec.timerKind exampleClient { w4 with outputs := [] } = none :=
  ⟨_, rfl, by decide, by decide⟩
theorem w5_quiet : DhcpEngineSpec.timerKind exampleClient w5 = none := by decide
theorem w5_room : DhcpEngineSpec.ClientRoom exampleClient w5 := by decide
theorem w5_phase : w5.phase = .requesting := by decide
theorem ack_lease : DhcpEngineSpec.leaseFrom w5.requestAt DhcpEngineSpec.Satisfiable.ackMessage =
    some l6 := by decide
theorem w6_quiet : DhcpEngineSpec.timerKind exampleClient w6 = none := by decide
theorem w6_drain : ∃ s h, w6.outputs = [.checkAddress offered s h] ∧
    DhcpEngineSpec.timerKind exampleClient { w6 with outputs := [] } = none :=
  ⟨_, _, rfl, by decide⟩
theorem w7_quiet : DhcpEngineSpec.timerKind exampleClient w7 = none := by decide
theorem w7_candidate : w7.candidate = some x7 := by decide
theorem x7_address : x7.lease.configuration.address = offered := by decide
theorem w7_room : DhcpEngineSpec.ClientOutputRoom exampleClient w7 := by decide
theorem w8_quiet : DhcpEngineSpec.timerKind exampleClient w8 = none := by decide
theorem w8_phase : w8.phase = .bound ∧ w8.lease = some x7.lease := by decide
theorem w8_drain : ∃ n h, w8.outputs = [.notice n, .announceAddress offered h] ∧
    DhcpEngineSpec.timerKind exampleClient { w8 with outputs := [.announceAddress offered h] } =
      none ∧
    DhcpEngineSpec.timerKind exampleClient { w8 with outputs := [] } = none :=
  ⟨_, _, rfl, by decide, by decide⟩

theorem ack_enabled : ClientTransition exampleClient exampleEntropy w5
    (.receive DhcpEngineSpec.Satisfiable.ackMessage) .consumed w6 :=
  .step (.receive (.done _ w5_quiet) w5_room
    (.ack _ _ _ (by decide) (by decide) (by decide) (by decide) ack_lease)) (.done _ w6_quiet)

theorem ack_only {o : ClientObservation} {t : ClientState}
    (h : ClientTransition exampleClient exampleEntropy w5
      (.receive DhcpEngineSpec.Satisfiable.ackMessage) o t) :
    o = .consumed ∧ t = w6 := by
  obtain ⟨op, hp⟩ := h
  cases op with
  | receive hp0 _ hin =>
    rw [pump_quiet w5_quiet hp0] at hin
    have hact : DhcpEngineSpec.actionable exampleClient w5
        DhcpEngineSpec.Satisfiable.ackMessage = true := by decide
    cases hin with
    | discard ha => rw [hact] at ha; cases ha
    | offer _ hph => rw [w5_phase] at hph; cases hph
    | inform _ hph => rw [w5_phase] at hph; cases hph
    | nak _ _ _ hty => cases hty
    | ack l _ _ _ _ hl =>
      rw [ack_lease] at hl
      cases hl
      exact ⟨rfl, pump_quiet w6_quiet hp⟩
  | fullReceive hp0 hnr =>
    rw [pump_quiet w5_quiet hp0] at hnr
    exact absurd w5_room hnr

theorem probe_enabled : ClientTransition exampleClient exampleEntropy w7
    (.probe offered .clear) .consumed w8 :=
  .step (.clear (.done _ w7_quiet) w7_candidate x7_address w7_room) (.done _ w8_quiet)

theorem probe_only {o : ClientObservation} {t : ClientState}
    (h : ClientTransition exampleClient exampleEntropy w7 (.probe offered .clear) o t) :
    o = .consumed ∧ t = w8 := by
  obtain ⟨op, hp⟩ := h
  cases op with
  | clear hp0 hc _ _ =>
    obtain rfl := pump_quiet w7_quiet hp0
    rw [w7_candidate] at hc
    cases hc
    exact ⟨rfl, pump_quiet w8_quiet hp⟩
  | fullProbe hp0 _ _ hnr =>
    rw [pump_quiet w7_quiet hp0] at hnr
    exact absurd w7_room hnr
  | staleProbe hp0 hall =>
    rw [pump_quiet w7_quiet hp0] at hall
    exact absurd x7_address (hall x7 w7_candidate)

/-- The actions of run 1, from the client's start to BOUND. -/
def boundActs : List ClientAction :=
  offerActs ++ [.drain, .receive DhcpEngineSpec.Satisfiable.ackMessage, .drain,
    .probe offered .clear, .drain, .drain]

/-- Witness run 1: from a new client to BOUND. After `discover_offer`,
drain the DHCPREQUEST, receive the server's DHCPACK from its payload,
drain the address check, probe the address Clear, and drain the notice
and the ARP announcement. Every state is reachable with its named view;
the end state is BOUND with the lease and an empty queue, reached by
exactly `boundActs`. -/
theorem lease_bound (enc : Dhcp.Interface.Encoder) :
    ∃ st4 st5 st6 st7 st8 st9 st10 y s h n h',
      (impl enc).Reachable exampleClient exampleEntropy st4 ∧ (impl enc).view st4 = w4 ∧
      (impl enc).step exampleEntropy st4 .drain = (some (.output (some (.send y))), st5) ∧
      y.message.msgType = .request ∧
      (impl enc).Reachable exampleClient exampleEntropy st5 ∧ (impl enc).view st5 = w5 ∧
      (impl enc).receive DhcpEngineSpec.Satisfiable.ackPayload =
        some DhcpEngineSpec.Satisfiable.ackMessage ∧
      (impl enc).step exampleEntropy st5 (.receive DhcpEngineSpec.Satisfiable.ackMessage) =
        (some .consumed, st6) ∧
      (impl enc).Reachable exampleClient exampleEntropy st6 ∧ (impl enc).view st6 = w6 ∧
      (impl enc).step exampleEntropy st6 .drain =
        (some (.output (some (.checkAddress offered s h))), st7) ∧
      (impl enc).Reachable exampleClient exampleEntropy st7 ∧ (impl enc).view st7 = w7 ∧
      (impl enc).step exampleEntropy st7 (.probe offered .clear) = (some .consumed, st8) ∧
      (impl enc).Reachable exampleClient exampleEntropy st8 ∧ (impl enc).view st8 = w8 ∧
      (impl enc).step exampleEntropy st8 .drain = (some (.output (some (.notice n))), st9) ∧
      (impl enc).Reachable exampleClient exampleEntropy st9 ∧
      (impl enc).step exampleEntropy st9 .drain =
        (some (.output (some (.announceAddress offered h'))), st10) ∧
      (impl enc).Reachable exampleClient exampleEntropy st10 ∧ (impl enc).view st10 = w10 ∧
      w10.phase = .bound ∧ w10.lease = some x7.lease ∧ w10.outputs = [] ∧
      ∃ s10 os, st10 = some s10 ∧
        Reached Examples.readSlice exampleClient exampleEntropy s10 w10 boundActs os := by
  obtain ⟨-, -, -, st4, -, -, -, -, -, -, -, -, -, -, -, -, -, hreach4, hv4, s4, os4, rfl,
    hr4⟩ := discover_offer enc
  -- 5. The DHCPREQUEST.
  obtain ⟨y, hy, hyk, hq5⟩ := w4_drain
  have hd5 := drain_gen (r := exampleEntropy) hy hq5
  obtain ⟨o5, s5, he5, ht5, hr5, hreach5⟩ := advance hr4 hreach4 (x := .drain)
    (within_of (by decide)) trivial ⟨_, _, hd5.1⟩
  obtain ⟨rfl, hv5⟩ := hd5.2 _ _ ht5
  rw [hv5] at hr5
  -- 6. The DHCPACK.
  obtain ⟨hconf, hwire⟩ := ack_conforms
  obtain ⟨o6, s6, he6, ht6, hr6, hreach6⟩ := advance hr5 hreach5
    (x := .receive DhcpEngineSpec.Satisfiable.ackMessage) (within_of (by decide))
    ⟨_, ackWire, DhcpEngineSpec.Interface.Deliverable.of_conforms hconf, hwire⟩
    ⟨_, _, ack_enabled⟩
  obtain ⟨rfl, hv6⟩ := ack_only ht6
  rw [hv6] at hr6
  have hrecv : (impl enc).receive DhcpEngineSpec.Satisfiable.ackPayload =
      some DhcpEngineSpec.Satisfiable.ackMessage := by
    obtain ⟨rd, hrd, -, -⟩ := id hconf
    exact receive_conforming _ _ _ (fits_usize (decode_length hrd).2) hconf hwire
  -- 7. The address check.
  obtain ⟨sa, ha, hc7, hq7⟩ := w6_drain
  have hd7 := drain_gen (r := exampleEntropy) hc7 hq7
  obtain ⟨o7, s7, he7, ht7, hr7, hreach7⟩ := advance hr6 hreach6 (x := .drain)
    (within_of (by decide)) trivial ⟨_, _, hd7.1⟩
  obtain ⟨rfl, hv7⟩ := hd7.2 _ _ ht7
  rw [hv7] at hr7
  -- 8. The probe.
  obtain ⟨o8, s8, he8, ht8, hr8, hreach8⟩ := advance hr7 hreach7 (x := .probe offered .clear)
    (within_of (by decide)) trivial ⟨_, _, probe_enabled⟩
  obtain ⟨rfl, hv8⟩ := probe_only ht8
  rw [hv8] at hr8
  -- 9 and 10. The notice and the announcement.
  obtain ⟨n, h', hn8, hq9, hq10⟩ := w8_drain
  have hd9 := drain_gen (r := exampleEntropy) hn8 hq9
  obtain ⟨o9, s9, he9, ht9, hr9, hreach9⟩ := advance hr8 hreach8 (x := .drain)
    (within_of (by decide)) trivial ⟨_, _, hd9.1⟩
  obtain ⟨rfl, hv9⟩ := hd9.2 _ _ ht9
  rw [hv9] at hr9
  have hd10 := drain_gen (r := exampleEntropy) (s := { w8 with outputs := [.announceAddress offered h'] })
    rfl hq10
  obtain ⟨o10, s10, he10, ht10, hr10, hreach10⟩ := advance hr9 hreach9 (x := .drain)
    (within_of (show w8.now + 0 ≤ limit ∧ w8.entropyIndex ≤ limit ∧ w8.tries ≤ limit by decide))
    trivial ⟨_, _, hd10.1⟩
  obtain ⟨rfl, hv10⟩ := hd10.2 _ _ ht10
  exact ⟨some s4, some s5, some s6, some s7, some s8, some s9, some s10, y, sa, ha, n, h',
    hreach4, hv4, he5, hyk, hreach5, hv5, hrecv, he6, hreach6, hv6, he7, hreach7, hv7, he8,
    hreach8, hv8, he9, hreach9, he10, hreach10, hv10, w8_phase.1, w8_phase.2, rfl, s10, _, rfl,
    hv10 ▸ hr10⟩

/-! ## Releasing the lease (brief witness run 7, replacing `release_run`)

From run 1's BOUND state `w10`: `command release` gives up the lease and
queues the DHCPRELEASE, then a notice (`w11`, STOPPED); the address stays
in the host's view while the DHCPRELEASE is queued (RFC 2131 section
4.4.6). The first drain returns the DHCPRELEASE (`w12`), the second the
notice (`w13`), after which the address is gone. -/

/-- After the release command. -/
def w11 : ClientState := DhcpEngineSpec.releaseClient exampleClient w10 x7.lease

/-- After the DHCPRELEASE is drained. -/
def w12 : ClientState := { w11 with outputs := w11.outputs.drop 1 }

/-- After the notice is drained. -/
def w13 : ClientState := { w11 with outputs := [] }

theorem w10_quiet : DhcpEngineSpec.timerKind exampleClient w10 = none := by decide
theorem w10_room : DhcpEngineSpec.ClientOutputRoom exampleClient w10 := by decide
theorem w10_lease : w10.lease = some x7.lease := by decide
theorem w11_quiet : DhcpEngineSpec.timerKind exampleClient w11 = none := by decide
theorem w11_drain : ∃ d n, w11.outputs = [.send d, .notice n] ∧ d.message.msgType = .release ∧
    DhcpEngineSpec.timerKind exampleClient { w11 with outputs := [.notice n] } = none ∧
    DhcpEngineSpec.timerKind exampleClient w13 = none :=
  ⟨_, _, rfl, by decide, by decide, by decide⟩
theorem w11_state : w11.phase = .stopped ∧ w11.lease = none ∧ w11.addresses = [offered] ∧
    w13.addresses = [] := by decide
theorem w11_releasing : w11.releasing = some x7.lease := by decide
theorem w11_queued : w11.outputs.any (releaseFor x7.lease.configuration.address) = true := by
  decide
theorem w11_last : ∀ i (hi : i < w11.outputs.length), 0 < i →
    releaseFor x7.lease.configuration.address w11.outputs[i] = false := by decide
theorem w11_host : (w11.releasing.filter fun l =>
      DhcpEngineSpec.releaseQueued w11 l.configuration.address &&
        !DhcpEngineSpec.reached w11.now l.expires).map (·.configuration.address) = some offered := by
  decide
theorem w13_host : (w13.releasing.filter fun l =>
      DhcpEngineSpec.releaseQueued w13 l.configuration.address &&
        !DhcpEngineSpec.reached w13.now l.expires).map (·.configuration.address) = none := by
  decide

/-- A count of outputs up to the newest DHCPRELEASE, with one queued and
none after the first output, is 1. -/
theorem ahead_one {k : Nat} {l : DhcpEngineSpec.Lease} {os : List DhcpEngineSpec.ClientOutput}
    (h : ReleaseAhead k (some l) os) (hq : os.any (releaseFor l.configuration.address) = true)
    (hlast : ∀ i (hi : i < os.length), 0 < i → releaseFor l.configuration.address os[i] = false) :
    k = 1 := by
  have hk : 0 < k := by
    rw [queued_iff h] at hq
    simpa using hq
  obtain ⟨l', hl', hr⟩ := h.newest hk
  cases hl'
  by_contra hne
  rw [hlast (k - 1) (by have := h.le; omega) (by omega)] at hr
  exact Bool.false_ne_true hr

/-- With nothing queued the count is 0. -/
theorem ahead_zero {k : Nat} {r : Option DhcpEngineSpec.Lease} (h : ReleaseAhead k r []) :
    k = 0 := by
  have := h.le
  simpa using this

theorem release_enabled : ClientTransition exampleClient exampleEntropy w10
    (.command .release) .consumed w11 :=
  .step (.release (.done _ w10_quiet) w10_lease w10_room) (.done _ w11_quiet)

theorem release_only {o : ClientObservation} {t : ClientState}
    (h : ClientTransition exampleClient exampleEntropy w10 (.command .release) o t) :
    o = .consumed ∧ t = w11 := by
  obtain ⟨op, hp⟩ := h
  cases op with
  | release hp0 hl _ =>
    obtain rfl := pump_quiet w10_quiet hp0
    rw [w10_lease] at hl
    cases hl
    exact ⟨rfl, pump_quiet w11_quiet hp⟩
  | busy hp0 hnr =>
    obtain rfl := pump_quiet w10_quiet hp0
    exact absurd w10_room hnr

/-- Witness run 7: from run 1's BOUND client, `command release` is
consumed, the client is STOPPED with no lease and the address still in
its addresses; the drains return the DHCPRELEASE and then the notice,
after which the address is gone. Every state is reachable with its named
view. At the Rust level: after the release the translated
`Client.addresses` gives no bound address and the released one, with
`release_ahead` 1 (the DHCPRELEASE is the first queued output); after
both drains it gives neither, with `release_ahead` 0. -/
theorem release_after_bound (enc : Dhcp.Interface.Encoder) :
    ∃ st10 st11 st12 st13 d n s11 s13,
      st11 = some s11 ∧ st13 = some s13 ∧
      (∃ ad, Client.addresses Examples.sliceRef Examples.sliceClone s11 = ok ad ∧
        ad.bound = none ∧ ad.releasing.map w32 = some offered) ∧
      s11.release_ahead.val = 1 ∧
      (∃ ad, Client.addresses Examples.sliceRef Examples.sliceClone s13 = ok ad ∧
        ad.bound = none ∧ ad.releasing = none) ∧
      s13.release_ahead.val = 0 ∧
      (impl enc).Reachable exampleClient exampleEntropy st10 ∧ (impl enc).view st10 = w10 ∧
      (impl enc).step exampleEntropy st10 (.command .release) = (some .consumed, st11) ∧
      (impl enc).Reachable exampleClient exampleEntropy st11 ∧ (impl enc).view st11 = w11 ∧
      (impl enc).step exampleEntropy st11 .drain = (some (.output (some (.send d))), st12) ∧
      d.message.msgType = .release ∧
      (impl enc).Reachable exampleClient exampleEntropy st12 ∧ (impl enc).view st12 = w12 ∧
      (impl enc).step exampleEntropy st12 .drain = (some (.output (some (.notice n))), st13) ∧
      (impl enc).Reachable exampleClient exampleEntropy st13 ∧ (impl enc).view st13 = w13 ∧
      w11.phase = .stopped ∧ w11.lease = none ∧ w11.addresses = [offered] ∧
      w13.addresses = [] ∧
      ∃ acts os, Reached Examples.readSlice exampleClient exampleEntropy s13 w13 acts os := by
  obtain ⟨-, -, -, -, -, -, st10, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, hreach10, hv10, -, -, -, s10, os10, rfl, hr10⟩ := lease_bound enc
  obtain ⟨o11, s11, he11, ht11, hr11, hreach11⟩ := advance hr10 hreach10
    (x := .command .release) (within_of (by decide)) trivial ⟨_, _, release_enabled⟩
  obtain ⟨rfl, hv11⟩ := release_only ht11
  rw [hv11] at hr11
  obtain ⟨d, n, hd, hdk, hq12, hq13⟩ := w11_drain
  have hd12 := drain_gen (r := exampleEntropy) hd hq12
  obtain ⟨o12, s12, he12, ht12, hr12, hreach12⟩ := advance hr11 hreach11 (x := .drain)
    (within_of (by decide)) trivial ⟨_, _, hd12.1⟩
  obtain ⟨rfl, hv12⟩ := hd12.2 _ _ ht12
  have hw12 : ({ w11 with outputs := [.notice n] } : ClientState) = w12 := by
    simp only [w12, hd, List.drop_succ_cons, List.drop_zero]
  rw [hv12] at hr12
  have hd13 := drain_gen (r := exampleEntropy) (s := { w11 with outputs := [.notice n] }) rfl hq13
  obtain ⟨o13, s13, he13, ht13, hr13, hreach13⟩ := advance hr12 hreach12 (x := .drain)
    (within_of (show w11.now + 0 ≤ limit ∧ w11.entropyIndex ≤ limit ∧ w11.tries ≤ limit
      by decide)) trivial ⟨_, _, hd13.1⟩
  obtain ⟨rfl, hv13⟩ := hd13.2 _ _ ht13
  obtain ⟨h1, h2, h3, h4⟩ := w11_state
  -- The Rust view of the host's addresses, after the release and after the drains.
  obtain ⟨ad11, hc11, hb11, hrel11⟩ := addresses_spec (inst := Examples.sliceRef)
    (cl := Examples.sliceClone) hr11.related hr11.inv.ahead
  rw [h2] at hb11
  rw [w11_host] at hrel11
  have hahead11 := hr11.inv.ahead
  rw [w11_releasing] at hahead11
  have hk11 := ahead_one hahead11 w11_queued w11_last
  have hr13w : Reached Examples.readSlice exampleClient exampleEntropy s13 w13 _ _ := hv13 ▸ hr13
  obtain ⟨ad13, hc13, hb13, hrel13⟩ := addresses_spec (inst := Examples.sliceRef)
    (cl := Examples.sliceClone) hr13w.related hr13w.inv.ahead
  have hl13 : w13.lease = none := h2
  rw [hl13] at hb13
  rw [w13_host] at hrel13
  have hk13 := ahead_zero hr13w.inv.ahead
  exact ⟨some s10, some s11, some s12, some s13, d, n, s11, s13, rfl, rfl,
    ⟨ad11, hc11, by simpa using hb11, hrel11⟩, hk11,
    ⟨ad13, hc13, by simpa using hb13, Option.map_eq_none_iff.mp hrel13⟩, hk13,
    hreach10, hv10, he11, hreach11, hv11,
    he12, hdk, hreach12, hv12.trans hw12, he13, hreach13, hv13, h1, h2, h3, h4, _, _, hr13w⟩

/-! ## A refusal (brief witness run 8, RenewEarly while STOPPED)

After the release the client is STOPPED. `command renewEarly` has no
spec transition there: `early` needs BOUND and `busy` needs a full
queue. The step is refused through the Interface: no observation, and
the client unchanged (`step_refused`, `refused_iff`). -/

theorem w13_quiet : DhcpEngineSpec.timerKind exampleClient w13 = none := by decide
theorem w13_room : DhcpEngineSpec.ClientOutputRoom exampleClient w13 := by decide
theorem w13_stopped : w13.phase = .stopped := by decide

theorem renew_stopped_none (o : ClientObservation) (t : ClientState) :
    ¬ ClientTransition exampleClient exampleEntropy w13 (.command .renewEarly) o t := by
  rintro ⟨op, -⟩
  cases op with
  | early hp0 hph _ _ =>
    obtain rfl := pump_quiet w13_quiet hp0
    rw [w13_stopped] at hph
    cases hph
  | busy hp0 hnr =>
    obtain rfl := pump_quiet w13_quiet hp0
    exact absurd w13_room hnr

/-- The only Rust action standing for `command renewEarly` is
`Command::RenewEarly`. -/
theorem act_renew {OFFERS OUT : Usize} {s : Client (Slice U8) OFFERS OUT} {y : Action (Slice U8)}
    (h : act Examples.readSlice s y = .command .renewEarly) : y = .Command .RenewEarly := by
  cases y with
  | Command k => cases k <;> simp_all [act, command]
  | _ => simp [act] at h

/-- Witness run 8, refusal: from the released, STOPPED client of run 7,
`command renewEarly` is admitted (in the machine domain, its data fits)
but has no spec transition. The Rust action for it is
`Command::RenewEarly`, and the translated `Client.step` answers `Refused`
with the client unchanged; the Interface step is the refusal (`none`),
the same client. -/
theorem renew_refused (enc : Dhcp.Interface.Encoder) :
    ∃ s13 : Client (Slice U8) (usizeOf exampleClient.offerCapacity)
        (usizeOf exampleClient.outputCapacity),
      (impl enc).Reachable exampleClient exampleEntropy (some s13) ∧
      (impl enc).view (some s13) = w13 ∧
      (impl enc).admits ((impl enc).view (some s13)) (.command .renewEarly) ∧
      (∀ o t, ¬ ClientTransition exampleClient exampleEntropy w13 (.command .renewEarly) o t) ∧
      rustAction _ _ s13 (.command .renewEarly) = some (.Command .RenewEarly) ∧
      Client.step Examples.sliceRef Examples.sliceClone (specEntropy exampleEntropy) s13 ()
        (.Command .RenewEarly) = ok (.Refused, s13) ∧
      (impl enc).step exampleEntropy (some s13) (.command .renewEarly) = (none, some s13) := by
  obtain ⟨-, -, -, -, -, -, -, s13, -, rfl, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hreach13, hv13, -, -, -, -, acts, os, hr13⟩ := release_after_bound enc
  obtain ⟨he, hcall⟩ := step_refused hr13 (x := .command .renewEarly)
    (Or.inr (Or.inr renew_stopped_none))
  have hy : ∃ y, act Examples.readSlice s13 y = .command .renewEarly ∧
      ∀ m, y = .Receive m → Decoded id m := ⟨.Command .RenewEarly, rfl, fun _ h => by cases h⟩
  have hra : rustAction _ _ s13 (.command .renewEarly) = some (.Command .RenewEarly) := by
    rw [rustAction_exists hy, act_renew hy.choose_spec.1]
  refine ⟨s13, hreach13, hv13, ⟨?_, trivial⟩, renew_stopped_none, hra, hcall _ hra, he⟩
  rw [hv13]
  exact within_of (by decide)

end Witness

end DhcpClient

#print axioms DhcpClient.Witness.offer_conforms
#print axioms DhcpClient.Witness.discover_offer
#print axioms DhcpClient.Witness.lease_bound
#print axioms DhcpClient.Witness.release_after_bound
#print axioms DhcpClient.Witness.renew_refused
