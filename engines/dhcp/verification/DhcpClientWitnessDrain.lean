import DhcpClientWitnessTwo

/-! # The choice of offer after a drain

`engine enc drainClient` is the translated client with the spec's example
configuration, a collection window of 5000 ms and room for seven outputs
(six of them reserved for T1, T2 and expiry, RFC 2131 section 4.4.5, so an
ordinary send needs the queue at most one long). Witness run 10, through
the Interface, from the client's start:

1. `command (boot none)`, `tick 1000`: SELECTING, the DHCPDISCOVER queued
   and not drainEngine (`dw2`), the first retransmission due at 4000 ms;
2. `receive` of the DHCPOFFERs from 192.0.2.1 and 192.0.2.2 (`offerPayload`,
   `offerPayloadB`): both collected, the choice due at 6000 ms (`dw4`);
3. `tick 3000`: the retransmission, a second DHCPDISCOVER queued (`dw5`);
4. `tick 2000`: the choice is due, but two sends are queued and the
   choice waits for room (`ClientPump.full`): the state does not change
   but for the clock (`dw6`). No choice is made at a tick here;
5. `drain`: the first DHCPDISCOVER comes back, which makes room, so the
   pump after the drain makes the choice. The spec allows two successors
   (`drain_first` to `dw7`, `drain_second` to `dw7b`, which differ). The
   translated client takes `dw7`, the first acceptable offer
   (`rust_drain_chooses`, from `step_first`): REQUESTING with the offer
   from 192.0.2.1 chosen and its DHCPREQUEST to 192.0.2.1 queued behind
   the second DHCPDISCOVER. -/

set_option maxRecDepth 8192

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

namespace DhcpClient

namespace Witness

open DhcpEngineSpec (ClientState ClientAction ClientObservation ClientTransition ClientPump
  ClientTimer ClientOperation)
open DhcpEngineSpec.Satisfiable (exampleClient exampleEntropy)

/-! ## The configuration -/

/-- The example configuration with a collection window of 5000 ms and an
output queue of seven. -/
def drainClient : DhcpEngineSpec.ClientConfig :=
  { exampleClient with collectMilliseconds := 5000, outputCapacity := 7 }

theorem drainClient_sound : drainClient.Sound := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    DhcpEngineSpec.Satisfiable.recommendedBackoff_sound,
    DhcpEngineSpec.Satisfiable.recommendedBackoff_recommended,
    by decide, ?_, ?_, by decide⟩
  · intro id h; cases h
  · intro p h; cases h

theorem drainClient_fits : drainClient.Fits := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, ?_, ?_⟩ <;>
    simp [drainClient, exampleClient, DhcpEngineSpec.Interface.ListFits,
      DhcpEngineSpec.Interface.DurationFits]

/-- The translated client with the capacities of `drainClient`. -/
noncomputable abbrev drainEngine (enc : Dhcp.Interface.Encoder) := engine enc drainClient

theorem drainEngine_supported (enc : Dhcp.Interface.Encoder) : (drainEngine enc).supports drainClient :=
  engine_supports drainClient_sound drainClient_fits

/-! ## The spec states -/

/-- After the boot. -/
def dw1 : ClientState := DhcpEngineSpec.bootClient exampleEntropy {} none
/-- After the start timer: SELECTING, the DHCPDISCOVER queued. -/
def dw2 : ClientState := DhcpEngineSpec.startClient drainClient exampleEntropy
  { dw1 with now := dw1.now + 1000 }
/-- The first offer collected, the choice due at 6000 ms. -/
def dw3 : ClientState := DhcpEngineSpec.collectOffer drainClient dw2 offerMessage
/-- Both offers collected. -/
def dw4 : ClientState := DhcpEngineSpec.collectOffer drainClient dw3 offerMessageB
/-- At the first retransmission. -/
def dw4' : ClientState := { dw4 with now := dw4.now + 3000 }
/-- After it: a second DHCPDISCOVER queued. -/
def dw5 : ClientState := DhcpEngineSpec.retryClient drainClient exampleEntropy dw4'
/-- At the end of the window: the choice due, no room. -/
def dw6 : ClientState := { dw5 with now := dw5.now + 2000 }
/-- After the first DHCPDISCOVER is drainEngine. -/
def dw6r : ClientState := { dw6 with outputs := dw6.outputs.tail }
/-- The Rust's successor: the first offer chosen, REQUESTING. -/
def dw7 : ClientState := DhcpEngineSpec.chooseOffer drainClient exampleEntropy dw6r offerMessage
/-- The other allowed successor: the second offer chosen. -/
def dw7b : ClientState := DhcpEngineSpec.chooseOffer drainClient exampleEntropy dw6r offerMessageB

theorem dw0_quiet : DhcpEngineSpec.timerKind drainClient {} = none := by decide
theorem dw0_room : DhcpEngineSpec.ClientOutputRoom drainClient {} := by decide
theorem dw1_quiet : DhcpEngineSpec.timerKind drainClient dw1 = none := by decide
theorem dw1_due : DhcpEngineSpec.timerKind drainClient { dw1 with now := dw1.now + 1000 } =
    some .start := by decide
theorem dw1_room : DhcpEngineSpec.ClientOutputRoom drainClient { dw1 with now := dw1.now + 1000 } := by
  decide
theorem dw2_quiet : DhcpEngineSpec.timerKind drainClient dw2 = none := by decide
theorem dw2_room : DhcpEngineSpec.ClientRoom drainClient dw2 := by decide
theorem dw3_quiet : DhcpEngineSpec.timerKind drainClient dw3 = none := by decide
theorem dw3_room : DhcpEngineSpec.ClientRoom drainClient dw3 := by decide
theorem dw4_quiet : DhcpEngineSpec.timerKind drainClient dw4 = none := by decide
theorem dw4'_due : DhcpEngineSpec.timerKind drainClient dw4' = some .retry := by decide
theorem dw4'_room : DhcpEngineSpec.ClientOutputRoom drainClient dw4' := by decide
theorem dw5_quiet : DhcpEngineSpec.timerKind drainClient dw5 = none := by decide
theorem dw6_due : DhcpEngineSpec.timerKind drainClient dw6 = some .choose := by decide
theorem dw6_full : ¬ DhcpEngineSpec.ClientOutputRoom drainClient dw6 := by decide
theorem dw6r_due : DhcpEngineSpec.timerKind drainClient dw6r = some .choose := by decide
theorem dw6r_room : DhcpEngineSpec.ClientOutputRoom drainClient dw6r := by decide
theorem dw6_first : dw6.offers.find? (DhcpEngineSpec.acceptableOffer drainClient) =
    some offerMessage := by decide
theorem dw7_quiet : DhcpEngineSpec.timerKind drainClient dw7 = none := by decide
theorem dw7b_quiet : DhcpEngineSpec.timerKind drainClient dw7b = none := by decide
theorem dw7_differ : dw7 ≠ dw7b := by decide

/-- One DHCPDISCOVER queued after the start, not drainEngine. -/
theorem dw2_outputs : ∃ d, dw2.outputs = [.send d] ∧ d.message.msgType = .discover :=
  ⟨_, rfl, by decide⟩

/-- Both DHCPOFFERs collected, in the order received. -/
theorem dw4_offers : dw4.offers = [offerMessage, offerMessageB] := by decide

/-- Two DHCPDISCOVERs queued when the choice falls due. -/
theorem dw6_outputs : ∃ d d', dw6.outputs = [.send d, .send d'] ∧
    d.message.msgType = .discover ∧ d'.message.msgType = .discover :=
  ⟨_, _, rfl, by decide, by decide⟩

/-- The first queued DHCPDISCOVER at the head of the queue. -/
theorem dw6_head : ∃ d, dw6.outputs = .send d :: dw6.outputs.tail ∧ d.message.msgType = .discover :=
  ⟨_, rfl, by decide⟩

/-- The Rust's successor: REQUESTING with the first offer chosen, the
second DHCPDISCOVER still queued, then the DHCPREQUEST to 192.0.2.1 for
192.0.2.10. -/
theorem dw7_state : dw7.phase = .requesting ∧ dw7.chosen = some offerMessage ∧
    ∃ d d', dw7.outputs = [.send d, .send d'] ∧ d.message.msgType = .discover ∧
      d'.message.msgType = .request ∧ d'.message.serverId = some 0xc0000201 ∧
      d'.message.requestedIp = some 0xc000020a :=
  ⟨by decide, by decide, _, _, rfl, by decide, by decide, by decide, by decide⟩

/-- The other successor: the second offer chosen, its DHCPREQUEST to
192.0.2.2 for 192.0.2.11 queued. -/
theorem dw7b_state : dw7b.phase = .requesting ∧ dw7b.chosen = some offerMessageB ∧
    ∃ d d', dw7b.outputs = [.send d, .send d'] ∧ d'.message.msgType = .request ∧
      d'.message.serverId = some 0xc0000202 ∧ d'.message.requestedIp = some 0xc000020b :=
  ⟨by decide, by decide, _, _, rfl, by decide, by decide, by decide⟩

/-! ## Each step -/

/-- A due retransmission is the only timer step. -/
theorem timer_retry {c : DhcpEngineSpec.ClientConfig} {r : DhcpEngineSpec.Entropy}
    {s t : ClientState} (hk : DhcpEngineSpec.timerKind c s = some .retry)
    (ht : ClientTimer c r s t) : t = DhcpEngineSpec.retryClient c r s := by
  cases ht <;> simp_all

/-- A due choice with no room: the pump stays where it is. -/
theorem blocked_pump {c : DhcpEngineSpec.ClientConfig} {r : DhcpEngineSpec.Entropy}
    {s t : ClientState} (hk : DhcpEngineSpec.timerKind c s = some .choose)
    (hnr : ¬ DhcpEngineSpec.ClientOutputRoom c s) (hp : ClientPump c r s t) : t = s := by
  cases hp with
  | done _ h => rw [hk] at h
  | full => rfl
  | step ht _ => exfalso; cases ht <;> simp_all

theorem drain_boot_enabled : ClientTransition drainClient exampleEntropy {}
    (.command (.boot none)) .consumed dw1 :=
  .step (.boot (.done _ dw0_quiet) rfl dw0_room) (.done _ dw1_quiet)

theorem drain_boot_only {o : ClientObservation} {t : ClientState}
    (h : ClientTransition drainClient exampleEntropy {} (.command (.boot none)) o t) :
    o = .consumed ∧ t = dw1 := by
  obtain ⟨op, hp⟩ := h
  cases op with
  | boot hp0 _ _ =>
    rw [Settled.pump_eq (Or.inl dw0_quiet) hp0] at hp
    exact ⟨rfl, Settled.pump_eq (Or.inl dw1_quiet) hp⟩
  | busy hp0 hnr =>
    rw [Settled.pump_eq (Or.inl dw0_quiet) hp0] at hnr
    exact absurd dw0_room hnr

theorem drain_start_enabled : ClientTransition drainClient exampleEntropy dw1 (.tick 1000)
    .consumed dw2 :=
  .step (.tick (.current (.step (.start _ dw1_due dw1_room) (.done _ dw2_quiet)))) (.done _ dw2_quiet)

theorem drain_start_only {o : ClientObservation} {t : ClientState}
    (h : ClientTransition drainClient exampleEntropy dw1 (.tick 1000) o t) :
    o = .consumed ∧ t = dw2 := by
  obtain ⟨op, hp⟩ := h
  cases op with
  | tick hadv =>
    obtain ⟨hp0⟩ := hadv
    cases hp0 with
    | done _ hk => rw [dw1_due] at hk; cases hk
    | full _ hnr => exact absurd dw1_room hnr
    | step ht hp' =>
      rw [(DhcpEngineSpec.Satisfiable.timer_start dw1_due dw1_room).1 ht] at hp'
      rw [Settled.pump_eq (Or.inl dw2_quiet) hp'] at hp
      exact ⟨rfl, Settled.pump_eq (Or.inl dw2_quiet) hp⟩

theorem drain_recvA_enabled : ClientTransition drainClient exampleEntropy dw2
    (.receive offerMessage) .consumed dw3 :=
  .step (.receive (.done _ dw2_quiet) dw2_room (.offer _ _ (by decide) (by decide)))
    (.done _ dw3_quiet)

theorem drain_recvB_enabled : ClientTransition drainClient exampleEntropy dw3
    (.receive offerMessageB) .consumed dw4 :=
  .step (.receive (.done _ dw3_quiet) dw3_room (.offer _ _ (by decide) (by decide)))
    (.done _ dw4_quiet)

theorem drain_retry_enabled : ClientTransition drainClient exampleEntropy dw4 (.tick 3000)
    .consumed dw5 :=
  .step (.tick (.current (.step (.retry _ dw4'_due dw4'_room) (.done _ dw5_quiet)))) (.done _ dw5_quiet)

theorem drain_retry_only {o : ClientObservation} {t : ClientState}
    (h : ClientTransition drainClient exampleEntropy dw4 (.tick 3000) o t) :
    o = .consumed ∧ t = dw5 := by
  obtain ⟨op, hp⟩ := h
  cases op with
  | tick hadv =>
    obtain ⟨hp0⟩ := hadv
    cases hp0 with
    | done _ hk => rw [show ({ dw4 with now := dw4.now + 3000 } : ClientState) = dw4' from rfl,
        dw4'_due] at hk; cases hk
    | full _ hnr => exact absurd dw4'_room hnr
    | step ht hp' =>
      rw [timer_retry dw4'_due ht] at hp'
      rw [Settled.pump_eq (Or.inl dw5_quiet) hp'] at hp
      exact ⟨rfl, Settled.pump_eq (Or.inl dw5_quiet) hp⟩

/-- The tick to the end of the window: the choice is due, but it waits for
room, so only the clock moves. -/
theorem drain_wait_enabled : ClientTransition drainClient exampleEntropy dw5 (.tick 2000)
    .consumed dw6 :=
  .step (.tick (.current (.full _ dw6_full (by decide) (by decide)
    (by decide) (by decide))))
    (.full _ dw6_full (by decide) (by decide)
      (by decide) (by decide))

theorem drain_wait_only {o : ClientObservation} {t : ClientState}
    (h : ClientTransition drainClient exampleEntropy dw5 (.tick 2000) o t) :
    o = .consumed ∧ t = dw6 := by
  obtain ⟨op, hp⟩ := h
  cases op with
  | tick hadv =>
    obtain ⟨hp0⟩ := hadv
    have h0 := blocked_pump dw6_due dw6_full hp0
    subst h0
    exact ⟨rfl, blocked_pump dw6_due dw6_full hp⟩

/-- The drain may be followed by the choice of the first offer. -/
theorem drain_first {d : DhcpEngineSpec.Send} (hd : dw6.outputs = .send d :: dw6.outputs.tail) :
    ClientTransition drainClient exampleEntropy dw6 .drain (.output (some (.send d))) dw7 :=
  .step (.drain _ _ _ hd) (.step (.choose _ offerMessage dw6r_due (by decide) (by decide)
    (by decide) dw6r_room) (.done _ dw7_quiet))

/-- The same drain may be followed by the choice of the second offer: the
spec leaves the choice open. -/
theorem drain_second {d : DhcpEngineSpec.Send}
    (hd : dw6.outputs = .send d :: dw6.outputs.tail) :
    ClientTransition drainClient exampleEntropy dw6 .drain (.output (some (.send d))) dw7b :=
  .step (.drain _ _ _ hd) (.step (.choose _ offerMessageB dw6r_due (by decide) (by decide)
    (by decide) dw6r_room) (.done _ dw7b_quiet))

/-! ## The run through the Interface -/

/-- Witness run 10, the choice made after a drain: boot and start with
the DHCPDISCOVER left queued, receive the DHCPOFFERs of 192.0.2.1 and
192.0.2.2 from their payloads, the retransmission queues a second
DHCPDISCOVER, and the tick to the end of the collection window leaves
the choice waiting for room (the state after it is `dw6`, the offers still
collected, nothing chosen). The drain returns the first DHCPDISCOVER and
has two allowed successors, `dw7` and `dw7b`, which differ; the translated
client takes `dw7`, the first acceptable offer: REQUESTING with the
DHCPREQUEST to 192.0.2.1. -/
theorem drain_chooses (enc : Dhcp.Interface.Encoder) :
    ∃ s1 s2 s3 s4 s5 s6 s7 d,
      (drainEngine enc).step exampleEntropy (drainEngine enc).start (.command (.boot none)) =
        (some .consumed, some s1) ∧
      (drainEngine enc).step exampleEntropy (some s1) (.tick 1000) = (some .consumed, some s2) ∧
      (drainEngine enc).view (some s2) = dw2 ∧
      (drainEngine enc).receive offerPayload = some offerMessage ∧
      (drainEngine enc).step exampleEntropy (some s2) (.receive offerMessage) =
        (some .consumed, some s3) ∧
      (drainEngine enc).receive offerPayloadB = some offerMessageB ∧
      (drainEngine enc).step exampleEntropy (some s3) (.receive offerMessageB) =
        (some .consumed, some s4) ∧
      (drainEngine enc).view (some s4) = dw4 ∧ dw4.offers = [offerMessage, offerMessageB] ∧
      (drainEngine enc).step exampleEntropy (some s4) (.tick 3000) = (some .consumed, some s5) ∧
      (drainEngine enc).step exampleEntropy (some s5) (.tick 2000) = (some .consumed, some s6) ∧
      (drainEngine enc).view (some s6) = dw6 ∧
      DhcpEngineSpec.timerKind drainClient dw6 = some .choose ∧
      ¬ DhcpEngineSpec.ClientOutputRoom drainClient dw6 ∧ dw6.chosen = none ∧
      dw6.phase = .selecting ∧
      d.message.msgType = .discover ∧
      ClientTransition drainClient exampleEntropy dw6 .drain (.output (some (.send d))) dw7 ∧
      ClientTransition drainClient exampleEntropy dw6 .drain (.output (some (.send d))) dw7b ∧
      dw7 ≠ dw7b ∧
      (drainEngine enc).step exampleEntropy (some s6) .drain =
        (some (.output (some (.send d))), some s7) ∧
      (drainEngine enc).Reachable drainClient exampleEntropy (some s7) ∧
      (drainEngine enc).view (some s7) = dw7 ∧
      dw7 = DhcpEngineSpec.chooseOffer drainClient exampleEntropy
        { dw6 with outputs := dw6.outputs.tail } offerMessage ∧
      dw7.phase = .requesting ∧ dw7.chosen = some offerMessage := by
  have hs := drainEngine_supported enc
  have h0 := DhcpEngineSpec.Interface.Client.Reachable.start (impl := drainEngine enc)
    (c := drainClient) (r := exampleEntropy)
  obtain ⟨s0, acts0, os0, hst0, hr0⟩ := reachable_reached enc hs h0
  have hv0 : viewOf _ _ drainClient (some s0) = ({} : ClientState) := by
    have := rust_start (OFFERS := usizeOf drainClient.offerCapacity)
      (OUT := usizeOf drainClient.outputCapacity) (c := drainClient) enc
    rw [← this]
    exact congrArg _ hst0.symm
  rw [hv0] at hr0
  rw [hst0] at h0
  -- 1. The boot and the start; the DHCPDISCOVER stays queued.
  obtain ⟨o1, s1, he1, ht1, hr1, hreach1⟩ := advance hr0 h0 (x := .command (.boot none))
    (within_of (by decide)) trivial ⟨_, _, drain_boot_enabled⟩
  obtain ⟨rfl, hv1⟩ := drain_boot_only ht1
  rw [hv1] at hr1
  obtain ⟨o2, s2, he2, ht2, hr2, hreach2⟩ := advance hr1 hreach1 (x := .tick 1000)
    (within_of (by decide)) trivial ⟨_, _, drain_start_enabled⟩
  obtain ⟨rfl, hv2⟩ := drain_start_only ht2
  rw [hv2] at hr2
  -- 2. The two offers.
  obtain ⟨hconf, hwire⟩ := offer_conforms
  obtain ⟨o3, s3, he3, ht3, hr3, hreach3⟩ := advance hr2 hreach2 (x := .receive offerMessage)
    (within_of (by decide))
    ⟨offerPayload, offerWire, DhcpEngineSpec.Interface.Deliverable.of_conforms hconf, hwire⟩
    ⟨_, _, drain_recvA_enabled⟩
  obtain ⟨rfl, hv3⟩ := collect_only dw2_quiet dw2_room (by decide) (by decide) dw3_quiet ht3
  rw [hv3] at hr3
  obtain ⟨hconfB, hwireB⟩ := offerB_conforms
  obtain ⟨o4, s4, he4, ht4, hr4, hreach4⟩ := advance hr3 hreach3 (x := .receive offerMessageB)
    (within_of (by decide))
    ⟨offerPayloadB, offerWireB, DhcpEngineSpec.Interface.Deliverable.of_conforms hconfB, hwireB⟩
    ⟨_, _, drain_recvB_enabled⟩
  obtain ⟨rfl, hv4⟩ := collect_only dw3_quiet dw3_room (by decide) (by decide) dw4_quiet ht4
  rw [hv4] at hr4
  have hrecvA : (drainEngine enc).receive offerPayload = some offerMessage := by
    obtain ⟨rd, hrd, -, -⟩ := id hconf
    exact receive_conforming _ _ _ (fits_usize (decode_length hrd).2) hconf hwire
  have hrecvB : (drainEngine enc).receive offerPayloadB = some offerMessageB := by
    obtain ⟨rd, hrd, -, -⟩ := id hconfB
    exact receive_conforming _ _ _ (fits_usize (decode_length hrd).2) hconfB hwireB
  -- 3. The retransmission.
  obtain ⟨o5, s5, he5, ht5, hr5, hreach5⟩ := advance hr4 hreach4 (x := .tick 3000)
    (within_of (by decide)) trivial ⟨_, _, drain_retry_enabled⟩
  obtain ⟨rfl, hv5⟩ := drain_retry_only ht5
  rw [hv5] at hr5
  -- 4. The end of the window: the choice waits for room.
  obtain ⟨o6, s6, he6, ht6, hr6, hreach6⟩ := advance hr5 hreach5 (x := .tick 2000)
    (within_of (by decide)) trivial ⟨_, _, drain_wait_enabled⟩
  obtain ⟨rfl, hv6⟩ := drain_wait_only ht6
  rw [hv6] at hr6
  -- 5. The drain makes room; the Rust takes the first offer.
  obtain ⟨d, hd, hdk⟩ := dw6_head
  obtain ⟨o7, s7, he7, -, -, hreach7⟩ := advance hr6 hreach6 (x := .drain)
    (within_of (by decide)) trivial ⟨_, _, drain_first hd⟩
  obtain ⟨rfl, hp7⟩ := rust_drain_chooses hr6 hd he7 dw6r_due dw6r_room dw6_first
  have hv7 : viewOf _ _ drainClient (some s7) = dw7 :=
    Settled.pump_eq (Or.inl dw7_quiet) hp7.pump
  rw [hst0]
  exact ⟨s1, s2, s3, s4, s5, s6, s7, d, he1, he2, hv2, hrecvA, he3, hrecvB, he4, hv4, dw4_offers,
    he5, he6, hv6, dw6_due, dw6_full, by decide, by decide, hdk, drain_first hd, drain_second hd,
    dw7_differ, he7, hreach7, hv7, rfl, dw7_state.1, dw7_state.2.1⟩

end Witness

end DhcpClient

#print axioms DhcpClient.Witness.drain_chooses
