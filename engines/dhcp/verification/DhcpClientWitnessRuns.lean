import DhcpClientWitness

/-! # Witness runs 3, 4, 5 and a stale probe (brief witness runs)

More runs of `engine enc exampleClient` through the Interface, each
continuing a state that `DhcpClientWitness` reaches from the client's
start, each step through `advance` (the Rust call is the spec transition
and the new client is reachable) with the spec step pinned by an `_only`
inversion:

* `nak_restart` (brief run 3): from REQUESTING (`w5`, after the
  DHCPREQUEST is drained) a DHCPNAK from concrete payload bytes is
  consumed, and the client is in INIT with its restart one second later
  (RFC 2131 sections 3.1 and 4.4.1; the start delay draw is 0);
* `decline_restart` (brief run 4): from the address check (`w7`) the probe
  answers InUse: a DHCPDECLINE is queued and the client is in INIT
  (RFC 2131 section 4.4.1). The DHCPDECLINE is drained; the client waits
  ten seconds plus the one-second start delay (RFC 2131 section 3.1 item
  5), and a tick of 11 s starts discovery again: SELECTING with a
  DHCPDISCOVER queued;
* `inform_run` (brief run 5): from the released, STOPPED client (`w13`),
  `command (inform 192.0.2.10)` queues a DHCPINFORM (RFC 2131 section
  3.4); its drain returns it, the server's DHCPACK from concrete bytes
  is consumed, and the client is INFORMED with the configuration notice,
  which the next drain returns;
* `stale_probe` (brief run 8, a stale probe): at the address check a
  probe result for another address is consumed and changes nothing. -/

set_option maxRecDepth 4096

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

namespace DhcpClient

namespace Witness

open DhcpEngineSpec (ClientState ClientAction ClientObservation ClientTransition ClientPump
  ClientTimer ClientOperation)
open DhcpEngineSpec.Satisfiable (exampleClient exampleEntropy ethernetPayload)

/-- A reachable client whose view is `w` is a reached client at `w`. -/
theorem reached_of (enc : Dhcp.Interface.Encoder) {st : Option (Client (Slice U8)
    (usizeOf exampleClient.offerCapacity) (usizeOf exampleClient.outputCapacity))}
    {w : ClientState} (hreach : (impl enc).Reachable exampleClient exampleEntropy st)
    (hv : (impl enc).view st = w) :
    ∃ s acts os, st = some s ∧
      Reached Examples.readSlice exampleClient exampleEntropy s w acts os := by
  obtain ⟨s, acts, os, rfl, hr⟩ := reachable_reached enc (Examples.example_supported enc).2 hreach
  exact ⟨s, acts, os, rfl, hv ▸ hr⟩

/-- A tick that runs exactly one timer, from a state with room, into a
quiet state, is that timer and nothing else. -/
theorem tick_gen {s t : ClientState} {ms : Nat} {k : DhcpEngineSpec.TimerKind}
    (hk : DhcpEngineSpec.timerKind exampleClient { s with now := s.now + ms } = some k)
    (hroom : DhcpEngineSpec.ClientOutputRoom exampleClient { s with now := s.now + ms })
    (ht : ClientTimer exampleClient exampleEntropy { s with now := s.now + ms } t)
    (huniq : ∀ t', ClientTimer exampleClient exampleEntropy { s with now := s.now + ms } t' →
      t' = t)
    (hq : DhcpEngineSpec.timerKind exampleClient t = none) :
    ClientTransition exampleClient exampleEntropy s (.tick ms) .consumed t ∧
    ∀ o u, ClientTransition exampleClient exampleEntropy s (.tick ms) o u →
      o = .consumed ∧ u = t := by
  refine ⟨.step (.tick (.current (.step ht (.done _ hq)))) (.done _ hq), fun o u h => ?_⟩
  obtain ⟨op, hp⟩ := h
  cases op with
  | tick hadv =>
    obtain ⟨hp0⟩ := hadv
    cases hp0 with
    | done _ hk' => rw [hk] at hk'; cases hk'
    | full _ hnr => exact absurd hroom hnr
    | step ht' hp' =>
      rw [huniq _ ht'] at hp'
      rw [pump_quiet hq hp'] at hp
      exact ⟨rfl, pump_quiet hq hp⟩

/-! ## Run 3: a DHCPNAK while REQUESTING -/

/-- The server's DHCPNAK on the wire: 'op' BOOTREPLY, xid 0x12345678,
chaddr 02:00:00:00:00:01, message type 6, server identifier 192.0.2.1. -/
def nakPayload : Dhcp.Bytes :=
  ethernetPayload 2 false [0, 0, 0, 0] [53, 1, 6, 54, 4, 192, 0, 2, 1, 255]

def nakWire : Dhcp.Message :=
  ((Dhcp.decode nakPayload).toOption.getD ⟨Dhcp.Examples.discoverMessage, [], []⟩).msg

/-- The DHCPNAK as the engine reads it. -/
def nakMessage : DhcpEngineSpec.Message where
  msgType := .nak
  htype := 1
  hwAddr := [2, 0, 0, 0, 0, 1]
  xid := 0x12345678
  serverId := some 0xc0000201

theorem nak_conforms :
    Dhcp.Conforms nakPayload nakWire ∧
    DhcpEngineSpec.Interface.ofWire nakWire = some nakMessage := by
  refine ⟨⟨(Dhcp.decode nakPayload).toOption.getD ⟨Dhcp.Examples.discoverMessage, [], []⟩,
    ?_, rfl, ?_⟩, ?_⟩
  · with_unfolding_all rfl
  · decide +kernel
  · decide +kernel

/-- After the DHCPNAK: INIT, restarting. -/
def wn : ClientState := DhcpEngineSpec.nakClient exampleEntropy w5

theorem wn_quiet : DhcpEngineSpec.timerKind exampleClient wn = none := by decide
theorem wn_state : wn.phase = .init ∧ wn.nextAt = some (w5.now + 1000) ∧ wn.outputs = [] ∧
    wn.lease = none ∧ wn.candidate = none := by decide
theorem nak_actionable : DhcpEngineSpec.actionable exampleClient w5 nakMessage = true := by
  decide

theorem nak_enabled : ClientTransition exampleClient exampleEntropy w5
    (.receive nakMessage) .consumed wn :=
  .step (.receive (.done _ w5_quiet) w5_room
    (.nak _ _ nak_actionable (by decide) (by decide) rfl)) (.done _ wn_quiet)

theorem nak_only {o : ClientObservation} {t : ClientState}
    (h : ClientTransition exampleClient exampleEntropy w5 (.receive nakMessage) o t) :
    o = .consumed ∧ t = wn := by
  obtain ⟨op, hp⟩ := h
  cases op with
  | receive hp0 _ hin =>
    rw [pump_quiet w5_quiet hp0] at hin
    cases hin with
    | discard ha => rw [nak_actionable] at ha; cases ha
    | offer _ hph => rw [w5_phase] at hph; cases hph
    | inform _ hph => rw [w5_phase] at hph; cases hph
    | nak => exact ⟨rfl, pump_quiet wn_quiet hp⟩
    | ack _ _ _ _ hty _ => cases hty
  | fullReceive hp0 hnr =>
    rw [pump_quiet w5_quiet hp0] at hnr
    exact absurd w5_room hnr

/-- The reached client at `w5` (run 1, after the DHCPREQUEST is drained). -/
theorem at_w5 (enc : Dhcp.Interface.Encoder) :
    ∃ s acts os, (impl enc).Reachable exampleClient exampleEntropy (some s) ∧
      Reached Examples.readSlice exampleClient exampleEntropy s w5 acts os := by
  obtain ⟨-, st5, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreach5, hv5, -⟩ := lease_bound enc
  obtain ⟨s, acts, os, rfl, hr⟩ := reached_of enc hreach5 hv5
  exact ⟨s, acts, os, hreach5, hr⟩

/-- Witness run 3: from REQUESTING, the adapter decodes the DHCPNAK from
its payload, and the step is consumed: the client is in INIT with no
lease or candidate, nothing queued, and its restart one second on. -/
theorem nak_restart (enc : Dhcp.Interface.Encoder) :
    ∃ s5 s5', (impl enc).Reachable exampleClient exampleEntropy (some s5) ∧
      (impl enc).view (some s5) = w5 ∧ w5.phase = .requesting ∧
      (impl enc).receive nakPayload = some nakMessage ∧
      (impl enc).step exampleEntropy (some s5) (.receive nakMessage) =
        (some .consumed, some s5') ∧
      (impl enc).Reachable exampleClient exampleEntropy (some s5') ∧
      (impl enc).view (some s5') = wn ∧
      wn.phase = .init ∧ wn.nextAt = some (w5.now + 1000) ∧ wn.outputs = [] ∧
      wn.lease = none ∧ wn.candidate = none := by
  have hs := (Examples.example_supported enc).2
  obtain ⟨s5, acts, os, hreach5, hr5⟩ := at_w5 enc
  obtain ⟨hconf, hwire⟩ := nak_conforms
  obtain ⟨o, s', he, ht, -, hreach'⟩ := advance hs hr5 hreach5 (x := .receive nakMessage)
    (within_of (by decide))
    ⟨nakPayload, nakWire, DhcpEngineSpec.Interface.Deliverable.of_conforms hconf, hwire⟩
    ⟨_, _, nak_enabled⟩
  obtain ⟨rfl, hv⟩ := nak_only ht
  have hrecv : (impl enc).receive nakPayload = some nakMessage := by
    obtain ⟨rd, hrd, -, -⟩ := id hconf
    exact receive_conforming _ _ _ (fits_usize (decode_length hrd).2) hconf hwire
  exact ⟨s5, s', hreach5, viewOf_related hr5.related, w5_phase, hrecv, he, hreach', hv,
    wn_state⟩

/-! ## Run 4: the address is in use -/

/-- After the probe answers InUse: the DHCPDECLINE queued, INIT. -/
def wd : ClientState := DhcpEngineSpec.declineClient exampleClient exampleEntropy w7 x7.lease

/-- After the DHCPDECLINE is drained. -/
def wd2 : ClientState := { wd with outputs := [] }

/-- After the restart: SELECTING, a DHCPDISCOVER queued. -/
def wd3 : ClientState := DhcpEngineSpec.startClient exampleClient exampleEntropy
  { wd2 with now := wd2.now + 11000 }

theorem wd_quiet : DhcpEngineSpec.timerKind exampleClient wd = none := by decide
theorem wd_drain : ∃ d, wd.outputs = [.send d] ∧ d.message.msgType = .decline ∧
    d.message.requestedIp = some offered ∧
    DhcpEngineSpec.timerKind exampleClient { wd with outputs := [] } = none :=
  ⟨_, rfl, by decide, by decide, by decide⟩
theorem wd_state : wd.phase = .init ∧ wd.nextAt = some (w7.now + 11000) ∧ wd.lease = none ∧
    wd.candidate = none := by decide
theorem wd2_due : DhcpEngineSpec.timerKind exampleClient { wd2 with now := wd2.now + 11000 } =
    some .start := by decide
theorem wd2_room : DhcpEngineSpec.ClientOutputRoom exampleClient
    { wd2 with now := wd2.now + 11000 } := by decide
theorem wd3_quiet : DhcpEngineSpec.timerKind exampleClient wd3 = none := by decide
theorem wd3_state : wd3.phase = .selecting ∧ ∃ d, wd3.outputs = [.send d] ∧
    d.message.msgType = .discover := ⟨by decide, _, rfl, by decide⟩

theorem conflict_enabled : ClientTransition exampleClient exampleEntropy w7
    (.probe offered .inUse) .consumed wd :=
  .step (.conflict (.done _ w7_quiet) w7_candidate x7_address w7_room) (.done _ wd_quiet)

theorem conflict_only {o : ClientObservation} {t : ClientState}
    (h : ClientTransition exampleClient exampleEntropy w7 (.probe offered .inUse) o t) :
    o = .consumed ∧ t = wd := by
  obtain ⟨op, hp⟩ := h
  cases op with
  | conflict hp0 hc _ _ =>
    obtain rfl := pump_quiet w7_quiet hp0
    rw [w7_candidate] at hc
    cases hc
    exact ⟨rfl, pump_quiet wd_quiet hp⟩
  | fullProbe hp0 _ _ hnr =>
    rw [pump_quiet w7_quiet hp0] at hnr
    exact absurd w7_room hnr
  | staleProbe hp0 hall =>
    rw [pump_quiet w7_quiet hp0] at hall
    exact absurd x7_address (hall x7 w7_candidate)

/-- The restart tick: the start timer, and nothing else. -/
theorem restart_tick :
    ClientTransition exampleClient exampleEntropy wd2 (.tick 11000) .consumed wd3 ∧
    ∀ o u, ClientTransition exampleClient exampleEntropy wd2 (.tick 11000) o u →
      o = .consumed ∧ u = wd3 :=
  tick_gen wd2_due wd2_room (.start _ wd2_due wd2_room)
    (fun _ h => (DhcpEngineSpec.Satisfiable.timer_start wd2_due wd2_room).1 h) wd3_quiet

/-- The reached client at `w7` (run 1, the address check drained). -/
theorem at_w7 (enc : Dhcp.Interface.Encoder) :
    ∃ s acts os, (impl enc).Reachable exampleClient exampleEntropy (some s) ∧
      Reached Examples.readSlice exampleClient exampleEntropy s w7 acts os := by
  obtain ⟨-, -, -, st7, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreach7, hv7,
    -⟩ := lease_bound enc
  obtain ⟨s, acts, os, rfl, hr⟩ := reached_of enc hreach7 hv7
  exact ⟨s, acts, os, hreach7, hr⟩

/-- Witness run 4: at the address check the probe answers InUse; the
step is consumed and the client is in INIT with a DHCPDECLINE for the
address queued and its restart 11 s on. The drain returns the
DHCPDECLINE; a tick of 11 s runs the start timer: SELECTING with a
DHCPDISCOVER queued. -/
theorem decline_restart (enc : Dhcp.Interface.Encoder) :
    ∃ s7 s7' s7'' s7''' d,
      (impl enc).Reachable exampleClient exampleEntropy (some s7) ∧
      (impl enc).view (some s7) = w7 ∧
      (impl enc).step exampleEntropy (some s7) (.probe offered .inUse) =
        (some .consumed, some s7') ∧
      (impl enc).Reachable exampleClient exampleEntropy (some s7') ∧
      (impl enc).view (some s7') = wd ∧
      wd.phase = .init ∧ wd.nextAt = some (w7.now + 11000) ∧ wd.lease = none ∧
      (impl enc).step exampleEntropy (some s7') .drain =
        (some (.output (some (.send d))), some s7'') ∧
      d.message.msgType = .decline ∧ d.message.requestedIp = some offered ∧
      (impl enc).Reachable exampleClient exampleEntropy (some s7'') ∧
      (impl enc).view (some s7'') = wd2 ∧
      (impl enc).step exampleEntropy (some s7'') (.tick 11000) =
        (some .consumed, some s7''') ∧
      (impl enc).Reachable exampleClient exampleEntropy (some s7''') ∧
      (impl enc).view (some s7''') = wd3 ∧ wd3.phase = .selecting := by
  have hs := (Examples.example_supported enc).2
  obtain ⟨s7, acts, os, hreach7, hr7⟩ := at_w7 enc
  obtain ⟨o1, s1, he1, ht1, hr1, hreach1⟩ := advance hs hr7 hreach7 (x := .probe offered .inUse)
    (within_of (by decide)) trivial ⟨_, _, conflict_enabled⟩
  obtain ⟨rfl, hv1⟩ := conflict_only ht1
  rw [hv1] at hr1
  obtain ⟨d, hd, hdk, hdip, hq⟩ := wd_drain
  have hd2 := drain_gen (r := exampleEntropy) hd hq
  obtain ⟨o2, s2, he2, ht2, hr2, hreach2⟩ := advance hs hr1 hreach1 (x := .drain)
    (within_of (by decide)) trivial ⟨_, _, hd2.1⟩
  obtain ⟨rfl, hv2⟩ := hd2.2 _ _ ht2
  rw [hv2] at hr2
  obtain ⟨o3, s3, he3, ht3, -, hreach3⟩ := advance hs hr2 hreach2 (x := .tick 11000)
    (within_of (show wd2.now + 11000 ≤ limit ∧ wd2.entropyIndex ≤ limit ∧ wd2.tries ≤ limit
      by decide)) trivial ⟨_, _, restart_tick.1⟩
  obtain ⟨rfl, hv3⟩ := restart_tick.2 _ _ ht3
  obtain ⟨h1, h2, h3, -⟩ := wd_state
  exact ⟨s7, s1, s2, s3, d, hreach7, viewOf_related hr7.related, he1, hreach1, hv1, h1, h2, h3,
    he2, hdk, hdip, hreach2, hv2, he3, hreach3, hv3, wd3_state.1⟩

/-! ## Run 8, a stale probe -/

/-- Another address than the one being checked: 192.0.2.11. -/
def other : Dhcp.IPv4 := 0xc000020b

theorem stale_enabled : ClientTransition exampleClient exampleEntropy w7
    (.probe other .clear) .consumed w7 :=
  .step (.staleProbe (.done _ w7_quiet) (fun x hx => by
    rw [w7_candidate] at hx
    cases hx
    rw [x7_address]
    decide)) (.done _ w7_quiet)

theorem stale_only {o : ClientObservation} {t : ClientState}
    (h : ClientTransition exampleClient exampleEntropy w7 (.probe other .clear) o t) :
    o = .consumed ∧ t = w7 := by
  obtain ⟨op, hp⟩ := h
  cases op with
  | clear hp0 hc ha _ =>
    obtain rfl := pump_quiet w7_quiet hp0
    rw [w7_candidate] at hc
    cases hc
    rw [x7_address] at ha
    cases ha
  | fullProbe hp0 hc ha _ =>
    obtain rfl := pump_quiet w7_quiet hp0
    rw [w7_candidate] at hc
    cases hc
    rw [x7_address] at ha
    cases ha
  | staleProbe hp0 _ =>
    obtain rfl := pump_quiet w7_quiet hp0
    exact ⟨rfl, pump_quiet w7_quiet hp⟩

/-- Witness run 8, a stale probe: at the address check a Clear result for
another address is consumed, and the client stands for the same state. -/
theorem stale_probe (enc : Dhcp.Interface.Encoder) :
    ∃ s7 s7', (impl enc).Reachable exampleClient exampleEntropy (some s7) ∧
      (impl enc).view (some s7) = w7 ∧
      (impl enc).step exampleEntropy (some s7) (.probe other .clear) =
        (some .consumed, some s7') ∧
      (impl enc).Reachable exampleClient exampleEntropy (some s7') ∧
      (impl enc).view (some s7') = w7 := by
  have hs := (Examples.example_supported enc).2
  obtain ⟨s7, acts, os, hreach7, hr7⟩ := at_w7 enc
  obtain ⟨o1, s1, he1, ht1, -, hreach1⟩ := advance hs hr7 hreach7 (x := .probe other .clear)
    (within_of (by decide)) trivial ⟨_, _, stale_enabled⟩
  obtain ⟨rfl, hv1⟩ := stale_only ht1
  exact ⟨s7, s1, hreach7, viewOf_related hr7.related, he1, hreach1, hv1⟩

end Witness

end DhcpClient

#print axioms DhcpClient.Witness.nak_conforms
#print axioms DhcpClient.Witness.nak_restart
#print axioms DhcpClient.Witness.decline_restart
#print axioms DhcpClient.Witness.stale_probe
