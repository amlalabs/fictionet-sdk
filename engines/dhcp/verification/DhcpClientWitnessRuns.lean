import DhcpClientWitness

/-! # Witness runs 2, 3, 4, 5 and a stale probe (brief witness runs)

More runs of `engine enc exampleClient` through the Interface, each
continuing a state that `DhcpClientWitness` reaches from the client's
start, each step through `advance` (the Rust call is the spec transition
and the new client is reachable) with the spec step pinned by an `_only`
inversion:

* `renew_then_expire` (brief run 2): from run 1's BOUND client a tick to
  T1 starts the renewal (RENEWING, a DHCPREQUEST from the address, RFC
  2131 section 4.4.5), drained; the server's DHCPACK from concrete bytes
  renews the lease (BOUND, a new lease), its notice drained. A tick to
  the new T1 renews again, the DHCPREQUEST is drained and no ACK comes;
  a tick to the lease's expiry ends it: INIT with no lease and no
  address, the stop notice drained;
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

/-! ## Run 5: DHCPINFORM -/

/-- After `command (inform 192.0.2.10)`: INFORMING, the DHCPINFORM queued. -/
def wi1 : ClientState := DhcpEngineSpec.startInform exampleClient exampleEntropy w13 offered

/-- After the DHCPINFORM is drained. -/
def wi2 : ClientState := { wi1 with outputs := [] }

/-- After the server's DHCPACK: INFORMED, the configuration notice queued. -/
def wi3 : ClientState :=
  DhcpEngineSpec.informAck exampleClient wi2 DhcpEngineSpec.Satisfiable.ackMessage

/-- After the notice is drained. -/
def wi4 : ClientState := { wi3 with outputs := [] }

theorem wi1_quiet : DhcpEngineSpec.timerKind exampleClient wi1 = none := by decide
theorem wi1_drain : ∃ d, wi1.outputs = [.send d] ∧ d.message.msgType = .inform ∧
    d.message.ciaddr = offered ∧ DhcpEngineSpec.timerKind exampleClient wi2 = none :=
  ⟨_, rfl, by decide, by decide, by decide⟩
theorem wi1_phase : wi1.phase = .informing := by decide
theorem wi2_phase : wi2.phase = .informing := by decide
theorem wi2_quiet : DhcpEngineSpec.timerKind exampleClient wi2 = none := by decide
theorem wi2_room : DhcpEngineSpec.ClientRoom exampleClient wi2 := by decide
theorem wi3_quiet : DhcpEngineSpec.timerKind exampleClient wi3 = none := by decide
theorem wi3_drain : ∃ n, wi3.outputs = [.notice n] ∧
    DhcpEngineSpec.timerKind exampleClient wi4 = none :=
  ⟨_, rfl, by decide⟩
theorem wi3_phase : wi3.phase = .informed := by decide
theorem inform_actionable :
    DhcpEngineSpec.actionable exampleClient wi2 DhcpEngineSpec.Satisfiable.ackMessage = true := by
  decide

theorem inform_enabled : ClientTransition exampleClient exampleEntropy w13
    (.command (.inform offered)) .consumed wi1 :=
  .step (.inform (.done _ w13_quiet) w13_stopped (by decide) w13_room) (.done _ wi1_quiet)

theorem inform_only {o : ClientObservation} {t : ClientState}
    (h : ClientTransition exampleClient exampleEntropy w13 (.command (.inform offered)) o t) :
    o = .consumed ∧ t = wi1 := by
  obtain ⟨op, hp⟩ := h
  cases op with
  | inform hp0 _ _ _ =>
    obtain rfl := pump_quiet w13_quiet hp0
    exact ⟨rfl, pump_quiet wi1_quiet hp⟩
  | busy hp0 hnr =>
    obtain rfl := pump_quiet w13_quiet hp0
    exact absurd w13_room hnr

theorem inform_ack_enabled : ClientTransition exampleClient exampleEntropy wi2
    (.receive DhcpEngineSpec.Satisfiable.ackMessage) .consumed wi3 :=
  .step (.receive (.done _ wi2_quiet) wi2_room (.inform _ _ inform_actionable wi2_phase))
    (.done _ wi3_quiet)

theorem inform_ack_only {o : ClientObservation} {t : ClientState}
    (h : ClientTransition exampleClient exampleEntropy wi2
      (.receive DhcpEngineSpec.Satisfiable.ackMessage) o t) :
    o = .consumed ∧ t = wi3 := by
  obtain ⟨op, hp⟩ := h
  cases op with
  | receive hp0 _ hin =>
    rw [pump_quiet wi2_quiet hp0] at hin
    cases hin with
    | discard ha => rw [inform_actionable] at ha; cases ha
    | offer _ hph => rw [wi2_phase] at hph; cases hph
    | inform => exact ⟨rfl, pump_quiet wi3_quiet hp⟩
    | nak _ _ hni _ => exact absurd wi2_phase hni
    | ack _ _ _ hni _ _ => exact absurd wi2_phase hni
  | fullReceive hp0 hnr =>
    rw [pump_quiet wi2_quiet hp0] at hnr
    exact absurd wi2_room hnr

/-- The reached client at `w13` (run 7, released and drained). -/
theorem at_w13 (enc : Dhcp.Interface.Encoder) :
    ∃ s acts os, (impl enc).Reachable exampleClient exampleEntropy (some s) ∧
      Reached Examples.readSlice exampleClient exampleEntropy s w13 acts os := by
  obtain ⟨-, -, -, st13, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreach13,
    hv13, -⟩ := release_after_bound enc
  obtain ⟨s, acts, os, rfl, hr⟩ := reached_of enc hreach13 hv13
  exact ⟨s, acts, os, hreach13, hr⟩

/-- Witness run 5: from the released, STOPPED client, `command (inform
192.0.2.10)` is consumed (INFORMING); the drain returns the DHCPINFORM
with 'ciaddr' 192.0.2.10 (RFC 2131 section 3.4); the server's DHCPACK,
decoded from its payload, is consumed (INFORMED); the drain returns the
configuration notice. -/
theorem inform_run (enc : Dhcp.Interface.Encoder) :
    ∃ s13 s1 s2 s3 s4 d n,
      (impl enc).Reachable exampleClient exampleEntropy (some s13) ∧
      (impl enc).view (some s13) = w13 ∧
      (impl enc).step exampleEntropy (some s13) (.command (.inform offered)) =
        (some .consumed, some s1) ∧
      (impl enc).Reachable exampleClient exampleEntropy (some s1) ∧
      (impl enc).view (some s1) = wi1 ∧ wi1.phase = .informing ∧
      (impl enc).step exampleEntropy (some s1) .drain =
        (some (.output (some (.send d))), some s2) ∧
      d.message.msgType = .inform ∧ d.message.ciaddr = offered ∧
      (impl enc).Reachable exampleClient exampleEntropy (some s2) ∧
      (impl enc).view (some s2) = wi2 ∧
      (impl enc).receive DhcpEngineSpec.Satisfiable.ackPayload =
        some DhcpEngineSpec.Satisfiable.ackMessage ∧
      (impl enc).step exampleEntropy (some s2) (.receive DhcpEngineSpec.Satisfiable.ackMessage) =
        (some .consumed, some s3) ∧
      (impl enc).Reachable exampleClient exampleEntropy (some s3) ∧
      (impl enc).view (some s3) = wi3 ∧ wi3.phase = .informed ∧
      (impl enc).step exampleEntropy (some s3) .drain =
        (some (.output (some (.notice n))), some s4) ∧
      (impl enc).Reachable exampleClient exampleEntropy (some s4) ∧
      (impl enc).view (some s4) = wi4 := by
  have hs := (Examples.example_supported enc).2
  obtain ⟨s13, acts, os, hreach13, hr13⟩ := at_w13 enc
  obtain ⟨o1, s1, he1, ht1, hr1, hreach1⟩ := advance hs hr13 hreach13
    (x := .command (.inform offered)) (within_of (by decide)) trivial ⟨_, _, inform_enabled⟩
  obtain ⟨rfl, hv1⟩ := inform_only ht1
  rw [hv1] at hr1
  obtain ⟨d, hd, hdk, hdc, hq2⟩ := wi1_drain
  have hd2 := drain_gen (r := exampleEntropy) hd hq2
  obtain ⟨o2, s2, he2, ht2, hr2, hreach2⟩ := advance hs hr1 hreach1 (x := .drain)
    (within_of (by decide)) trivial ⟨_, _, hd2.1⟩
  obtain ⟨rfl, hv2⟩ := hd2.2 _ _ ht2
  rw [hv2] at hr2
  obtain ⟨hconf, hwire⟩ := ack_conforms
  obtain ⟨o3, s3, he3, ht3, hr3, hreach3⟩ := advance hs hr2 hreach2
    (x := .receive DhcpEngineSpec.Satisfiable.ackMessage)
    (within_of (show wi2.now + 0 ≤ limit ∧ wi2.entropyIndex ≤ limit ∧ wi2.tries ≤ limit
      by decide))
    ⟨_, ackWire, DhcpEngineSpec.Interface.Deliverable.of_conforms hconf, hwire⟩
    ⟨_, _, inform_ack_enabled⟩
  obtain ⟨rfl, hv3⟩ := inform_ack_only ht3
  rw [hv3] at hr3
  have hrecv : (impl enc).receive DhcpEngineSpec.Satisfiable.ackPayload =
      some DhcpEngineSpec.Satisfiable.ackMessage := by
    obtain ⟨rd, hrd, -, -⟩ := id hconf
    exact receive_conforming _ _ _ (fits_usize (decode_length hrd).2) hconf hwire
  obtain ⟨n, hn, hq4⟩ := wi3_drain
  have hd4 := drain_gen (r := exampleEntropy) hn hq4
  obtain ⟨o4, s4, he4, ht4, -, hreach4⟩ := advance hs hr3 hreach3 (x := .drain)
    (within_of (show wi3.now + 0 ≤ limit ∧ wi3.entropyIndex ≤ limit ∧ wi3.tries ≤ limit
      by decide)) trivial ⟨_, _, hd4.1⟩
  obtain ⟨rfl, hv4⟩ := hd4.2 _ _ ht4
  exact ⟨s13, s1, s2, s3, s4, d, n, hreach13, viewOf_related hr13.related, he1, hreach1, hv1,
    wi1_phase, he2, hdk, hdc, hreach2, hv2, hrecv, he3, hreach3, hv3, wi3_phase, he4, hreach4,
    hv4⟩

/-! ## Run 2: renewal at T1, then expiry after an unanswered renewal -/

/-- The expiry timer, with the lease `l`, is the only timer due. -/
theorem timer_expire_only {s t : ClientState} {l : DhcpEngineSpec.Lease}
    (hk : DhcpEngineSpec.timerKind exampleClient s = some .expire) (hl : s.lease = some l)
    (ht : ClientTimer exampleClient exampleEntropy s t) :
    t = DhcpEngineSpec.expireClient exampleEntropy s l := by
  cases ht <;> simp_all

/-- The lease run 1 binds. -/
def l10 : DhcpEngineSpec.Lease := x7.lease

/-- At T1 of the bound lease. -/
def wr0 : ClientState := { w10 with now := w10.now + ((l10.t1.getD 0) - w10.now) }

/-- RENEWING: the DHCPREQUEST to the server queued. -/
def wr1 : ClientState := DhcpEngineSpec.beginRenewal exampleClient exampleEntropy wr0 l10 false

/-- After the renewing DHCPREQUEST is drained. -/
def wr2 : ClientState := { wr1 with outputs := [] }

/-- The lease the renewing ACK gives. -/
def l3 : DhcpEngineSpec.Lease :=
  (DhcpEngineSpec.leaseFrom wr2.requestAt DhcpEngineSpec.Satisfiable.ackMessage).getD l10

/-- BOUND again, with the renewed lease and its notice queued. -/
def wr3 : ClientState :=
  DhcpEngineSpec.acceptAck exampleClient exampleEntropy wr2 DhcpEngineSpec.Satisfiable.ackMessage l3

/-- After the notice is drained. -/
def wr4 : ClientState := { wr3 with outputs := [] }

/-- The renewed lease. -/
def l4 : DhcpEngineSpec.Lease := wr4.lease.getD l10

/-- At T1 of the renewed lease. -/
def wr4' : ClientState := { wr4 with now := wr4.now + ((l4.t1.getD 0) - wr4.now) }

/-- RENEWING again, a DHCPREQUEST queued. -/
def wr5 : ClientState := DhcpEngineSpec.beginRenewal exampleClient exampleEntropy wr4' l4 false

/-- After that DHCPREQUEST is drained; no ACK comes. -/
def wr6 : ClientState := { wr5 with outputs := [] }

/-- At the renewed lease's expiry. -/
def wr6' : ClientState := { wr6 with now := wr6.now + ((l4.expires.getD 0) - wr6.now) }

/-- The lease expired: INIT, the stop notice queued. -/
def wr7 : ClientState := DhcpEngineSpec.expireClient exampleEntropy wr6' l4

/-- After the stop notice is drained. -/
def wr8 : ClientState := { wr7 with outputs := [] }

theorem wr0_due : DhcpEngineSpec.timerKind exampleClient wr0 = some .renew := by decide
theorem wr0_lease : wr0.lease = some l10 := by decide
theorem wr0_room : DhcpEngineSpec.ClientOutputRoom exampleClient wr0 := by decide
theorem wr1_quiet : DhcpEngineSpec.timerKind exampleClient wr1 = none := by decide
theorem wr1_drain : ∃ d, wr1.outputs = [.send d] ∧ d.message.msgType = .request ∧
    d.message.ciaddr = offered ∧ DhcpEngineSpec.timerKind exampleClient wr2 = none :=
  ⟨_, rfl, by decide, by decide, by decide⟩
theorem wr1_phase : wr1.phase = .renewing := by decide
theorem wr2_quiet : DhcpEngineSpec.timerKind exampleClient wr2 = none := by decide
theorem wr2_room : DhcpEngineSpec.ClientRoom exampleClient wr2 := by decide
theorem wr2_phase : wr2.phase = .renewing := by decide
theorem ack2_lease : DhcpEngineSpec.leaseFrom wr2.requestAt DhcpEngineSpec.Satisfiable.ackMessage =
    some l3 := by decide
theorem ack2_actionable :
    DhcpEngineSpec.actionable exampleClient wr2 DhcpEngineSpec.Satisfiable.ackMessage = true := by
  decide
theorem wr3_quiet : DhcpEngineSpec.timerKind exampleClient wr3 = none := by decide
theorem wr3_drain : ∃ n, wr3.outputs = [.notice n] ∧
    DhcpEngineSpec.timerKind exampleClient wr4 = none := ⟨_, rfl, by decide⟩
theorem wr3_state : wr3.phase = .bound ∧ wr3.lease = some l4 ∧ l4 ≠ l10 := by decide
theorem wr4_due : DhcpEngineSpec.timerKind exampleClient wr4' = some .renew := by decide
theorem wr4_lease : wr4'.lease = some l4 := by decide
theorem wr4_room : DhcpEngineSpec.ClientOutputRoom exampleClient wr4' := by decide
theorem wr5_quiet : DhcpEngineSpec.timerKind exampleClient wr5 = none := by decide
theorem wr5_drain : ∃ d, wr5.outputs = [.send d] ∧ d.message.msgType = .request ∧
    DhcpEngineSpec.timerKind exampleClient wr6 = none :=
  ⟨_, rfl, by decide, by decide⟩
theorem wr6_due : DhcpEngineSpec.timerKind exampleClient wr6' = some .expire := by decide
theorem wr6_lease : wr6'.lease = some l4 := by decide
theorem wr6_room : DhcpEngineSpec.ClientOutputRoom exampleClient wr6' := by decide
theorem wr7_quiet : DhcpEngineSpec.timerKind exampleClient wr7 = none := by decide
theorem wr7_drain : wr7.outputs = [.notice (.stopAddress offered)] ∧
    DhcpEngineSpec.timerKind exampleClient wr8 = none := ⟨by decide, by decide⟩
theorem wr8_state : wr8.phase = .init ∧ wr8.lease = none ∧ wr8.addresses = [] := by decide

theorem renew_ack_enabled : ClientTransition exampleClient exampleEntropy wr2
    (.receive DhcpEngineSpec.Satisfiable.ackMessage) .consumed wr3 :=
  .step (.receive (.done _ wr2_quiet) wr2_room
    (.ack _ _ _ ack2_actionable (by decide) (by decide) (by decide) ack2_lease)) (.done _ wr3_quiet)

theorem renew_ack_only {o : ClientObservation} {t : ClientState}
    (h : ClientTransition exampleClient exampleEntropy wr2
      (.receive DhcpEngineSpec.Satisfiable.ackMessage) o t) :
    o = .consumed ∧ t = wr3 := by
  obtain ⟨op, hp⟩ := h
  cases op with
  | receive hp0 _ hin =>
    rw [pump_quiet wr2_quiet hp0] at hin
    cases hin with
    | discard ha => rw [ack2_actionable] at ha; cases ha
    | offer _ hph => rw [wr2_phase] at hph; cases hph
    | inform _ hph => rw [wr2_phase] at hph; cases hph
    | nak _ _ _ hty => cases hty
    | ack l _ _ _ _ hl =>
      rw [ack2_lease] at hl
      cases hl
      exact ⟨rfl, pump_quiet wr3_quiet hp⟩
  | fullReceive hp0 hnr =>
    rw [pump_quiet wr2_quiet hp0] at hnr
    exact absurd wr2_room hnr

theorem renew_tick :
    ClientTransition exampleClient exampleEntropy w10 (.tick ((l10.t1.getD 0) - w10.now))
      .consumed wr1 ∧
    ∀ o u, ClientTransition exampleClient exampleEntropy w10 (.tick ((l10.t1.getD 0) - w10.now))
      o u → o = .consumed ∧ u = wr1 :=
  tick_gen wr0_due wr0_room (.renew _ _ wr0_due wr0_lease)
    (fun _ h => DhcpEngineSpec.Satisfiable.timer_renew wr0_due wr0_lease h) wr1_quiet

theorem renew_tick' :
    ClientTransition exampleClient exampleEntropy wr4 (.tick ((l4.t1.getD 0) - wr4.now))
      .consumed wr5 ∧
    ∀ o u, ClientTransition exampleClient exampleEntropy wr4 (.tick ((l4.t1.getD 0) - wr4.now))
      o u → o = .consumed ∧ u = wr5 :=
  tick_gen wr4_due wr4_room (.renew _ _ wr4_due wr4_lease)
    (fun _ h => DhcpEngineSpec.Satisfiable.timer_renew wr4_due wr4_lease h) wr5_quiet

theorem expire_tick :
    ClientTransition exampleClient exampleEntropy wr6 (.tick ((l4.expires.getD 0) - wr6.now))
      .consumed wr7 ∧
    ∀ o u, ClientTransition exampleClient exampleEntropy wr6
      (.tick ((l4.expires.getD 0) - wr6.now)) o u → o = .consumed ∧ u = wr7 :=
  tick_gen wr6_due wr6_room (.expire _ _ wr6_due wr6_lease)
    (fun _ h => timer_expire_only wr6_due wr6_lease h) wr7_quiet

/-- The reached client at `w10` (run 1, BOUND with an empty queue). -/
theorem at_w10 (enc : Dhcp.Interface.Encoder) :
    ∃ s acts os, (impl enc).Reachable exampleClient exampleEntropy (some s) ∧
      Reached Examples.readSlice exampleClient exampleEntropy s w10 acts os := by
  obtain ⟨-, -, -, -, -, -, st10, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, hreach10, hv10, -⟩ := lease_bound enc
  obtain ⟨s, acts, os, rfl, hr⟩ := reached_of enc hreach10 hv10
  exact ⟨s, acts, os, hreach10, hr⟩

/-- Witness run 2: from run 1's BOUND client, a tick to T1 starts the
renewal (RENEWING, a DHCPREQUEST from the address, RFC 2131 section
4.4.5); its drain returns it; the server's DHCPACK, decoded from its
payload, renews the lease (BOUND, a new lease), and the drain returns
the notice. A tick to the new T1 renews again and the drain returns the
DHCPREQUEST; no ACK comes, and a tick to the lease's expiry ends it:
INIT with no lease and no address, the stop notice drained. -/
theorem renew_then_expire (enc : Dhcp.Interface.Encoder) :
    ∃ s0 s1 s2 s3 s4 s5 s6 s7 s8 d1 d5 n3,
      (impl enc).Reachable exampleClient exampleEntropy (some s0) ∧
      (impl enc).view (some s0) = w10 ∧
      (impl enc).step exampleEntropy (some s0) (.tick ((l10.t1.getD 0) - w10.now)) =
        (some .consumed, some s1) ∧
      (impl enc).view (some s1) = wr1 ∧ wr1.phase = .renewing ∧
      (impl enc).step exampleEntropy (some s1) .drain =
        (some (.output (some (.send d1))), some s2) ∧
      d1.message.msgType = .request ∧ d1.message.ciaddr = offered ∧
      (impl enc).view (some s2) = wr2 ∧
      (impl enc).step exampleEntropy (some s2) (.receive DhcpEngineSpec.Satisfiable.ackMessage) =
        (some .consumed, some s3) ∧
      (impl enc).view (some s3) = wr3 ∧ wr3.phase = .bound ∧ wr3.lease = some l4 ∧ l4 ≠ l10 ∧
      (impl enc).step exampleEntropy (some s3) .drain =
        (some (.output (some (.notice n3))), some s4) ∧
      (impl enc).view (some s4) = wr4 ∧
      (impl enc).step exampleEntropy (some s4) (.tick ((l4.t1.getD 0) - wr4.now)) =
        (some .consumed, some s5) ∧
      (impl enc).view (some s5) = wr5 ∧
      (impl enc).step exampleEntropy (some s5) .drain =
        (some (.output (some (.send d5))), some s6) ∧
      d5.message.msgType = .request ∧
      (impl enc).view (some s6) = wr6 ∧
      (impl enc).step exampleEntropy (some s6) (.tick ((l4.expires.getD 0) - wr6.now)) =
        (some .consumed, some s7) ∧
      (impl enc).view (some s7) = wr7 ∧
      (impl enc).step exampleEntropy (some s7) .drain =
        (some (.output (some (.notice (.stopAddress offered)))), some s8) ∧
      (impl enc).Reachable exampleClient exampleEntropy (some s8) ∧
      (impl enc).view (some s8) = wr8 ∧
      wr8.phase = .init ∧ wr8.lease = none ∧ wr8.addresses = [] := by
  have hs := (Examples.example_supported enc).2
  obtain ⟨s0, acts, os, hreach0, hr0⟩ := at_w10 enc
  -- T1.
  obtain ⟨o1, s1, he1, ht1, hr1, hreach1⟩ := advance hs hr0 hreach0
    (x := .tick ((l10.t1.getD 0) - w10.now)) (within_of (by decide)) trivial
    ⟨_, _, renew_tick.1⟩
  obtain ⟨rfl, hv1⟩ := renew_tick.2 _ _ ht1
  rw [hv1] at hr1
  -- The renewing DHCPREQUEST.
  obtain ⟨d1, hd1, hdk1, hdc1, hq2⟩ := wr1_drain
  have hd2 := drain_gen (r := exampleEntropy) hd1 hq2
  obtain ⟨o2, s2, he2, ht2, hr2, hreach2⟩ := advance hs hr1 hreach1 (x := .drain)
    (within_of (by decide)) trivial ⟨_, _, hd2.1⟩
  obtain ⟨rfl, hv2⟩ := hd2.2 _ _ ht2
  rw [hv2] at hr2
  -- The DHCPACK.
  obtain ⟨hconf, hwire⟩ := ack_conforms
  obtain ⟨o3, s3, he3, ht3, hr3, hreach3⟩ := advance hs hr2 hreach2
    (x := .receive DhcpEngineSpec.Satisfiable.ackMessage)
    (within_of (show wr2.now + 0 ≤ limit ∧ wr2.entropyIndex ≤ limit ∧ wr2.tries ≤ limit
      by decide))
    ⟨_, ackWire, DhcpEngineSpec.Interface.Deliverable.of_conforms hconf, hwire⟩
    ⟨_, _, renew_ack_enabled⟩
  obtain ⟨rfl, hv3⟩ := renew_ack_only ht3
  rw [hv3] at hr3
  -- Its notice.
  obtain ⟨n3, hn3, hq4⟩ := wr3_drain
  have hd4 := drain_gen (r := exampleEntropy) hn3 hq4
  obtain ⟨o4, s4, he4, ht4, hr4, hreach4⟩ := advance hs hr3 hreach3 (x := .drain)
    (within_of (show wr3.now + 0 ≤ limit ∧ wr3.entropyIndex ≤ limit ∧ wr3.tries ≤ limit
      by decide)) trivial ⟨_, _, hd4.1⟩
  obtain ⟨rfl, hv4⟩ := hd4.2 _ _ ht4
  rw [hv4] at hr4
  -- The new T1.
  obtain ⟨o5, s5, he5, ht5, hr5, hreach5⟩ := advance hs hr4 hreach4
    (x := .tick ((l4.t1.getD 0) - wr4.now))
    (within_of (show wr4.now + ((l4.t1.getD 0) - wr4.now) ≤ limit ∧ wr4.entropyIndex ≤ limit ∧
      wr4.tries ≤ limit by decide)) trivial ⟨_, _, renew_tick'.1⟩
  obtain ⟨rfl, hv5⟩ := renew_tick'.2 _ _ ht5
  rw [hv5] at hr5
  -- The second DHCPREQUEST; no answer.
  obtain ⟨d5, hd5, hdk5, hq6⟩ := wr5_drain
  have hd6 := drain_gen (r := exampleEntropy) hd5 hq6
  obtain ⟨o6, s6, he6, ht6, hr6, hreach6⟩ := advance hs hr5 hreach5 (x := .drain)
    (within_of (show wr5.now + 0 ≤ limit ∧ wr5.entropyIndex ≤ limit ∧ wr5.tries ≤ limit
      by decide)) trivial ⟨_, _, hd6.1⟩
  obtain ⟨rfl, hv6⟩ := hd6.2 _ _ ht6
  rw [hv6] at hr6
  -- Expiry.
  obtain ⟨o7, s7, he7, ht7, hr7, hreach7⟩ := advance hs hr6 hreach6
    (x := .tick ((l4.expires.getD 0) - wr6.now))
    (within_of (show wr6.now + ((l4.expires.getD 0) - wr6.now) ≤ limit ∧
      wr6.entropyIndex ≤ limit ∧ wr6.tries ≤ limit by decide)) trivial ⟨_, _, expire_tick.1⟩
  obtain ⟨rfl, hv7⟩ := expire_tick.2 _ _ ht7
  rw [hv7] at hr7
  -- The stop notice.
  obtain ⟨hn7, hq8⟩ := wr7_drain
  have hd8 := drain_gen (r := exampleEntropy) hn7 hq8
  obtain ⟨o8, s8, he8, ht8, -, hreach8⟩ := advance hs hr7 hreach7 (x := .drain)
    (within_of (show wr7.now + 0 ≤ limit ∧ wr7.entropyIndex ≤ limit ∧ wr7.tries ≤ limit
      by decide)) trivial ⟨_, _, hd8.1⟩
  obtain ⟨rfl, hv8⟩ := hd8.2 _ _ ht8
  obtain ⟨h31, h32, h33⟩ := wr3_state
  obtain ⟨h81, h82, h83⟩ := wr8_state
  exact ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, d1, d5, n3, hreach0, viewOf_related hr0.related,
    he1, hv1, wr1_phase, he2, hdk1, hdc1, hv2, he3, hv3, h31, h32, h33, he4, hv4, he5, hv5, he6,
    hdk5, hv6, he7, hv7, he8, hreach8, hv8, h81, h82, h83⟩

/-! ## A run through a refusal (brief witness run 8, continued)

The refused `command renewEarly` of `renew_refused` leaves the client
reachable through the `refused` constructor of `Reachable`, and the run
goes on from that state: `command (inform 192.0.2.10)` is then taken as
in run 5. -/

/-- From the released, STOPPED client: `command renewEarly` is refused
(no observation, the same client), the state after the refusal is
reachable (by `Reachable.refused`), and from that state `command (inform
192.0.2.10)` is consumed, INFORMING with the DHCPINFORM queued, reachable. -/
theorem refused_then_inform (enc : Dhcp.Interface.Encoder) :
    ∃ s13 s1,
      (impl enc).Reachable exampleClient exampleEntropy (some s13) ∧
      (impl enc).view (some s13) = w13 ∧
      (impl enc).step exampleEntropy (some s13) (.command .renewEarly) = (none, some s13) ∧
      (impl enc).Reachable exampleClient exampleEntropy
        ((impl enc).step exampleEntropy (some s13) (.command .renewEarly)).2 ∧
      (impl enc).step exampleEntropy
          ((impl enc).step exampleEntropy (some s13) (.command .renewEarly)).2
          (.command (.inform offered)) = (some .consumed, some s1) ∧
      (impl enc).Reachable exampleClient exampleEntropy (some s1) ∧
      (impl enc).view (some s1) = wi1 ∧ wi1.phase = .informing := by
  have hs := (Examples.example_supported enc).2
  obtain ⟨s13, hreach13, hv13, hadm, hdis, -, -, hstep⟩ := renew_refused enc
  have hrefused : (impl enc).Reachable exampleClient exampleEntropy
      ((impl enc).step exampleEntropy (some s13) (.command .renewEarly)).2 :=
    .refused hreach13 hadm (fun ⟨o, t, ht⟩ => hdis o t (hv13 ▸ ht))
  have hafter : ((impl enc).step exampleEntropy (some s13) (.command .renewEarly)).2 =
      some s13 := by rw [hstep]
  have hreachR : (impl enc).Reachable exampleClient exampleEntropy (some s13) :=
    hafter ▸ hrefused
  obtain ⟨s, acts, os, hss, hr⟩ := reached_of enc hreachR hv13
  cases hss
  obtain ⟨o1, s1, he1, ht1, -, hreach1⟩ := advance hs hr hreachR
    (x := .command (.inform offered)) (within_of (by decide)) trivial ⟨_, _, inform_enabled⟩
  obtain ⟨rfl, hv1⟩ := inform_only ht1
  refine ⟨s13, s1, hreach13, hv13, hstep, hrefused, ?_, hreach1, hv1, wi1_phase⟩
  rw [hafter]
  exact he1

end Witness

end DhcpClient

#print axioms DhcpClient.Witness.nak_conforms
#print axioms DhcpClient.Witness.nak_restart
#print axioms DhcpClient.Witness.decline_restart
#print axioms DhcpClient.Witness.stale_probe
#print axioms DhcpClient.Witness.inform_run
#print axioms DhcpClient.Witness.renew_then_expire
#print axioms DhcpClient.Witness.refused_then_inform
