import DhcpClientWitness

/-! # Two acceptable offers: the Rust's choice is one allowed successor

`engine enc twoClient` is the translated client with the spec's example
configuration but a collection window of 1000 ms, so offers are gathered
before the client picks one (RFC 2131 section 4.4.1: the client collects
DHCPOFFERs and chooses among them; the choice is left to the client).
From the client's start, through the Interface:

1. `command (boot none)` and `tick 1000`: SELECTING, the DHCPDISCOVER
   queued (`t2`), then drained (`t3`);
2. `receive` of the DHCPOFFER from 192.0.2.1 (`offerPayload`, yiaddr
   192.0.2.10): collected, the choice due at 2000 ms (`t4`);
3. `receive` of a second DHCPOFFER, from 192.0.2.2 (`offerPayloadB`,
   yiaddr 192.0.2.11): collected too (`t5`); both are acceptable;
4. `tick 1000` to the end of the window. The spec allows two successors
   (`tick_first` to `t6`, `tick_second` to `t6b`, which differ): choose the
   first offer or the second. The Rust's `first_acceptable` takes the
   first: the client is REQUESTING with the offer from 192.0.2.1 chosen
   and its DHCPREQUEST to 192.0.2.1 queued (`t6`).

Steps 1 to 3 go through `advance` with an `_only` inversion; step 4 goes
through `advance` for the spec transition and `rust_tick_chooses` (the
translated `tick`, through `step_first`) for the
successor the Rust takes. -/

set_option maxRecDepth 8192

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

namespace DhcpClient

namespace Witness

open DhcpEngineSpec (ClientState ClientAction ClientObservation ClientTransition ClientPump
  ClientTimer ClientOperation)
open DhcpEngineSpec.Satisfiable (exampleClient exampleEntropy ethernetPayload)

/-! ## The Rust's choice -/

/-- A tick the Interface takes, from a reached client whose choice timer
falls due at the new time with room: the client after it stands for a
state the pump reaches from the choice of the first acceptable collected
offer, each later choice the first acceptable one too (`step_first`). -/
theorem rust_tick_chooses {OFFERS OUT : Usize} {c : DhcpEngineSpec.ClientConfig}
    {r : DhcpEngineSpec.Entropy} {s s' : Client (Slice U8) OFFERS OUT} {a : ClientState}
    {acts : List ClientAction} {os : List ClientObservation}
    (hr : Reached Examples.readSlice c r s a acts os) {ms : Nat} {ob : ClientObservation}
    (he : rustStep OFFERS OUT r (some s) (.tick ms) = (some ob, some s'))
    (hk : DhcpEngineSpec.timerKind c { a with now := a.now + ms } = some .choose)
    (hroom : DhcpEngineSpec.ClientOutputRoom c { a with now := a.now + ms })
    {m : DhcpEngineSpec.Message}
    (hm : a.offers.find? (DhcpEngineSpec.acceptableOffer c) = some m) :
    ∃ a', ClientPumpFirst c r (DhcpEngineSpec.chooseOffer c r { a with now := a.now + ms } m) a' ∧
      viewOf OFFERS OUT c (some s') = a' := by
  obtain ⟨op, hp⟩ := step_first hr he
  cases op with
  | tick hp0 =>
    exact ⟨_, hp0.chooses hk hroom hm, Settled.pump_eq (settled_of_pumpFirst hp0) hp.pump⟩

/-- A drain the Interface takes, from a reached client with `o` at the
head of its queue, after which the choice timer is due with room: the
drain returns `o`, and the client after it stands for a state the pump
reaches from the choice of the first acceptable collected offer. -/
theorem rust_drain_chooses {OFFERS OUT : Usize} {c : DhcpEngineSpec.ClientConfig}
    {r : DhcpEngineSpec.Entropy} {s s' : Client (Slice U8) OFFERS OUT} {a : ClientState}
    {acts : List ClientAction} {os : List ClientObservation}
    (hr : Reached Examples.readSlice c r s a acts os) {o : DhcpEngineSpec.ClientOutput}
    {rest : List DhcpEngineSpec.ClientOutput} (ho : a.outputs = o :: rest)
    {ob : ClientObservation} (he : rustStep OFFERS OUT r (some s) .drain = (some ob, some s'))
    (hk : DhcpEngineSpec.timerKind c { a with outputs := rest } = some .choose)
    (hroom : DhcpEngineSpec.ClientOutputRoom c { a with outputs := rest })
    {m : DhcpEngineSpec.Message}
    (hm : a.offers.find? (DhcpEngineSpec.acceptableOffer c) = some m) :
    ob = .output (some o) ∧
      ClientPumpFirst c r (DhcpEngineSpec.chooseOffer c r { a with outputs := rest } m)
        (viewOf OFFERS OUT c (some s')) := by
  obtain ⟨op, hp⟩ := step_first hr he
  cases op with
  | drainEmpty hnil => rw [ho] at hnil; cases hnil
  | drain o' rest' hout =>
    rw [ho] at hout
    simp only [List.cons.injEq] at hout
    obtain ⟨rfl, rfl⟩ := hout
    exact ⟨rfl, hp.chooses hk hroom hm⟩

/-! ## The configuration -/

/-- The example configuration with a collection window of 1000 ms. -/
def twoClient : DhcpEngineSpec.ClientConfig := { exampleClient with collectMilliseconds := 1000 }

theorem twoClient_sound : twoClient.Sound := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    DhcpEngineSpec.Satisfiable.recommendedBackoff_sound,
    DhcpEngineSpec.Satisfiable.recommendedBackoff_recommended,
    by decide, ?_, ?_, by decide⟩
  · intro id h; cases h
  · intro p h; cases h

theorem twoClient_fits : twoClient.Fits := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, ?_, ?_⟩ <;>
    simp [twoClient, exampleClient, DhcpEngineSpec.Interface.ListFits,
      DhcpEngineSpec.Interface.DurationFits]

/-- The translated client with the capacities of `twoClient`. -/
noncomputable abbrev two (enc : Dhcp.Interface.Encoder) := engine enc twoClient

theorem two_supported (enc : Dhcp.Interface.Encoder) : (two enc).supports twoClient :=
  engine_supports twoClient_sound twoClient_fits

/-! ## The second offer -/

/-- A second server's DHCPOFFER on the wire: 'op' BOOTREPLY, xid
0x12345678, chaddr 02:00:00:00:00:01, yiaddr 192.0.2.11, message type 2,
server identifier 192.0.2.2, lease time 3600 s. -/
def offerPayloadB : Dhcp.Bytes :=
  ethernetPayload 2 false [192, 0, 2, 11] [53, 1, 2, 54, 4, 192, 0, 2, 2, 51, 4, 0, 0, 14, 16, 255]

def offerWireB : Dhcp.Message :=
  ((Dhcp.decode offerPayloadB).toOption.getD ⟨Dhcp.Examples.discoverMessage, [], []⟩).msg

/-- The second DHCPOFFER as the engine reads it. -/
def offerMessageB : DhcpEngineSpec.Message where
  msgType := .offer
  htype := 1
  hwAddr := [2, 0, 0, 0, 0, 1]
  xid := 0x12345678
  yiaddr := 0xc000020b
  serverId := some 0xc0000202
  leaseTime := some (.seconds 3600)

theorem offerB_conforms :
    Dhcp.Conforms offerPayloadB offerWireB ∧
    DhcpEngineSpec.Interface.ofWire offerWireB = some offerMessageB := by
  refine ⟨⟨(Dhcp.decode offerPayloadB).toOption.getD ⟨Dhcp.Examples.discoverMessage, [], []⟩,
    ?_, rfl, ?_⟩, ?_⟩
  · with_unfolding_all rfl
  · decide +kernel
  · decide +kernel

/-! ## The spec states -/

/-- After the boot. -/
def t1 : ClientState := DhcpEngineSpec.bootClient exampleEntropy {} none
/-- After the start timer: SELECTING, the DHCPDISCOVER queued. -/
def t2 : ClientState := DhcpEngineSpec.startClient twoClient exampleEntropy
  { t1 with now := t1.now + 1000 }
/-- After the drain. -/
def t3 : ClientState := { t2 with outputs := [] }
/-- The first offer collected, the choice due at 2000 ms. -/
def t4 : ClientState := DhcpEngineSpec.collectOffer twoClient t3 offerMessage
/-- Both offers collected. -/
def t5 : ClientState := DhcpEngineSpec.collectOffer twoClient t4 offerMessageB
/-- At the end of the window. -/
def t5' : ClientState := { t5 with now := t5.now + 1000 }
/-- The Rust's successor: the first offer chosen, REQUESTING. -/
def t6 : ClientState := DhcpEngineSpec.chooseOffer twoClient exampleEntropy t5' offerMessage
/-- The other allowed successor: the second offer chosen. -/
def t6b : ClientState := DhcpEngineSpec.chooseOffer twoClient exampleEntropy t5' offerMessageB

theorem two_pump {s t : ClientState} (hk : DhcpEngineSpec.timerKind twoClient s = none)
    (hp : ClientPump twoClient exampleEntropy s t) : t = s :=
  Settled.pump_eq (Or.inl hk) hp

theorem t0_quiet : DhcpEngineSpec.timerKind twoClient {} = none := by decide
theorem t0_room : DhcpEngineSpec.ClientOutputRoom twoClient {} := by decide
theorem t1_quiet : DhcpEngineSpec.timerKind twoClient t1 = none := by decide
theorem t1_due : DhcpEngineSpec.timerKind twoClient { t1 with now := t1.now + 1000 } =
    some .start := by decide
theorem t1_room : DhcpEngineSpec.ClientOutputRoom twoClient { t1 with now := t1.now + 1000 } := by
  decide
theorem t2_quiet : DhcpEngineSpec.timerKind twoClient t2 = none := by decide
theorem t2_outputs : ∃ d, t2.outputs = [.send d] ∧ d.message.msgType = .discover :=
  ⟨_, rfl, by decide⟩
theorem t3_quiet : DhcpEngineSpec.timerKind twoClient t3 = none := by decide
theorem t3_room : DhcpEngineSpec.ClientRoom twoClient t3 := by decide
theorem t4_quiet : DhcpEngineSpec.timerKind twoClient t4 = none := by decide
theorem t4_room : DhcpEngineSpec.ClientRoom twoClient t4 := by decide
theorem t5_quiet : DhcpEngineSpec.timerKind twoClient t5 = none := by decide
theorem t5_offers : t5.offers = [offerMessage, offerMessageB] := by decide
theorem t5'_due : DhcpEngineSpec.timerKind twoClient t5' = some .choose := by decide
theorem t5'_room : DhcpEngineSpec.ClientOutputRoom twoClient t5' := by decide
theorem t5_first : t5.offers.find? (DhcpEngineSpec.acceptableOffer twoClient) =
    some offerMessage := by decide
theorem t6_quiet : DhcpEngineSpec.timerKind twoClient t6 = none := by decide
theorem t6b_quiet : DhcpEngineSpec.timerKind twoClient t6b = none := by decide
theorem t6_differ : t6 ≠ t6b := by decide

/-- The Rust's successor: REQUESTING with the first offer chosen, its
DHCPREQUEST to 192.0.2.1 for 192.0.2.10 queued. -/
theorem t6_state : t6.phase = .requesting ∧ t6.chosen = some offerMessage ∧
    ∃ d, t6.outputs = [.send d] ∧ d.message.msgType = .request ∧
      d.message.serverId = some 0xc0000201 ∧ d.message.requestedIp = some 0xc000020a :=
  ⟨by decide, by decide, _, rfl, by decide, by decide, by decide⟩

/-- The other successor: the second offer chosen, its DHCPREQUEST to
192.0.2.2 for 192.0.2.11 queued. -/
theorem t6b_state : t6b.phase = .requesting ∧ t6b.chosen = some offerMessageB ∧
    ∃ d, t6b.outputs = [.send d] ∧ d.message.msgType = .request ∧
      d.message.serverId = some 0xc0000202 ∧ d.message.requestedIp = some 0xc000020b :=
  ⟨by decide, by decide, _, rfl, by decide, by decide, by decide⟩

/-! ## Each step -/

theorem two_boot_enabled : ClientTransition twoClient exampleEntropy {}
    (.command (.boot none)) .consumed t1 :=
  .step (.boot (.done _ t0_quiet) rfl t0_room) (.done _ t1_quiet)

theorem two_boot_only {o : ClientObservation} {t : ClientState}
    (h : ClientTransition twoClient exampleEntropy {} (.command (.boot none)) o t) :
    o = .consumed ∧ t = t1 := by
  obtain ⟨op, hp⟩ := h
  cases op with
  | boot hp0 _ _ =>
    rw [two_pump t0_quiet hp0] at hp
    exact ⟨rfl, two_pump t1_quiet hp⟩
  | busy hp0 hnr =>
    rw [two_pump t0_quiet hp0] at hnr
    exact absurd t0_room hnr

theorem two_tick_enabled : ClientTransition twoClient exampleEntropy t1 (.tick 1000)
    .consumed t2 :=
  .step (.tick (.current (.step (.start _ t1_due t1_room) (.done _ t2_quiet)))) (.done _ t2_quiet)

theorem two_tick_only {o : ClientObservation} {t : ClientState}
    (h : ClientTransition twoClient exampleEntropy t1 (.tick 1000) o t) :
    o = .consumed ∧ t = t2 := by
  obtain ⟨op, hp⟩ := h
  cases op with
  | tick hadv =>
    obtain ⟨hp0⟩ := hadv
    cases hp0 with
    | done _ hk => rw [t1_due] at hk; cases hk
    | full _ hnr => exact absurd t1_room hnr
    | step ht hp' =>
      rw [(DhcpEngineSpec.Satisfiable.timer_start t1_due t1_room).1 ht] at hp'
      rw [two_pump t2_quiet hp'] at hp
      exact ⟨rfl, two_pump t2_quiet hp⟩

/-- Receiving an offer in SELECTING from a quiet state with room, into a
quiet state: it is collected, and nothing else. -/
theorem collect_only {c : DhcpEngineSpec.ClientConfig} {r : DhcpEngineSpec.Entropy}
    {s : ClientState} {m : DhcpEngineSpec.Message}
    (hq : DhcpEngineSpec.timerKind c s = none)
    (hroom : DhcpEngineSpec.ClientRoom c s)
    (hsel : s.phase = .selecting) (hact : DhcpEngineSpec.actionable c s m = true)
    (hq' : DhcpEngineSpec.timerKind c (DhcpEngineSpec.collectOffer c s m) = none)
    {o : ClientObservation} {t : ClientState}
    (h : ClientTransition c r s (.receive m) o t) :
    o = .consumed ∧ t = DhcpEngineSpec.collectOffer c s m := by
  obtain ⟨op, hp⟩ := h
  cases op with
  | receive hp0 _ hin =>
    rw [Settled.pump_eq (Or.inl hq) hp0] at hin
    cases hin with
    | discard ha => rw [hact] at ha; cases ha
    | offer => exact ⟨rfl, Settled.pump_eq (Or.inl hq') hp⟩
    | inform _ hph => rw [hsel] at hph; cases hph
    | nak hty hph => exact absurd hsel hph
    | ack hty _ hph => exact absurd hsel hph
  | fullReceive hp0 hnr =>
    rw [Settled.pump_eq (Or.inl hq) hp0] at hnr
    exact absurd hroom hnr

theorem recvA_enabled : ClientTransition twoClient exampleEntropy t3
    (.receive offerMessage) .consumed t4 :=
  .step (.receive (.done _ t3_quiet) t3_room (.offer _ _ (by decide) (by decide)))
    (.done _ t4_quiet)

theorem recvB_enabled : ClientTransition twoClient exampleEntropy t4
    (.receive offerMessageB) .consumed t5 :=
  .step (.receive (.done _ t4_quiet) t4_room (.offer _ _ (by decide) (by decide)))
    (.done _ t5_quiet)

/-- The tick to the end of the window may choose the first offer. -/
theorem tick_first : ClientTransition twoClient exampleEntropy t5 (.tick 1000) .consumed t6 :=
  .step (.tick (.current (.step (.choose _ offerMessage t5'_due (by decide) (by decide)
    (by decide) t5'_room) (.done _ t6_quiet)))) (.done _ t6_quiet)

/-- The same tick may choose the second offer: the spec leaves the
choice open. -/
theorem tick_second : ClientTransition twoClient exampleEntropy t5 (.tick 1000) .consumed t6b :=
  .step (.tick (.current (.step (.choose _ offerMessageB t5'_due (by decide) (by decide)
    (by decide) t5'_room) (.done _ t6b_quiet)))) (.done _ t6b_quiet)

/-! ## The run through the Interface -/

/-- Witness run 9, two acceptable offers: boot, start, drain the
DHCPDISCOVER, receive the DHCPOFFERs of 192.0.2.1 and 192.0.2.2 from their
payloads (both collected), then a tick to the end of the collection
window. That tick has two allowed successors, `t6` and `t6b`, which
differ; the translated client takes `t6`, the first acceptable offer
(`first_acceptable`): REQUESTING with the DHCPREQUEST to 192.0.2.1. -/
theorem two_offers (enc : Dhcp.Interface.Encoder) :
    ∃ s1 s2 s3 s4 s5 s6 d,
      (two enc).step exampleEntropy (two enc).start (.command (.boot none)) =
        (some .consumed, some s1) ∧
      (two enc).view (some s1) = t1 ∧
      (two enc).step exampleEntropy (some s1) (.tick 1000) = (some .consumed, some s2) ∧
      (two enc).view (some s2) = t2 ∧
      (two enc).step exampleEntropy (some s2) .drain =
        (some (.output (some (.send d))), some s3) ∧
      d.message.msgType = .discover ∧
      (two enc).view (some s3) = t3 ∧
      (two enc).receive offerPayload = some offerMessage ∧
      (two enc).step exampleEntropy (some s3) (.receive offerMessage) =
        (some .consumed, some s4) ∧
      (two enc).view (some s4) = t4 ∧
      (two enc).receive offerPayloadB = some offerMessageB ∧
      (two enc).step exampleEntropy (some s4) (.receive offerMessageB) =
        (some .consumed, some s5) ∧
      (two enc).Reachable twoClient exampleEntropy (some s5) ∧
      (two enc).view (some s5) = t5 ∧ t5.offers = [offerMessage, offerMessageB] ∧
      ClientTransition twoClient exampleEntropy t5 (.tick 1000) .consumed t6 ∧
      ClientTransition twoClient exampleEntropy t5 (.tick 1000) .consumed t6b ∧ t6 ≠ t6b ∧
      (two enc).step exampleEntropy (some s5) (.tick 1000) = (some .consumed, some s6) ∧
      (two enc).Reachable twoClient exampleEntropy (some s6) ∧
      (two enc).view (some s6) = t6 ∧ t6.phase = .requesting ∧
      t6.chosen = some offerMessage := by
  have hs := two_supported enc
  have h0 := DhcpEngineSpec.Interface.Client.Reachable.start (impl := two enc)
    (c := twoClient) (r := exampleEntropy)
  obtain ⟨s0, acts0, os0, hst0, hr0⟩ := reachable_reached enc hs h0
  have hv0 : viewOf _ _ twoClient (some s0) = ({} : ClientState) := by
    have := rust_start (OFFERS := usizeOf twoClient.offerCapacity)
      (OUT := usizeOf twoClient.outputCapacity) (c := twoClient) enc
    rw [← this]
    exact congrArg _ hst0.symm
  rw [hv0] at hr0
  rw [hst0] at h0
  -- 1. The boot and the start.
  obtain ⟨o1, s1, he1, ht1, hr1, hreach1⟩ := advance hr0 h0 (x := .command (.boot none))
    (within_of (by decide)) trivial ⟨_, _, two_boot_enabled⟩
  obtain ⟨rfl, hv1⟩ := two_boot_only ht1
  rw [hv1] at hr1
  obtain ⟨o2, s2, he2, ht2, hr2, hreach2⟩ := advance hr1 hreach1 (x := .tick 1000)
    (within_of (by decide)) trivial ⟨_, _, two_tick_enabled⟩
  obtain ⟨rfl, hv2⟩ := two_tick_only ht2
  rw [hv2] at hr2
  -- 2. The drain of the DHCPDISCOVER.
  obtain ⟨d, hd, hdk⟩ := t2_outputs
  have hd3 := drain_gen (c := twoClient) (r := exampleEntropy) hd t3_quiet
  obtain ⟨o3, s3, he3, ht3, hr3, hreach3⟩ := advance hr2 hreach2 (x := .drain)
    (within_of (by decide)) trivial ⟨_, _, hd3.1⟩
  obtain ⟨rfl, hv3⟩ := hd3.2 _ _ ht3
  rw [hv3] at hr3
  -- 3. The two offers.
  obtain ⟨hconf, hwire⟩ := offer_conforms
  obtain ⟨o4, s4, he4, ht4, hr4, hreach4⟩ := advance hr3 hreach3 (x := .receive offerMessage)
    (within_of (by decide))
    ⟨offerPayload, offerWire, DhcpEngineSpec.Interface.Deliverable.of_conforms hconf, hwire⟩
    ⟨_, _, recvA_enabled⟩
  obtain ⟨rfl, hv4⟩ := collect_only t3_quiet t3_room (by decide) (by decide) t4_quiet ht4
  rw [hv4] at hr4
  obtain ⟨hconfB, hwireB⟩ := offerB_conforms
  obtain ⟨o5, s5, he5, ht5, hr5, hreach5⟩ := advance hr4 hreach4 (x := .receive offerMessageB)
    (within_of (by decide))
    ⟨offerPayloadB, offerWireB, DhcpEngineSpec.Interface.Deliverable.of_conforms hconfB, hwireB⟩
    ⟨_, _, recvB_enabled⟩
  obtain ⟨rfl, hv5⟩ := collect_only t4_quiet t4_room (by decide) (by decide) t5_quiet ht5
  rw [hv5] at hr5
  have hrecvA : (two enc).receive offerPayload = some offerMessage := by
    obtain ⟨rd, hrd, -, -⟩ := id hconf
    exact receive_conforming _ _ _ (fits_usize (decode_length hrd).2) hconf hwire
  have hrecvB : (two enc).receive offerPayloadB = some offerMessageB := by
    obtain ⟨rd, hrd, -, -⟩ := id hconfB
    exact receive_conforming _ _ _ (fits_usize (decode_length hrd).2) hconfB hwireB
  -- 4. The tick to the end of the window: the Rust takes the first offer.
  obtain ⟨o6, s6, he6, ht6, -, hreach6⟩ := advance hr5 hreach5 (x := .tick 1000)
    (within_of (by decide)) trivial ⟨_, _, tick_first⟩
  obtain ⟨a6, hp6, hv6⟩ := rust_tick_chooses hr5 he6 t5'_due t5'_room t5_first
  rw [two_pump t6_quiet hp6.pump] at hv6
  obtain rfl : o6 = .consumed := by
    obtain ⟨op, -⟩ := ht6
    cases op with
    | tick _ => rfl
  rw [hst0]
  exact ⟨s1, s2, s3, s4, s5, s6, d, he1, hv1, he2, hv2, he3, hdk, hv3, hrecvA, he4, hv4, hrecvB,
    he5, hreach5, hv5, t5_offers, tick_first, tick_second, t6_differ, he6, hreach6, hv6,
    t6_state.1, t6_state.2.1⟩

end Witness

end DhcpClient

#print axioms DhcpClient.Witness.rust_tick_chooses
#print axioms DhcpClient.Witness.rust_drain_chooses
#print axioms DhcpClient.Witness.two_offers
