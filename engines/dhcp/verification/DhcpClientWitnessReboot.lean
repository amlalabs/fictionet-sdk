import DhcpClientWitness

/-! # Reboot with a saved lease, no answer, fallback (brief witness run 6)

`engine enc fallbackClient` is the translated client with the spec's
example configuration but `rebootFallback` on: when INIT-REBOOT gets no
answer, the client MAY go on using its remembered lease for the rest of
its lifetime (RFC 2131 section 3.2 item 4 and section 3.7). From the
client's start, through the Interface:

1. `command (boot (some x7.lease))`, with run 1's lease (`x7.lease`, which
   has `LeaseFits` under this configuration): INIT-REBOOT, and the start
   timer runs at once: REBOOTING with the INIT-REBOOT DHCPREQUEST queued
   (`u1`);
2. its drain, then three retransmissions, each a tick to the retry time
   and a drain of the DHCPREQUEST (RFC 2131 section 4.1);
3. a tick to the next retry time, with the four attempts made: the client
   gives up and falls back to the remembered lease, BOUND with it
   (`u5`), the configuration notice queued, then drained (`u6`).

Every state is reachable with its named view, each step through `advance`
with an `_only` inversion. -/

set_option maxRecDepth 8192

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

namespace DhcpClient

namespace Witness

open DhcpEngineSpec (ClientState ClientAction ClientObservation ClientTransition ClientPump
  ClientTimer ClientOperation)
open DhcpEngineSpec.Satisfiable (exampleClient exampleEntropy)

/-- The example configuration with the reboot fallback on. -/
def fallbackClient : DhcpEngineSpec.ClientConfig := { exampleClient with rebootFallback := true }

theorem fallbackClient_sound : fallbackClient.Sound := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    DhcpEngineSpec.Satisfiable.recommendedBackoff_sound,
    DhcpEngineSpec.Satisfiable.recommendedBackoff_recommended, by decide, ?_, ?_, by decide⟩
  · intro id h; cases h
  · intro p h; cases h

theorem fallbackClient_fits : fallbackClient.Fits := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, ?_, ?_⟩ <;>
    simp [fallbackClient, exampleClient, DhcpEngineSpec.Interface.ListFits,
      DhcpEngineSpec.Interface.DurationFits]

/-- The translated client with the capacities of `fallbackClient`. -/
noncomputable abbrev fb (enc : Dhcp.Interface.Encoder) := engine enc fallbackClient

theorem fb_supported (enc : Dhcp.Interface.Encoder) : (fb enc).supports fallbackClient :=
  engine_supports fallbackClient_sound fallbackClient_fits

/-- Run 1's lease is one this client can hold: its configuration is what
the DHCPACK of `ackPayload` configures, and its times are 64-bit. -/
theorem saved_fits : DhcpEngineSpec.Interface.LeaseFits fallbackClient x7.lease := by
  refine ⟨⟨DhcpEngineSpec.Satisfiable.ackPayload, ackWire, DhcpEngineSpec.Satisfiable.ackMessage,
    offered, DhcpEngineSpec.Interface.Deliverable.of_conforms ack_conforms.1, ack_conforms.2,
    by decide⟩, by decide, ?_, ?_, ?_⟩
  · have h : x7.lease.t1 = some (x7.lease.t1.getD 0) := by decide
    rw [h]
    intro t ht
    cases ht
    decide
  · have h : x7.lease.t2 = some (x7.lease.t2.getD 0) := by decide
    rw [h]
    intro t ht
    cases ht
    decide
  · have h : x7.lease.expires = some (x7.lease.expires.getD 0) := by decide
    rw [h]
    intro t ht
    cases ht
    decide

/-- A pump from a quiet state stays. -/
theorem fb_pump {s t : ClientState} (hk : DhcpEngineSpec.timerKind fallbackClient s = none)
    (hp : ClientPump fallbackClient exampleEntropy s t) : t = s :=
  Settled.pump_eq (Or.inl hk) hp

/-- A tick that runs exactly one timer, from a state with room, into a
quiet state, is that timer and nothing else. -/
theorem fb_tick {s t : ClientState} {ms : Nat} {k : DhcpEngineSpec.TimerKind}
    (hk : DhcpEngineSpec.timerKind fallbackClient { s with now := s.now + ms } = some k)
    (hroom : DhcpEngineSpec.ClientOutputRoom fallbackClient { s with now := s.now + ms })
    (ht : ClientTimer fallbackClient exampleEntropy { s with now := s.now + ms } t)
    (huniq : ∀ t', ClientTimer fallbackClient exampleEntropy { s with now := s.now + ms } t' →
      t' = t)
    (hq : DhcpEngineSpec.timerKind fallbackClient t = none) :
    ClientTransition fallbackClient exampleEntropy s (.tick ms) .consumed t ∧
    ∀ o u, ClientTransition fallbackClient exampleEntropy s (.tick ms) o u →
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
      rw [fb_pump hq hp'] at hp
      exact ⟨rfl, fb_pump hq hp⟩

theorem timer_retry_only {s t : ClientState}
    (hk : DhcpEngineSpec.timerKind fallbackClient s = some .retry)
    (ht : ClientTimer fallbackClient exampleEntropy s t) :
    t = DhcpEngineSpec.retryClient fallbackClient exampleEntropy s := by
  cases ht <;> simp_all

theorem timer_giveUp_only {s t : ClientState}
    (hk : DhcpEngineSpec.timerKind fallbackClient s = some .giveUp)
    (ht : ClientTimer fallbackClient exampleEntropy s t) :
    t = DhcpEngineSpec.giveUpClient fallbackClient exampleEntropy s := by
  cases ht <;> simp_all

/-- The retry tick from `s`: the clock moved to the retry time. -/
def atRetry (s : ClientState) : ClientState := { s with now := s.now + ((s.nextAt.getD 0) - s.now) }

/-- The boot with run 1's lease, before the pump. -/
def b0 : ClientState := DhcpEngineSpec.bootClient exampleEntropy {} (some x7.lease)
/-- REBOOTING, the INIT-REBOOT DHCPREQUEST queued. -/
def u1 : ClientState := DhcpEngineSpec.startClient fallbackClient exampleEntropy b0
def u1d : ClientState := { u1 with outputs := [] }
/-- The first retransmission. -/
def u2 : ClientState := DhcpEngineSpec.retryClient fallbackClient exampleEntropy (atRetry u1d)
def u2d : ClientState := { u2 with outputs := [] }
/-- The second retransmission. -/
def u3 : ClientState := DhcpEngineSpec.retryClient fallbackClient exampleEntropy (atRetry u2d)
def u3d : ClientState := { u3 with outputs := [] }
/-- The third retransmission. -/
def u4 : ClientState := DhcpEngineSpec.retryClient fallbackClient exampleEntropy (atRetry u3d)
def u4d : ClientState := { u4 with outputs := [] }
/-- No answer after four attempts: BOUND with the remembered lease. -/
def u5 : ClientState := DhcpEngineSpec.giveUpClient fallbackClient exampleEntropy (atRetry u4d)
def u6 : ClientState := { u5 with outputs := [] }

theorem f0_quiet : DhcpEngineSpec.timerKind fallbackClient {} = none := by decide
theorem f0_room : DhcpEngineSpec.ClientOutputRoom fallbackClient {} := by decide
theorem b0_due : DhcpEngineSpec.timerKind fallbackClient b0 = some .start := by decide
theorem b0_room : DhcpEngineSpec.ClientOutputRoom fallbackClient b0 := by decide
theorem u1_quiet : DhcpEngineSpec.timerKind fallbackClient u1 = none := by decide
theorem u1_drain : ∃ d, u1.outputs = [.send d] ∧ d.message.msgType = .request ∧
    d.message.requestedIp = some offered ∧ DhcpEngineSpec.timerKind fallbackClient u1d = none :=
  ⟨_, rfl, by decide, by decide, by decide⟩
theorem u1_phase : u1.phase = .rebooting := by decide
theorem u1d_due : DhcpEngineSpec.timerKind fallbackClient (atRetry u1d) = some .retry := by decide
theorem u1d_room : DhcpEngineSpec.ClientOutputRoom fallbackClient (atRetry u1d) := by decide
theorem u2_quiet : DhcpEngineSpec.timerKind fallbackClient u2 = none := by decide
theorem u2_drain : ∃ d, u2.outputs = [.send d] ∧ d.message.msgType = .request ∧
    DhcpEngineSpec.timerKind fallbackClient u2d = none := ⟨_, rfl, by decide, by decide⟩
theorem u2d_due : DhcpEngineSpec.timerKind fallbackClient (atRetry u2d) = some .retry := by decide
theorem u2d_room : DhcpEngineSpec.ClientOutputRoom fallbackClient (atRetry u2d) := by decide
theorem u3_quiet : DhcpEngineSpec.timerKind fallbackClient u3 = none := by decide
theorem u3_drain : ∃ d, u3.outputs = [.send d] ∧ d.message.msgType = .request ∧
    DhcpEngineSpec.timerKind fallbackClient u3d = none := ⟨_, rfl, by decide, by decide⟩
theorem u3d_due : DhcpEngineSpec.timerKind fallbackClient (atRetry u3d) = some .retry := by decide
theorem u3d_room : DhcpEngineSpec.ClientOutputRoom fallbackClient (atRetry u3d) := by decide
theorem u4_quiet : DhcpEngineSpec.timerKind fallbackClient u4 = none := by decide
theorem u4_drain : ∃ d, u4.outputs = [.send d] ∧ d.message.msgType = .request ∧
    DhcpEngineSpec.timerKind fallbackClient u4d = none := ⟨_, rfl, by decide, by decide⟩
theorem u4d_due : DhcpEngineSpec.timerKind fallbackClient (atRetry u4d) = some .giveUp := by
  decide
theorem u4d_room : DhcpEngineSpec.ClientOutputRoom fallbackClient (atRetry u4d) := by decide
theorem u5_quiet : DhcpEngineSpec.timerKind fallbackClient u5 = none := by decide
theorem u5_drain : ∃ n, u5.outputs = [.notice n] ∧
    DhcpEngineSpec.timerKind fallbackClient u6 = none := ⟨_, rfl, by decide⟩
theorem u5_state : u5.phase = .bound ∧ u5.lease = some x7.lease ∧ u6.addresses = [offered] := by
  decide

theorem fb_boot_enabled : ClientTransition fallbackClient exampleEntropy {}
    (.command (.boot (some x7.lease))) .consumed u1 :=
  .step (.boot (.done _ f0_quiet) rfl f0_room) (.step (.start _ b0_due b0_room) (.done _ u1_quiet))

theorem fb_boot_only {o : ClientObservation} {t : ClientState}
    (h : ClientTransition fallbackClient exampleEntropy {} (.command (.boot (some x7.lease))) o t) :
    o = .consumed ∧ t = u1 := by
  obtain ⟨op, hp⟩ := h
  cases op with
  | boot hp0 _ _ =>
    rw [fb_pump f0_quiet hp0] at hp
    refine ⟨rfl, ?_⟩
    cases hp with
    | done _ hk => rw [show DhcpEngineSpec.bootClient exampleEntropy {} (some x7.lease) = b0 from rfl,
        b0_due] at hk; cases hk
    | full _ hnr => exact absurd b0_room hnr
    | step ht hp' =>
      rw [(DhcpEngineSpec.Satisfiable.timer_start b0_due b0_room).1 ht] at hp'
      exact fb_pump u1_quiet hp'
  | busy hp0 hnr =>
    rw [fb_pump f0_quiet hp0] at hnr
    exact absurd f0_room hnr


/-- Witness run 6: from the client's start, `command (boot (some
x7.lease))` with run 1's lease is consumed: REBOOTING, the INIT-REBOOT
DHCPREQUEST for 192.0.2.10 queued. It and three retransmissions are
drained with no answer; at the next retry time the four attempts are
made, and the client falls back to the remembered lease: BOUND with
`x7.lease`, its address in use, the notice drained. -/
theorem reboot_fallback (enc : Dhcp.Interface.Encoder) :
    ∃ s1 s1d s2 s2d s3 s3d s4 s4d s5 s6 d1 n5,
      (fb enc).step exampleEntropy (fb enc).start (.command (.boot (some x7.lease))) =
        (some .consumed, some s1) ∧
      (fb enc).view (some s1) = u1 ∧ u1.phase = .rebooting ∧
      (fb enc).step exampleEntropy (some s1) .drain =
        (some (.output (some (.send d1))), some s1d) ∧
      d1.message.msgType = .request ∧ d1.message.requestedIp = some offered ∧
      (fb enc).view (some s1d) = u1d ∧
      (fb enc).step exampleEntropy (some s1d) (.tick ((u1d.nextAt.getD 0) - u1d.now)) =
        (some .consumed, some s2) ∧
      (fb enc).view (some s2) = u2 ∧
      (∃ d, (fb enc).step exampleEntropy (some s2) .drain =
        (some (.output (some (.send d))), some s2d) ∧ d.message.msgType = .request) ∧
      (fb enc).step exampleEntropy (some s2d) (.tick ((u2d.nextAt.getD 0) - u2d.now)) =
        (some .consumed, some s3) ∧
      (fb enc).view (some s3) = u3 ∧
      (∃ d, (fb enc).step exampleEntropy (some s3) .drain =
        (some (.output (some (.send d))), some s3d) ∧ d.message.msgType = .request) ∧
      (fb enc).step exampleEntropy (some s3d) (.tick ((u3d.nextAt.getD 0) - u3d.now)) =
        (some .consumed, some s4) ∧
      (fb enc).view (some s4) = u4 ∧
      (∃ d, (fb enc).step exampleEntropy (some s4) .drain =
        (some (.output (some (.send d))), some s4d) ∧ d.message.msgType = .request) ∧
      (fb enc).step exampleEntropy (some s4d) (.tick ((u4d.nextAt.getD 0) - u4d.now)) =
        (some .consumed, some s5) ∧
      (fb enc).view (some s5) = u5 ∧ u5.phase = .bound ∧ u5.lease = some x7.lease ∧
      (fb enc).step exampleEntropy (some s5) .drain =
        (some (.output (some (.notice n5))), some s6) ∧
      (fb enc).Reachable fallbackClient exampleEntropy (some s6) ∧
      (fb enc).view (some s6) = u6 ∧ u6.addresses = [offered] := by
  have hs := fb_supported enc
  have retry1 := fb_tick u1d_due u1d_room (.retry _ u1d_due u1d_room)
    (fun _ h => timer_retry_only u1d_due h) u2_quiet
  have retry2 := fb_tick u2d_due u2d_room (.retry _ u2d_due u2d_room)
    (fun _ h => timer_retry_only u2d_due h) u3_quiet
  have retry3 := fb_tick u3d_due u3d_room (.retry _ u3d_due u3d_room)
    (fun _ h => timer_retry_only u3d_due h) u4_quiet
  have giveUp4 := fb_tick u4d_due u4d_room (.giveUp _ u4d_due u4d_room)
    (fun _ h => timer_giveUp_only u4d_due h) u5_quiet
  have h0 := DhcpEngineSpec.Interface.Client.Reachable.start (impl := fb enc)
    (c := fallbackClient) (r := exampleEntropy)
  obtain ⟨s0, acts0, os0, hst0, hr0⟩ := reachable_reached enc hs h0
  have hv0 : viewOf _ _ fallbackClient (some s0) = ({} : ClientState) := by
    have := rust_start (OFFERS := usizeOf fallbackClient.offerCapacity)
      (OUT := usizeOf fallbackClient.outputCapacity) (c := fallbackClient) enc
    rw [← this]
    exact congrArg _ hst0.symm
  rw [hv0] at hr0
  rw [hst0] at h0
  -- The boot with the saved lease.
  obtain ⟨o1, s1, he1, ht1, hr1, hreach1⟩ := advance hs hr0 h0
    (x := .command (.boot (some x7.lease))) (within_of (by decide)) saved_fits
    ⟨_, _, fb_boot_enabled⟩
  obtain ⟨rfl, hv1⟩ := fb_boot_only ht1
  rw [hv1] at hr1
  -- The INIT-REBOOT DHCPREQUEST.
  obtain ⟨d1, hd1, hdk1, hdip1, hq1⟩ := u1_drain
  have hdr1 := drain_gen (r := exampleEntropy) hd1 hq1
  obtain ⟨o1d, s1d, he1d, ht1d, hr1d, hreach1d⟩ := advance hs hr1 hreach1 (x := .drain)
    (within_of (by decide)) trivial ⟨_, _, hdr1.1⟩
  obtain ⟨rfl, hv1d⟩ := hdr1.2 _ _ ht1d
  rw [hv1d] at hr1d
  -- First retransmission.
  obtain ⟨o2, s2, he2, ht2, hr2, hreach2⟩ := advance hs hr1d hreach1d
    (x := .tick ((u1d.nextAt.getD 0) - u1d.now)) (within_of (by decide)) trivial
    ⟨_, _, retry1.1⟩
  obtain ⟨rfl, hv2⟩ := retry1.2 _ _ ht2
  rw [hv2] at hr2
  obtain ⟨d2, hd2, hdk2, hq2⟩ := u2_drain
  have hdr2 := drain_gen (r := exampleEntropy) hd2 hq2
  obtain ⟨o2d, s2d, he2d, ht2d, hr2d, hreach2d⟩ := advance hs hr2 hreach2 (x := .drain)
    (within_of (by decide)) trivial ⟨_, _, hdr2.1⟩
  obtain ⟨rfl, hv2d⟩ := hdr2.2 _ _ ht2d
  rw [hv2d] at hr2d
  -- Second retransmission.
  obtain ⟨o3, s3, he3, ht3, hr3, hreach3⟩ := advance hs hr2d hreach2d
    (x := .tick ((u2d.nextAt.getD 0) - u2d.now)) (within_of (by decide)) trivial
    ⟨_, _, retry2.1⟩
  obtain ⟨rfl, hv3⟩ := retry2.2 _ _ ht3
  rw [hv3] at hr3
  obtain ⟨d3, hd3, hdk3, hq3⟩ := u3_drain
  have hdr3 := drain_gen (r := exampleEntropy) hd3 hq3
  obtain ⟨o3d, s3d, he3d, ht3d, hr3d, hreach3d⟩ := advance hs hr3 hreach3 (x := .drain)
    (within_of (by decide)) trivial ⟨_, _, hdr3.1⟩
  obtain ⟨rfl, hv3d⟩ := hdr3.2 _ _ ht3d
  rw [hv3d] at hr3d
  -- Third retransmission.
  obtain ⟨o4, s4, he4, ht4, hr4, hreach4⟩ := advance hs hr3d hreach3d
    (x := .tick ((u3d.nextAt.getD 0) - u3d.now)) (within_of (by decide)) trivial
    ⟨_, _, retry3.1⟩
  obtain ⟨rfl, hv4⟩ := retry3.2 _ _ ht4
  rw [hv4] at hr4
  obtain ⟨d4, hd4, hdk4, hq4⟩ := u4_drain
  have hdr4 := drain_gen (r := exampleEntropy) hd4 hq4
  obtain ⟨o4d, s4d, he4d, ht4d, hr4d, hreach4d⟩ := advance hs hr4 hreach4 (x := .drain)
    (within_of (by decide)) trivial ⟨_, _, hdr4.1⟩
  obtain ⟨rfl, hv4d⟩ := hdr4.2 _ _ ht4d
  rw [hv4d] at hr4d
  -- No answer: fall back to the remembered lease.
  obtain ⟨o5, s5, he5, ht5, hr5, hreach5⟩ := advance hs hr4d hreach4d
    (x := .tick ((u4d.nextAt.getD 0) - u4d.now)) (within_of (by decide)) trivial
    ⟨_, _, giveUp4.1⟩
  obtain ⟨rfl, hv5⟩ := giveUp4.2 _ _ ht5
  rw [hv5] at hr5
  obtain ⟨n5, hn5, hq5⟩ := u5_drain
  have hdr5 := drain_gen (r := exampleEntropy) hn5 hq5
  obtain ⟨o6, s6, he6, ht6, -, hreach6⟩ := advance hs hr5 hreach5 (x := .drain)
    (within_of (by decide)) trivial ⟨_, _, hdr5.1⟩
  obtain ⟨rfl, hv6⟩ := hdr5.2 _ _ ht6
  obtain ⟨h51, h52, h53⟩ := u5_state
  rw [hst0]
  exact ⟨s1, s1d, s2, s2d, s3, s3d, s4, s4d, s5, s6, d1, n5, he1, hv1, u1_phase, he1d, hdk1,
    hdip1, hv1d, he2, hv2, ⟨d2, he2d, hdk2⟩, he3, hv3, ⟨d3, he3d, hdk3⟩, he4, hv4,
    ⟨d4, he4d, hdk4⟩, he5, hv5, h51, h52, he6, hreach6, hv6, h53⟩

end Witness

end DhcpClient

#print axioms DhcpClient.Witness.saved_fits
#print axioms DhcpClient.Witness.reboot_fallback
