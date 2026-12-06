import RfcFormUdp
import RfcFormUdpCoherentView
import UdpLayer.Record.Clause.Host
import UdpLayer.Record.Clause.Proto

/-!
# Positive and negative witnesses for `RfcFormUdp`

Concrete positive (valid RFC scenario accepted, proving zero deadlock /
unsatisfiability) and negative (counterexample rejected, proving zero
vacuity) witnesses for these rules of `RfcFormUdp.lean`:
* `sendFacts` depending on bound ports removes the `ownsSourcePort`
  deadlock after binding a port while still allowing `.portNotSenders` before
  binding (RFC 768 Fields & User Interface).
* `Facts.Coherent` constrains `f.route`/`f.routeSegmentsLeft` when
  `req.options = []` (RFC 8200 8.1), and reads `f.bootstrap` from the ports
  holding the bootstrap permission, so no configuration grants it (RFC 1122
  3.2.1.3 (a)).
* `Facts.Coherent` requires `(facts.ephemeralDraw ports req).Valid
  facts.ephemeral` (RFC 6056 3.3.1, 3.3.3).
* `localFragmentation` is pinned at host level on `Facts` rather than
  toggled per request (RFC 1122 3.3.3).
-/

namespace Udp.Host.FormAuditR3

open Udp Udp.Host

private def host4 : Address := .v4 [192, 0, 2, 1] rfl
private def peer4 : Address := .v4 [198, 51, 100, 2] rfl
private def host6 : Address := .v6 (List.replicate 15 0 ++ [1]) rfl
private def peer6 : Address := .v6 (List.replicate 15 0 ++ [2]) rfl
private def bogusRoute : Ipv6Address := ⟨[0xde, 0xad, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xbe, 0xef], rfl⟩

private def dualHostView : HostView :=
  { addresses := [host4, host6],
    services :=
      { getSrcAddr := fun remote _ => if remote.isV4 then some host4 else some host6,
        getMaxSizes := fun _ remote _ => if remote.isV4 then (65515, 1480) else (65535, 1240) } }

private def v6OnlyHostView : HostView :=
  { addresses := [host6],
    services :=
      { getSrcAddr := fun remote _ => if remote.isV4 then none else some host6,
        getMaxSizes := fun _ remote _ => if remote.isV4 then (65515, 556) else (65535, 1240) } }

private def alg2Small : Ephemeral.Facts :=
  { range := { min := 1024, max := 1025, ordered := by decide, fits := by decide }, algorithm := .random }

private def validAlg2Draw : Ephemeral.Draw :=
  { rands := [0, 1] }

private theorem validAlg2Draw_valid : validAlg2Draw.Valid alg2Small := by
  refine ⟨rfl, fun x hx => ?_⟩
  simp only [validAlg2Draw, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> (unfold Ephemeral.Random; decide)

/-- Coherent `Facts` where `ownsSourcePort` is `true` iff `srcPort = 0` or the
port is currently bound in `ports` (starts `false` for port 53!). -/
private def dynamicOwnFacts : Facts where
  settings := {}
  hostAddresses := [host4, host6]
  sendTunnelPorts := noTunnelPorts
  localFragmentation := false
  sendFacts := fun ports boots req =>
    { hostAddresses := [host4, host6],
      bootstrap := boots.any (fun p => p.port == req.srcPort),
      ownsSourcePort := decide (req.srcPort = 0) || ports.any (fun p => p.port == req.srcPort),
      chosenSource := if req.destination.isV4 then some host4 else some host6,
      mmsS := if req.destination.isV4 then 1480 else 1240,
      localFragmentation := false,
      }
  host := dualHostView
  ephemeral := alg2Small
  ephemeralDraw := fun _ _ _ => validAlg2Draw

private theorem dualHostView_sound : dualHostView.SourceSound := by
  refine ⟨?_, ?_⟩
  · intro a ha
    simp only [dualHostView, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> exact ⟨by decide, by decide⟩
  · intro remote _ a hg
    simp only [dualHostView] at hg
    cases remote with
    | v4 _ _ =>
      simp only [Address.isV4, ↓reduceIte, Option.some.injEq] at hg
      subst hg
      exact ⟨by simp [dualHostView], by simp [Address.sameFamily, Address.isV4, host4]⟩
    | v6 _ _ =>
      simp only [Address.isV4, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hg
      subst hg
      exact ⟨by simp [dualHostView], by simp [Address.sameFamily, Address.isV4, host6]⟩

private theorem dynamicOwnFacts_coherent : dynamicOwnFacts.Coherent := by
  refine (coherent_iff _).2
    { host_addresses := rfl, receive_buffer := (fun _ h => by cases h),
      send_buffer := (fun _ h => by cases h), unicast := dualHostView_sound.1,
      source_sound := dualHostView_sound, ephemeral := (fun _ h => by cases h),
      draw_valid := fun _ _ _ => validAlg2Draw_valid, send := fun ports boots req => ?_ }
  refine { host_addresses := rfl, tunnel_ports := rfl, local_fragmentation := rfl, send_buffer := rfl,
           max_options := rfl, owns_source_port := ?_, bootstrap := rfl, no_route := fun _ => Or.inl rfl,
           chosen_source := rfl, mms_s := ?_ }
  · rintro (h0 | ⟨p, hp, hpp⟩)
    · simp [dynamicOwnFacts, h0]
    · simp only [dynamicOwnFacts, Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
      exact Or.inr ⟨p, hp, hpp⟩
  · intro _ _
    simp only [dynamicOwnFacts, dualHostView]
    cases req.destination.isV4 <;> rfl

/-- An event from `q` that comes with the facts `facts` (`Ev.Factual`), and
that `RunStep` takes to `q'`. -/
structure FactualStep (facts : Facts) (q : Run) (e : Ev Unit) (q' : Run) : Prop where
  /-- The event comes with the configuration's facts. -/
  factual : e.Factual facts q
  /-- `RunStep` takes it from `q` to `q'`. -/
  step : RunStep q e q'

/-- The receive port bound to port 53. -/
private def p53 : ReceivePort := ⟨none, 53, none⟩

/-- A send from port 53. -/
private def req53 : SendRequest :=
  { srcPort := 53, source := some host4, destination := peer4, dstPort := 5353, data := [97, 98, 99] }

/-- What `r3_c1_pos_bind_then_send_no_deadlock` shows, by name: under
`dynamicOwnFacts`, a send from port 53 refused before binding, the bind of
port 53, and a send from port 53 after it. -/
structure BindThenSend : Prop where
  /-- The facts are coherent. -/
  coherent : dynamicOwnFacts.Coherent
  /-- Before binding, the send is refused with `.portNotSenders`. -/
  refused : FactualStep dynamicOwnFacts { host := { ports := [] } }
    (.step (.send (dynamicOwnFacts.sendFacts [] [] req53) req53) (.send (.refused .portNotSenders)))
    { host := { ports := [] } }
  /-- Port 53 is bound. -/
  bound : FactualStep dynamicOwnFacts { host := { ports := [] } }
    (.step (.bind [host4, host6] alg2Small validAlg2Draw ⟨none, 53, none⟩) (.bind (.bound p53)))
    { host := { ports := [p53] } }
  /-- After binding, the send goes. -/
  sent : ∃ o rep q2, FactualStep dynamicOwnFacts { host := { ports := [p53] } }
    (.step (.send (dynamicOwnFacts.sendFacts [p53] [] req53) req53) (.send (.sent o rep))) q2

/-! ## Bound-port `ownsSourcePort` coherence (no deadlock!) -/

/-- Positive: Under `dynamicOwnFacts` (where port 53 is initially
unowned), (1) before binding port 53, sending from port 53 can be refused with
`.portNotSenders`; (2) binding port 53 succeeds; and (3) sending from port 53
after binding succeeds with zero deadlock! -/
theorem r3_c1_pos_bind_then_send_no_deadlock : BindThenSend := by
  let addrs : IpAddrs := .v4 [192, 0, 2, 1] [198, 51, 100, 2] rfl rfl
  let dg : Datagram := ⟨53, 5353, [97, 98, 99]⟩
  let ck := transmittedChecksum (computedChecksum addrs (layout dg 0))
  let o : IpSend :=
    { ipv6 := false, source := host4.octets, destination := peer4.octets,
      protocol := protocolNumber.toNat, tos := 0, hopLimit := none,
      dontFragment := false, options := [], payload := layout dg ck,
      initializing := false, receiverLimit := none }
  have hfits : SendFits (dynamicOwnFacts.sendFacts [p53] [] req53) req53 := by
    simp only [SendFits, Datagram.Fits, lengthLimit, effectiveOptionLen, paddedOptionLen,
      routingHeaderLen, dynamicOwnFacts, req53, peer4, Address.isV4, headerLen,
      maxLength, List.length_cons, List.length_nil, ↓reduceIte, Bool.true_or]
    omega
  have hsent : SendAllowed (dynamicOwnFacts.sendFacts [p53] [] req53) req53 (.sent o (some host4)) :=
    UdpClause.sent_allowed_iff.2 ⟨host4,
      { addressed := ⟨rfl, rfl, rfl⟩, protocol := rfl, options := rfl, hop_limit := rfl, tos := rfl,
        dont_fragment := rfl, initializing := rfl, receiver_limit := rfl, source := rfl,
        reported_eq := fun _ hb => (Option.some.inj hb).symm,
        source_ok := Or.inl ⟨List.mem_cons_self, by decide, by decide⟩,
        owns_port := by decide, fits := hfits,
        encoded := ⟨addrs, rfl, UdpClause.encodes_iff.2 ⟨ck,
          { src_port := by decide, dst_port := by decide, length := by decide, octets := rfl,
            checksum := Or.inl rfl }⟩⟩ }⟩
  exact
    { coherent := dynamicOwnFacts_coherent
      refused :=
        { factual := rfl
          step := runStep_step_iff.2
            { send_error_room := (fun _ h => by cases h), unreachable := (fun _ _ _ h => by cases h),
              step := ⟨rfl, rfl⟩, sending := rfl, errors := rfl, ephemeral_binds := rfl } }
      bound :=
        { factual := ⟨rfl, rfl, rfl, rfl⟩
          step := runStep_step_iff.2
            { send_error_room := (fun _ h => by cases h), unreachable := (fun _ _ _ h => by cases h),
              step := ⟨UdpClause.bound_iff.2
                { address_held := (fun _ h => by cases h), remote_ok := (fun _ _ h => by cases h),
                  fresh := (fun h => by cases h), port := Or.inl ⟨rfl, by decide⟩ }, rfl⟩,
              sending := rfl, errors := rfl, ephemeral_binds := rfl } }
      sent := ⟨o, some host4, { host := { ports := [p53], sent := 1 } },
        { factual := rfl
          step := runStep_step_iff.2
            { send_error_room := (fun _ h => by cases h), unreachable := (fun _ _ _ h => by cases h),
              step := ⟨hsent, rfl⟩, sending := rfl, errors := rfl, ephemeral_binds := rfl } }⟩ }

/-- Negative: A static `sendFacts` that leaves
`ownsSourcePort = false` for port 53 even when port 53 is in `ports` is
rejected by `Facts.Coherent`. -/
theorem r3_c1_neg_static_unowned_bound_port_rejected :
    let badFacts : Facts :=
      { dynamicOwnFacts with
        sendFacts := fun _ _ req =>
          { dynamicOwnFacts.sendFacts [] [] req with ownsSourcePort := decide (req.srcPort = 0) } }
    ¬ badFacts.Coherent := by
  intro badFacts hcoh
  have h53 := (((coherent_iff _).mp hcoh).send [⟨none, 53, none⟩] []
    { srcPort := 53, destination := peer4, dstPort := 80, data := [] }).owns_source_port
    (Or.inr ⟨⟨none, 53, none⟩, List.mem_cons_self, rfl⟩)
  cases h53

/-! ## `Facts.Coherent` constrains `route`/`routeSegmentsLeft` and `bootstrap` -/

/-- Positive: under `dynamicOwnFacts`, a send from a port holding the
bootstrap permission reads it, and one from any other port does not; the
facts are coherent. -/
theorem r3_c4_pos_bootstrap_read_from_state :
    dynamicOwnFacts.Coherent ∧
    (dynamicOwnFacts.sendFacts [⟨none, 68, none⟩] [⟨none, 68, none⟩]
        { srcPort := 68, destination := peer4, dstPort := 67, data := [] }).bootstrap = true ∧
    (dynamicOwnFacts.sendFacts [⟨none, 68, none⟩, ⟨none, 69, none⟩] [⟨none, 68, none⟩]
        { srcPort := 69, destination := peer4, dstPort := 67, data := [] }).bootstrap = false :=
  ⟨dynamicOwnFacts_coherent, rfl, rfl⟩

/-- Negative 1: Setting a bogus IPv6
`route := [dead::beef]` with `routeSegmentsLeft := 1` when `req.options = []`
(corrupting every outgoing IPv6 UDP checksum) is rejected by `Facts.Coherent`. -/
theorem r3_c4_neg_phantom_route_rejected :
    let badRouteFacts : Facts :=
      { dynamicOwnFacts with
        sendFacts := fun ports boots req =>
          { dynamicOwnFacts.sendFacts ports boots req with
            route := [bogusRoute], routeSegmentsLeft := 1 } }
    ¬ badRouteFacts.Coherent := by
  intro badRouteFacts hcoh
  have hr := (((coherent_iff _).mp hcoh).send [] []
    { srcPort := 1234, source := some host6, destination := peer6, dstPort := 53,
      data := [1, 2, 3], options := [] }).no_route rfl
  rcases hr with h | h <;> cases h

/-- Negative 2: a configuration that grants
the bootstrap permission to every send (`bootstrap := true`), so that one
from a port that does not hold it may go from `0.0.0.0`, is rejected by
`Facts.Coherent`. -/
theorem r3_c4_neg_configured_bootstrap_rejected :
    let badBootFacts : Facts :=
      { dynamicOwnFacts with
        sendFacts := fun ports boots req =>
          { dynamicOwnFacts.sendFacts ports boots req with bootstrap := true } }
    ¬ badBootFacts.Coherent := by
  intro badBootFacts hcoh
  have hi := (((coherent_iff _).mp hcoh).send [] []
    { srcPort := 1234, source := some (.v4 [0, 0, 0, 0] rfl), destination := peer4,
      dstPort := 53, data := [1, 2, 3] }).bootstrap
  cases hi

/-! ## `Facts.Coherent` requires valid `ephemeralDraw` -/

/-- Positive: Under `dynamicOwnFacts` (Algorithm 2 with valid
`ephemeralDraw`), binding with `port = 0` succeeds and selects an ephemeral
port in range. -/
theorem r3_m1_pos_alg2_valid_draw_binds :
    let q0 : Run := { host := { ports := [] } }
    let req : BindRequest := ⟨none, 0, none⟩
    let p1024 : ReceivePort := ⟨none, 1024, none⟩
    let q1 : Run := { host := { ports := [p1024] }, ephemeralBinds := 1 }
    dynamicOwnFacts.Coherent ∧
    FactualStep dynamicOwnFacts q0
      (.step (.bind [host4, host6] alg2Small validAlg2Draw req) (.bind (.bound p1024))) q1 := by
  intro q0 req p1024 q1
  have hsel : Ephemeral.SelectsFor alg2Small validAlg2Draw
      (fun port => ReceivePort.Unique [] ((⟨none, 0, none⟩ : BindRequest).withPort port))
      (ReceivePort.InUse []) (some 1024) :=
    UdpClause.selectsFor_iff.2 ⟨fun _ => true,
      { permitted := (fun _ h => by cases h), valid := validAlg2Draw_valid,
        suitable := { accepts_unique := (fun _ _ _ hp => by cases hp),
                      refuses_for_reason := (fun _ h => by cases h) },
        result_eq := by decide }⟩
  exact ⟨dynamicOwnFacts_coherent,
    { factual := ⟨rfl, rfl, rfl, rfl⟩
      step := runStep_step_iff.2
        { send_error_room := (fun _ h => by cases h), unreachable := (fun _ _ _ h => by cases h),
          step := ⟨UdpClause.bound_iff.2
            { address_held := (fun _ h => by cases h), remote_ok := (fun _ _ h => by cases h),
              fresh := (fun h => by cases h),
              port := Or.inr { zero := rfl, selected := ⟨1024, rfl, fun _ => ⟨by decide, by decide⟩, hsel⟩ } },
            rfl⟩,
          sending := rfl, errors := rfl, ephemeral_binds := rfl } }⟩

/-- Negative: Using Algorithm 2 (`.random`)
with the empty draw `{}` (`rands = []`) is rejected by `Facts.Coherent`. -/
theorem r3_m1_neg_invalid_empty_draw_rejected :
    let badDrawFacts : Facts :=
      { dynamicOwnFacts with ephemeralDraw := fun _ _ _ => {} }
    ¬ badDrawFacts.Coherent := by
  intro badDrawFacts hcoh
  have hv := ((coherent_iff _).mp hcoh).draw_valid 0 [] ⟨none, 0, none⟩
  exact absurd hv.1 (by decide)

/-! ## Host-level `localFragmentation` (no per-request toggle) -/

/-- Negative: A host with `localFragmentation := false` cannot flip
`f.localFragmentation := true` on oversized send requests. -/
theorem r3_m3_neg_per_request_frag_toggle_rejected :
    let badFragFacts : Facts :=
      { dynamicOwnFacts with
        localFragmentation := false,
        sendFacts := fun ports boots req =>
          { dynamicOwnFacts.sendFacts ports boots req with
            localFragmentation := decide (1480 < req.data.length) } }
    ¬ badFragFacts.Coherent := by
  intro badFragFacts hcoh
  obtain ⟨d, hd⟩ : ∃ d : Bytes, d.length = 1500 := ⟨List.replicate 1500 0, List.length_replicate⟩
  have hf := (((coherent_iff _).mp hcoh).send [] []
    { srcPort := 0, destination := peer4, dstPort := 53, data := d }).local_fragmentation
  have hf' : decide (1480 < d.length) = false := hf
  rw [hd] at hf'
  cases hf'

/-! ## Receive and send buffer capacity coherence (`Facts.Coherent`) -/

/-- Positive witness: configuring `receiveBuffer := some 8192` (`net`'s real
UDP receive buffer size) satisfies `Facts.Coherent`. -/
theorem receiveBuffer_8192_coherent :
    ({ dynamicOwnFacts with settings := { receiveBuffer := some 8192 } } : Facts).Coherent :=
  (coherent_iff _).2
    { (coherent_iff _).1 dynamicOwnFacts_coherent with
      send := fun ports boots req => { ((coherent_iff _).1 dynamicOwnFacts_coherent).send ports boots req with }
      receive_buffer := fun cap hc => by
        simp only [Option.some.injEq] at hc
        subst hc
        decide }

/-- Negative witness: configuring an undersized `receiveBuffer := some 100`
(below RFC 8200 5 / RFC 1122 3.3.2 minimum) is rejected by `Facts.Coherent`. -/
theorem receiveBuffer_100_not_coherent :
    ¬ ({ dynamicOwnFacts with settings := { receiveBuffer := some 100 } } : Facts).Coherent := by
  intro hcoh
  have h100 := ((coherent_iff _).1 hcoh).receive_buffer 100 rfl
  exact absurd h100 (by decide)

/-- Positive and negative witnesses for `Facts.sendBuffer` coherence. -/
theorem sendBuffer_8192_coherent :
    ({ dynamicOwnFacts with
       sendBuffer := some 8192,
       sendFacts := fun ports boots req =>
         { dynamicOwnFacts.sendFacts ports boots req with sendBuffer := some 8192 } } : Facts).Coherent := by
  have h := (coherent_iff _).1 dynamicOwnFacts_coherent
  exact (coherent_iff _).2
    { h with
      send_buffer := fun cap hc => by cases hc; decide
      send := fun ports boots req => { h.send ports boots req with send_buffer := rfl } }

theorem sendBuffer_100_not_coherent :
    ¬ ({ dynamicOwnFacts with sendBuffer := some 100 } : Facts).Coherent := by
  intro hcoh
  exact absurd (((coherent_iff _).1 hcoh).send_buffer 100 rfl) (by decide)

#print axioms r3_c1_pos_bind_then_send_no_deadlock
#print axioms r3_c1_neg_static_unowned_bound_port_rejected
#print axioms r3_c4_pos_bootstrap_read_from_state
#print axioms r3_c4_neg_phantom_route_rejected
#print axioms r3_c4_neg_configured_bootstrap_rejected
#print axioms r3_m1_pos_alg2_valid_draw_binds
#print axioms r3_m1_neg_invalid_empty_draw_rejected
#print axioms r3_m3_neg_per_request_frag_toggle_rejected

end Udp.Host.FormAuditR3
