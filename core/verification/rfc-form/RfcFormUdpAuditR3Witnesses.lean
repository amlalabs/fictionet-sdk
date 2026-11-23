import RfcFormUdp

/-!
# Round-3 RFC Audit Positive and Negative Witnesses (`RfcFormUdp`)

Concrete positive (valid RFC scenario accepted, proving zero deadlock /
unsatisfiability) and negative (auditor counterexample rejected, proving zero
vacuity) witnesses for the Round-3 UDP audit findings in `RfcFormUdp.lean`:
* `R3-C1`: `sendFacts` depending on bound ports removes the `ownsSourcePort`
  deadlock after binding a port while still allowing `.portNotSenders` before
  binding (RFC 768 Fields & User Interface).
* `R3-C4`: `Facts.Coherent` constrains `f.route`/`f.routeSegmentsLeft` when
  `req.options = []` (RFC 8200 8.1) and forbids `f.initialization = true` when
  the host already has a configured address of `req.destination`'s family
  (RFC 1122 4.1.3.6, 3.2.1.3 (a)–(b); RFC 4291 2.5.2).
* `R3-M1`: `Facts.Coherent` requires `(facts.ephemeralDraw ports req).Valid
  facts.ephemeral` (RFC 6056 3.3.1, 3.3.3).
* `R3-m3`: `localFragmentation` is pinned at host level on `Facts` rather than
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
  { range := ⟨1024, 1025, by decide, by decide, by decide⟩, algorithm := .random }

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
  pathScope := .perPath
  sendFacts := fun ports req =>
    { hostAddresses := [host4, host6],
      initialization := false,
      ownsSourcePort := decide (req.srcPort = 0) || ports.any (fun p => p.port == req.srcPort),
      chosenSource := if req.destination.isV4 then some host4 else some host6,
      mmsS := if req.destination.isV4 then 1480 else 1240,
      localFragmentation := false,
      pathScope := .perPath }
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
  refine ⟨rfl, rfl, (fun _ h => by cases h), (fun _ h => by cases h), dualHostView_sound.1,
    dualHostView_sound, (fun _ h => by cases h), (fun _ _ _ => validAlg2Draw_valid), ?_⟩
  intro ports req
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, (fun h => by cases h), (fun _ => Or.inl rfl), rfl, ?_⟩
  · rintro (h0 | ⟨p, hp, hpp⟩)
    · simp [dynamicOwnFacts, h0]
    · simp only [dynamicOwnFacts, Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
      exact Or.inr ⟨p, hp, hpp⟩
  · intro _ _
    simp only [dynamicOwnFacts, dualHostView]
    cases req.destination.isV4 <;> rfl

/-! ## R3-C1: Bound-port `ownsSourcePort` coherence (no deadlock!) -/

/-- R3-C1 (Positive): Under `dynamicOwnFacts` (where port 53 is initially
unowned), (1) before binding port 53, sending from port 53 can be refused with
`.portNotSenders`; (2) binding port 53 succeeds; and (3) sending from port 53
after binding succeeds with zero deadlock! -/
theorem r3_c1_pos_bind_then_send_no_deadlock :
    let q0 : Run := { host := { ports := [] } }
    let p53 : ReceivePort := ⟨none, 53, none⟩
    let q1 : Run := { host := { ports := [p53] } }
    let req53 : SendRequest :=
      { srcPort := 53, source := some host4, destination := peer4, dstPort := 5353,
        data := [97, 98, 99] }
    dynamicOwnFacts.Coherent ∧
    (Ev.Factual (Message := Unit) dynamicOwnFacts q0
        (.step (.send (dynamicOwnFacts.sendFacts [] req53) req53) (.send (.refused .portNotSenders))) ∧
      RunStep (Message := Unit) q0
        (.step (.send (dynamicOwnFacts.sendFacts [] req53) req53) (.send (.refused .portNotSenders))) q0) ∧
    (Ev.Factual (Message := Unit) dynamicOwnFacts q0
        (.step (.bind [host4, host6] alg2Small validAlg2Draw ⟨none, 53, none⟩) (.bind (.bound p53))) ∧
      RunStep (Message := Unit) q0
        (.step (.bind [host4, host6] alg2Small validAlg2Draw ⟨none, 53, none⟩) (.bind (.bound p53))) q1) ∧
    ∃ o rep q2,
      Ev.Factual (Message := Unit) dynamicOwnFacts q1
        (.step (.send (dynamicOwnFacts.sendFacts [p53] req53) req53) (.send (.sent o rep))) ∧
      RunStep (Message := Unit) q1
        (.step (.send (dynamicOwnFacts.sendFacts [p53] req53) req53) (.send (.sent o rep))) q2 := by
  refine ⟨dynamicOwnFacts_coherent, ?_, ?_, ?_⟩
  · exact ⟨rfl, (fun _ h => by cases h), (fun _ _ _ h => by cases h), ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
  · refine ⟨⟨rfl, rfl, rfl, rfl⟩, (fun _ h => by cases h), (fun _ _ _ h => by cases h), ⟨?_, rfl⟩, rfl, rfl, rfl⟩
    exact ⟨(fun _ h => by cases h), (fun _ _ h => by cases h), (fun h => by cases h),
      Or.inl ⟨rfl, by decide⟩⟩
  · let req53 : SendRequest :=
      { srcPort := 53, source := some host4, destination := peer4, dstPort := 5353,
        data := [97, 98, 99] }
    let p53 : ReceivePort := ⟨none, 53, none⟩
    let addrs : IpAddrs := .v4 [192, 0, 2, 1] [198, 51, 100, 2] rfl rfl
    let dg : Datagram := ⟨53, 5353, [97, 98, 99]⟩
    let ck := transmittedChecksum (computedChecksum addrs (layout dg 0))
    let o : IpSend :=
      { ipv6 := false, source := host4.octets, destination := peer4.octets,
        protocol := protocolNumber.toNat, tos := 0, hopLimit := none,
        dontFragment := false, options := [], payload := layout dg ck,
        initializing := false, receiverLimit := none }
    refine ⟨o, some host4, { host := { ports := [p53], sent := 1 } }, rfl,
      (fun _ h => by cases h), (fun _ _ _ h => by cases h), ⟨?_, rfl⟩, rfl, rfl, rfl⟩
    refine ⟨host4, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      (fun _ hb => (Option.some.inj hb).symm),
      Or.inl ⟨List.mem_cons_self, by decide, by decide⟩,
      by decide, ?_, addrs, rfl, by decide, by decide, by decide, ck, rfl, Or.inl rfl⟩
    simp only [SendFits, Datagram.Fits, lengthLimit, effectiveOptionLen, paddedOptionLen,
      routingHeaderLen, State.effectiveSendFacts, sendSource, effectiveDestination, sendTos,
      pmtuBound, dynamicOwnFacts, peer4, Address.isV4, headerLen,
      maxLength, List.length_cons, List.length_nil, ↓reduceIte, Bool.true_or,
      Option.map_none, Option.getD_none, List.find?_nil]
    omega

/-- R3-C1 (Negative — Auditor Counterexample): A static `sendFacts` that leaves
`ownsSourcePort = false` for port 53 even when port 53 is in `ports` is
rejected by `Facts.Coherent`. -/
theorem r3_c1_neg_static_unowned_bound_port_rejected :
    let badFacts : Facts :=
      { dynamicOwnFacts with
        sendFacts := fun _ req =>
          { dynamicOwnFacts.sendFacts [] req with ownsSourcePort := decide (req.srcPort = 0) } }
    ¬ badFacts.Coherent := by
  intro badFacts hcoh
  have h53 := (hcoh.2.2.2.2.2.2.2.2 [⟨none, 53, none⟩]
    { srcPort := 53, destination := peer4, dstPort := 80, data := [] }).2.2.2.2.2.2.1
    (Or.inr ⟨⟨none, 53, none⟩, List.mem_cons_self, rfl⟩)
  cases h53

/-! ## R3-C4: `Facts.Coherent` constrains `route`/`routeSegmentsLeft` and `initialization` -/

/-- R3-C4 (Positive): An IPv6-only host (no configured IPv4 address) may set
`initialization = true` for IPv4 sends (e.g., DHCPv4 from `0.0.0.0`) and
satisfy `Facts.Coherent`, and a normal send with `req.options = []` and
`f.route = []` satisfies `Facts.Coherent`. -/
theorem r3_c4_pos_init_without_family_addr_coherent :
    let initV4Facts : Facts :=
      { settings := {},
        hostAddresses := [host6],
        sendTunnelPorts := noTunnelPorts,
        localFragmentation := false,
        pathScope := .perPath,
        sendFacts := fun _ req =>
          { hostAddresses := [host6],
            initialization := req.destination.isV4,
            ownsSourcePort := true,
            chosenSource := if req.destination.isV4 then none else some host6,
            route := [],
            mmsS := if req.destination.isV4 then 556 else 1240,
            localFragmentation := false,
            pathScope := .perPath },
        host := v6OnlyHostView,
        ephemeral := alg2Small,
        ephemeralDraw := fun _ _ _ => validAlg2Draw }
    initV4Facts.Coherent := by
  have hsound : v6OnlyHostView.SourceSound := by
    refine ⟨?_, ?_⟩
    · intro a ha
      simp only [v6OnlyHostView, List.mem_singleton] at ha
      subst ha; exact ⟨by decide, by decide⟩
    · intro remote _ a hg
      simp only [v6OnlyHostView] at hg
      cases remote with
      | v4 _ _ => simp [Address.isV4] at hg
      | v6 _ _ =>
        simp only [Address.isV4, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hg
        subst hg
        exact ⟨by simp [v6OnlyHostView], by simp [Address.sameFamily, Address.isV4, host6]⟩
  intro initV4Facts
  refine ⟨rfl, rfl, (fun _ h => by cases h), (fun _ h => by cases h), hsound.1, hsound,
    (fun _ h => by cases h), (fun _ _ _ => validAlg2Draw_valid), ?_⟩
  intro ports req
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, (fun _ => rfl), ?_, (fun _ => Or.inl rfl), rfl, ?_⟩
  · intro hinit a ha
    have ha' : a = host6 := List.mem_singleton.1 ha
    subst ha'
    have hv4 : req.destination.isV4 = true := hinit
    rw [Address.sameFamily, hv4]
    rfl
  · intro _ _
    dsimp only [initV4Facts, v6OnlyHostView]
    cases req.destination.isV4 <;> rfl

/-- R3-C4 (Negative 1 — Auditor Counterexample 1): Setting a bogus IPv6
`route := [dead::beef]` with `routeSegmentsLeft := 1` when `req.options = []`
(corrupting every outgoing IPv6 UDP checksum) is rejected by `Facts.Coherent`. -/
theorem r3_c4_neg_phantom_route_rejected :
    let badRouteFacts : Facts :=
      { dynamicOwnFacts with
        sendFacts := fun ports req =>
          { dynamicOwnFacts.sendFacts ports req with
            route := [bogusRoute], routeSegmentsLeft := 1 } }
    ¬ badRouteFacts.Coherent := by
  intro badRouteFacts hcoh
  have hr := (hcoh.2.2.2.2.2.2.2.2 []
    { srcPort := 1234, source := some host6, destination := peer6, dstPort := 53,
      data := [1, 2, 3], options := [] }).2.2.2.2.2.2.2.2.1 rfl
  rcases hr with h | h <;> cases h

/-- R3-C4 (Negative 2 — Auditor Counterexample 2): Setting `initialization := true`
on a configured dual-stack host (`hostAddresses = [host4, host6]`) to bypass
`SourceOk` for `0.0.0.0` / `::` is rejected by `Facts.Coherent`. -/
theorem r3_c4_neg_configured_host_init_rejected :
    let badInitFacts : Facts :=
      { dynamicOwnFacts with
        sendFacts := fun ports req =>
          { dynamicOwnFacts.sendFacts ports req with
            initialization := true, thisNetworkSource := fun _ => true } }
    ¬ badInitFacts.Coherent := by
  intro badInitFacts hcoh
  have hi := (hcoh.2.2.2.2.2.2.2.2 []
    { srcPort := 1234, source := some (.v4 [0, 0, 0, 0] rfl), destination := peer4,
      dstPort := 53, data := [1, 2, 3] }).2.2.2.2.2.2.2.1 rfl host4 List.mem_cons_self
  cases hi

/-! ## R3-M1: `Facts.Coherent` requires valid `ephemeralDraw` -/

/-- R3-M1 (Positive): Under `dynamicOwnFacts` (Algorithm 2 with valid
`ephemeralDraw`), binding with `port = 0` succeeds and selects an ephemeral
port in range. -/
theorem r3_m1_pos_alg2_valid_draw_binds :
    let q0 : Run := { host := { ports := [] } }
    let req : BindRequest := ⟨none, 0, none⟩
    let p1024 : ReceivePort := ⟨none, 1024, none⟩
    let q1 : Run := { host := { ports := [p1024] }, ephemeralBinds := 1 }
    dynamicOwnFacts.Coherent ∧
    Ev.Factual (Message := Unit) dynamicOwnFacts q0
      (.step (.bind [host4, host6] alg2Small validAlg2Draw req) (.bind (.bound p1024))) ∧
    RunStep (Message := Unit) q0
      (.step (.bind [host4, host6] alg2Small validAlg2Draw req) (.bind (.bound p1024))) q1 := by
  refine ⟨dynamicOwnFacts_coherent, ⟨rfl, rfl, rfl, rfl⟩, (fun _ h => by cases h),
    (fun _ _ _ h => by cases h), ⟨?_, rfl⟩, rfl, rfl, rfl⟩
  refine ⟨(fun _ h => by cases h), (fun _ _ h => by cases h), (fun h => by cases h),
    Or.inr ⟨rfl, 1024, rfl, (fun _ => ⟨by decide, by decide⟩), ?_⟩⟩
  refine ⟨(fun _ h => by cases h), validAlg2Draw_valid, (fun _ => true),
    ⟨(fun _ _ _ hp => by cases hp), (fun _ h => by cases h)⟩, by decide⟩

/-- R3-M1 (Negative — Auditor Counterexample): Using Algorithm 2 (`.random`)
with the empty draw `{}` (`rands = []`) is rejected by `Facts.Coherent`. -/
theorem r3_m1_neg_invalid_empty_draw_rejected :
    let badDrawFacts : Facts :=
      { dynamicOwnFacts with ephemeralDraw := fun _ _ _ => {} }
    ¬ badDrawFacts.Coherent := by
  intro badDrawFacts hcoh
  have hv := hcoh.2.2.2.2.2.2.2.1 0 [] ⟨none, 0, none⟩
  exact absurd hv.1 (by decide)

/-! ## R3-m3: Host-level `localFragmentation` (no per-request toggle) -/

/-- R3-m3 (Negative): A host with `localFragmentation := false` cannot flip
`f.localFragmentation := true` on oversized send requests. -/
theorem r3_m3_neg_per_request_frag_toggle_rejected :
    let badFragFacts : Facts :=
      { dynamicOwnFacts with
        localFragmentation := false,
        sendFacts := fun ports req =>
          { dynamicOwnFacts.sendFacts ports req with
            localFragmentation := decide (1480 < req.data.length) } }
    ¬ badFragFacts.Coherent := by
  intro badFragFacts hcoh
  obtain ⟨d, hd⟩ : ∃ d : Bytes, d.length = 1500 := ⟨List.replicate 1500 0, List.length_replicate⟩
  have hf := (hcoh.2.2.2.2.2.2.2.2 []
    { srcPort := 0, destination := peer4, dstPort := 53, data := d }).2.2.1
  have hf' : decide (1480 < d.length) = false := hf
  rw [hd] at hf'
  cases hf'

/-! ## Receive and send buffer capacity coherence (`Facts.Coherent`) -/

/-- Positive witness: configuring `receiveBuffer := some 8192` (`net`'s real
UDP receive buffer size) satisfies `Facts.Coherent`. -/
theorem receiveBuffer_8192_coherent :
    ({ dynamicOwnFacts with settings := { receiveBuffer := some 8192 } } : Facts).Coherent := by
  obtain ⟨h1, h2, -, hsb, h3, h4, h5, h6, h7⟩ := dynamicOwnFacts_coherent
  exact ⟨h1, h2, (fun cap hc => by
    simp only [Option.some.injEq] at hc
    subst hc
    decide), hsb, h3, h4, h5, h6, h7⟩

/-- Negative witness: configuring an undersized `receiveBuffer := some 100`
(below RFC 8200 5 / RFC 1122 3.3.2 minimum) is rejected by `Facts.Coherent`. -/
theorem receiveBuffer_100_not_coherent :
    ¬ ({ dynamicOwnFacts with settings := { receiveBuffer := some 100 } } : Facts).Coherent := by
  intro hcoh
  have h100 := hcoh.2.2.1 100 rfl
  exact absurd h100 (by decide)

/-- Positive and negative witnesses for `Facts.sendBuffer` coherence. -/
theorem sendBuffer_8192_coherent :
    ({ dynamicOwnFacts with
       sendBuffer := some 8192,
       sendFacts := fun ports req =>
         { dynamicOwnFacts.sendFacts ports req with sendBuffer := some 8192 } } : Facts).Coherent := by
  obtain ⟨h1, h2, hrb, -, h3, h4, h5, h6, h7⟩ := dynamicOwnFacts_coherent
  refine ⟨h1, h2, hrb, (fun cap hc => by cases hc; decide), h3, h4, h5, h6, fun ports req => ?_⟩
  obtain ⟨a1, a2, a3, a4, -, a6, a7, a8, a9, a10, a11⟩ := h7 ports req
  exact ⟨a1, a2, a3, a4, rfl, a6, a7, a8, a9, a10, a11⟩

theorem sendBuffer_100_not_coherent :
    ¬ ({ dynamicOwnFacts with sendBuffer := some 100 } : Facts).Coherent := by
  intro hcoh
  exact absurd (hcoh.2.2.2.1 100 rfl) (by decide)

#print axioms r3_c1_pos_bind_then_send_no_deadlock
#print axioms r3_c1_neg_static_unowned_bound_port_rejected
#print axioms r3_c4_pos_init_without_family_addr_coherent
#print axioms r3_c4_neg_phantom_route_rejected
#print axioms r3_c4_neg_configured_host_init_rejected
#print axioms r3_m1_pos_alg2_valid_draw_binds
#print axioms r3_m1_neg_invalid_empty_draw_rejected
#print axioms r3_m3_neg_per_request_frag_toggle_rejected

end Udp.Host.FormAuditR3
