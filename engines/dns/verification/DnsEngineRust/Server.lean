import DnsEngineRust.Send

/-! # The server side: a message the codec could not decode

`Input::Malformed { route, octets, opt_present }` is the spec's
`.malformed (routeView route) (failView octets opt_present)`: the header,
the questions and the OPT record the codec recovered are read from the
octets (`failView`), so only the codec's OPT finding is carried beside
them.

* `listening_spec`, `connected_spec`: the engine's tests are the spec's
  `listening` and `connected` of the related state.
* `query_header_spec`: a whole header with QR clear, as the decoder reads
  the octets (`Dns.decodeHeader`, RFC 1035 section 4.1.1).
* `reply_route_spec`: on a listening route the engine's reply route meets
  `ServerRoute` (RFC 2181 section 4.1).
* `malformed_step`, both sides: FORMERR exactly where
  `Transition.malformed` applies, nothing otherwise, each time by the
  premise of `malformedIgnored` that holds. The spec also lets an engine
  ignore a malformed message without OPT (`malformedClassicIgnored`); this
  engine answers it like any other (RFC 1035 section 4.1.1). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace DnsEngineRust

variable {B : Type} [ob : message.Octets B] {L S A C Q P X : Usize} {cfg : DnsEngine.Config}

/-! ## The configuration's tables -/

theorem listens_spec (c : Config P X) (hc : c.listener_count.val ≤ P.val) (l : Endpoint) :
    Config.listens c l =
      ok (decide (epView l ∈ (c.listeners.val.take c.listener_count.val).map epView)) := by
  unfold Config.listens
  rw [any_spec table.SameEndpoint.Insts.Fictionet_engine_dnsTableTestEndpoint l
    (fun row => decide (epView row = epView l)) (sameEndpoint_test l) c.listeners
    c.listener_count hc]
  congr 1
  simp only [List.any_eq, List.mem_map, decide_eq_decide, decide_eq_true_eq]

theorem addressOf_test (e : Endpoint) (row : Address) :
    table.AddressOf.Insts.Fictionet_engine_dnsTableTestAddress.test e row =
      ok (decide (addressView row = addrView e)) := by
  show Address.is_of row e = _
  unfold Address.is_of
  rw [same_addr_spec]
  rfl

theorem is_unicast_spec (c : Config P X) (hc : c.unicast_count.val ≤ P.val) (e : Endpoint) :
    Config.is_unicast c e =
      ok (decide (addrView e ∈ (c.unicast.val.take c.unicast_count.val).map addressView)) := by
  unfold Config.is_unicast
  rw [any_spec table.AddressOf.Insts.Fictionet_engine_dnsTableTestAddress e
    (fun row => decide (addressView row = addrView e)) (addressOf_test e) c.unicast
    c.unicast_count hc]
  congr 1
  simp only [List.any_eq, List.mem_map, decide_eq_decide, decide_eq_true_eq]

/-- `Config::reply_address`: with a unicast address, one of them. -/
theorem reply_address_loop_spec (c : Config P X) (hc : c.unicast_count.val ≤ P.val)
    (hpos : 0 < c.unicast_count.val) (remote : Endpoint) :
    ∀ (n : Nat) (at' : Usize), c.unicast_count.val - at'.val = n → at'.val ≤ c.unicast_count.val →
      ∃ a, Config.reply_address_loop c remote at' = ok (some a) ∧
        a ∈ c.unicast.val.take c.unicast_count.val := by
  have h0 : (0 : Nat) < (c.unicast.val.take c.unicast_count.val).length := by
    simp [array_length]; omega
  have hP : (0 : Nat) < P.val := by omega
  have hfirst : c.unicast.val[0]'(by rw [array_length]; exact hP) ∈
      c.unicast.val.take c.unicast_count.val := by
    have := List.getElem_mem h0
    simpa using this
  intro n
  induction n with
  | zero =>
    intro at' hn hle
    have hnot : ¬ at' < c.unicast_count := by scalar_tac
    have hcp : c.unicast_count > 0#usize := by scalar_tac
    have hP' : (0#usize) < P := by scalar_tac
    refine ⟨_, ?_, hfirst⟩
    rw [Config.reply_address_loop]
    simp only [hnot, ↓reduceIte, hcp, hP', decide_true, Bool.and_self]
    rw [index_ok c.unicast 0#usize hP]
    simp
  | succ n ih =>
    intro at' hn hle
    have hlt : at' < c.unicast_count := by scalar_tac
    have hPa : at' < P := by scalar_tac
    have hPv : at'.val < P.val := by scalar_tac
    obtain ⟨a1, hadd, hv⟩ := add_one_ok at' (by scalar_tac)
    rw [Config.reply_address_loop]
    simp only [hlt, hPa, ↓reduceIte, index_ok c.unicast at' hPv, bind_ok]
    by_cases hw : (c.unicast.val[at'.val]'(by rw [array_length]; exact hPv)).wide = remote.wide
    · refine ⟨c.unicast.val[at'.val]'(by rw [array_length]; exact hPv), by simp [hw], ?_⟩
      have hlen : at'.val < (c.unicast.val.take c.unicast_count.val).length := by
        simp [array_length]; omega
      have := List.getElem_mem hlen
      simpa using this
    · simp only [hw, ↓reduceIte, hadd, bind_ok]
      exact ih a1 (by omega) (by omega)

theorem reply_address_spec (c : Config P X) (hc : c.unicast_count.val ≤ P.val)
    (hpos : 0 < c.unicast_count.val) (remote : Endpoint) :
    ∃ a, Config.reply_address c remote = ok (some a) ∧
      a ∈ c.unicast.val.take c.unicast_count.val :=
  reply_address_loop_spec c hc hpos remote _ 0#usize rfl (by simp)

/-! ## The tests on a route -/

/-- A connection a peer opened to a listener, as `ServedOn` tests it. -/
theorem servedOn_test (key : U64) (listeners : Array Endpoint P) (count : Usize)
    (hc : count.val ≤ P.val) (row : Connection) :
    (server.ServedOn.Insts.Fictionet_engine_dnsTableTestConnection P).test
        { key, listeners, count } row =
      ok (decide (row.key = key) && !row.client &&
        decide (epView row.local ∈ (listeners.val.take count.val).map epView)) := by
  show server.ServedOn.Insts.Fictionet_engine_dnsTableTestConnection.test _ row = _
  unfold server.ServedOn.Insts.Fictionet_engine_dnsTableTestConnection.test
  by_cases hk : row.key = key
  · subst hk
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, decide_true, Bool.true_and]
    cases hcl : row.client
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and]
      rw [any_spec table.SameEndpoint.Insts.Fictionet_engine_dnsTableTestEndpoint row.local
        (fun r => decide (epView r = epView row.local)) (sameEndpoint_test row.local) listeners
        count hc]
      congr 1
      simp only [List.any_eq, List.mem_map, decide_eq_decide, decide_eq_true_eq]
    · simp
  · have hk' : (row.key != key) = true := by simp [hk]
    simp [hk', hk]

/-- `listening`: a datagram to a listener, or a peer's connection to one. -/
theorem listening_spec {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (r : Route) :
    server.Dns.listening st r = ok (DnsEngine.listening cfg s (routeView r)) := by
  have hag := h.agrees
  cases r with
  | Udp l rm =>
    simp only [server.Dns.listening, routeView, DnsEngine.listening]
    rw [listens_spec st.config hag.listenerCount l, hag.listeners]
  | Tcp key =>
    simp only [server.Dns.listening, routeView, DnsEngine.listening]
    rw [any_spec (server.ServedOn.Insts.Fictionet_engine_dnsTableTestConnection P)
      { key, listeners := st.config.listeners, count := st.config.listener_count }
      (fun row => decide (row.key = key) && !row.client &&
        decide (epView row.local ∈
          (st.config.listeners.val.take st.config.listener_count.val).map epView))
      (servedOn_test key _ _ hag.listenerCount) st.connections st.connection_count
      h.connectionCount]
    rw [h.connections, List.any_map, hag.listeners]
    congr 1
    congr 1
    funext c
    simp only [Function.comp, connView]
    by_cases e : c.key = key
    · simp [e]
    · have hv : c.key.val ≠ key.val := fun v => e (UScalar.eq_of_val_eq v)
      simp [e, hv]

/-- `connected`: UDP always, TCP on a live connection. -/
theorem connected_spec {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (r : Route) :
    server.Dns.connected st r = ok (DnsEngine.connected s (routeView r)) := by
  cases r with
  | Udp l rm => rfl
  | Tcp key =>
    simp only [server.Dns.connected, Dns.has_connection, routeView, DnsEngine.connected]
    rw [any_spec table.KeyIs.Insts.Fictionet_engine_dnsTableTestConnection key
      (fun row => decide (row.key = key)) (keyIs_test key) st.connections st.connection_count
      h.connectionCount]
    rw [h.connections, List.any_map]
    congr 1
    congr 1
    funext c
    simp only [Function.comp, connView]
    by_cases e : c.key = key
    · simp [e]
    · have hv : c.key.val ≠ key.val := fun v => e (UScalar.eq_of_val_eq v)
      simp [e, hv]

/-- A whole header (12 octets) with QR clear, as the decoder reads it. -/
theorem query_header_spec (bytes : Slice U8) :
    message.query_header bytes = ok (decide (12 ≤ (octetsView bytes).length ∧
      (Dns.decodeHeader (octetsView bytes)).qr = false)) := by
  obtain ⟨v, hv, hvv⟩ := octet_spec bytes 2#usize
  unfold message.query_header
  simp only [hv, bind_ok]
  congr 1
  have hlen : (octetsView bytes).length = bytes.length := by simp [octetsView]
  have h2 : Dns.octet (octetsView bytes) 2 = v.val := hvv.symm
  have hqr : (Dns.decodeHeader (octetsView bytes)).qr = false ↔ v.val < 128 := by
    simp only [Dns.decodeHeader, h2]
    have : v.val < 256 := by scalar_tac
    constructor
    · intro hq
      by_contra hge
      have : v.val / 128 % 2 = 1 := by omega
      simp [this] at hq
    · intro hlt
      have : v.val / 128 % 2 = 0 := by omega
      simp [this]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, hlen, hqr]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by scalar_tac, by scalar_tac⟩
  · rintro ⟨h1, h2⟩; exact ⟨by scalar_tac, by scalar_tac⟩

/-- On a listening route the engine has a reply route, and it meets
`ServerRoute`: the same connection, or the datagram reversed, from the
listener's own address when it is unicast and otherwise from one of the
host's unicast addresses with the listener's port. -/
theorem reply_route_spec {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (r : Route) (hl : DnsEngine.listening cfg s (routeView r) = true) :
    ∃ reply, server.Dns.reply_route st r = ok (some reply) ∧
      DnsEngine.ServerRoute cfg (routeView r) (routeView reply) := by
  have hag := h.agrees
  cases r with
  | Tcp key => exact ⟨.Tcp key, rfl, rfl⟩
  | Udp l rm =>
    simp only [server.Dns.reply_route, is_unicast_spec st.config hag.unicastCount l, bind_ok]
    by_cases hu : addrView l ∈ (st.config.unicast.val.take st.config.unicast_count.val).map addressView
    · refine ⟨.Udp l rm, by simp only [decide_eq_true hu, ↓reduceIte], ?_⟩
      refine ⟨rfl, rfl, Or.inl ⟨rfl, ?_⟩⟩
      show addrView l ∈ cfg.unicastAddresses
      rw [hag.unicast]; exact hu
    · have hpos : 0 < st.config.unicast_count.val := by
        rcases h.replies with hp | hz
        · exact hp
        · exfalso
          simp only [routeView, DnsEngine.listening, decide_eq_true_eq] at hl
          rw [hag.listeners, hz] at hl
          simp at hl
      obtain ⟨a, ha, hmem⟩ := reply_address_spec st.config hag.unicastCount hpos rm
      refine ⟨.Udp { l with addr := a.addr, wide := a.wide } rm, by simp only [decide_eq_false hu, Bool.false_eq_true, ↓reduceIte, ha, bind_ok], ?_⟩
      refine ⟨rfl, rfl, Or.inr ⟨?_, ?_⟩⟩
      · show addrView l ∉ cfg.unicastAddresses
        rw [hag.unicast]; exact hu
      · show addrView { l with addr := a.addr, wide := a.wide } ∈ cfg.unicastAddresses
        rw [hag.unicast]
        exact List.mem_map.mpr ⟨a, hmem, rfl⟩

/-! ## The step -/

/-- The retained credit is unchanged by `touch`. -/
theorem retained_touch (s : DnsEngine.State) (r : DnsEngine.Route) :
    DnsEngine.retainedCredits (DnsEngine.touch s r) = DnsEngine.retainedCredits s := by
  cases r <;> simp [DnsEngine.touch, DnsEngine.retainedCredits]

/-- `Input::Malformed`, both sides: the engine queues FORMERR exactly where
`Transition.malformed` applies (a listening, live route and a whole header
with QR clear), after `touch`, and otherwise changes nothing, which is
`malformedIgnored` by the premise that holds. The driver reserved credit
for the reply (`ServerRoom` in `InputBelow`), and the octets handle hands
its octets over. -/
theorem malformed_step {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (r : Route) (b : B) (opt : Bool) {bytes : Slice U8} (hb : ob.octets b = ok bytes)
    (room : DnsEngine.retainedCredits s < cfg.maxRetained) :
    ∃ st' s', server.Dns.malformed ob st r b opt = ok st' ∧
      DnsEngine.Transition cfg s (.malformed (routeView r) (failView b opt)) none s' ∧
      Rel cfg st' s' := by
  have hbytes : bytesOf b = octetsView bytes := bytesOf_eq hb
  have hlist := listening_spec h r
  have hconn := connected_spec h r
  have hqh := query_header_spec bytes
  cases hl : DnsEngine.listening cfg s (routeView r) with
  | false =>
    refine ⟨st, s, by simp [server.Dns.malformed, hlist, hl], ?_, h⟩
    exact .malformedIgnored s _ _ (Or.inl hl)
  | true =>
    cases hc : DnsEngine.connected s (routeView r) with
    | false =>
      refine ⟨st, s, by simp [server.Dns.malformed, hlist, hl, hconn, hc], ?_, h⟩
      exact .malformedIgnored s _ _ (Or.inr (Or.inl hc))
    | true =>
      by_cases hq : 12 ≤ (octetsView bytes).length ∧ (Dns.decodeHeader (octetsView bytes)).qr = false
      · obtain ⟨reply, hrr, hroute⟩ := reply_route_spec h r hl
        obtain ⟨cs, htouch, hrel1⟩ := touch_spec h r
        have room1 : ∀ xs, QueueProofs.Holds ({ st with connections := cs } : Dns B L S A C Q P X).output xs →
            xs.length < Q.val := by
          intro xs hx
          have := retained_eq hrel1 xs hx
          have := retained_touch s (routeView r)
          have := h.capQ
          omega
        obtain ⟨q', henq, hrel2⟩ := enqueue_spec hrel1
          (Queued.Respond reply (Origin.Malformed b opt)) trivial room1
        refine ⟨_, _, ?_, ?_, hrel2⟩
        · simp [server.Dns.malformed, hlist, hl, hconn, hc, hb, hqh, hq, hrr, htouch, henq]
        · have hhead : (failView b opt).header = some (Dns.decodeHeader (bytesOf b)) := by
            simp only [failView, hbytes, hq.1, ↓reduceIte]
          have ht := DnsEngine.Transition.malformed (cfg := cfg) s (routeView r) (routeView reply)
            (failView b opt) (Dns.decodeHeader (bytesOf b)) hl hc hhead
            (by rw [hbytes]; exact hq.2) hroute
          exact ht
      · refine ⟨st, s, by simp [server.Dns.malformed, hlist, hl, hconn, hc, hb, hqh, hq], ?_, h⟩
        refine .malformedIgnored s _ _ (Or.inr (Or.inr ?_))
        by_cases hlen : 12 ≤ (octetsView bytes).length
        · have hqr : (Dns.decodeHeader (octetsView bytes)).qr = true := by
            cases e : (Dns.decodeHeader (octetsView bytes)).qr
            · exact absurd ⟨hlen, e⟩ hq
            · rfl
          refine Or.inr ⟨Dns.decodeHeader (octetsView bytes), ?_, hqr⟩
          simp only [failView, hbytes, hlen, ↓reduceIte]
        · left
          simp only [failView, hbytes, hlen, ↓reduceIte]

end DnsEngineRust

#print axioms DnsEngineRust.listening_spec
#print axioms DnsEngineRust.connected_spec
#print axioms DnsEngineRust.query_header_spec
#print axioms DnsEngineRust.reply_route_spec
#print axioms DnsEngineRust.malformed_step
