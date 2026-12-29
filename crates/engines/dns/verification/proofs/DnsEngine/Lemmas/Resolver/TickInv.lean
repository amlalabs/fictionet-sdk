import DnsEngine.Lemmas.Resolver.TickHelpers
import DnsEngine.Lemmas.Resolver.UdpRoute
import DnsEngine.Lemmas.Names.WithCase
import DnsEngine.Effect.Tick.Expire
import DnsEngine.Effect.Tick.Advance
import DnsEngine.Effect.Tick.Touch
import DnsEngine.Effect.Tick.Send
import DnsEngine.Effect.Dns.Question
import DnsEngine.Effect.Tick.UdpSource
import DnsEngine.Effect.Tick.UdpRoute
import DnsEngine.Effect.Tick.TcpRoute
import DnsEngine.Effect.Lookup.ServerCount
import DnsEngine.Effect.Tick.ServiceUdp
import DnsEngine.Effect.Tick.StartOpen
import DnsEngine.Effect.Tick.ServiceTcp
import DnsEngine.Effect.Tick.ServiceOne
import DnsEngine.Effect.Tick.Service

open Aeneas Aeneas.Std Result fictionet_engine_dns
open fictionet_core.addresses

namespace DnsResolverInv

variable {L S A C Q P X : Usize}

theorem expire_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (at_ : Usize) (h : Inv cfg d s) :
    Ok (tick.Dns.expire s at_) (fun r => Inv cfg d r.2) := by
  rintro ⟨b, s'⟩ h'
  match (DnsEffect.Tick.expire_effect s s' at_ b).mp h' with
  | .outside .. => exact h
  | .timeout (finish := finish) .. => exact finish_inv s at_ _ h timeout_ok s' finish
  | .exhausted (finish := finish) .. => exact finish_inv s at_ _ h exhausted_ok s' finish
  | .kept .. => exact h

/-- The fields of a state, as the tick loops return them. -/
def loopFields (s : Dns L S A C Q P X) :=
  (s.now, s.connection_count, s.opening_count, s.client_credits, s.draw, s.server_idle,
    s.output, s.config, s.lookups.rows, s.lookups.order, s.lookups.count, s.rtts,
    s.connections, s.opening)

private theorem advance_steps_inv {cfg : Config P X} {d : List (U16 × U16)}
    {s s' : Dns L S A C Q P X} {at_ : Usize} (steps : DnsEffect.Tick.AdvanceSteps s at_ s')
    (h : Inv cfg d s) : Inv cfg d s' := by
  match steps with
  | .done .. => exact h
  | .left (expire := expire) (rest := rest) .. =>
    exact advance_steps_inv rest (expire_inv _ _ h (true, _) expire)
  | .kept (expire := expire) (rest := rest) .. =>
    exact advance_steps_inv rest (expire_inv _ _ h (false, _) expire)

theorem advance_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (elapsed : U64) (h : Inv cfg d s) :
    Ok (tick.Dns.advance s elapsed) (Inv cfg d) := by
  intro s' h'
  cases (DnsEffect.Tick.advance_effect s s' elapsed).mp h' with
  | run _ walk _ => exact (advance_steps_inv walk (h.same rfl rfl rfl rfl)).same rfl rfl rfl rfl

/-! ## Sending a query -/

private theorem touch_steps_inv {cfg : Config P X} {d : List (U16 × U16)} {key : U64}
    {s s' : Dns L S A C Q P X} {at_ : Usize} (steps : DnsEffect.Tick.TouchSteps key s at_ s')
    (h : Inv cfg d s) : Inv cfg d s' := by
  match steps with
  | .done .. => exact h
  | .outside (rest := rest) .. => exact touch_steps_inv rest h
  | .other (rest := rest) .. => exact touch_steps_inv rest h
  | .active (rest := rest) .. => exact touch_steps_inv rest (h.same rfl rfl rfl rfl)

theorem touch_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (route : Route) (h : Inv cfg d s) :
    Ok (tick.Dns.touch s route) (Inv cfg d) := by
  intro s' h'
  cases (DnsEffect.Tick.touch_effect s s' route).mp h' with
  | udp => exact h
  | tcp walk => exact touch_steps_inv walk h

/-- The root name's octets are a valid domain name's. -/
theorem nameOk_root : NameOk names.Name.ROOT :=
  ⟨[], DnsQueryWire.root_valid, DnsResolverRun.root_octets⟩

/-- The question a row's query asks: its request's, with a valid name and no
zone-transfer QTYPE. -/
theorem question_ok {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (slot : U16) (h : Inv cfg d s) :
    Ok (Dns.question s slot) (fun q => NameOk q.name ∧ q.qtype.val ≠ 252) := by
  intro q h'
  match (DnsEffect.Lib.question_effect s slot q).mp h' with
  | .root (rootName := rootName) (rootType := rootType) .. =>
      exact ⟨rootName ▸ nameOk_root, by rw [rootType]; decide⟩
  | .row (read := read) .. =>
    obtain ⟨hs, rfl⟩ := rows_index _ _ _ read
    have hrow := rowsOk_get h.rows _ hs
    exact ⟨by simp only; rw [hrow.current]; exact hrow.name_ok, hrow.not_axfr⟩

theorem send_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (slot server : Usize) (route : Route) (draw : Draw) (delay : U64)
    (all_in : Bool) (h : Inv cfg d s) (hsrv : server.val < S.val)
    (hnext : ∀ p, Array.index_usize s.lookups.rows slot = ok p →
      ∃ ai, lookup.is_next p server s.config.retry_limit ai = ok true)
    (hdraw : ∃ port, (draw.id, port) ∈ d ∧ ∀ loc rem, route = .Udp loc rem → loc.port = port)
    (hudp : ∀ loc rem, route = .Udp loc rem →
      Dns.QueryPortRange (portFin loc.port) ∧ portFin loc.port ∉ excludedOf cfg ∧
        Dns.Endpoint.SameFamily (epOf loc) (epOf rem) ∧ (epOf loc).addr ∈ unicastOf cfg) :
    Ok (tick.Dns.send s slot server route draw delay all_in) (Inv cfg d) := by
  intro s' h'
  match (DnsEffect.Tick.send_effect s s' slot server route draw delay all_in).mp h' with
  | .outside .. => exact h
  | .sent (row := row) (row' := row') (cred := cred) (s1 := s1) (q := q) (cased := cased)
      (read := read) (record := record) (touch := touch) (ask := ask) (with_case := hwc)
      (enqueue := enqueue) .. =>
    obtain ⟨hs, rfl⟩ := rows_index _ _ _ read
    have hrow := rowsOk_get h.rows slot hs
    obtain ⟨ai, hnx⟩ := hnext _ read
    have helig := is_next_elig _ server _ ai hnx hsrv
    rw [h.config] at helig
    have hrow2 := record_rowOk _ server _ _ _ _ hrow h.dims.1 h.dims.2 hsrv helig row' record
    have hinv0 : Inv cfg d { DnsResolverRecord.withRow s slot row' with client_credits := cred } :=
      h.row slot row' hrow2 rfl rfl rfl rfl
    have hs1 := touch_inv _ route hinv0 s1 touch
    have hs1' : Inv cfg d { s1 with draw := none } :=
      Inv.frame hs1 [.dns .draw] (by inv_same)
        (by intro f hf; cases f <;> simp [InvFld.Touched, InvFld.reads] at hf; intro _ hd; cases hd)
    have hq := question_ok _ _ hs1' q ask
    have hcased : NameOk cased := DnsEngineNames.with_case_preserves_valid q.name cased draw.case hwc hq.1
    refine enqueue_inv _ _ hs1' ?_ s' enqueue
    refine { name_ok := hcased, not_axfr := hq.2, opt_le := ?_, drawn := hdraw, udp_route := hudp }
    intro sz hsz
    unfold DnsEffect.Tick.sendOpt at hsz
    split at hsz
    · simp only [Option.some.injEq] at hsz; subst hsz
      exact hrow.udp_size_le
    · cases hsz

/-! ## The UDP route a query goes on -/

/-- A UDP route from source `j` of `sources` (one of the first `count`)
with port `port`. -/
structure FromSourceAt (sources : Array Endpoint P) (count : Usize) (port : U16)
    (r : Route) (j : Nat) : Prop where
  inP : j < P.val
  listed : j < count.val
  route : ∃ remote,
    r = .Udp { sources.val[j]'(by rw [sources.property]; exact inP) with port } remote

/-- A UDP route from one of the first `count` sources of `sources`, with port
`port`. -/
def FromSources (sources : Array Endpoint P) (count : Usize) (port : U16)
    (r : Route) : Prop :=
  ∃ j, FromSourceAt sources count port r j

/-- A UDP route from a configured source with port `port`. -/
def FromSource (c : Config P X) (port : U16) (r : Route) : Prop :=
  FromSources c.sources c.source_count port r

theorem udp_source_src (self : Dns L S A C Q P X) (slot server : Usize)
    (id port : U16) :
    Ok (tick.Dns.udp_source self slot server id port)
      (fun r => ∀ route, r = some route → FromSource self.config port route) := by
  intro r h
  match (DnsEffect.Tick.udp_source_effect self slot server id port r).mp h with
  | .far .. => intro route hr; cases hr
  | .found (remote := remote) (i := i) (below := below) (src := src) .. =>
    intro route hr
    simp only [Option.some.injEq] at hr
    subst hr
    obtain ⟨hi, rfl⟩ := arr_index _ _ _ src
    exact ⟨i.val, { inP := hi, listed := below, route := ⟨remote, rfl⟩ }⟩
  | .none .. => intro route hr; cases hr

theorem udp_route_src (self : Dns L S A C Q P X) (slot : Usize)
    (all_in : Bool) (id port : U16) :
    Ok (tick.Dns.udp_route self slot all_in id port)
      (fun r => ∀ srv route, r = some (srv, route) → FromSource self.config port route) := by
  intro r h
  match (DnsEffect.Tick.udp_route_effect self slot all_in id port r).mp h with
  | .found (src := src) .. =>
    intro srv route hr
    simp only [Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact udp_source_src _ slot _ id port _ src _ rfl
  | .unusable .. => intro srv route hr; cases hr
  | .taken .. => intro srv route hr; cases hr
  | .none .. => intro srv route hr; cases hr

theorem server_count_le (l : Lookup S) (c : Usize) (h : lookup.server_count l = ok c) :
    c.val ≤ S.val := by
  rw [DnsEffect.Lookup.server_count_eq, ok_eq_ok] at h
  subst h
  unfold DnsEffect.Lookup.serverCount
  split <;> scalar_tac

/-- `udp_route` picks a server of the table that `is_next`. -/
theorem udp_route_next (self : Dns L S A C Q P X) (slot : Usize)
    (all_in : Bool) (id port : U16) :
    Ok (tick.Dns.udp_route self slot all_in id port)
      (fun r => ∀ srv route, r = some (srv, route) → srv.val < S.val ∧
        ∀ p, Array.index_usize self.lookups.rows slot = ok p →
          lookup.is_next p srv self.config.retry_limit all_in = ok true ∧
          lookup.ready p srv self.now = ok true) := by
  intro r h
  match (DnsEffect.Tick.udp_route_effect self slot all_in id port r).mp h with
  | .found (read := read) (count := count) (below := below) (next := next) (ready := ready) .. =>
    intro srv route hr
    simp only [Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    refine ⟨Nat.lt_of_lt_of_le below (server_count_le _ _ count), fun p hp => ?_⟩
    rw [read, ok_eq_ok] at hp
    subst hp
    exact ⟨next, ready⟩
  | .unusable .. => intro srv route hr; cases hr
  | .taken .. => intro srv route hr; cases hr
  | .none .. => intro srv route hr; cases hr

/-- `tcp_route` picks a server of the table that `is_next`. -/
theorem tcp_route_next (self : Dns L S A C Q P X) (slot : Usize)
    (all_in : Bool) (id : U16) :
    Ok (tick.Dns.tcp_route self slot all_in id)
      (fun r => ∀ srv key, r = some (srv, key) → srv.val < S.val ∧
        ∀ p, Array.index_usize self.lookups.rows slot = ok p →
          lookup.is_next p srv self.config.retry_limit all_in = ok true) := by
  intro r h
  match (DnsEffect.Tick.tcp_route_effect self slot all_in id r).mp h with
  | .found (read := read) (count := count) (below := below) (next := next) .. =>
    intro srv key hr
    simp only [Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    refine ⟨Nat.lt_of_lt_of_le below (server_count_le _ _ count), fun p hp => ?_⟩
    rw [read, ok_eq_ok] at hp
    subst hp
    exact next
  | .none .. => intro srv key hr; cases hr

/-- What `udp_route` chose meets `send_inv`'s UDP premises. -/
theorem udp_route_ok {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (slot : Usize) (hslot : slot.val < L.val) (all_in : Bool)
    (id port : U16) (h : Inv cfg d s) (hd : (id, port) ∈ d) (srv : Usize) (route : Route)
    (hr : tick.Dns.udp_route s slot all_in id port = ok (some (srv, route))) :
    (∃ port, (id, port) ∈ d ∧ ∀ loc rem, route = .Udp loc rem → loc.port = port) ∧
    (∀ loc rem, route = .Udp loc rem →
      Dns.QueryPortRange (portFin loc.port) ∧ portFin loc.port ∉ excludedOf cfg ∧
        Dns.Endpoint.SameFamily (epOf loc) (epOf rem) ∧ (epOf loc).addr ∈ unicastOf cfg) := by
  have hx : s.config.excluded_count.val ≤ X.val := h.config ▸ h.cfgOk.excluded
  have hf := DnsEngineRetry.udp_route_facts_iff.mp
    (DnsEngineRetry.udp_route_rfc s slot all_in id port srv route hslot hx hr)
  have hrange := hf.range
  have hnex := hf.not_excluded
  obtain ⟨loc0, rem0, hsrc0⟩ := hf.source
  have hs := DnsEngineRetry.udp_route_source_iff.mp hsrc0
  have hroute := hs.route_eq
  have hport := hs.port_eq
  have hfam := hs.family
  obtain ⟨j, hat⟩ := udp_route_src s slot all_in id port _ hr srv route rfl
  obtain ⟨remote, hsrc⟩ := hat.route
  subst hroute
  refine ⟨⟨port, hd, fun loc rem he => ?_⟩, fun loc rem he => ?_⟩
  · simp only [Route.Udp.injEq] at he
    obtain ⟨rfl, -⟩ := he
    exact hport
  · simp only [Route.Udp.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hcfg := h.config
    refine ⟨hport ▸ hrange, ?_, hfam, ?_⟩
    · rw [hport]; unfold excludedOf; rw [← hcfg]; exact hnex
    · simp only [Route.Udp.injEq] at hsrc
      obtain ⟨hl0, -⟩ := hsrc
      rw [hl0]
      subst hcfg
      exact h.cfgOk.own j hat.inP hat.listed

theorem service_udp_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (at_ slot : Usize) (all_in : Bool) (h : Inv cfg d s) :
    Ok (tick.Dns.service_udp s at_ slot all_in) (fun r => Inv cfg d r.2) := by
  rintro ⟨b, s'⟩ h'
  match (DnsEffect.Tick.service_udp_effect s s' at_ slot all_in b).mp h' with
  | .exhausted (finish := finish) .. => exact finish_inv s at_ _ h exhausted_ok s' finish
  | .later (read := read) .. =>
    -- RFC 1035 7.2: no next server's wait has passed; the lookup waits.
    exact h.withRow read ⟨rfl, rfl, rfl⟩ (SameCount.refl' rfl rfl rfl rfl rfl)
  | .noDraw .. => exact h
  | .noRoute .. =>
    exact Inv.frame h [.dns .draw] (by inv_same)
      (by intro f hf; cases f <;> simp [InvFld.Touched, InvFld.reads] at hf; intro _ hd; cases hd)
  | .sent (draw := draw) (server := server) (route := route) (read := read)
      (held := held) (pick := pick) (send := send) .. =>
    obtain ⟨hs, -⟩ := rows_index _ _ _ read
    obtain ⟨hdr, hudp⟩ := udp_route_ok s slot hs all_in draw.id draw.port h (h.draw draw held)
      server route pick
    obtain ⟨hsrv, hnx⟩ := udp_route_next s slot all_in draw.id draw.port _ pick server route rfl
    exact send_inv s slot server route draw _ all_in h hsrv (fun p hp => ⟨all_in, (hnx p hp).1⟩)
      hdr hudp s' send

/-- `start_open`'s charge: one unit of work and two credits. -/
private theorem start_open_charge_inv {cfg : Config P X} {d : List (U16 × U16)}
    {s : Dns L S A C Q P X} {slot : Usize} {row : Pending S A} {rem : U32} {cred : U64}
    (h : Inv cfg d s) (cost : DnsEffect.Tick.StartOpenCharge s slot row rem cred) :
    Inv cfg d (DnsResolverRecord.withRow s slot { row with remaining := rem }) := by
  have hv := u32_pred cost.take
  have hc : SameCount row { row with remaining := rem } := {
    sent := rfl
    sent_count := rfl
    udp_sends := rfl
    tcp_sends := rfl
    remaining_le := by simp only; omega }
  exact h.withRow cost.read ⟨rfl, rfl, rfl⟩ hc

theorem start_open_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (slot : Usize) (loc remote : Endpoint) (h : Inv cfg d s) :
    Ok (tick.Dns.start_open s slot loc remote) (Inv cfg d) := by
  intro s' h'
  match (DnsEffect.Tick.start_open_effect s s' slot loc remote).mp h' with
  | .opened (cost := cost) (enqueue := enqueue) .. =>
    refine enqueue_inv _ (Queued.Connect loc remote) ?_ trivial s' enqueue
    exact (start_open_charge_inv h cost).same rfl rfl rfl rfl
  | .full (cost := cost) (enqueue := enqueue) .. =>
    refine enqueue_inv _ (Queued.Connect loc remote) ?_ trivial s' enqueue
    exact (start_open_charge_inv h cost).same rfl rfl rfl rfl

theorem service_tcp_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (at_ slot : Usize) (all_in : Bool) (h : Inv cfg d s) :
    Ok (tick.Dns.service_tcp s at_ slot all_in) (fun r => Inv cfg d r.2) := by
  rintro ⟨b, s'⟩ h'
  match (DnsEffect.Tick.service_tcp_effect s s' at_ slot all_in b).mp h' with
  | .noDraw .. => exact h
  | .noRoute .. =>
    exact Inv.frame h [.dns .draw] (by inv_same)
      (by intro f hf; cases f <;> simp [InvFld.Touched, InvFld.reads] at hf; intro _ hd; cases hd)
  | .sent (draw := draw) (srv := srv) (key := key) (held := held) (pick := pick)
      (send := send) .. =>
    obtain ⟨hsrv, hnx⟩ := tcp_route_next s slot all_in draw.id _ pick srv key rfl
    exact send_inv s slot srv (Route.Tcp key) draw _ all_in h hsrv (fun p hp => ⟨all_in, hnx p hp⟩)
      ⟨draw.port, h.draw draw held, fun _ _ he => by cases he⟩ (fun _ _ he => by cases he) s' send
  | .wait .. => exact h
  | .opens (start := start) .. => exact start_open_inv s slot _ _ h s' start
  | .exhausted (finish := finish) .. => exact finish_inv s at_ _ h exhausted_ok s' finish

theorem service_one_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (at_ : Usize) (h : Inv cfg d s) :
    Ok (tick.Dns.service_one s at_) (fun r => Inv cfg d r.2) := by
  rintro ⟨b, s'⟩ h'
  match (DnsEffect.Tick.service_one_effect s s' at_ b).mp h' with
  | .outside .. => exact h
  | .waiting .. => exact h
  | .full .. => exact h
  | .noServers (finish := finish) .. => exact finish_inv s at_ _ h no_servers_ok s' finish
  | .tcp (serve := serve) .. => exact service_tcp_inv s at_ _ _ h (b, s') serve
  | .udp (serve := serve) .. => exact service_udp_inv s at_ _ _ h (b, s') serve

private theorem service_steps_inv {cfg : Config P X} {d : List (U16 × U16)}
    {s s' : Dns L S A C Q P X} {at_ : Usize} (steps : DnsEffect.Tick.ServiceSteps s at_ s')
    (h : Inv cfg d s) : Inv cfg d s' := by
  match steps with
  | .done .. => exact h
  | .left (serve := serve) (rest := rest) .. =>
    exact service_steps_inv rest (service_one_inv _ _ h (true, _) serve)
  | .kept (serve := serve) (rest := rest) .. =>
    exact service_steps_inv rest (service_one_inv _ _ h (false, _) serve)

theorem service_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (h : Inv cfg d s) :
    Ok (tick.Dns.service s) (Inv cfg d) := fun s' h' =>
  service_steps_inv ((DnsEffect.Tick.service_effect s s').mp h') h

end DnsResolverInv
