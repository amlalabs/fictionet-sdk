import DnsEngineRust.First
import DnsEngineRust.Ports

/-! # Tick, the UDP path: the draw's route

The tests `udp_route` makes before it takes a draw `(id, port)`, against
the spec (RFC 5452 section 9.2, RFC 2181 section 4):

* `usable_port_spec`: `Config::usable_port` is `UsablePort`.
* `fresh_spec`: `Dns::fresh` is the first half of `FreshAttempt`: no
  transmission in flight has the route and the ID.
* `port_taken_spec`: the `PortTaken` scan is the negation of the second
  half of `FreshAttempt`: another lookup has a UDP transmission from the
  port.
* `udp_source_spec`, `udp_route_spec`: the first same-family source, and
  the first next server with one, for which the draw is fresh. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace DnsEngineRust

variable {B : Type} [ob : message.Octets B] {L S A C Q P X : Usize} {cfg : DnsEngine.Config}

/-! ## Row tests -/

theorem route_same_spec (x y : Route) :
    Route.same x y = ok (decide (routeView x = routeView y)) := by
  cases x with
  | Udp l r =>
    cases y with
    | Udp l' r' =>
      simp only [Route.same, same_spec, bind_ok, routeView, DnsEngine.Route.udp.injEq]
      by_cases h : epView l = epView l' <;> simp [h]
    | Tcp k => simp [Route.same, routeView]
  | Tcp k =>
    cases y with
    | Udp l' r' => simp [Route.same, Route.is_tcp, routeView]
    | Tcp k' =>
      simp only [Route.same, Route.is_tcp, routeView, DnsEngine.Route.tcp.injEq]
      congr 1
      exact decide_eq_decide.mpr ⟨fun e => by rw [e], fun e => (UScalar.eq_of_val_eq e).symm⟩

theorem transmission_test (r : Route) (id : U16) (a : Attempt) :
    table.Transmission.Insts.Fictionet_engine_dnsTableTestAttempt.test { route := r, id } a =
      ok (decide (fin16 a.id = fin16 id ∧ routeView a.route = routeView r)) := by
  unfold table.Transmission.Insts.Fictionet_engine_dnsTableTestAttempt.test
  by_cases h : a.id = id
  · have : fin16 a.id = fin16 id := by rw [h]
    simp [h, this, route_same_spec]
  · have : ¬ fin16 a.id = fin16 id := fun e => h (fin16_inj.mp e)
    simp [h, this]

/-- `table::any` for any count: past the table's end there is nothing. -/
theorem any_loop_all {T K : Type} {N : Usize} (inst : table.Test K T) (test : K)
    (p : T → Bool) (hp : ∀ x, inst.test test x = ok (p x)) (rows : Array T N) (count : Usize) :
    ∀ (n : Nat) (at' : Usize), count.val - at'.val = n → at'.val ≤ count.val →
      table.any_loop inst rows count test at' =
        ok (((rows.val.take count.val).drop at'.val).any p) := by
  intro n
  induction n with
  | zero =>
    intro at' hn hle
    have hnot : ¬ at' < count := by scalar_tac
    rw [table.any_loop]
    simp only [hnot, ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by simp; omega)]
    rfl
  | succ n ih =>
    intro at' hn hle
    have hlt : at' < count := by scalar_tac
    obtain ⟨at1, hadd, hv⟩ := add_one_ok at' (by scalar_tac)
    have hrest := ih at1 (by omega) (by omega)
    rw [table.any_loop]
    by_cases hN : at'.val < N.val
    · have hN' : at' < N := by scalar_tac
      have hlen : at'.val < (rows.val.take count.val).length := by
        simp [array_length]; omega
      rw [List.drop_eq_getElem_cons hlen, List.any_cons]
      simp only [hlt, hN', ↓reduceIte, index_ok rows at' hN, bind_ok, hp]
      have hget : (rows.val.take count.val)[at'.val]'hlen = rows.val[at'.val]'(by
          rw [array_length]; exact hN) := by simp
      rw [hget]
      cases hx : p (rows.val[at'.val]'(by rw [array_length]; exact hN))
      · simp only [Bool.false_eq_true, ↓reduceIte, hadd, bind_ok, hrest, hv, Bool.false_or]
      · simp
    · have hN' : ¬ at' < N := by scalar_tac
      simp only [hlt, hN', ↓reduceIte, hadd, bind_ok, hrest]
      rw [List.drop_eq_nil_of_le (by simp [array_length]; omega),
        List.drop_eq_nil_of_le (by simp [array_length]; omega)]

theorem any_all {T K : Type} {N : Usize} (inst : table.Test K T) (test : K)
    (p : T → Bool) (hp : ∀ x, inst.test test x = ok (p x)) (rows : Array T N) (count : Usize) :
    table.any inst rows count test = ok ((rows.val.take count.val).any p) := by
  have := any_loop_all inst test p hp rows count (count.val - 0) 0#usize (by simp) (by simp)
  simpa [table.any] using this

/-- The transmissions of a row, as the engine holds them. -/
def rowAttempts (q : Pending S A) : List Attempt := q.attempts.val.take q.attempt_count.val

theorem pendView_attempts (q : Pending S A) :
    (pendView q).attempts = (rowAttempts q).map (attemptView (currentView q)) := rfl

/-- A lookup with a transmission on `r` with ID `id`. -/
def holdsKey (r : Route) (id : U16) (q : Pending S A) : Bool :=
  (rowAttempts q).any fun a => decide (fin16 a.id = fin16 id ∧ routeView a.route = routeView r)

theorem transmission_pending_test (r : Route) (id : U16) (q : Pending S A) :
    table.Transmission.Insts.Fictionet_engine_dnsTableTestPending.test { route := r, id } q =
      ok (holdsKey r id q) := by
  unfold table.Transmission.Insts.Fictionet_engine_dnsTableTestPending.test
  exact any_all _ _ _ (transmission_test r id) _ _

/-- The first half of `FreshAttempt`, for a route and an ID. -/
def KeyFresh (s : DnsEngine.State) (r : DnsEngine.Route) (id : Fin (2^16)) : Prop :=
  ∀ other ∈ s.lookups, ∀ old ∈ other.attempts, r = old.route → id ≠ old.id

instance (s : DnsEngine.State) (r : DnsEngine.Route) (id : Fin (2^16)) :
    Decidable (KeyFresh s r id) := by unfold KeyFresh; infer_instance

/-- `Dns::fresh` is the first half of `FreshAttempt`. -/
theorem fresh_spec {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (r : Route) (id : U16) :
    tick.Dns.fresh st r id = ok (decide (KeyFresh s (routeView r) (fin16 id))) := by
  unfold tick.Dns.fresh
  rw [any_slots_spec _ _ _ _ (transmission_pending_test r id) _ h.lookupsOk, bind_ok]
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', decide_eq_true_eq, KeyFresh, h.lookups, List.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, pendView_attempts]
  constructor
  · intro hno q hq a ha hr hid
    apply hno
    refine List.any_eq_true.mpr ⟨q, hq, ?_⟩
    simp only [holdsKey, List.any_eq_true, decide_eq_true_eq]
    exact ⟨a, ha, hid.symm, hr.symm⟩
  · intro hall hk
    obtain ⟨q, hq, hk⟩ := List.any_eq_true.mp hk
    simp only [holdsKey, List.any_eq_true, decide_eq_true_eq] at hk
    obtain ⟨a, ha, hid, hr⟩ := hk
    exact hall q hq a ha hr.symm hid.symm

/-! ## Ports -/

theorem portIs_test (port row : U16) :
    table.PortIs.Insts.Fictionet_engine_dnsTableTestU16.test port row =
      ok (decide (fin16 row = fin16 port)) := by
  unfold table.PortIs.Insts.Fictionet_engine_dnsTableTestU16.test
  congr 1
  exact decide_eq_decide.mpr fin16_inj.symm

/-- `Config::usable_port` is `UsablePort` (RFC 5452 section 9.2). -/
theorem usable_port_spec (c : Config P X) (hag : Agrees c cfg) (port : U16) :
    c.usable_port port = ok (decide (DnsEngine.UsablePort cfg (fin16 port))) := by
  unfold Config.usable_port
  rw [any_all _ _ _ (portIs_test port)]
  simp only [bind_ok]
  have hv : (fin16 port).val = port.val := rfl
  by_cases hlow : port ≠ 53#u16 ∧ port < 1024#u16
  · have h1 : port.val ≠ 53 := fun e => hlow.1 (UScalar.eq_of_val_eq e)
    have h2 : port.val < 1024 := by scalar_tac
    have : ¬ DnsEngine.UsablePort cfg (fin16 port) := by
      unfold DnsEngine.UsablePort; omega
    simp [hlow, this]
  · have hok : (fin16 port).val = 53 ∨ 1024 ≤ (fin16 port).val := by
      rw [hv]
      by_cases h53 : port = 53#u16
      · left; rw [h53]; rfl
      · right
        have : ¬ port < 1024#u16 := fun hl => hlow ⟨h53, hl⟩
        scalar_tac
    have hc : ¬ ((port != 53#u16) && decide (port < 1024#u16)) = true := by
      simp only [bne_iff_ne, ne_eq, Bool.and_eq_true, decide_eq_true_eq]; exact hlow
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    congr 1
    apply decide_eq_decide.mpr
    unfold DnsEngine.UsablePort
    rw [hag.excluded]
    constructor
    · intro hn
      refine ⟨hok, fun hm => hn ?_⟩
      obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hm
      exact List.any_eq_true.mpr ⟨x, hx, decide_eq_true hxe⟩
    · rintro ⟨_, hn⟩ ha
      obtain ⟨x, hx, hxe⟩ := List.any_eq_true.mp ha
      exact hn (List.mem_map.mpr ⟨x, hx, of_decide_eq_true hxe⟩)

theorem fromPort_test (port : U16) (a : Attempt) :
    table.FromPort.Insts.Fictionet_engine_dnsTableTestAttempt.test port a =
      ok (match a.route with
        | .Udp l _ => decide (fin16 l.port = fin16 port)
        | .Tcp _ => false) := by
  unfold table.FromPort.Insts.Fictionet_engine_dnsTableTestAttempt.test
  cases a.route with
  | Udp l r =>
    show ok (decide (l.port = port)) = ok (decide (fin16 l.port = fin16 port))
    congr 1
    exact decide_eq_decide.mpr fin16_inj.symm
  | Tcp k => rfl

/-- Another lookup than `handle` has a UDP transmission from `port`. -/
def takenB (handle : U64) (port : U16) (q : Pending S A) : Bool :=
  !(decide (q.request.handle = handle)) && (rowAttempts q).any fun a =>
    match a.route with
    | .Udp l _ => decide (fin16 l.port = fin16 port)
    | .Tcp _ => false

theorem portTaken_test (handle : U64) (port : U16) (q : Pending S A) :
    table.PortTaken.Insts.Fictionet_engine_dnsTableTestPending.test { handle, port } q =
      ok (takenB handle port q) := by
  unfold table.PortTaken.Insts.Fictionet_engine_dnsTableTestPending.test takenB
  by_cases hh : q.request.handle = handle
  · simp [hh]
  · simp only [hh, ↓reduceIte, decide_false, Bool.not_false, Bool.true_and]
    exact any_all _ _ _ (fromPort_test port) _ _

/-- The second half of `FreshAttempt`, for a lookup and a source port: no
other lookup has a UDP transmission from the port. -/
def PortFree (s : DnsEngine.State) (handle : Nat) (port : Fin (2^16)) : Prop :=
  ∀ other ∈ s.lookups, other.request.handle ≠ handle →
    port ∉ other.attempts.filterMap Ports.udpPort

instance (s : DnsEngine.State) (handle : Nat) (port : Fin (2^16)) :
    Decidable (PortFree s handle port) := by unfold PortFree; infer_instance

theorem portFree_iff (s : DnsEngine.State) (handle : Nat) (port : Fin (2^16)) :
    PortFree s handle port ↔ ∀ other ∈ s.lookups, other.request.handle ≠ handle →
      ∀ old ∈ other.attempts, ∀ l r, old.route = .udp l r → port ≠ l.port := by
  unfold PortFree
  constructor
  · intro hf other ho hh old hold l r hr hp
    exact hf other ho hh (List.mem_filterMap.mpr ⟨old, hold, by simp [Ports.udpPort, hr, hp]⟩)
  · intro hf other ho hh hm
    obtain ⟨old, hold, hu⟩ := List.mem_filterMap.mp hm
    unfold Ports.udpPort at hu
    split at hu
    · rename_i l r hr
      exact hf other ho hh old hold l r hr (Option.some.inj hu).symm
    · cases hu

theorem mem_udpPorts_view (q : Pending S A) (port : U16) :
    fin16 port ∈ (pendView q).attempts.filterMap Ports.udpPort ↔
      ((rowAttempts q).any fun a => match a.route with
        | .Udp l _ => decide (fin16 l.port = fin16 port)
        | .Tcp _ => false) = true := by
  rw [pendView_attempts, List.filterMap_map, List.mem_filterMap, List.any_eq_true]
  apply exists_congr
  intro a
  apply and_congr_right
  intro _
  simp only [Function.comp, Ports.udpPort, attemptView]
  cases a.route <;> simp [routeView, epView]

/-- The `PortTaken` scan: another lookup has a UDP transmission from the
port, which is the second half of `FreshAttempt` failing. -/
theorem port_taken_spec {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (handle : U64) (port : U16) :
    slots.Slots.any (Pending.Insts.CoreMarkerCopy S A)
        (table.PortTaken.Insts.Fictionet_engine_dnsTableTestPending S A) st.lookups
        { handle, port } =
      ok (!decide (PortFree s handle.val (fin16 port))) := by
  rw [any_slots_spec _ _ _ _ (portTaken_test handle port) _ h.lookupsOk]
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, PortFree, h.lookups, List.mem_map,
    List.any_eq_true, takenB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ⟨q, hq, hh, hany⟩ hall
    refine hall _ ⟨q, hq, rfl⟩ ?_ ((mem_udpPorts_view q port).mpr (List.any_eq_true.mpr hany))
    intro e
    exact hh (UScalar.eq_of_val_eq e)
  · intro hnot
    simp only [not_forall, exists_prop] at hnot
    obtain ⟨_, ⟨q, hq, rfl⟩, hh, hm⟩ := hnot
    exact ⟨q, hq, fun e => hh (by simp [pendView, lookupView, e]),
      List.any_eq_true.mp ((mem_udpPorts_view q port).mp (Classical.not_not.mp hm))⟩

/-! ## The source and the server -/

theorem index_some {α : Type} {n : Usize} (v : Array α n) (i : Usize) {x : α}
    (h : v.val[i.val]? = some x) : Array.index_usize v i = ok x := by
  simp [Array.index_usize, h]

/-- The UDP route of a draw's port from source row `e` to `remote`. -/
def mkRoute (port : U16) (remote e : Endpoint) : Route :=
  .Udp { e with port := port } remote

/-- Source row `e` is of `remote`'s family and the draw is fresh from it. -/
def srcOk (fr : Route → Bool) (port : U16) (remote : Endpoint) (e : Endpoint) : Bool :=
  e.wide == remote.wide && fr (mkRoute port remote e)

/-- What `udp_source` returns: the route from the first source row of the
remote's family from which the draw is fresh. -/
def sourcePick (c : Config P X) (fr : Route → Bool) (port : U16) (remote : Endpoint) :
    Option Route :=
  ((sourceRows c).find? (srcOk fr port remote)).map (mkRoute port remote)

theorem udp_source_loop_spec (st : Dns B L S A C Q P X) (id port : U16) (fr : Route → Bool)
    (hfr : ∀ r, tick.Dns.fresh st r id = ok (fr r)) (remote : Endpoint)
    (hc : st.config.source_count.val ≤ P.val) :
    ∀ (n : Nat) (k : Usize), st.config.source_count.val - k.val = n →
      k.val ≤ st.config.source_count.val →
      tick.Dns.udp_source_loop st.now st.connection_count st.opening_count st.client_credits
          st.draw st.server_idle st.output st.asked st.next_handle st.config st.lookups.rows
          st.lookups.order
          st.lookups.count st.rtts st.connections st.opening id port remote k =
        ok ((((sourceRows st.config).drop k.val).find? (srcOk fr port remote)).map
          (mkRoute port remote)) := by
  intro n
  induction n with
  | zero =>
    intro k hn hle
    have hnot : ¬ k < st.config.source_count := by scalar_tac
    rw [tick.Dns.udp_source_loop]
    simp only [hnot, ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by simp [sourceRows]; omega)]
    rfl
  | succ n ih =>
    intro k hn hle
    have hlt : k < st.config.source_count := by scalar_tac
    have hP : k < P := by scalar_tac
    have hPv : k.val < P.val := by scalar_tac
    obtain ⟨k1, hadd, hv⟩ := add_one_ok k (by scalar_tac)
    have hlen : k.val < (sourceRows st.config).length := by simp [sourceRows, array_length]; omega
    have hdrop : (sourceRows st.config).drop k.val =
        st.config.sources.val[k.val]'(by rw [array_length]; exact hPv) ::
          (sourceRows st.config).drop k1.val := by
      rw [List.drop_eq_getElem_cons hlen, hv]
      simp [sourceRows]
    have hrest := ih k1 (by omega) (by omega)
    rw [tick.Dns.udp_source_loop]
    simp only [hlt, hP, ↓reduceIte, index_ok st.config.sources k hPv, bind_ok]
    simp only [hadd, bind_ok]
    rw [hdrop, List.find?_cons, hrest]
    generalize st.config.sources.val[k.val]'(by rw [array_length]; exact hPv) = e
    simp only [srcOk]
    by_cases hw : e.wide = remote.wide
    · have hb : (e.wide == remote.wide) = true := by simp [hw]
      have hfr' := hfr (mkRoute port remote e)
      split
      · erw [hfr']
        simp only [bind_ok, hb, Bool.true_and]
        cases fr (mkRoute port remote e)
        · rfl
        · rfl
      · contradiction
    · have hb : (e.wide == remote.wide) = false := by simp [hw]
      split
      · contradiction
      · simp only [hb, Bool.false_and]

/-- `udp_source` for a server row of the lookup in slot `slot`. -/
theorem udp_source_spec (st : Dns B L S A C Q P X) (id port : U16) (fr : Route → Bool)
    (hfr : ∀ r, tick.Dns.fresh st r id = ok (fr r)) (hc : st.config.source_count.val ≤ P.val)
    (slot server : Usize) {p : Pending S A} (hp : st.lookups.rows.val[slot.val]? = some p)
    (hS : server.val < S.val) :
    tick.Dns.udp_source st slot server id port = ok (sourcePick st.config fr port (serverRow p server.val)) := by
  have hge : ¬ server ≥ S := by scalar_tac
  have hrow : serverRow p server.val = p.request.servers.val[server.val]'(by
      rw [array_length]; exact hS) := by
    simp [serverRow, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [array_length]; exact hS : server.val < p.request.servers.val.length)]
  unfold tick.Dns.udp_source
  simp only [hge, ↓reduceIte, index_some _ _ hp, bind_ok, index_ok _ _ hS]
  rw [udp_source_loop_spec st id port fr hfr _ hc _ 0#usize rfl (by simp), hrow]
  simp [sourcePick]

/-- What `udp_route` looks for at server `j`: a next server with a source
pick. -/
def serverPick (c : Config P X) (fr : Route → Bool) (port : U16) (retry : Nat) (allIn : Bool)
    (p : Pending S A) (j : Nat) : Option (Nat × Route) :=
  if isNextAt retry p allIn j then (sourcePick c fr port (serverRow p j)).map fun r => (j, r)
  else none

theorem udp_route_loop_spec (st : Dns B L S A C Q P X) (id port : U16) (fr : Route → Bool)
    (hfr : ∀ r, tick.Dns.fresh st r id = ok (fr r)) (hc : st.config.source_count.val ≤ P.val)
    (slot : Usize) {p : Pending S A} (hp : st.lookups.rows.val[slot.val]? = some p)
    (hround : p.round_count.val ≤ S.val) (allIn : Bool) (count : Usize)
    (hcount : count.val ≤ S.val) :
    ∀ (n : Nat) (k : Usize), count.val - k.val = n → k.val ≤ count.val →
      ∃ o, tick.Dns.udp_route_loop st.now st.connection_count st.opening_count
          st.client_credits st.draw st.server_idle st.output st.asked st.next_handle
          st.config.work_limit
          st.config.max_retained st.config.max_lookups st.config.udp_receive
          st.config.udp_minimum st.config.no_history st.config.retry_limit st.config.tcp_wait
          st.config.server_idle st.config.sources st.config.source_count st.config.excluded
          st.config.excluded_count st.config.listeners st.config.listener_count st.config.unicast
          st.config.unicast_count st.config.server_hold_ms st.config.held_max
          st.lookups.rows st.lookups.order st.lookups.count st.rtts
          st.connections st.opening slot allIn id port st.config.retry_limit count k = ok o ∧
        o.map (fun x => (x.1.val, x.2)) =
          ((List.range count.val).drop k.val).findSome?
            (serverPick st.config fr port st.config.retry_limit.val allIn p) := by
  intro n
  induction n with
  | zero =>
    intro k hn hle
    have hnot : ¬ k < count := by scalar_tac
    refine ⟨none, ?_, ?_⟩
    · rw [tick.Dns.udp_route_loop]; simp only [hnot, ↓reduceIte]
    · rw [List.drop_eq_nil_of_le (by simp; omega)]; rfl
  | succ n ih =>
    intro k hn hle
    have hlt : k < count := by scalar_tac
    have hS : k.val < S.val := by scalar_tac
    obtain ⟨k1, hadd, hv⟩ := add_one_ok k (by scalar_tac)
    obtain ⟨o, ho, hov⟩ := ih k1 (by omega) (by omega)
    rw [hv] at hov
    rw [range_drop_cons (by omega), List.findSome?_cons]
    rw [tick.Dns.udp_route_loop]
    simp only [hlt, ↓reduceIte, index_some _ _ hp, bind_ok, is_next_spec p k _ allIn hround]
    have hsrc := udp_source_spec st id port fr hfr hc slot k hp hS
    cases hk : isNextAt st.config.retry_limit.val p allIn k.val with
    | false =>
      refine ⟨o, ?_, ?_⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, hadd, bind_ok, ho]
      · simp [serverPick, hk, hov]
    | true =>
      simp only [↓reduceIte]
      rw [hsrc]
      cases hpick : sourcePick st.config fr port (serverRow p k.val) with
      | none =>
        refine ⟨o, ?_, ?_⟩
        · simp only [bind_ok, hadd, ho]
        · simp [serverPick, hk, hpick, hov]
      | some r =>
        refine ⟨some (k, r), ?_, ?_⟩
        · simp
        · simp [serverPick, hk, hpick]

/-- `udp_route`: none when the port is not usable or another lookup has a
UDP transmission from it; otherwise the first next server with a source
pick. -/
theorem udp_route_spec {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (slot : Usize) {p : Pending S A} (hp : st.lookups.rows.val[slot.val]? = some p)
    (hround : p.round_count.val ≤ S.val) (allIn : Bool) (id port : U16) :
    ∃ o, tick.Dns.udp_route st slot allIn id port = ok o ∧
      o.map (fun x => (x.1.val, x.2)) =
        if DnsEngine.UsablePort cfg (fin16 port) ∧ PortFree s p.request.handle.val (fin16 port) then
          (List.range (serverCount p)).findSome?
            (serverPick st.config (fun r => decide (KeyFresh s (routeView r) (fin16 id))) port
              cfg.retryLimit allIn p)
        else none := by
  have hag := h.agrees
  unfold tick.Dns.udp_route
  rw [usable_port_spec st.config hag port, bind_ok]
  by_cases hu : DnsEngine.UsablePort cfg (fin16 port)
  · simp only [hu, decide_true, ↓reduceIte, index_some _ _ hp, bind_ok, port_taken_spec h]
    by_cases hf : PortFree s p.request.handle.val (fin16 port)
    · simp only [hf, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
      obtain ⟨n, hn, hnv⟩ := server_count_spec p.request
      rw [hn, bind_ok]
      obtain ⟨o, ho, hov⟩ := udp_route_loop_spec st id port
        (fun r => decide (KeyFresh s (routeView r) (fin16 id))) (fun r => fresh_spec h r id) hag.sourceCount slot
        hp hround allIn n (by omega) _ 0#usize rfl (by simp)
      refine ⟨o, ho, ?_⟩
      rw [hov, ← hag.retry]
      simp [serverCount, hnv]
    · refine ⟨none, by simp [hf], by simp [hf]⟩
  · refine ⟨none, by simp [hu], by simp [hu]⟩

/-! ## The route against `SendAllowed` -/

/-- The transmission a UDP send on route `r` with the draw's ID makes. -/
def udpAttempt (s : DnsEngine.State) (p : Pending S A) (r : Route) (id : U16) :
    DnsEngine.Attempt :=
  ⟨routeView r, fin16 id, (pendView p).current,
    DnsEngine.queryOpt (pendView p).udpSize (pendView p).edns, s.now⟩

theorem routeView_mkRoute (port : U16) (remote x : Endpoint) :
    routeView (mkRoute port remote x) = .udp ⟨addrView x, fin16 port⟩ (epView remote) := rfl

theorem sameFamily_addr (x remote : Endpoint) (port : Fin (2^16)) :
    DnsEngine.SameFamily ⟨addrView x, port⟩ (epView remote) ↔ x.wide = remote.wide := by
  unfold DnsEngine.SameFamily
  simp only [epView, addrView_length]
  exact ⟨width_inj, fun h => by rw [h]⟩

theorem mem_sources {c : Config P X} (hag : Agrees c cfg) {src : Dns.Endpoint}
    (h : src ∈ cfg.sources) : ∃ x ∈ sourceRows c, src = epView x := by
  rw [hag.sources] at h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  exact ⟨x, hx, rfl⟩

/-- `udp_route` with the spec's `all` test, for a due UDP lookup holding
the draw `(id, port)`: none exactly when the spec allows no send
(`ServiceOne.discardDraw`), and a route that the spec allows with every
`RetryDelay` (`ServiceOne.send`). -/
theorem udp_route_view {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (slot : Usize) {p : Pending S A} (hp : st.lookups.rows.val[slot.val]? = some p)
    (hlive : p ∈ live st.lookups) (id port : U16) (hdraw : st.draw = some (id, port))
    (hdead : s.now < (pendView p).request.deadline) (hdue : (pendView p).next ≤ s.now)
    (hwork : 0 < (pendView p).remaining) (hudp : p.tcp = false) :
    ∃ o, tick.Dns.udp_route st slot (allInSpec cfg p) id port = ok o ∧
      (o = none ↔ ¬ ∃ e a d, DnsEngine.SendAllowed cfg s (pendView p) e a d) ∧
      (∀ j r, o = some (j, r) → j.val < serverCount p ∧
        ∃ l, routeView r = .udp l (epView (serverRow p j.val)) ∧
          ∀ d, DnsEngine.RetryDelay cfg s.rtts l (epView (serverRow p j.val)) d →
            DnsEngine.SendAllowed cfg s (pendView p) (epView (serverRow p j.val))
              (udpAttempt s p r id) d) := by
  have hag := h.agrees
  have hok := h.rows p hlive
  have hS := h.capS
  have hmem : pendView p ∈ s.lookups := by rw [h.lookups]; exact List.mem_map_of_mem hlive
  have hdraws : s.draws = [(fin16 id, fin16 port)] := by rw [h.draws, hdraw]; rfl
  obtain ⟨o, ho, hov⟩ := udp_route_spec h slot hp hok.roundCount (allInSpec cfg p) id port
  -- A route the engine picks is a send the spec allows.
  have hsome : ∀ j r, o = some (j, r) → j.val < serverCount p ∧
      ∃ l, routeView r = .udp l (epView (serverRow p j.val)) ∧
        ∀ d, DnsEngine.RetryDelay cfg s.rtts l (epView (serverRow p j.val)) d →
          DnsEngine.SendAllowed cfg s (pendView p) (epView (serverRow p j.val))
            (udpAttempt s p r id) d := by
    intro j r hjr
    rw [hjr] at hov
    split at hov
    · rename_i hcond
      obtain ⟨i, hi, hpick⟩ := List.exists_of_findSome?_eq_some hov.symm
      have hi' : i < serverCount p := List.mem_range.mp hi
      unfold serverPick at hpick
      split at hpick
      · rename_i hnext
        obtain ⟨r', hr', hrr⟩ := Option.map_eq_some_iff.mp hpick
        simp only [Prod.mk.injEq] at hrr
        obtain ⟨rfl, rfl⟩ := hrr
        obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hr'
        have hxs := List.mem_of_find?_eq_some hx
        have hxok := List.find?_some hx
        simp only [srcOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hxok
        refine ⟨hi', _, routeView_mkRoute port _ x, fun d hd => ⟨⟨hmem, hdead, hdue, hwork,
          (isNextAt_iff hok hS _ hi').mp hnext, rfl, rfl, rfl, ⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
        · intro other ho old hold hroute
          exact hxok.2 other ho old hold hroute
        · intro other ho hh old hold l1 r1 l2 r2 h1 h2
          have hpf := (portFree_iff s _ _).mp hcond.2 other ho hh old hold l2 r2 h2
          rw [udpAttempt, routeView_mkRoute] at h1
          cases h1
          exact hpf
        · show p.tcp = false ∧ _ = _ ∧ _
          refine ⟨hudp, rfl, ⟨epView x, ?_, rfl⟩, (sameFamily_addr _ _ _).mpr hxok.1, hcond.1, hd⟩
          rw [hag.sources]; exact List.mem_map_of_mem hxs
        · exact ⟨fin16 port, [], hdraws, rfl⟩
      · cases hpick
    · cases hov
  refine ⟨o, ho, ⟨?_, ?_⟩, hsome⟩
  · rintro rfl ⟨e, a, d, hshape, hdrawn⟩
    obtain ⟨_, _, _, _, hnext, _, _, _, hfresh, hroute⟩ := hshape
    obtain ⟨port0, rest, hd0, hport0⟩ := hdrawn
    rw [hdraws] at hd0
    simp only [List.cons.injEq, Prod.mk.injEq, List.nil_eq] at hd0
    obtain ⟨⟨hid, rfl⟩, -⟩ := hd0
    cases hr : a.route with
    | tcp key =>
      rw [hr] at hroute
      exact absurd hroute.1 (by simp [pendView, hudp])
    | udp l e' =>
      rw [hr] at hroute hport0
      simp only at hroute hport0
      obtain ⟨_, rfl, ⟨src, hsrc, haddr⟩, hfam, husable, _⟩ := hroute
      obtain ⟨i, hi, rfl⟩ := eligible_index hnext.1
      obtain ⟨x, hx, rfl⟩ := mem_sources hag hsrc
      have hl : l = ⟨addrView x, fin16 port⟩ := by
        cases l; simp only [Dns.Endpoint.mk.injEq] at haddr hport0 ⊢
        exact ⟨haddr.symm, hport0⟩
      subst hl
      have hcond : DnsEngine.UsablePort cfg (fin16 port) ∧
          PortFree s p.request.handle.val (fin16 port) := by
        refine ⟨husable, (portFree_iff s _ _).mpr ?_⟩
        intro other ho hh old hold l2 r2 h2
        exact hfresh.2 other ho hh old hold _ _ l2 r2 hr h2
      have hkey : KeyFresh s (routeView (mkRoute port (serverRow p i) x)) (fin16 id) := by
        intro other ho old hold heq
        rw [routeView_mkRoute, ← hr] at heq
        rw [hid]
        exact hfresh.1 other ho old hold heq
      have hpick : serverPick st.config (fun r => decide (KeyFresh s (routeView r) (fin16 id)))
          port cfg.retryLimit (allInSpec cfg p) p i ≠ none := by
        unfold serverPick
        simp only [(isNextAt_iff hok hS i hi).mpr hnext, ↓reduceIte]
        simp only [ne_eq, Option.map_eq_none_iff, sourcePick, List.find?_eq_none, not_forall,
          Classical.not_not]
        refine ⟨x, hx, ?_⟩
        simp only [srcOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        exact ⟨(sameFamily_addr _ _ _).mp hfam, hkey⟩
      simp only [hcond.1, hcond.2, and_self, ↓reduceIte] at hov
      apply hpick
      have := List.findSome?_eq_none_iff.mp hov.symm i (List.mem_range.mpr hi)
      exact this
  · intro hnone
    cases o with
    | none => rfl
    | some jr =>
      exfalso
      apply hnone
      obtain ⟨j, r⟩ := jr
      obtain ⟨_, l, _, hall⟩ := hsome j r rfl
      obtain ⟨d, hd⟩ := Ports.retryDelay_exists cfg s.rtts l (epView (serverRow p j.val))
      exact ⟨_, _, d, hall d hd⟩

#print axioms udp_route_view
#print axioms fresh_spec
#print axioms usable_port_spec
#print axioms port_taken_spec
#print axioms udp_route_spec

end DnsEngineRust

