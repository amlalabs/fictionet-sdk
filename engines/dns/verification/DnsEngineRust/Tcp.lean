import DnsEngineRust.ServiceUdp

/-! # Tick, part 5: the TCP route

For a due TCP lookup, against the spec:

* `tcp_server_view`: `tcp_server` is true exactly when some next server
  has a connection this endpoint opened (`hasConnection`);
* `tcp_route_view`: with the draw's ID, `tcp_route` returns none exactly
  when the spec allows no send (`ServiceOne.discardDraw`), and a server and
  connection it returns is a send the spec allows with the `tcpWait` delay
  (`ServiceOne.send`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace DnsEngineRust

variable {B : Type} [ob : message.Octets B] {L S A C Q P X : Usize} {cfg : DnsEngine.Config}

/-- `ClientTo(e)`: a connection this endpoint opened, to `e`. -/
theorem clientTo_test (e : Endpoint) (row : Connection) :
    table.ClientTo.Insts.Fictionet_engine_dnsTableTestConnection.test e row =
      ok (row.client && decide (epView row.remote = epView e)) := by
  unfold table.ClientTo.Insts.Fictionet_engine_dnsTableTestConnection.test
  cases hc : row.client
  · simp
  · simp [same_spec]

/-- Connection row `c` was opened by this endpoint to `e`. -/
def clientOf (e : Endpoint) (c : Connection) : Bool :=
  c.client && decide (epView c.remote = epView e)

/-- Some live connection was opened by this endpoint to `e`. -/
def clientAny (cs : Array Connection C) (n : Usize) (e : Endpoint) : Bool :=
  (cs.val.take n.val).any (clientOf e)

theorem server_row_eq (p : Pending S A) (k : Nat) (hk : k < S.val) :
    serverRow p k = p.request.servers.val[k]'(by rw [array_length]; exact hk) := by
  rw [serverRow, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [array_length]; exact hk)]
  rfl

theorem tcp_server_loop_spec (n : Usize) (rows : Array (Pending S A) L) (cs : Array Connection C)
    (slot : Usize) {p : Pending S A} (hp : rows.val[slot.val]? = some p)
    (hround : p.round_count.val ≤ S.val) (allIn : Bool) (retry : U32) (count : Usize)
    (hcount : count.val ≤ S.val) :
    ∀ (m : Nat) (k : Usize), count.val - k.val = m → k.val ≤ count.val →
      tick.Dns.tcp_server_loop n rows cs slot allIn retry count k =
        ok (((List.range count.val).drop k.val).any fun j =>
          isNextAt retry.val p allIn j && clientAny cs n (serverRow p j)) := by
  intro m
  induction m with
  | zero =>
    intro k hm hle
    have hnot : ¬ k < count := by scalar_tac
    rw [tick.Dns.tcp_server_loop]
    simp only [hnot, ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by simp; omega)]
    rfl
  | succ m ih =>
    intro k hm hle
    have hlt : k < count := by scalar_tac
    have hS : k < S := by scalar_tac
    have hSv : k.val < S.val := by scalar_tac
    obtain ⟨k1, hadd, hv⟩ := add_one_ok k (by scalar_tac)
    have hrest := ih k1 (by omega) (by omega)
    rw [hv] at hrest
    rw [tick.Dns.tcp_server_loop, range_drop_cons (by omega), List.any_cons]
    simp only [hlt, hS, ↓reduceIte, index_some _ _ hp, bind_ok, is_next_spec p k retry allIn hround]
    cases hk : isNextAt retry.val p allIn k.val with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, hadd, bind_ok, hrest, Bool.false_and,
        Bool.false_or]
    | true =>
      have hany : table.any table.ClientTo.Insts.Fictionet_engine_dnsTableTestConnection cs n
          (serverRow p k.val) = ok ((cs.val.take n.val).any (clientOf (serverRow p k.val))) :=
        any_all _ _ _ (fun x => clientTo_test _ x) cs n
      simp only [↓reduceIte, index_ok _ _ hSv, bind_ok, Bool.true_and]
      rw [← server_row_eq p k.val hSv, hany]
      cases hc : clientAny cs n (serverRow p k.val) with
      | true =>
        have : (cs.val.take n.val).any (clientOf (serverRow p k.val)) = true := hc
        simp [this]
      | false =>
        have : (cs.val.take n.val).any (clientOf (serverRow p k.val)) = false := hc
        simp only [this, Bool.false_eq_true, ↓reduceIte, hadd, bind_ok, hrest, Bool.false_or]

theorem tcp_server_spec (st : Dns B L S A C Q P X) (slot : Usize) {p : Pending S A}
    (hp : st.lookups.rows.val[slot.val]? = some p) (hround : p.round_count.val ≤ S.val)
    (allIn : Bool) :
    tick.Dns.tcp_server st slot allIn =
      ok ((List.range (serverCount p)).any fun j =>
        isNextAt st.config.retry_limit.val p allIn j &&
          clientAny st.connections st.connection_count (serverRow p j)) := by
  obtain ⟨n, hn, hnv⟩ := server_count_spec p.request
  unfold tick.Dns.tcp_server
  simp only [index_some _ _ hp, bind_ok, hn]
  rw [tcp_server_loop_spec _ _ _ slot hp hround allIn _ n (by omega) _ 0#usize rfl (by simp)]
  simp [serverCount, hnv]

/-- `tcp_server` with the spec's `all` test: true exactly when some next
server has a connection this endpoint opened. -/
theorem tcp_server_view {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (slot : Usize) {p : Pending S A} (hp : st.lookups.rows.val[slot.val]? = some p)
    (hlive : p ∈ live st.lookups) :
    ∃ b, tick.Dns.tcp_server st slot (allInSpec cfg p) = ok b ∧
      (b = true ↔ ∃ e, DnsEngine.NextServer cfg (pendView p) e ∧
        ∃ c ∈ s.connections, c.client = true ∧ c.remote = e) := by
  have hok := h.rows p hlive
  have hS := h.capS
  refine ⟨_, tcp_server_spec st slot hp hok.roundCount _, ?_⟩
  rw [h.agrees.retry, h.connections]
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, clientAny, clientOf,
    decide_eq_true_eq, List.mem_map]
  constructor
  · rintro ⟨i, hi, hn, x, hx, hcl, hre⟩
    exact ⟨_, (isNextAt_iff hok hS i hi).mp hn, connView x, ⟨x, hx, rfl⟩, hcl, hre⟩
  · rintro ⟨e, hne, c, ⟨x, hx, rfl⟩, hcl, rfl⟩
    obtain ⟨i, hi, he⟩ := eligible_index hne.1
    refine ⟨i, hi, (isNextAt_iff hok hS i hi).mpr (he ▸ hne), x, hx, hcl, he⟩

/-! ## `tcp_connection` -/

/-- Connection row `c` was opened to `e` and the draw is fresh on it. -/
def connOk (fr : Route → Bool) (e : Endpoint) (c : Connection) : Bool :=
  clientOf e c && fr (.Tcp c.key)

/-- What `tcp_connection` returns: the key of the first live connection
opened to `e` on which the draw is fresh. -/
def connPick (cs : Array Connection C) (n : Usize) (fr : Route → Bool) (e : Endpoint) :
    Option U64 :=
  ((cs.val.take n.val).find? (connOk fr e)).map (·.key)

theorem tcp_connection_loop_spec (st : Dns B L S A C Q P X) (id : U16) (fr : Route → Bool)
    (hfr : ∀ r, tick.Dns.fresh st r id = ok (fr r)) (remote : Endpoint)
    (hc : st.connection_count.val ≤ C.val) :
    ∀ (m : Nat) (k : Usize), st.connection_count.val - k.val = m →
      k.val ≤ st.connection_count.val →
      tick.Dns.tcp_connection_loop st id remote k =
        ok ((((st.connections.val.take st.connection_count.val).drop k.val).find?
          (connOk fr remote)).map (·.key)) := by
  intro m
  induction m with
  | zero =>
    intro k hm hle
    have hnot : ¬ k < st.connection_count := by scalar_tac
    rw [tick.Dns.tcp_connection_loop]
    simp only [hnot, ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by simp; omega)]
    rfl
  | succ m ih =>
    intro k hm hle
    have hlt : k < st.connection_count := by scalar_tac
    have hCv : k.val < C.val := by omega
    have hC : k < C := by scalar_tac
    obtain ⟨k1, hadd, hv⟩ := add_one_ok k (by scalar_tac)
    have hrest := ih k1 (by omega) (by omega)
    rw [hv] at hrest
    have hlen : k.val < (st.connections.val.take st.connection_count.val).length := by
      simp [array_length]; omega
    have hdrop : (st.connections.val.take st.connection_count.val).drop k.val =
        st.connections.val[k.val]'(by rw [array_length]; exact hCv) ::
          (st.connections.val.take st.connection_count.val).drop (k.val + 1) := by
      rw [List.drop_eq_getElem_cons hlen]; simp
    rw [tick.Dns.tcp_connection_loop, hdrop]
    simp only [hlt, hC, ↓reduceIte, index_ok _ _ hCv, bind_ok, clientTo_test]
    generalize st.connections.val[k.val]'(by rw [array_length]; exact hCv) = x
    cases hcx : connOk fr remote x with
    | true =>
      rw [List.find?_cons_of_pos hcx]
      simp only [connOk, clientOf, Bool.and_eq_true, decide_eq_true_eq] at hcx
      obtain ⟨⟨hcl, hre⟩, hf⟩ := hcx
      simp [hcl, hre, hfr, hf]
    | false =>
      rw [List.find?_cons_of_neg (by simp [hcx])]
      cases hcl : x.client with
      | false => simp [hadd, hrest]
      | true =>
        by_cases hre : epView x.remote = epView remote
        · have hf : fr (.Tcp x.key) = false := by simpa [connOk, clientOf, hcl, hre] using hcx
          simp [hre, hfr, hf, hadd, hrest]
        · simp [hre, hadd, hrest]

theorem tcp_connection_spec (st : Dns B L S A C Q P X) (id : U16) (fr : Route → Bool)
    (hfr : ∀ r, tick.Dns.fresh st r id = ok (fr r)) (remote : Endpoint)
    (hc : st.connection_count.val ≤ C.val) :
    tick.Dns.tcp_connection st remote id = ok (connPick st.connections st.connection_count fr remote) := by
  unfold tick.Dns.tcp_connection
  rw [tcp_connection_loop_spec st id fr hfr remote hc _ 0#usize rfl (by simp)]
  simp [connPick]

/-! ## `tcp_route` -/

/-- What `tcp_route` looks for at server `j`: a next server with a
connection pick. -/
def tcpPick (cs : Array Connection C) (n : Usize) (fr : Route → Bool) (retry : Nat)
    (allIn : Bool) (p : Pending S A) (j : Nat) : Option (Nat × U64) :=
  if isNextAt retry p allIn j then (connPick cs n fr (serverRow p j)).map fun k => (j, k)
  else none

theorem tcp_route_loop_spec (st : Dns B L S A C Q P X) (id : U16) (fr : Route → Bool)
    (hfr : ∀ r, tick.Dns.fresh st r id = ok (fr r)) (hc : st.connection_count.val ≤ C.val)
    (slot : Usize) {p : Pending S A} (hp : st.lookups.rows.val[slot.val]? = some p)
    (hround : p.round_count.val ≤ S.val) (allIn : Bool) (count : Usize)
    (hcount : count.val ≤ S.val) :
    ∀ (n : Nat) (k : Usize), count.val - k.val = n → k.val ≤ count.val →
      ∃ o, tick.Dns.tcp_route_loop st.now st.connection_count st.opening_count
          st.client_credits st.draw st.server_idle st.output st.asked st.next_handle
          st.config.work_limit
          st.config.max_retained st.config.max_lookups st.config.udp_receive
          st.config.udp_minimum st.config.no_history st.config.retry_limit st.config.tcp_wait
          st.config.server_idle st.config.sources st.config.source_count st.config.excluded
          st.config.excluded_count st.config.listeners st.config.listener_count st.config.unicast
          st.config.unicast_count st.config.server_hold_ms st.config.held_max
          st.lookups.rows st.lookups.order st.lookups.count st.rtts
          st.connections st.opening slot allIn id st.config.retry_limit count k = ok o ∧
        o.map (fun x => (x.1.val, x.2)) =
          ((List.range count.val).drop k.val).findSome?
            (tcpPick st.connections st.connection_count fr st.config.retry_limit.val allIn p) := by
  intro n
  induction n with
  | zero =>
    intro k hn hle
    have hnot : ¬ k < count := by scalar_tac
    refine ⟨none, ?_, ?_⟩
    · rw [tick.Dns.tcp_route_loop]; simp only [hnot, ↓reduceIte]
    · rw [List.drop_eq_nil_of_le (by simp; omega)]; rfl
  | succ n ih =>
    intro k hn hle
    have hlt : k < count := by scalar_tac
    have hS : k < S := by scalar_tac
    have hSv : k.val < S.val := by scalar_tac
    obtain ⟨k1, hadd, hv⟩ := add_one_ok k (by scalar_tac)
    obtain ⟨o, ho, hov⟩ := ih k1 (by omega) (by omega)
    rw [hv] at hov
    rw [range_drop_cons (by omega), List.findSome?_cons]
    rw [tick.Dns.tcp_route_loop]
    simp only [hlt, hS, ↓reduceIte, index_some _ _ hp, bind_ok, is_next_spec p k _ allIn hround]
    have hconn := tcp_connection_spec st id fr hfr (serverRow p k.val) hc
    rw [server_row_eq p k.val hSv] at hconn
    cases hk : isNextAt st.config.retry_limit.val p allIn k.val with
    | false =>
      refine ⟨o, ?_, ?_⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, hadd, bind_ok, ho]
      · simp [tcpPick, hk, hov]
    | true =>
      simp only [↓reduceIte, index_ok _ _ hSv, bind_ok]
      erw [hconn]
      rw [← server_row_eq p k.val hSv]
      cases hpick : connPick st.connections st.connection_count fr (serverRow p k.val) with
      | none =>
        refine ⟨o, ?_, ?_⟩
        · simp only [bind_ok, hadd, ho]
        · simp [tcpPick, hk, hpick, hov]
      | some key =>
        refine ⟨some (k, key), ?_, ?_⟩
        · simp
        · simp [tcpPick, hk, hpick]

theorem tcp_route_spec {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (slot : Usize) {p : Pending S A} (hp : st.lookups.rows.val[slot.val]? = some p)
    (hround : p.round_count.val ≤ S.val) (allIn : Bool) (id : U16) :
    ∃ o, tick.Dns.tcp_route st slot allIn id = ok o ∧
      o.map (fun x => (x.1.val, x.2)) =
        (List.range (serverCount p)).findSome?
          (tcpPick st.connections st.connection_count
            (fun r => decide (KeyFresh s (routeView r) (fin16 id))) cfg.retryLimit allIn p) := by
  obtain ⟨n, hn, hnv⟩ := server_count_spec p.request
  unfold tick.Dns.tcp_route
  simp only [index_some _ _ hp, bind_ok, hn]
  obtain ⟨o, ho, hov⟩ := tcp_route_loop_spec st id
    (fun r => decide (KeyFresh s (routeView r) (fin16 id))) (fun r => fresh_spec h r id)
    h.connectionCount slot hp hround allIn n (by omega) _ 0#usize rfl (by simp)
  refine ⟨o, ho, ?_⟩
  rw [hov, ← h.agrees.retry]
  simp [serverCount, hnv]

/-- `tcp_route` with the spec's `all` test, for a due TCP lookup holding a
draw with ID `id`: none exactly when the spec allows no send
(`ServiceOne.discardDraw`), and a server and connection it returns is a
send the spec allows with the `tcpWait` delay (`ServiceOne.send`). -/
theorem tcp_route_view {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (slot : Usize) {p : Pending S A} (hp : st.lookups.rows.val[slot.val]? = some p)
    (hlive : p ∈ live st.lookups) (id port : U16) (hdraw : st.draw = some (id, port))
    (hdead : s.now < (pendView p).request.deadline) (hdue : (pendView p).next ≤ s.now)
    (hwork : 0 < (pendView p).remaining) (htcp : p.tcp = true) :
    ∃ o, tick.Dns.tcp_route st slot (allInSpec cfg p) id = ok o ∧
      (o = none ↔ ¬ ∃ e a d, DnsEngine.SendAllowed cfg s (pendView p) e a d) ∧
      (∀ j key, o = some (j, key) → j.val < serverCount p ∧
        DnsEngine.SendAllowed cfg s (pendView p) (epView (serverRow p j.val))
          (udpAttempt s p (.Tcp key) id) cfg.tcpWait) := by
  have hok := h.rows p hlive
  have hS := h.capS
  have hmem : pendView p ∈ s.lookups := by rw [h.lookups]; exact List.mem_map_of_mem hlive
  have hdraws : s.draws = [(fin16 id, fin16 port)] := by rw [h.draws, hdraw]; rfl
  obtain ⟨o, ho, hov⟩ := tcp_route_spec h slot hp hok.roundCount (allInSpec cfg p) id
  have hsome : ∀ j key, o = some (j, key) → j.val < serverCount p ∧
      DnsEngine.SendAllowed cfg s (pendView p) (epView (serverRow p j.val))
        (udpAttempt s p (.Tcp key) id) cfg.tcpWait := by
    intro j key hjk
    rw [hjk] at hov
    obtain ⟨i, hi, hpick⟩ := List.exists_of_findSome?_eq_some hov.symm
    have hi' : i < serverCount p := List.mem_range.mp hi
    unfold tcpPick at hpick
    split at hpick
    · rename_i hnext
      obtain ⟨k', hk', hkk⟩ := Option.map_eq_some_iff.mp hpick
      simp only [Prod.mk.injEq] at hkk
      obtain ⟨hij, rfl⟩ := hkk
      unfold connPick at hk'
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hk'
      have hxs := List.mem_of_find?_eq_some hx
      have hxok := List.find?_some hx
      simp only [connOk, clientOf, Bool.and_eq_true, decide_eq_true_eq] at hxok
      obtain ⟨⟨hcl, hre⟩, hfr⟩ := hxok
      rw [← hij]
      refine ⟨hi', ⟨hmem, hdead, hdue, hwork, (isNextAt_iff hok hS _ hi').mp hnext, rfl, rfl, rfl,
        ⟨fun other ho old hold hroute => hfr other ho old hold hroute, ?_⟩, ?_⟩,
        ⟨fin16 port, [], hdraws, trivial⟩⟩
      · intro other _ _ old _ l1 r1 l2 r2 h1
        cases h1
      · show p.tcp = true ∧ _ = _ ∧ _
        refine ⟨htcp, rfl, connView x, ?_, rfl, hcl, hre⟩
        rw [h.connections]; exact List.mem_map_of_mem hxs
    · cases hpick
  refine ⟨o, ho, ⟨?_, ?_⟩, hsome⟩
  · rintro rfl ⟨e, a, d, hshape, hdrawn⟩
    obtain ⟨_, _, _, _, hnext, _, _, _, hfresh, hroute⟩ := hshape
    obtain ⟨port0, rest, hd0, _⟩ := hdrawn
    rw [hdraws] at hd0
    simp only [List.cons.injEq, Prod.mk.injEq, List.nil_eq] at hd0
    obtain ⟨⟨hid, -⟩, -⟩ := hd0
    cases hr : a.route with
    | udp l e' =>
      rw [hr] at hroute
      exact absurd hroute.1 (by simp [pendView, htcp])
    | tcp key =>
      rw [hr] at hroute
      simp only at hroute
      obtain ⟨_, _, c, hc, hkey, hcl, hre⟩ := hroute
      obtain ⟨i, hi, rfl⟩ := eligible_index hnext.1
      rw [h.connections] at hc
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
      have hkf : KeyFresh s (routeView (.Tcp x.key)) (fin16 id) := by
        intro other ho old hold heq
        rw [hid]
        exact hfresh.1 other ho old hold (by rw [hr, ← heq, ← hkey]; rfl)
      have hpick : tcpPick st.connections st.connection_count
          (fun r => decide (KeyFresh s (routeView r) (fin16 id))) cfg.retryLimit (allInSpec cfg p)
          p i ≠ none := by
        unfold tcpPick
        simp only [(isNextAt_iff hok hS i hi).mpr hnext, ↓reduceIte]
        simp only [ne_eq, Option.map_eq_none_iff, connPick, List.find?_eq_none, not_forall,
          Classical.not_not]
        refine ⟨x, hx, ?_⟩
        simp only [connOk, clientOf, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨hcl, hre⟩, hkf⟩
      apply hpick
      exact List.findSome?_eq_none_iff.mp hov.symm i (List.mem_range.mpr hi)
  · intro hnone
    cases o with
    | none => rfl
    | some jk =>
      exfalso
      apply hnone
      obtain ⟨j, key⟩ := jk
      exact ⟨_, _, _, (hsome j key rfl).2⟩

end DnsEngineRust

#print axioms DnsEngineRust.tcp_server_view
#print axioms DnsEngineRust.tcp_route_view
