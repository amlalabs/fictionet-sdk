import FictionetEngineHttp1
import Http1Properties.ClientStep
import Http1Engine.Lemmas.Rules.ClientBasics

/-! # The client's rule state against `ClientStepOk`

`ClientInv ch retry r log` says what the rule state `connection::Rules` is for
the events `log` of `Http1Spec.ClientEvent` so far: the outstanding requests in
the order sent (RFC 9112 9.2), what each was sent with, and the stop flags.
Each method of `Rules` a client event goes through is proved here: when the
engine calls it as it does, the event meets `Http1Spec.ClientStepOk` after
`log` (`ClientTraceOk` one event at a time: `clientTraceOk_snoc`), and the state
after it is the state for `log` with the event added.

A response is logged with the method of the first outstanding request
(`outstandingMethods`): that is the association RFC 9112 9.2 requires; the
engine frames the response by that request's method (`asked`), which a row
ties to the method sent.

The engine is a persistent client (`persistent = true`); `retry` is the
connection's `failed_pipeline` (RFC 9112 9.3.2). -/

open Aeneas Aeneas.Std Result fictionet_engine_http1 Http1Spec

namespace Http1EngineRules

set_option autoImplicit false

/-- How a request's method frames its response (`asked`). -/
def AskedOf (m : Bytes) (a : fictionet_proto_http1.http1.head.Asked) : Prop :=
  (a = fictionet_proto_http1.http1.head.Asked.Head ↔ m = str "HEAD") ∧
  (a = fictionet_proto_http1.http1.head.Asked.Connect ↔ m = str "CONNECT")

/-- What row `info` says about an outstanding request sent with method `m`. -/
structure ClientRow (m : Bytes) (info : connection.Info) : Prop where
  asked : AskedOf m info.asked
  idempotent : info.traits.idempotent = idempotentMethodKnown (fun _ => false) m

/-- The row `k` places after the oldest outstanding request. -/
def crowAt {P : Usize} (r : connection.Rules P) (k : Nat) : Option connection.Info :=
  r.rows.val[(r.start.val + k) % P.val]?

/-- A response that hands the connection over (RFC 9110 7.8, 9.3.6). -/
def ClientEvent.switches : ClientEvent → Prop
  | .recvResponse m s _ _ _ => s = 101 ∨ (m = str "CONNECT" ∧ isSuccessful s = true)
  | _ => False

/-- While HTTP/1.1 goes on (no close, no switch): the outstanding requests. -/
structure ClientLive {P : Usize} (r : connection.Rules P) (log : List ClientEvent) : Prop where
  pending : r.pending.val = (outstandingMethods log).length
  count : sends log = finals log + r.pending.val
  first : r.first.val = finals log % 2 ^ 64
  next : r.next_number.val = sends log % 2 ^ 64
  rows : ∀ k < r.pending.val, ∃ info m, crowAt r k = some info ∧
    (outstandingMethods log)[k]? = some m ∧ ClientRow m info
  unrepeatable : r.unrepeatable.val = ((List.range r.pending.val).filter fun k =>
    match crowAt r k with | some info => !info.traits.idempotent | none => false).length
  /-- A request with "close" is the last sent; its row says so. -/
  closeLast : ∀ m, ClientEvent.sendRequest m true ∈ log →
    0 < r.pending.val → ∃ info, crowAt r (r.pending.val - 1) = some info ∧ info.close = true

/-- The rule state `r` is the client's state for the events `log`. -/
structure ClientInv {P : Usize} (retry : Bool) (ch : Choices) (r : connection.Rules P)
    (log : List ClientEvent) : Prop where
  pos : 0 < P.val
  start : r.start.val < P.val
  pend : r.pending.val ≤ P.val
  live : ClientEvent.close ∉ log → (¬ ∃ e ∈ log, ClientEvent.switches e) → ClientLive r log
  /-- Until requests stop, nothing ends the connection. -/
  open_ : r.stop_requests = false →
    ClientEvent.close ∉ log ∧ (¬ ∃ e ∈ log, ClientEvent.switches e) ∧
    (∀ m, ClientEvent.sendRequest m true ∉ log) ∧
    (∀ m s v fs t, ClientEvent.recvResponse m s v fs t ∈ log → ¬ responseEnds ch v fs t)
  /-- RFC 9112 9.3.2: a connection that retries a failed pipeline holds back a
  second request until the first final response. -/
  gate : r.recovery_gate = true → r.stop_requests = false → finals log = 0
  gateOpen : r.recovery_gate = false → retry = false ∨ 1 ≤ finals log

/-! ## Helpers -/

section Helpers

variable {P : Usize}

/-- What the client facts read of a row. -/
def rowKey (i : connection.Info) : fictionet_proto_http1.http1.head.Asked × Bool × Bool :=
  (i.asked, i.traits.idempotent, i.close)

/-- A row counts toward `unrepeatable`. -/
def unrepAt (o : Option connection.Info) : Bool :=
  match o with | some info => !info.traits.idempotent | none => false

theorem unrepAt_key {a b : Option connection.Info} (h : a.map rowKey = b.map rowKey) :
    unrepAt a = unrepAt b := by
  cases a <;> cases b <;> simp_all [rowKey, unrepAt]

theorem count_snoc (f : Nat → Bool) (n : Nat) :
    ((List.range (n + 1)).filter f).length =
      ((List.range n).filter f).length + (if f n then 1 else 0) := by
  rw [List.range_succ, List.filter_append, List.length_append]
  cases h : f n <;> simp [h]

theorem count_cons (f : Nat → Bool) (n : Nat) :
    ((List.range (n + 1)).filter f).length =
      (if f 0 then 1 else 0) + ((List.range n).filter fun k => f (k + 1)).length := by
  rw [List.range_succ_eq_map, List.filter_cons, List.filter_map]
  cases f 0 <;> simp [Function.comp_def]
  omega

/-- `ClientLive` reads only the ring's counts and what `rowKey` reads of its rows. -/
theorem ClientLive.of_rows {r r' : connection.Rules P} {log : List ClientEvent}
    (h : ClientLive r log) (hp : r'.pending = r.pending) (hf : r'.first = r.first)
    (hn : r'.next_number = r.next_number) (hu : r'.unrepeatable = r.unrepeatable)
    (hrow : ∀ k, (crowAt r' k).map rowKey = (crowAt r k).map rowKey) : ClientLive r' log := by
  refine ⟨hp ▸ h.pending, hp ▸ h.count, hf ▸ h.first, hn ▸ h.next, ?_, ?_, ?_⟩
  · intro k hk
    rw [hp] at hk
    obtain ⟨info, m, hc, hm, hr⟩ := h.rows k hk
    have := hrow k
    rw [hc] at this
    cases hc' : crowAt r' k with
    | none => rw [hc'] at this; cases this
    | some info' =>
      rw [hc'] at this
      simp only [Option.map_some, Option.some.injEq, rowKey, Prod.mk.injEq] at this
      exact ⟨info', m, rfl, hm, ⟨this.1 ▸ hr.asked, this.2.1 ▸ hr.idempotent⟩⟩
  · rw [hu, hp, h.unrepeatable]
    congr 1
    apply List.filter_congr
    intro k _
    exact (unrepAt_key (hrow k)).symm
  · intro m hm hpos
    rw [hp] at hpos ⊢
    obtain ⟨info, hc, hcl⟩ := h.closeLast m hm hpos
    have := hrow (r.pending.val - 1)
    rw [hc] at this
    cases hc' : crowAt r' (r.pending.val - 1) with
    | none => rw [hc'] at this; cases this
    | some info' =>
      rw [hc'] at this
      simp only [Option.map_some, Option.some.injEq, rowKey, Prod.mk.injEq] at this
      exact ⟨info', rfl, this.2.2 ▸ hcl⟩

theorem ring_ne {s k p n : Nat} (hs : s < n) (hk : k < p) (hp : p < n) :
    (s + k) % n ≠ (s + p) % n := by
  rw [client_mod_two (n := n) (by omega), client_mod_two (n := n) (by omega)]
  split <;> split <;> omega

/-- After `insert`, the rows before the new one are as they were, and the new
one is at offset `pending`. -/
theorem crow_insert {r r1 : connection.Rules P} {info : connection.Info} (hI : client_Inserted r r1 info)
    (hs : r.start.val < P.val) (hp : r.pending.val < P.val) (k : Nat) (hk : k ≤ r.pending.val) :
    crowAt r1 k = if k = r.pending.val then some info else crowAt r k := by
  unfold crowAt
  rw [hI.rows, hI.start]
  split
  · rename_i hkp
    subst hkp
    rw [List.getElem?_set_self]
    rw [r.rows.property]
    exact Nat.mod_lt _ (by omega)
  · rename_i hkp
    rw [List.getElem?_set_ne (ring_ne hs (by omega) hp).symm]

/-- After `remove_oldest`, row `k` is the old row `k + 1`. -/
theorem crow_remove {r r' : connection.Rules P} (hR : client_Removed r r') (k : Nat) :
    crowAt r' k = crowAt r (k + 1) := by
  unfold crowAt
  rw [hR.rows, hR.start, Nat.mod_add_mod]
  congr 2
  omega

theorem noSwitch {log : List ClientEvent} (hsw : ¬ ∃ e ∈ log, ClientEvent.switches e) :
    ¬ ∃ m s v fs t, ClientEvent.recvResponse m s v fs t ∈ log ∧
      (s = 101 ∨ (m = str "CONNECT" ∧ isSuccessful s = true)) :=
  fun ⟨_, _, _, _, _, hm, hs⟩ => hsw ⟨_, hm, hs⟩

theorem noSwitch_snoc {log : List ClientEvent} {e : ClientEvent}
    (hsw : ¬ ∃ x ∈ log, ClientEvent.switches x) (he : ¬ ClientEvent.switches e) :
    ¬ ∃ x ∈ log ++ [e], ClientEvent.switches x := by
  rintro ⟨x, hx, hs⟩
  rcases List.mem_append.mp hx with hx | hx
  · exact hsw ⟨x, hx, hs⟩
  · rw [List.mem_singleton] at hx
    subst hx
    exact he hs

/-- A response to the first outstanding request, read while nothing ended the
connection and no close is due, meets `ClientStepOk`. -/
theorem recv_step (ch : Choices) (retry : Bool) {log : List ClientEvent}
    (hclosed : ClientEvent.close ∉ log) (hsw : ¬ ∃ e ∈ log, ClientEvent.switches e)
    (hdue : ¬ ClientEvent.closeDue ch log) {m : Bytes}
    (hm : (outstandingMethods log).head? = some m) (s : Nat) (v : Version) (fs : List Field)
    (t : Bool) : ClientStepOk ch retry true log (.recvResponse m s v fs t) := by
  refine ⟨hclosed, fun h => absurd h (noSwitch hsw), ?_, ?_, ?_, fun h => absurd h hdue⟩
  · intro _ _ h; cases h
  · intro h; cases h
  · intro m' s' v' fs' t' h
    injection h with h1
    subst h1
    exact hm

theorem ite_t {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

theorem ite_f {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

/-- A request is outstanding: some row is in use. -/
theorem pending_pos {r : connection.Rules P} {log : List ClientEvent} (hL : ClientLive r log)
    {m : Bytes} (hm : (outstandingMethods log).head? = some m) : 0 < r.pending.val := by
  rw [hL.pending]
  cases h : outstandingMethods log with
  | nil => rw [h] at hm; cases hm
  | cons _ _ => simp

end Helpers

variable {P : Usize} (ch : Choices) (retry : Bool)

/-- A new connection's rule state is the state for no events. -/
theorem client_new_inv (hP : 0 < P.val) (r : connection.Rules P)
    (h : connection.Rules.new P retry = ok r) : ClientInv retry ch r [] := by
  unfold connection.Rules.new at h
  simp only [Result.ok.injEq] at h
  subst h
  refine ⟨hP, by simpa using hP, by simp, fun _ _ => ?_, fun _ => ?_, fun _ _ => by simp [finals],
    fun hg => Or.inl hg⟩
  · exact ⟨by simp [outstandingMethods], by simp [sends, finals], by simp [finals],
      by simp [sends], fun k hk => by simp at hk, by simp, fun m hm => by simp at hm⟩
  · exact ⟨by simp, by simp, by simp, by simp⟩

/-- `sendRequest`: a request the engine sends after `request_allowed`; `c` is
whether it carries "close", and the row records it. -/
theorem send_request_spec {r : connection.Rules P} {log : List ClientEvent}
    (hI : ClientInv retry ch r log) (hallowed : connection.Rules.request_allowed r = ok true)
    (m : Bytes) (c : Bool) (info : connection.Info) (hrow : ClientRow m info)
    (hclose : info.close = c)
    (p : Option U64 × connection.Rules P) (h : connection.Rules.send_request r info = ok p) :
    p.1 = some r.next_number ∧
      ClientStepOk ch retry true log (.sendRequest m c) ∧
      ClientInv retry ch p.2 (log ++ [.sendRequest m c]) := by
  obtain ⟨hstop, hgate, hunrep0, hpP⟩ := request_allowed_true hallowed
  obtain ⟨hcl, hsw, hnoclose, hnoend⟩ := hI.open_ hstop
  have hL := hI.live hcl hsw
  obtain ⟨hp1, r1, hins, hp2⟩ := send_request_ok hI.start hpP h
  refine ⟨hp1, ?_, ?_⟩
  · refine ⟨hcl, fun h' => absurd h' (noSwitch hsw), ?_, fun h' => (by cases h'), ?_, ?_⟩
    · intro m' c' _
      refine ⟨hnoclose, hnoend, ?_, fun h' => (by cases h')⟩
      intro hretry hs1
      cases hgv : r.recovery_gate
      · rcases hI.gateOpen hgv with h' | h'
        · rw [h'] at hretry; cases hretry
        · exact h'
      · have hf := hI.gate hgv hstop
        have hc := hL.count
        have hp0 : r.pending.val = 0 := by
          rcases hgate with hg | hg
          · rw [hg] at hgv; cases hgv
          · exact hg
        omega
    · intro m' s' v' fs' t' h'; cases h'
    · rintro ⟨pre, m', s', v', fs', t', hlog, hd⟩
      exfalso
      rcases hd with hd | ⟨⟨m'', hm''⟩, -, -⟩
      · exact hnoend m' s' v' fs' t' (by rw [hlog]; simp) hd.ends
      · exact hnoclose m'' (by rw [hlog]; exact List.mem_append_left _ hm'')
  · rw [hp2]
    have hpe := hins.pending
    have hsend := sends_send log m c
    have hfin := finals_send log m c
    have hom := om_send log m c
    have hcrow := crow_insert hins hI.start hpP
    have hL1 : ClientLive r1 (log ++ [.sendRequest m c]) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hpe, hom, List.length_append, hL.pending]; simp
      · have := hL.count; omega
      · rw [hins.first, hfin]; exact hL.first
      · rw [hins.next, hL.next, hsend, Nat.mod_add_mod]
      · intro k hk
        rw [hpe] at hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
        · rw [hcrow k hk.le, ite_f hk.ne]
          obtain ⟨info', m', hc, hm', hr⟩ := hL.rows k hk
          refine ⟨info', m', hc, ?_, hr⟩
          rw [hom, List.getElem?_append_left (by rw [← hL.pending]; exact hk)]
          exact hm'
        · rw [hcrow _ le_rfl, ite_t rfl]
          refine ⟨info, m, rfl, ?_, hrow⟩
          rw [hom, hL.pending, List.getElem?_append_right le_rfl]
          simp
      · have e1 : ((List.range r.pending.val).filter fun k => unrepAt (crowAt r1 k)).length =
            r.unrepeatable.val := by
          rw [hL.unrepeatable]
          congr 1
          apply List.filter_congr
          intro k hk
          rw [List.mem_range] at hk
          rw [hcrow k hk.le, ite_f hk.ne]
          rfl
        have e2 : unrepAt (crowAt r1 r.pending.val) = !info.traits.idempotent := by
          rw [hcrow _ le_rfl, ite_t rfl]
          rfl
        change r1.unrepeatable.val =
          ((List.range r1.pending.val).filter fun k => unrepAt (crowAt r1 k)).length
        rw [hins.unrep, hpe, count_snoc, e1, e2, hunrep0]
        cases info.traits.idempotent <;> simp
      · intro m' hm' _
        rw [List.mem_append, List.mem_singleton] at hm'
        rcases hm' with hm' | hm'
        · exact absurd hm' (hnoclose m')
        · injection hm' with _ hc
          refine ⟨info, ?_, hclose.trans hc.symm⟩
          rw [hpe, Nat.add_sub_cancel, hcrow _ le_rfl, ite_t rfl]
    have hgate' : r1.recovery_gate = r.recovery_gate := hins.gate
    refine ⟨hI.pos, ?_, ?_, fun _ _ => hL1.of_rows rfl rfl rfl rfl (fun _ => rfl), ?_, ?_, ?_⟩
    · show r1.start.val < P.val
      rw [hins.start]; exact hI.start
    · show r1.pending.val ≤ P.val
      omega
    · intro hc'
      have hcf : c = false := hclose ▸ hc'
      refine ⟨by simpa using hcl, noSwitch_snoc hsw (fun h' => h'), ?_, ?_⟩
      · intro m'
        rw [List.mem_append, List.mem_singleton]
        rintro (h' | h')
        · exact hnoclose m' h'
        · injection h' with _ h2
          rw [hcf] at h2
          cases h2
      · intro m' s' v' fs' t' hm'
        rw [List.mem_append, List.mem_singleton] at hm'
        rcases hm' with hm' | hm'
        · exact hnoend _ _ _ _ _ hm'
        · cases hm'
    · intro hg _
      rw [hfin]
      exact hI.gate (by rw [← hgate']; exact hg) hstop
    · intro hg
      rw [hfin]
      exact hI.gateOpen (by rw [← hgate']; exact hg)

/-- The content of an outstanding request is all sent: no event. -/
theorem request_sent_spec {r : connection.Rules P} {log : List ClientEvent}
    (hI : ClientInv retry ch r log) (n : U64) (r' : connection.Rules P)
    (h : connection.Rules.request_sent r n = ok r') : ClientInv retry ch r' log := by
  rcases request_sent_ok h with rfl | ⟨j, x, hx, rfl⟩
  · exact hI
  · have hrow : ∀ k, (crowAt { r with
        rows := (Aeneas.Std.Array.set r.rows j { x with received := true }) } k).map rowKey = (crowAt r k).map rowKey := by
      intro k
      unfold crowAt
      simp only [Aeneas.Std.Array.set_val_eq]
      by_cases hk : j.val = (r.start.val + k) % P.val
      · rw [← hk, List.getElem?_set_self (by
          have := List.getElem?_eq_some_iff.mp hx
          exact this.1), hx]
        rfl
      · rw [List.getElem?_set_ne hk]
    exact ⟨hI.pos, hI.start, hI.pend, fun a b => (hI.live a b).of_rows rfl rfl rfl rfl hrow,
      hI.open_, hI.gate, hI.gateOpen⟩

/-- `recvResponse` of an interim response (not 101) to the first outstanding
request. `stops`: the engine stops requests when the response ends the
connection (RFC 9112 9.3: "until it ... receives an HTTP/1.0 response without
a "keep-alive" connection option"). The engine reads it only while no close is
due, nothing closed and nothing switched. -/
theorem interim_received_spec {r : connection.Rules P} {log : List ClientEvent}
    (hI : ClientInv retry ch r log) (hclosed : ClientEvent.close ∉ log)
    (hsw : ¬ ∃ e ∈ log, ClientEvent.switches e) (hdue : ¬ ClientEvent.closeDue ch log)
    (m : Bytes) (hm : (outstandingMethods log).head? = some m)
    (s : Nat) (h1xx : isInformational s = true) (h101 : s ≠ 101)
    (v : Version) (fs : List Field) (stops : Bool)
    (hstops : responseEnds ch v fs false → stops = true)
    (r' : connection.Rules P) (h : connection.Rules.interim_received r stops = ok r') :
    ClientStepOk ch retry true log (.recvResponse m s v fs false) ∧
      ClientInv retry ch r' (log ++ [.recvResponse m s v fs false]) := by
  unfold connection.Rules.interim_received at h
  simp only [Result.ok.injEq] at h
  subst h
  refine ⟨recv_step ch retry hclosed hsw hdue hm s v fs false, ?_⟩
  have hL := hI.live hclosed hsw
  have hom := om_interim log m s v fs false h1xx
  have hsn := sends_recv log m s v fs false
  have hfn := finals_interim log m s v fs false h1xx
  have hnsw : ¬ ClientEvent.switches (.recvResponse m s v fs false) := by
    rintro (h' | ⟨-, h'⟩)
    · exact h101 h'
    · rw [not_successful_of_informational h1xx] at h'; cases h'
  have hL1 : ClientLive r (log ++ [.recvResponse m s v fs false]) :=
    ⟨by rw [hom]; exact hL.pending, by rw [hsn, hfn]; exact hL.count,
      by rw [hfn]; exact hL.first, by rw [hsn]; exact hL.next,
      fun k hk => by rw [hom]; exact hL.rows k hk, hL.unrepeatable,
      fun m' hm' hp => hL.closeLast m' (by simpa using hm') hp⟩
  refine ⟨hI.pos, hI.start, hI.pend, fun _ _ => hL1.of_rows rfl rfl rfl rfl (fun _ => rfl),
    ?_, ?_, ?_⟩
  · intro hst
    have hst' : r.stop_requests = false ∧ stops = false := by simpa using hst
    obtain ⟨h1, h2, h3, h4⟩ := hI.open_ hst'.1
    refine ⟨by simpa using h1, noSwitch_snoc h2 hnsw, fun m' => by simpa using h3 m', ?_⟩
    intro m' s' v' fs' t' hm'
    rw [List.mem_append, List.mem_singleton] at hm'
    rcases hm' with hm' | hm'
    · exact h4 _ _ _ _ _ hm'
    · cases hm'
      intro he
      have := hstops he
      rw [hst'.2] at this
      cases this
  · intro hg hst
    have hst' : r.stop_requests = false ∧ stops = false := by simpa using hst
    rw [hfn]
    exact hI.gate hg hst'.1
  · intro hg
    rw [hfn]
    exact hI.gateOpen hg

/-- `recvResponse` of the final response to the first outstanding request
(not a tunnel). `closes`: the engine closes after it when the response or the
request says so (RFC 9112 6.1, 9.3, 9.6). The proof does not read `_hreq`:
requests stopped when the request with "close" was sent. -/
theorem final_received_spec {r : connection.Rules P} {log : List ClientEvent}
    (hI : ClientInv retry ch r log) (hclosed : ClientEvent.close ∉ log)
    (hsw : ¬ ∃ e ∈ log, ClientEvent.switches e) (hdue : ¬ ClientEvent.closeDue ch log)
    (m : Bytes) (hm : (outstandingMethods log).head? = some m)
    (s : Nat) (hfinal : isInformational s = false)
    (htunnel : ¬ (m = str "CONNECT" ∧ isSuccessful s = true))
    (v : Version) (fs : List Field) (t : Bool) (closes : Bool)
    (hcloses : responseEnds ch v fs t → closes = true)
    (_hreq : (∃ m', ClientEvent.sendRequest m' true ∈ log) → sends log = finals log + 1 →
      closes = true)
    (r' : connection.Rules P) (h : connection.Rules.final_received r closes = ok r') :
    ClientStepOk ch retry true log (.recvResponse m s v fs t) ∧
      ClientInv retry ch r' (log ++ [.recvResponse m s v fs t]) := by
  unfold connection.Rules.final_received at h
  ok_simp h
  obtain ⟨r1, hr1, h⟩ := h
  subst h
  refine ⟨recv_step ch retry hclosed hsw hdue hm s v fs t, ?_⟩
  have hL := hI.live hclosed hsw
  have hpos := pending_pos hL hm
  have hR := client_remove_oldest_ok hI.start hpos hr1
  have hom := om_final log m s v fs t hfinal
  have hsn := sends_recv log m s v fs t
  have hfn := finals_final log m s v fs t hfinal
  have hnsw : ¬ ClientEvent.switches (.recvResponse m s v fs t) := by
    rintro (h' | h')
    · subst h'; rw [informational_101] at hfinal; cases hfinal
    · exact htunnel h'
  have hL1 : ClientLive r1 (log ++ [.recvResponse m s v fs t]) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hR.pending, hom, List.length_drop, hL.pending]
    · rw [hsn, hfn, hR.pending]; have := hL.count; omega
    · rw [hR.first, hfn, hL.first, Nat.mod_add_mod]
    · rw [hR.next, hsn]; exact hL.next
    · intro k hk
      rw [hR.pending] at hk
      obtain ⟨info, m', hc, hm', hr⟩ := hL.rows (k + 1) (by omega)
      refine ⟨info, m', by rw [crow_remove hR]; exact hc, ?_, hr⟩
      rw [hom, List.getElem?_drop, Nat.add_comm]
      exact hm'
    · obtain ⟨x, hx, hu⟩ := hR.unrep
      have hcount := hL.unrepeatable
      have hp1 : r.pending.val = (r.pending.val - 1) + 1 := by omega
      rw [hp1, count_cons] at hcount
      have h0 : crowAt r 0 = some x := by
        unfold crowAt
        rw [Nat.add_zero, Nat.mod_eq_of_lt hI.start]
        exact hx
      have hrest : ((List.range (r.pending.val - 1)).filter fun k => unrepAt (crowAt r1 k)).length =
          ((List.range (r.pending.val - 1)).filter fun k => unrepAt (crowAt r (k + 1))).length := by
        congr 1
        apply List.filter_congr
        intro k _
        rw [crow_remove hR]
      change r1.unrepeatable.val =
        ((List.range r1.pending.val).filter fun k => unrepAt (crowAt r1 k)).length
      rw [hR.pending, hrest, hu]
      change r.unrepeatable.val = (if unrepAt (crowAt r 0) then 1 else 0) +
        ((List.range (r.pending.val - 1)).filter fun k => unrepAt (crowAt r (k + 1))).length
        at hcount
      rw [h0] at hcount
      generalize ((List.range (r.pending.val - 1)).filter
        fun k => unrepAt (crowAt r (k + 1))).length = rest at hcount ⊢
      have hk : unrepAt (some x) = !x.traits.idempotent := rfl
      rw [hk] at hcount
      cases hid : x.traits.idempotent
      · rw [hid] at hcount
        rw [ite_t ⟨rfl, by simp at hcount; omega⟩]
        simp at hcount
        omega
      · rw [hid] at hcount
        rw [ite_f (fun h => by cases h.1)]
        simp at hcount
        omega
    · intro m' hm' hp'
      have := hR.pending
      rw [hR.pending, crow_remove hR, show r.pending.val - 1 - 1 + 1 = r.pending.val - 1 by omega]
      exact hL.closeLast m' (by simpa using hm') hpos
  refine ⟨hI.pos, ?_, ?_, fun _ _ => hL1.of_rows rfl rfl rfl rfl (fun _ => rfl), ?_,
    fun hg => (by cases hg), fun _ => Or.inr (by rw [hfn]; omega)⟩
  · show r1.start.val < P.val
    rw [hR.start]; exact Nat.mod_lt _ hI.pos
  · show r1.pending.val ≤ P.val
    rw [hR.pending]; have := hI.pend; omega
  · intro hst
    have hst' : r1.stop_requests = false ∧ closes = false := by simpa using hst
    obtain ⟨h1, h2, h3, h4⟩ := hI.open_ (by rw [← hR.stop]; exact hst'.1)
    refine ⟨by simpa using h1, noSwitch_snoc h2 hnsw, fun m' => by simpa using h3 m', ?_⟩
    intro m' s' v' fs' t' hm'
    rw [List.mem_append, List.mem_singleton] at hm'
    rcases hm' with hm' | hm'
    · exact h4 _ _ _ _ _ hm'
    · cases hm'
      intro he
      have := hcloses he
      rw [hst'.2] at this
      cases this

/-- A response that hands the connection over (a 101 the request asked for, or
a 2xx to CONNECT), after which HTTP/1.1 on it is over. -/
theorem switch_received_spec {r : connection.Rules P} {log : List ClientEvent}
    (hI : ClientInv retry ch r log) (hclosed : ClientEvent.close ∉ log)
    (hsw : ¬ ∃ e ∈ log, ClientEvent.switches e) (hdue : ¬ ClientEvent.closeDue ch log)
    (m : Bytes) (hm : (outstandingMethods log).head? = some m)
    (s : Nat) (hs : s = 101 ∨ (m = str "CONNECT" ∧ isSuccessful s = true))
    (v : Version) (fs : List Field) (t : Bool)
    (r' : connection.Rules P) (h : connection.Rules.switched r = ok r') :
    ClientStepOk ch retry true log (.recvResponse m s v fs t) ∧
      ClientInv retry ch r' (log ++ [.recvResponse m s v fs t]) := by
  unfold connection.Rules.switched at h
  ok_simp h
  obtain ⟨r1, hr1, h⟩ := h
  subst h
  refine ⟨recv_step ch retry hclosed hsw hdue hm s v fs t, ?_⟩
  have hL := hI.live hclosed hsw
  have hpos := pending_pos hL hm
  have hR := client_remove_oldest_ok hI.start hpos hr1
  refine ⟨hI.pos, ?_, ?_,
    fun _ hsw' => absurd ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hs⟩ hsw',
    fun h' => (by cases h'), fun _ h' => (by cases h'), ?_⟩
  · show r1.start.val < P.val
    rw [hR.start]; exact Nat.mod_lt _ hI.pos
  · show r1.pending.val ≤ P.val
    rw [hR.pending]; have := hI.pend; omega
  · intro hg
    rcases hI.gateOpen (by rw [← hR.gate]; exact hg) with h' | h'
    · exact Or.inl h'
    · exact Or.inr (le_trans h' (finals_le log _))

/-- Data with no request outstanding (RFC 9112 9.2): it is not delivered. -/
theorem unsolicited_spec {r : connection.Rules P} {log : List ClientEvent}
    (hI : ClientInv retry ch r log) (hclosed : ClientEvent.close ∉ log)
    (hsw : ¬ ∃ e ∈ log, ClientEvent.switches e) (hdue : ¬ ClientEvent.closeDue ch log) :
    ClientStepOk ch retry true log .recvUnsolicited ∧
      ClientInv retry ch r (log ++ [.recvUnsolicited]) := by
  refine ⟨⟨hclosed, fun h => absurd h (noSwitch hsw), fun _ _ h => (by cases h), fun h => (by cases h),
    fun _ _ _ _ _ h => (by cases h), fun h => absurd h hdue⟩, ?_⟩
  have hL := hI.live hclosed hsw
  refine ⟨hI.pos, hI.start, hI.pend, fun _ _ => ?_, ?_, ?_, ?_⟩
  · exact ⟨by rw [om_unsolicited]; exact hL.pending,
      by rw [sends_unsolicited, finals_unsolicited]; exact hL.count,
      by rw [finals_unsolicited]; exact hL.first, by rw [sends_unsolicited]; exact hL.next,
      fun k hk => by rw [om_unsolicited]; exact hL.rows k hk, hL.unrepeatable,
      fun m hm hp => hL.closeLast m (by simpa using hm) hp⟩
  · intro hst
    obtain ⟨h1, h2, h3, h4⟩ := hI.open_ hst
    exact ⟨by simpa using h1, noSwitch_snoc h2 (fun h => h), fun m => by simpa using h3 m,
      fun m s v fs t hm => h4 m s v fs t (by simpa using hm)⟩
  · intro hg hst
    rw [finals_unsolicited]
    exact hI.gate hg hst
  · intro hg
    rw [finals_unsolicited]
    exact hI.gateOpen hg

/-- Requests stop, or HTTP ends: no event. -/
theorem client_end_requests_spec {r : connection.Rules P} {log : List ClientEvent}
    (hI : ClientInv retry ch r log) (r' : connection.Rules P)
    (h : connection.Rules.end_requests r = ok r') : ClientInv retry ch r' log := by
  unfold connection.Rules.end_requests at h
  simp only [Result.ok.injEq] at h
  subst h
  exact ⟨hI.pos, hI.start, hI.pend, fun a b => (hI.live a b).of_rows rfl rfl rfl rfl (fun _ => rfl),
    fun h => (by cases h), fun _ h => (by cases h), hI.gateOpen⟩

theorem client_close_spec {r : connection.Rules P} {log : List ClientEvent}
    (hI : ClientInv retry ch r log) (r' : connection.Rules P)
    (h : connection.Rules.close r = ok r') : ClientInv retry ch r' log := by
  unfold connection.Rules.close at h
  simp only [Result.ok.injEq] at h
  subst h
  exact ⟨hI.pos, hI.start, hI.pend, fun a b => (hI.live a b).of_rows rfl rfl rfl rfl (fun _ => rfl),
    fun h => (by cases h), fun _ h => (by cases h), hI.gateOpen⟩

/-- The `close` event: the client closes the connection or hands it over, once,
with requests stopped. -/
theorem client_close_event {r : connection.Rules P} {log : List ClientEvent}
    (hI : ClientInv retry ch r log) (hstop : r.stop_requests = true)
    (hnot : ClientEvent.close ∉ log) :
    ClientStepOk ch retry true log .close ∧ ClientInv retry ch r (log ++ [.close]) := by
  refine ⟨⟨hnot, fun _ => rfl, fun _ _ h => (by cases h), fun h => (by cases h),
    fun _ _ _ _ _ h => (by cases h), fun _ => rfl⟩, ?_⟩
  exact ⟨hI.pos, hI.start, hI.pend,
    fun hc => absurd (List.mem_append_right _ (List.mem_singleton_self _)) hc,
    fun h => (by rw [hstop] at h; cases h), fun _ h => (by rw [hstop] at h; cases h),
    fun hg => by rw [finals_close]; exact hI.gateOpen hg⟩

end Http1EngineRules

#print axioms Http1EngineRules.client_new_inv
#print axioms Http1EngineRules.send_request_spec
#print axioms Http1EngineRules.request_sent_spec
#print axioms Http1EngineRules.interim_received_spec
#print axioms Http1EngineRules.final_received_spec
#print axioms Http1EngineRules.switch_received_spec
#print axioms Http1EngineRules.unsolicited_spec
#print axioms Http1EngineRules.client_end_requests_spec
#print axioms Http1EngineRules.client_close_spec
#print axioms Http1EngineRules.client_close_event
