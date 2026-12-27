import FictionetEngineHttp1
import Http1Properties.ClientStep
import Http1Engine.Lemmas.Rules.ClientBasics

/-! # The client's rule state against `ClientStepOk`

`ClientInv ch retry r log` says what the rule state `connection::Rules` is for
the events `log` of `Http1Spec.ClientEvent` so far: the outstanding requests in
the order sent (RFC 9112 9.2), what each was sent with, and the stop flags. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1 Http1Spec

namespace Http1EngineRules

set_option autoImplicit false

/-- Named fields for constructing `ClientStepOk`. -/
structure ClientStepSpec (ch : Choices) (retry persistent : Bool) (pre : List ClientEvent)
    (e : ClientEvent) : Prop where
  not_closed : ClientEvent.close ∉ pre
  after_switch : (∃ m s v fs t, ClientEvent.recvResponse m s v fs t ∈ pre ∧
    (s = 101 ∨ (m = str "CONNECT" ∧ isSuccessful s = true))) → e = .close
  on_send : ∀ m c, e = .sendRequest m c →
    (∀ m', ¬ (ClientEvent.sendRequest m' true ∈ pre)) ∧
    (∀ m' s v fs t, ClientEvent.recvResponse m' s v fs t ∈ pre → ¬ responseEnds ch v fs t) ∧
    (retry = true → sends pre ≥ 1 → finals pre ≥ 1) ∧
    (persistent = false → c = true)
  not_unsolicited : e = .deliverUnsolicited → False
  on_recv : ∀ m s v fs t, e = .recvResponse m s v fs t → (outstandingMethods pre).head? = some m
  after_closeDue : ClientEvent.closeDue ch pre → e = .close

theorem ClientStepSpec.to_stepOk {ch : Choices} {retry persistent : Bool} {pre : List ClientEvent}
    {e : ClientEvent} (h : ClientStepSpec ch retry persistent pre e) :
    ClientStepOk ch retry persistent pre e := by
  constructor; · exact h.not_closed
  constructor; · exact h.after_switch
  constructor; · exact h.on_send
  constructor; · exact h.not_unsolicited
  constructor; · exact h.on_recv
  · exact h.after_closeDue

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

/-- Named row witness at pending offset `k` for a live client. -/
structure ClientRowAtData {P : Usize} (r : connection.Rules P) (log : List ClientEvent) (k : Nat) where
  info : connection.Info
  m : Bytes
  at_k : crowAt r k = some info
  mem : (outstandingMethods log)[k]? = some m
  row_ok : ClientRow m info

abbrev ClientRowAt {P : Usize} (r : connection.Rules P) (log : List ClientEvent) (k : Nat) : Prop :=
  Nonempty (ClientRowAtData r log k)

/-- While HTTP/1.1 goes on (no close, no switch): the outstanding requests. -/
structure ClientLive {P : Usize} (r : connection.Rules P) (log : List ClientEvent) : Prop where
  pending : r.pending.val = (outstandingMethods log).length
  count : sends log = finals log + r.pending.val
  first : r.first.val = finals log % 2 ^ 64
  next : r.next_number.val = sends log % 2 ^ 64
  rows : ∀ k < r.pending.val, ClientRowAt r log k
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
    (hrow : ∀ k, (crowAt r' k).map rowKey = (crowAt r k).map rowKey) : ClientLive r' log where
  pending := hp ▸ h.pending
  count := hp ▸ h.count
  first := hf ▸ h.first
  next := hn ▸ h.next
  rows k hk := by
    rw [hp] at hk
    obtain ⟨hrowk⟩ := h.rows k hk
    have := hrow k
    rw [hrowk.at_k] at this
    cases hc' : crowAt r' k with
    | none => rw [hc'] at this; cases this
    | some info' =>
      rw [hc'] at this
      simp only [Option.map_some, Option.some.injEq, rowKey, Prod.mk.injEq] at this
      exact ⟨{
        info := info', m := hrowk.m, at_k := hc', mem := hrowk.mem
        row_ok := { asked := this.1 ▸ hrowk.row_ok.asked, idempotent := this.2.1 ▸ hrowk.row_ok.idempotent }
      }⟩
  unrepeatable := by
    rw [hu, hp, h.unrepeatable]
    congr 1
    apply List.filter_congr
    intro k _
    exact (unrepAt_key (hrow k)).symm
  closeLast m hm hpos := by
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
      (s = 101 ∨ (m = str "CONNECT" ∧ isSuccessful s = true)) := by
  simp only [not_exists, not_and]
  intro m s v fs t hm hs
  exact hsw ⟨_, hm, hs⟩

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
    (t : Bool) : ClientStepOk ch retry true log (.recvResponse m s v fs t) :=
  ClientStepSpec.to_stepOk {
    not_closed := hclosed
    after_switch := fun h => absurd h (noSwitch hsw)
    on_send := fun _ _ h => by cases h
    not_unsolicited := fun h => by cases h
    on_recv := fun m' s' v' fs' t' h => by
      injection h with h1
      subst h1
      exact hm
    after_closeDue := fun h => absurd h hdue
  }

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
  have hn := rules_new_post h
  refine {
    pos := hP
    start := by rw [hn.start]; simpa using hP
    pend := by rw [hn.pending]; simp
    live := fun _ _ => {
      pending := by rw [hn.pending]; simp [outstandingMethods]
      count := by rw [hn.pending]; simp [sends, finals]
      first := by rw [hn.first]; simp [finals]
      next := by rw [hn.next_number]; simp [sends]
      rows := fun k hk => by rw [hn.pending] at hk; simp at hk
      unrepeatable := by rw [hn.unrepeatable, hn.pending]; simp
      closeLast := fun m hm => by simp at hm
    }
    open_ := fun _ => ⟨by simp, by simp, by simp, by simp⟩
    gate := fun _ _ => by simp [finals]
    gateOpen := fun hg => Or.inl (by rw [← hn.recovery_gate]; exact hg)
  }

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
  · apply ClientStepSpec.to_stepOk
    refine {
      not_closed := hcl
      after_switch := fun h' => absurd h' (noSwitch hsw)
      on_send := fun m' c' _ => ?_
      not_unsolicited := fun h' => by cases h'
      on_recv := fun m' s' v' fs' t' h' => by cases h'
      after_closeDue := ?_
    }
    · refine ⟨hnoclose, hnoend, ?_, fun h' => (by cases h')⟩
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
    · intro hdue
      revert hdue
      simp only [ClientEvent.closeDue, forall_exists_index, and_imp]
      intro pre m' s' v' fs' t' hlog hd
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
    have hL1 : ClientLive r1 (log ++ [.sendRequest m c]) := {
      pending := by rw [hpe, hom, List.length_append, hL.pending]; simp
      count := by have := hL.count; omega
      first := by rw [hins.first, hfin]; exact hL.first
      next := by rw [hins.next, hL.next, hsend, Nat.mod_add_mod]
      rows := fun k hk => by
        rw [hpe] at hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
        · obtain ⟨hrowk⟩ := hL.rows k hk
          exact ⟨{
            info := hrowk.info, m := hrowk.m
            at_k := by rw [hcrow k hk.le, ite_f hk.ne]; exact hrowk.at_k
            mem := by
              rw [hom, List.getElem?_append_left (by rw [← hL.pending]; exact hk)]
              exact hrowk.mem
            row_ok := hrowk.row_ok
          }⟩
        · exact ⟨{
            info := info, m := m
            at_k := by rw [hcrow _ le_rfl, ite_t rfl]
            mem := by rw [hom, hL.pending, List.getElem?_append_right le_rfl]; simp
            row_ok := hrow
          }⟩
      unrepeatable := by
        have e1 : ((List.range r.pending.val).filter fun k => unrepAt (crowAt r1 k)).length =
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
      closeLast := fun m' hm' _ => by
        rw [List.mem_append, List.mem_singleton] at hm'
        rcases hm' with hm' | hm'
        · exact absurd hm' (hnoclose m')
        · injection hm' with _ hc
          refine ⟨info, ?_, hclose.trans hc.symm⟩
          rw [hpe, Nat.add_sub_cancel, hcrow _ le_rfl, ite_t rfl]
    }
    have hgate' : r1.recovery_gate = r.recovery_gate := hins.gate
    refine {
      pos := hI.pos
      start := by show r1.start.val < P.val; rw [hins.start]; exact hI.start
      pend := by show r1.pending.val ≤ P.val; omega
      live := fun _ _ => hL1.of_rows rfl rfl rfl rfl (fun _ => rfl)
      open_ := fun hc' => by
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
      gate := fun hg _ => by
        rw [hfin]
        exact hI.gate (by rw [← hgate']; exact hg) hstop
      gateOpen := fun hg => by
        rw [hfin]
        exact hI.gateOpen (by rw [← hgate']; exact hg)
    }

/-- The content of an outstanding request is all sent: no event. -/
theorem request_sent_spec {r : connection.Rules P} {log : List ClientEvent}
    (hI : ClientInv retry ch r log) (n : U64) (r' : connection.Rules P)
    (h : connection.Rules.request_sent r n = ok r') : ClientInv retry ch r' log := by
  rcases request_sent_ok h with rfl | ⟨j, x, hx, rfl⟩
  · exact hI
  · have hrow : ∀ k, (crowAt { r with
        rows := (Aeneas.Std.Array.set r.rows j { x with received := true }) } k).map rowKey =
        (crowAt r k).map rowKey := by
      intro k
      unfold crowAt
      simp only [Aeneas.Std.Array.set_val_eq]
      by_cases hk : j.val = (r.start.val + k) % P.val
      · rw [← hk, List.getElem?_set_self (by
          have := List.getElem?_eq_some_iff.mp hx
          exact this.1), hx]
        rfl
      · rw [List.getElem?_set_ne hk]
    exact {
      pos := hI.pos
      start := hI.start
      pend := hI.pend
      live := fun a b => (hI.live a b).of_rows rfl rfl rfl rfl hrow
      open_ := hI.open_
      gate := hI.gate
      gateOpen := hI.gateOpen
    }

/-- `recvResponse` of an interim response (not 101) to the first outstanding
request. -/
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
  rw [rules_interim_received_eq] at h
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
  have hL1 : ClientLive r (log ++ [.recvResponse m s v fs false]) := {
    pending := by rw [hom]; exact hL.pending
    count := by rw [hsn, hfn]; exact hL.count
    first := by rw [hfn]; exact hL.first
    next := by rw [hsn]; exact hL.next
    rows := fun k hk => by obtain ⟨rk⟩ := hL.rows k hk; exact ⟨{ rk with mem := by rw [hom]; exact rk.mem }⟩
    unrepeatable := hL.unrepeatable
    closeLast := fun m' hm' hp => hL.closeLast m' (by simpa using hm') hp
  }
  exact {
    pos := hI.pos
    start := hI.start
    pend := hI.pend
    live := fun _ _ => hL1.of_rows rfl rfl rfl rfl (fun _ => rfl)
    open_ := fun hst => by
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
    gate := fun hg hst => by
      have hst' : r.stop_requests = false ∧ stops = false := by simpa using hst
      rw [hfn]
      exact hI.gate hg hst'.1
    gateOpen := fun hg => by
      rw [hfn]
      exact hI.gateOpen hg
  }

/-- `recvResponse` of the final response to the first outstanding request
(not a tunnel). -/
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
  obtain ⟨r1, hr1, rfl⟩ := rules_final_received_ok h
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
  have hL1 : ClientLive r1 (log ++ [.recvResponse m s v fs t]) := {
    pending := by rw [hR.pending, hom, List.length_drop, hL.pending]
    count := by rw [hsn, hfn, hR.pending]; have := hL.count; omega
    first := by rw [hR.first, hfn, hL.first, Nat.mod_add_mod]
    next := by rw [hR.next, hsn]; exact hL.next
    rows := fun k hk => by
      rw [hR.pending] at hk
      obtain ⟨hrowk⟩ := hL.rows (k + 1) (by omega)
      exact ⟨{
        info := hrowk.info, m := hrowk.m
        at_k := by rw [crow_remove hR]; exact hrowk.at_k
        mem := by rw [hom, List.getElem?_drop, Nat.add_comm]; exact hrowk.mem
        row_ok := hrowk.row_ok
      }⟩
    unrepeatable := by
      obtain ⟨x, hx, hu⟩ := hR.unrep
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
    closeLast := fun m' hm' hp' => by
      have := hR.pending
      rw [hR.pending, crow_remove hR, show r.pending.val - 1 - 1 + 1 = r.pending.val - 1 by omega]
      exact hL.closeLast m' (by simpa using hm') hpos
  }
  exact {
    pos := hI.pos
    start := by show r1.start.val < P.val; rw [hR.start]; exact Nat.mod_lt _ hI.pos
    pend := by show r1.pending.val ≤ P.val; rw [hR.pending]; have := hI.pend; omega
    live := fun _ _ => hL1.of_rows rfl rfl rfl rfl (fun _ => rfl)
    open_ := fun hst => by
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
    gate := fun hg => by cases hg
    gateOpen := fun _ => Or.inr (by rw [hfn]; omega)
  }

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
  obtain ⟨r1, hr1, rfl⟩ := rules_switched_ok h
  refine ⟨recv_step ch retry hclosed hsw hdue hm s v fs t, ?_⟩
  have hL := hI.live hclosed hsw
  have hpos := pending_pos hL hm
  have hR := client_remove_oldest_ok hI.start hpos hr1
  exact {
    pos := hI.pos
    start := by show r1.start.val < P.val; rw [hR.start]; exact Nat.mod_lt _ hI.pos
    pend := by show r1.pending.val ≤ P.val; rw [hR.pending]; have := hI.pend; omega
    live := fun _ hsw' => absurd ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hs⟩ hsw'
    open_ := fun h' => by cases h'
    gate := fun _ h' => by cases h'
    gateOpen := fun hg => by
      rcases hI.gateOpen (by rw [← hR.gate]; exact hg) with h' | h'
      · exact Or.inl h'
      · exact Or.inr (le_trans h' (finals_le log _))
  }

/-- Data with no request outstanding (RFC 9112 9.2): it is not delivered. -/
theorem unsolicited_spec {r : connection.Rules P} {log : List ClientEvent}
    (hI : ClientInv retry ch r log) (hclosed : ClientEvent.close ∉ log)
    (hsw : ¬ ∃ e ∈ log, ClientEvent.switches e) (hdue : ¬ ClientEvent.closeDue ch log) :
    ClientStepOk ch retry true log .recvUnsolicited ∧
      ClientInv retry ch r (log ++ [.recvUnsolicited]) := by
  refine ⟨ClientStepSpec.to_stepOk {
    not_closed := hclosed
    after_switch := fun h => absurd h (noSwitch hsw)
    on_send := fun _ _ h => by cases h
    not_unsolicited := fun h => by cases h
    on_recv := fun _ _ _ _ _ h => by cases h
    after_closeDue := fun h => absurd h hdue
  }, ?_⟩
  have hL := hI.live hclosed hsw
  exact {
    pos := hI.pos
    start := hI.start
    pend := hI.pend
    live := fun _ _ => {
      pending := by rw [om_unsolicited]; exact hL.pending
      count := by rw [sends_unsolicited, finals_unsolicited]; exact hL.count
      first := by rw [finals_unsolicited]; exact hL.first
      next := by rw [sends_unsolicited]; exact hL.next
      rows := fun k hk => by obtain ⟨rk⟩ := hL.rows k hk; exact ⟨{ rk with mem := by rw [om_unsolicited]; exact rk.mem }⟩
      unrepeatable := hL.unrepeatable
      closeLast := fun m hm hp => hL.closeLast m (by simpa using hm) hp
    }
    open_ := fun hst => by
      obtain ⟨h1, h2, h3, h4⟩ := hI.open_ hst
      exact ⟨by simpa using h1, noSwitch_snoc h2 (fun h => h), fun m => by simpa using h3 m,
        fun m s v fs t hm => h4 m s v fs t (by simpa using hm)⟩
    gate := fun hg hst => by
      rw [finals_unsolicited]
      exact hI.gate hg hst
    gateOpen := fun hg => by
      rw [finals_unsolicited]
      exact hI.gateOpen hg
  }

/-- Requests stop, or HTTP ends: no event. -/
theorem client_end_requests_spec {r : connection.Rules P} {log : List ClientEvent}
    (hI : ClientInv retry ch r log) (r' : connection.Rules P)
    (h : connection.Rules.end_requests r = ok r') : ClientInv retry ch r' log := by
  rw [rules_end_requests_eq] at h
  simp only [Result.ok.injEq] at h
  subst h
  exact {
    pos := hI.pos
    start := hI.start
    pend := hI.pend
    live := fun a b => (hI.live a b).of_rows rfl rfl rfl rfl (fun _ => rfl)
    open_ := fun h => by cases h
    gate := fun _ h => by cases h
    gateOpen := hI.gateOpen
  }

theorem client_close_spec {r : connection.Rules P} {log : List ClientEvent}
    (hI : ClientInv retry ch r log) (r' : connection.Rules P)
    (h : connection.Rules.close r = ok r') : ClientInv retry ch r' log := by
  rw [rules_close_eq] at h
  simp only [Result.ok.injEq] at h
  subst h
  exact {
    pos := hI.pos
    start := hI.start
    pend := hI.pend
    live := fun a b => (hI.live a b).of_rows rfl rfl rfl rfl (fun _ => rfl)
    open_ := fun h => by cases h
    gate := fun _ h => by cases h
    gateOpen := hI.gateOpen
  }

/-- The `close` event: the client closes the connection or hands it over, once,
with requests stopped. -/
theorem client_close_event {r : connection.Rules P} {log : List ClientEvent}
    (hI : ClientInv retry ch r log) (hstop : r.stop_requests = true)
    (hnot : ClientEvent.close ∉ log) :
    ClientStepOk ch retry true log .close ∧ ClientInv retry ch r (log ++ [.close]) := by
  refine ⟨ClientStepSpec.to_stepOk {
    not_closed := hnot
    after_switch := fun _ => rfl
    on_send := fun _ _ h => by cases h
    not_unsolicited := fun h => by cases h
    on_recv := fun _ _ _ _ _ h => by cases h
    after_closeDue := fun _ => rfl
  }, {
    pos := hI.pos
    start := hI.start
    pend := hI.pend
    live := fun hc => absurd (List.mem_append_right _ (List.mem_singleton_self _)) hc
    open_ := fun h => by rw [hstop] at h; cases h
    gate := fun _ h => by rw [hstop] at h; cases h
    gateOpen := fun hg => by rw [finals_close]; exact hI.gateOpen hg
  }⟩

end Http1EngineRules
