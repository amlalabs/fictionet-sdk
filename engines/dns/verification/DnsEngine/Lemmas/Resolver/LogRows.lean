import DnsEngine.Inv.Resolver.Log
import DnsEngine.Lemmas.Resolver.TickHelpers
import DnsEngine.Effect.Lookup.Record
import DnsEngine.Effect.Lookup.Ready
import DnsEngine.Effect.Lib.ConfigUdpDelay
import DnsEngine.Effect.Tick.RouteDelay
import DnsEngine.Effect.Tick.UdpSource
import DnsEngine.Effect.Tick.UdpRoute
import DnsEngine.Effect.Table.Remove

/-! # What one send and one reply do to a lookup's row

Row-level facts the log invariant (`Inv2`) needs: `record` keeps the
request and the current name and, over UDP, sets the server's next-send time
to the send time plus the retry wait (`arm_server`); `ready` reads that time;
a UDP route `udp_route` picks goes to the chosen server's endpoint; the UDP
retry wait is at least `udp_minimum` (RFC 1035 7.2). Each fact is read from
the function's effect lemma (`DnsEffect.*`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResolverLog

open DnsResolverInv DnsEngineCancel DnsResolverRecord

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {L S A C Q P X : Usize}

/-- `arm_server`: over UDP, server `server`'s next-send time becomes the
row's `next`; nothing else changes. -/
theorem arm_server_spec (p p' : Pending S A) (server : Usize)
    (h : lookup.arm_server p server = ok p') :
    ∃ sn, p' = { p with server_next := sn } ∧
      (p.tcp = false → server.val < S.val → sn.val = p.server_next.val.set server.val p.next) ∧
      (p.tcp = true ∨ ¬ server.val < S.val → sn = p.server_next) := by
  rw [DnsEffect.Lookup.arm_server_eq, ok_eq_ok] at h
  subst h
  unfold DnsEffect.Lookup.armed
  by_cases ht : p.tcp = true
  · rw [ite_eq_left ht]
    exact ⟨p.server_next, rfl, fun hf => (by rw [ht] at hf; cases hf), fun _ => rfl⟩
  · rw [ite_eq_right ht]
    by_cases hs : server.val < S.val
    · rw [ite_eq_left hs]
      refine ⟨p.server_next.set server p.next, rfl,
        fun _ _ => by rw [Aeneas.Std.Array.set_val_eq], fun hor => ?_⟩
      rcases hor with h1 | h1
      · exact absurd h1 ht
      · exact absurd hs h1
    · rw [ite_eq_right hs]
      exact ⟨p.server_next, rfl, fun _ h2 => absurd h2 hs, fun _ => rfl⟩

/-- The parts `record` may change before it arms the server. -/
private abbrev recordParts : List PendingPart :=
  [PendingPart.round, PendingPart.round_count, PendingPart.attempts, PendingPart.attempt_count,
    PendingPart.sent, PendingPart.sent_count, PendingPart.udp_sends, PendingPart.tcp_sends,
    PendingPart.next, PendingPart.remaining, PendingPart.middle_size_tried, PendingPart.preferred]

/-- The row `record` hands to `arm_server`: every part but `recordParts`
kept, due `delay` after the send, no preference, and the transmission kept
while the table has room. -/
private structure RecordPre (p q : Pending S A) (attempt : Attempt) (delay : U64) : Prop where
  keep : ∀ k, k ∉ recordParts → k.Same p q
  next : q.next.val = attempt.sent.val + delay.val
  preferred : q.preferred = none
  attempts : DnsEffect.Lookup.Logged p.attempts p.attempt_count attempt q.attempts q.attempt_count

private theorem record_pre (p p' : Pending S A) (server : Usize) (attempt : Attempt)
    (delay : U64) (retry : U32) (all_in : Bool)
    (h : lookup.record p server attempt delay retry all_in = ok p') :
    ∃ q, RecordPre p q attempt delay ∧ p' = DnsEffect.Lookup.armed q server := by
  match (DnsEffect.Lookup.record_effect p p' server attempt delay retry all_in).mp h with
  | .mk (p1 := p1) (p2 := p2) (atts := atts) (ac := ac) (sents := sents) (sc := sc) (n := n)
      (r := r) (rot := rot) (att := att) (cnt := cnt) (due := due) (arm := arm) .. =>
    rw [DnsEffect.Lookup.arm_server_eq, ok_eq_ok] at arm
    have f1 := DnsEffect.Lookup.Rotate.same ((DnsEffect.Lookup.rotate_effect _ _ _ _ _).mp rot)
    have f2 : ∀ k, k ∉ [PendingPart.attempts, PendingPart.attempt_count, PendingPart.sent,
        PendingPart.sent_count] → k.Same p1
          { p1 with attempts := atts, attempt_count := ac, sent := sents, sent_count := sc } := by
      pending_same
    have f3 := DnsEffect.Lookup.CountSend.same
      ((DnsEffect.Lookup.count_send_effect _ _ _).mp cnt)
    have f4 : ∀ k, k ∉ [PendingPart.next, PendingPart.remaining,
        PendingPart.middle_size_tried, PendingPart.preferred] → k.Same p2
          { p2 with
            next := n, remaining := r, middle_size_tried := DnsEffect.Lookup.middleTried p2,
            preferred := none } := by
      pending_same
    have ea : p1.attempts = p.attempts := f1 .attempts (by decide)
    have ec : p1.attempt_count = p.attempt_count := f1 .attempt_count (by decide)
    have ea3 : p2.attempts = atts := f3 .attempts (by decide)
    have ec3 : p2.attempt_count = ac := f3 .attempt_count (by decide)
    rw [ea, ec] at att
    refine ⟨{ p2 with
        next := n, remaining := r, middle_size_tried := DnsEffect.Lookup.middleTried p2,
        preferred := none },
      { keep := fun k hk => ?_, next := ?_, preferred := rfl, attempts := ?_ }, arm.symm⟩
    · have m : ∀ l : List PendingPart, (∀ x ∈ l, x ∈ recordParts) → k ∉ l :=
        fun l hl hm => hk (hl k hm)
      exact (((f1 k (m _ (by decide))).trans (f2 k (m _ (by decide)))).trans
        (f3 k (m _ (by decide)))).trans (f4 k (m _ (by decide)))
    · show n.val = attempt.sent.val + delay.val
      have := UScalar.add_equiv attempt.sent delay
      rw [due] at this
      simp at this
      omega
    · show DnsEffect.Lookup.Logged p.attempts p.attempt_count attempt p2.attempts p2.attempt_count
      rw [ea3, ec3]
      exact att

/-- `record` keeps the row's request, current name and transport; over UDP
the chosen server's next-send time becomes the send time plus `delay`. -/
structure RecordLog (p p' : Pending S A) (server : Usize) (attempt : Attempt) (delay : U64) : Prop where
  request : p'.request = p.request
  current : p'.current = p.current
  tcp : p'.tcp = p.tcp
  udp_arm : p.tcp = false → server.val < S.val →
    p'.server_next.val = p.server_next.val.set server.val p'.next ∧
    p'.next.val = attempt.sent.val + delay.val
  tcp_unchanged : p.tcp = true → p'.server_next = p.server_next

theorem record_log (p p' : Pending S A) (server : Usize) (attempt : Attempt)
    (delay : U64) (retry : U32) (all_in : Bool)
    (h : lookup.record p server attempt delay retry all_in = ok p') :
    RecordLog p p' server attempt delay := by
  obtain ⟨q, pre, rfl⟩ := record_pre p p' server attempt delay retry all_in h
  have fa := DnsEffect.Lookup.armed_frame q server
  have r1 : (DnsEffect.Lookup.armed q server).request = q.request := fa .request (by decide)
  have r2 : q.request = p.request := pre.keep .request (by decide)
  have c1 : (DnsEffect.Lookup.armed q server).current = q.current := fa .current (by decide)
  have c2 : q.current = p.current := pre.keep .current (by decide)
  have t1 : (DnsEffect.Lookup.armed q server).tcp = q.tcp := fa .tcp (by decide)
  have qt : q.tcp = p.tcp := pre.keep .tcp (by decide)
  have qs : q.server_next = p.server_next := pre.keep .server_next (by decide)
  refine {
    request := r1.trans r2,
    current := c1.trans c2,
    tcp := t1.trans qt,
    udp_arm := fun hf hs => ?_,
    tcp_unchanged := fun ht => ?_ }
  · have hq : ¬ q.tcp = true := by rw [qt, hf]; decide
    have ha : DnsEffect.Lookup.armed q server =
        { q with server_next := q.server_next.set server q.next } := by
      unfold DnsEffect.Lookup.armed
      rw [ite_eq_right hq, ite_eq_left hs]
    rw [ha]
    refine ⟨?_, pre.next⟩
    show (q.server_next.set server q.next).val = p.server_next.val.set server.val q.next
    rw [Aeneas.Std.Array.set_val_eq, qs]
  · have hq : q.tcp = true := qt.trans ht
    show (DnsEffect.Lookup.armed q server).server_next = p.server_next
    unfold DnsEffect.Lookup.armed
    rw [ite_eq_left hq]
    exact qs

/-- `record` keeps the servers' marks and the extension, takes the preference
away, and adds at most the new transmission to those in flight. -/
theorem record_more (p p' : Pending S A) (server : Usize) (attempt : Attempt)
    (delay : U64) (retry : U32) (all_in : Bool)
    (h : lookup.record p server attempt delay retry all_in = ok p') :
    p'.removed = p.removed ∧ p'.edns = p.edns ∧ p'.preferred = none ∧
      ∀ a ∈ attList p', a ∈ attList p ∨ a = attempt := by
  obtain ⟨q, pre, rfl⟩ := record_pre p p' server attempt delay retry all_in h
  have fa := DnsEffect.Lookup.armed_frame q server
  have m1 : (DnsEffect.Lookup.armed q server).removed = q.removed := fa .removed (by decide)
  have m2 : q.removed = p.removed := pre.keep .removed (by decide)
  have e1 : (DnsEffect.Lookup.armed q server).edns = q.edns := fa .edns (by decide)
  have e2 : q.edns = p.edns := pre.keep .edns (by decide)
  have p1 : (DnsEffect.Lookup.armed q server).preferred = q.preferred := fa .preferred (by decide)
  have a1 : (DnsEffect.Lookup.armed q server).attempts = q.attempts := fa .attempts (by decide)
  have a2 : (DnsEffect.Lookup.armed q server).attempt_count = q.attempt_count :=
    fa .attempt_count (by decide)
  refine ⟨m1.trans m2, e1.trans e2, p1.trans pre.preferred, fun x hx => ?_⟩
  unfold attList at hx ⊢
  rw [a1, a2] at hx
  have hlog := pre.attempts
  generalize q.attempts = atts at hlog hx
  generalize q.attempt_count = ac at hlog hx
  cases hlog with
  | room hlt inc =>
    rw [Aeneas.Std.Array.set_val_eq, DnsResolverInv.usize_succ inc,
      DnsResolverInv.take_set_succ _ _ _ (by rw [p.attempts.property]; exact hlt)] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact Or.inl hx
    · simp at hx; exact Or.inr hx
  | full => exact Or.inl hx

/-- `ready`: the server's next-send time has come. -/
theorem ready_le (p : Pending S A) (server : Usize) (now : U64)
    (h : lookup.ready p server now = ok true) :
    ∃ hs : server.val < S.val,
      (p.server_next.val[server.val]'(by rw [p.server_next.property]; exact hs)).val ≤ now.val := by
  rw [DnsEffect.Lookup.ready_eq, ok_eq_ok] at h
  unfold DnsEffect.Lookup.readyAt at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hs, hle⟩ := h
  have hl : server.val < p.server_next.val.length := by rw [p.server_next.property]; exact hs
  refine ⟨hs, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some] at hle
  exact hle

/-- The UDP retry wait is at least `udp_minimum`. -/
theorem udp_delay_ge (cfg : Config P X) (predicted d : U64)
    (h : Config.udp_delay cfg predicted = ok d) : cfg.udp_minimum.val ≤ d.val := by
  obtain ⟨-, hd⟩ := (DnsEffect.Lib.udp_delay_effect cfg predicted d).mp h
  rw [hd]
  exact DnsEffect.Lib.udpDelay_ge cfg predicted

/-- A UDP send's retry wait is at least `udp_minimum`. -/
theorem route_delay_ge (s : Dns L S A C Q P X) (loc rem : Endpoint)
    (d : U64) (h : tick.Dns.route_delay s (.Udp loc rem) = ok d) :
    s.config.udp_minimum.val ≤ d.val := by
  match (DnsEffect.Tick.route_delay_effect s _ d).mp h with
  | .udp (delay := delay) .. => exact udp_delay_ge _ _ _ delay

/-- `udp_route` picks a route to the chosen server's endpoint. -/
theorem udp_route_rem (self : Dns L S A C Q P X) (slot : Usize)
    (all_in : Bool) (id port : U16) :
    Ok (tick.Dns.udp_route self slot all_in id port)
      (fun r => ∀ srv route, r = some (srv, route) →
        ∀ p, Array.index_usize self.lookups.rows slot = ok p →
          ∃ loc rem, Array.index_usize p.request.servers srv = ok rem ∧ route = Route.Udp loc rem) := by
  intro r h srv route hr p hp
  subst hr
  match (DnsEffect.Tick.udp_route_effect self slot all_in id port _).mp h with
  | .found (src := src) .. =>
    match (DnsEffect.Tick.udp_source_effect _ _ _ _ _ _).mp src with
    | .found (read := read) (toward := toward) .. =>
      rw [hp, ok_eq_ok] at read
      subst read
      exact ⟨_, _, toward, rfl⟩

end DnsResolverLog
