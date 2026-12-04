import DnsEngine.Top.Resolver.Limits
import DnsEngine.Effect.TakeReply.Header
import DnsEngine.Effect.TakeReply.Retry

/-! # Truncated replies over every run

RFC 2181 9: "When a DNS client receives a reply with TC set, it should
ignore that response, and query again, using a mechanism, such as a TCP
connection, that will permit larger replies." RFC 2181 3 makes that a
requirement.

`truncated_replies_handled`: in every run of the translated engine (from any
state, so in particular from `Dns::new`), whenever a reply with TC set is handed in the way the stack hands
one in (`Call.reply`) and `reply_lookup` names a lookup, the resolver does
not use it (`take_reply` never returns `Answer`). A truncated reply over TCP
ends the lookup (`Failure::Truncated`: no larger channel is left). Over UDP,
either the lookup ends, or it stays with its request, now on TCP (`tcp` set,
which makes every query `service_one` sends for it go over a TCP
connection), with no transmissions outstanding and due at once. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResolverInv

variable {B : Type} {L S A C Q P X R : Usize}

local macro "wire(" l:term ")" : term => `(List.map (fun b : Std.U8 => UInt8.ofBitVec b.bv) $l)

theorem clear_queries_rows (s : Dns L S A C Q P X) (slot : Usize) :
    Ok (tick.Dns.clear_queries s slot) (fun s' => s'.lookups = s.lookups ∧ s'.now = s.now) := by
  intro s' h
  unfold tick.Dns.clear_queries at h
  ok_simp h
  obtain ⟨p, -, h⟩ := h
  split at h
  · ok_simp h
    obtain ⟨q, -, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  · rw [ok_eq_ok] at h; subst h; exact ⟨rfl, rfl⟩

theorem restart_rows (s : Dns L S A C Q P X) (slot : Usize) :
    Ok (retry.Dns.restart s slot) (fun s' => s'.now = s.now ∧
      s'.lookups.count = s.lookups.count ∧ ∀ p, s.lookups.rows.val[slot.val]? = some p →
        s'.lookups.rows.val[slot.val]? = some { p with attempt_count := 0#usize, next := s.now }) := by
  intro s' h
  unfold retry.Dns.restart at h
  ok_simp h
  obtain ⟨s1, hs1, row, _hr7⟩ := h; obtain ⟨back, hmut, rfl⟩ := _hr7
  obtain ⟨hl, hn⟩ := clear_queries_rows s slot s1 hs1
  obtain ⟨hsl, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
  refine ⟨hn, by simp only; rw [hl], fun p hp => ?_⟩
  have hp1 : s1.lookups.rows.val[slot.val]? = some p := by rw [hl]; exact hp
  have hrow : (s1.lookups.rows.val[slot.val]'(by rw [s1.lookups.rows.property]; exact hsl)) = p :=
    Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hp1)
  simp only [hrow, hn]
  exact DnsEngineTakeReplyRetry.set_get _ slot p _ hp1

theorem spend_rows (s : Dns L S A C Q P X) (slot : Usize) :
    Ok (retry.Dns.spend s slot) (fun s' => s'.now = s.now ∧
      s'.lookups.count = s.lookups.count ∧ ∀ p, s.lookups.rows.val[slot.val]? = some p →
        ∃ rem, s'.lookups.rows.val[slot.val]? = some { p with remaining := rem }) := by
  intro s' h
  unfold retry.Dns.spend at h
  ok_simp h
  obtain ⟨row, back, hmut, h⟩ := h
  obtain ⟨hsl, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
  have hrowp : ∀ p, s.lookups.rows.val[slot.val]? = some p →
      (s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsl)) = p :=
    fun p hp => Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hp)
  split at h
  · ok_simp h
    obtain ⟨i, _, i1, _hr6⟩ := h; obtain ⟨-, rfl⟩ := _hr6
    refine ⟨rfl, rfl, fun p hp => ⟨i, ?_⟩⟩
    simp only [hrowp p hp]
    exact DnsEngineTakeReplyRetry.set_get _ slot p _ hp
  · rw [ok_eq_ok] at h; subst h
    refine ⟨rfl, rfl, fun p hp => ⟨p.remaining, ?_⟩⟩
    simp only [hrowp p hp]
    exact DnsEngineTakeReplyRetry.set_get _ slot p _ hp

/-- `retry_tcp`: the row goes over TCP, with no transmissions outstanding,
due now, with its request. -/
theorem retry_tcp_rows (s : Dns L S A C Q P X) (slot server : Usize) :
    Ok (retry.Dns.retry_tcp s slot server) (fun s' => s'.lookups.count = s.lookups.count ∧
      ∀ p, s.lookups.rows.val[slot.val]? = some p →
        ∃ p', s'.lookups.rows.val[slot.val]? = some p' ∧ p'.request = p.request ∧
          p'.tcp = true ∧ p'.attempt_count.val = 0 ∧ p'.next = s.now) := by
  intro s' h
  unfold retry.Dns.retry_tcp at h
  ok_simp h
  obtain ⟨s1, hs1, row, _hr4⟩ := h; obtain ⟨back, hmut, i, _hr5⟩ := _hr4; obtain ⟨-, h⟩ := _hr5
  obtain ⟨o, -, h⟩ := h
  obtain ⟨hn1, hc1, hr1⟩ := restart_rows s slot s1 hs1
  obtain ⟨hsl, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
  obtain ⟨-, hc2, hr2⟩ := spend_rows _ slot s' h
  refine ⟨by rw [hc2]; simp only; rw [hc1], fun p hp => ?_⟩
  have hp1 := hr1 p hp
  have hrow : (s1.lookups.rows.val[slot.val]'(by rw [s1.lookups.rows.property]; exact hsl)) =
      { p with attempt_count := 0#usize, next := s.now } :=
    Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hp1)
  obtain ⟨rem, hrem⟩ := hr2
    { p with attempt_count := 0#usize, next := s.now, tcp := true, preferred := o } (by
      simp only [hrow]
      exact DnsEngineTakeReplyRetry.set_get _ slot _ _ hp1)
  exact ⟨_, hrem, rfl, ⟨rfl, rfl, rfl⟩⟩

/-- RFC 2181 9 over every run: see the module comment. `bytes` are the
reply's octets as the engine's message view reads them and `r` its decoding,
whose additional section the view's rows locate (as
`DnsEngineTakeReplyHeader.classify_header_spec` reads them). -/
theorem truncated_replies_handled
    (inst : message.Octets B)
    (n : Nat) (st : Nat → Dns L S A C Q P X) (call : Nat → Call S B R) (ans : Nat → Returned)
    (hcalls : ∀ i < n, Called inst (st i) (call i) (ans i) (st (i + 1)))
    (i : Nat) (hi : i < n) (route : Route) (msg : message.Message B R)
    (at_ : Usize) (t : Option reply.Taken)
    (hc : call i = .reply route msg) (ha : ans i = .replied at_ t)
    (hat : at_.val < (st i).lookups.count.val)
    (bytes : Slice U8) (r : Dns.Message)
    (hoct : inst.octets msg.octets = ok bytes) (hlen : 12 ≤ bytes.length)
    (hdec : r.header = Dns.decodeHeader (wire(bytes.val)))
    (hfit : msg.answers.val + msg.authorities.val + r.additional.length ≤ R.val)
    (hadds : msg.additionals.val = r.additional.length)
    (hrows : ∀ (k : Nat) (row : message.Record), k < r.additional.length →
      msg.records.val[msg.answers.val + msg.authorities.val + k]? = some row →
      (row.kind.val = 41 ↔ ∃ o, r.additional[k]? = some (.opt o)) ∧
      (∀ o, r.additional[k]? = some (.opt o) → row.ttl.val / 2 ^ 24 = o.extendedRcode.val))
    (htc : r.header.tc = true) :
    t ≠ some .Answer ∧
    (∀ key, route = .Tcp key → t = some .Ended) ∧
    (∀ loc rem, route = .Udp loc rem → t = some .Ended ∨
      (t = some .Again ∧ ∃ slot p, slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A)
          (st i).lookups at_ = ok slot ∧ (st i).lookups.rows.val[slot.val]? = some p ∧
        ∃ p', (st (i + 1)).lookups.rows.val[slot.val]? = some p' ∧ p'.request = p.request ∧
          p'.tcp = true ∧ p'.attempt_count.val = 0 ∧ p'.next = (st i).now)) := by
  have hcall := hcalls i hi
  rw [hc, ha] at hcall
  obtain ⟨-, htake, -⟩ := hcall
  obtain ⟨t', rfl, htr⟩ := htake hat
  unfold reply.Dns.take_reply at htr
  have hge : ¬ (at_ >= (st i).lookups.count) := by
    intro hg; have := (UScalar.le_equiv _ _).mp hg; omega
  simp only [hge, ↓reduceIte] at htr
  ok_simp htr
  obtain ⟨slot, hslot, htr⟩ := htr
  split at htr
  · rw [ok_eq_ok, Prod.mk.injEq] at htr
    obtain ⟨rfl, -⟩ := htr
    exact ⟨by simp, fun _ _ => rfl, fun _ _ _ => Or.inl rfl⟩
  · ok_simp htr
    obtain ⟨k, _, p, _hr3⟩ := htr; obtain ⟨hp, act, hact, htr⟩ := _hr3
    obtain ⟨hsl, hpe⟩ := arr_index _ _ _ hp
    have hrowp : (st i).lookups.rows.val[slot.val]? = some p := by
      rw [hpe]; exact List.getElem?_eq_getElem _
    obtain ⟨act0, _hch⟩ := DnsEngineTakeReplyHeader.classify_header_spec inst p route msg
      bytes r hoct hlen hdec hfit hadds hrows
    have hact0 := _hch.ok_eq; have hA1 := _hch.on_tc
    rw [hact0, ok_eq_ok] at hact
    subst hact
    have hact1 := hA1 htc
    cases route with
    | Tcp key =>
      rw [hact1] at htr
      ok_simp htr
      obtain ⟨s1, -, htr⟩ := htr
      rw [Prod.mk.injEq] at htr
      obtain ⟨rfl, -⟩ := htr
      exact ⟨by simp, fun _ _ => rfl, fun _ _ h => by cases h⟩
    | Udp loc rem =>
      rw [hact1] at htr
      unfold reply.Dns.again_over_tcp at htr
      ok_simp htr
      obtain ⟨p1, _, cnt, _hr2⟩ := htr; obtain ⟨-, htr⟩ := _hr2
      split at htr
      · ok_simp htr
        obtain ⟨s1, -, htr⟩ := htr
        rw [Prod.mk.injEq] at htr
        obtain ⟨rfl, -⟩ := htr
        exact ⟨by simp, (fun _ h => by cases h), fun _ _ _ => Or.inl rfl⟩
      · ok_simp htr
        obtain ⟨s1, hs1, htr⟩ := htr
        rw [Prod.mk.injEq] at htr
        obtain ⟨rfl, hs1e⟩ := htr
        rw [hs1e] at hs1
        obtain ⟨-, hrt⟩ := retry_tcp_rows (st i) slot k _ hs1
        obtain ⟨p', hp', hreq, _hr1⟩ := hrt p hrowp; obtain ⟨htcp, hac, hnext⟩ := _hr1
        exact ⟨by simp, (fun _ h => by cases h),
          fun _ _ _ => Or.inr ⟨rfl, slot, p, ⟨hslot, hrowp, p', ⟨hp', hreq, htcp, ⟨hac, hnext⟩⟩⟩⟩⟩

#print axioms truncated_replies_handled

end DnsResolverInv
