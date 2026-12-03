import DnsResolverInv
import DnsNameWithCase

/-! # The invariant through `Transition.tick`

Each translated function of `engines/dns/src/tick.rs`, `retry.rs` and
`lookup.rs` a tick runs keeps `Inv`: `finish` queues a failure that is never
an absence, `send` queues a query whose question is its row's, whose ID and
port are the draw, and whose UDP route `udp_route` chose, `start_open` and
`close_idle` queue connects and closes, and nothing else writes the queue,
the rows' questions and offers, or the draw (other than to clear it). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResolverInv

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-! ## Rows -/

theorem rotate_same {S A : Usize} (p : Pending S A) (server : Usize) (retry : U32) (all_in : Bool) :
    Ok (lookup.rotate p server retry all_in) (SameKey p) := by
  intro p' h
  unfold lookup.rotate at h
  ok_simp h
  obtain ⟨p1, h1, h⟩ := h
  have hp1 : SameKey p p1 := by
    split at h1 <;> (rw [ok_eq_ok] at h1; subst h1; exact ⟨rfl, rfl, rfl⟩)
  obtain ⟨place, -, h⟩ := h
  split at h
  · ok_simp h
    obtain ⟨a, -, i, -, a1, -, i1, -, b, -, h⟩ := h
    split at h <;> (rw [ok_eq_ok] at h; subst h; exact hp1)
  · ok_simp h
    obtain ⟨b, -, h⟩ := h
    split at h <;> (rw [ok_eq_ok] at h; subst h; exact hp1)

theorem count_send_same {S A : Usize} (p : Pending S A) (server : Usize) :
    Ok (lookup.count_send p server) (SameKey p) := by
  intro p' h
  unfold lookup.count_send at h
  split at h
  · split at h
    · ok_simp h
      obtain ⟨_, -, _, -, _, -, rfl⟩ := h
      exact ⟨rfl, rfl, rfl⟩
    · ok_simp h
      obtain ⟨_, -, _, -, _, -, rfl⟩ := h
      exact ⟨rfl, rfl, rfl⟩
  · rw [ok_eq_ok] at h; subst h; exact ⟨rfl, rfl, rfl⟩

theorem SameKey.trans {S A : Usize} {p q r : Pending S A} (h1 : SameKey p q) (h2 : SameKey q r) :
    SameKey p r :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

/-- `arm_server` writes only the row's `server_next`. -/
theorem arm_server_frame {S A : Usize} (p : Pending S A) (server : Usize) :
    Ok (lookup.arm_server p server) (fun p' => ∃ sn, p' = { p with server_next := sn }) := by
  intro p' h
  unfold lookup.arm_server at h
  split at h
  · rw [ok_eq_ok] at h; subst h; exact ⟨p.server_next, rfl⟩
  · split at h
    · ok_simp h
      obtain ⟨a, -, rfl⟩ := h
      exact ⟨a, rfl⟩
    · rw [ok_eq_ok] at h; subst h; exact ⟨p.server_next, rfl⟩

theorem record_same {S A : Usize} (p : Pending S A) (server : Usize) (attempt : Attempt)
    (delay : U64) (retry : U32) (all_in : Bool) :
    Ok (lookup.record p server attempt delay retry all_in) (SameKey p) := by
  intro p' h
  unfold lookup.record at h
  ok_simp h
  obtain ⟨p1, h1, a, i, -, a1, i1, -, p2, h2, b, -, i2, -, i3, -, hfin⟩ := h
  obtain ⟨sn, rfl⟩ := arm_server_frame _ _ _ hfin
  have hk1 := rotate_same p server retry all_in p1 h1
  have hk2 := count_send_same _ server p2 h2
  exact hk1.trans (SameKey.trans ⟨rfl, rfl, rfl⟩ (hk2.trans ⟨rfl, rfl, rfl⟩))

/-! ## The record of transmissions (RFC 1035 7.1) -/

theorem spec_ok {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

theorem u32_succ {x z : U32} (h : x + 1#u32 = ok z) : z.val = x.val + 1 := by
  have := UScalar.add_equiv x 1#u32
  rw [h] at this
  simp at this
  omega

theorem u32_pred {x z : U32} (h : x - 1#u32 = ok z) : z.val + 1 = x.val := by
  have := UScalar.sub_equiv x 1#u32
  rw [h] at this
  simp at this
  omega

theorem usize_succ {x z : Usize} (h : x + 1#usize = ok z) : z.val = x.val + 1 := by
  have := UScalar.add_equiv x 1#usize
  rw [h] at this
  simp at this
  omega

/-- `index_usize`, in bounds. -/
theorem arr_index {α : Type _} {n : Usize} (v : Array α n) (i : Usize) (x : α)
    (h : Array.index_usize v i = ok x) :
    ∃ hi : i.val < n.val, x = v.val[i.val]'(by rw [v.property]; exact hi) := by
  by_cases hs : i.val < n.val
  · have hl : i.val < v.val.length := by rw [v.property]; exact hs
    have hidx : Array.index_usize v i = ok (v.val[i.val]'hl) := by
      simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem hl]
    rw [hidx, ok_eq_ok] at h
    exact ⟨hs, h.symm⟩
  · have hl : ¬ i.val < v.val.length := by rw [v.property]; exact hs
    have hidx : Array.index_usize v i = fail .arrayOutOfBounds := by
      simp [Array.index_usize, Slice.index_usize,
        List.getElem?_eq_none (by omega : v.val.length ≤ i.val)]
    rw [hidx] at h
    exact absurd h fail_not_ok

/-- `update`, in bounds. -/
theorem arr_update {α : Type _} {n : Usize} (v : Array α n) (i : Usize) (x : α) (v' : Array α n)
    (hi : i.val < n.val) (h : Array.update v i x = ok v') : v'.val = v.val.set i.val x := by
  obtain ⟨w, hw, hwv⟩ := spec_ok (Array.update_spec v i x (by simpa [v.property] using hi))
  rw [hw, ok_eq_ok] at h
  subst h hwv
  simp [Array.set_val_eq]

theorem take_set_succ {α : Type _} (l : List α) (n : Nat) (x : α) (h : n < l.length) :
    (l.set n x).take (n + 1) = l.take n ++ [x] := by
  rw [List.take_add_one, List.getElem?_set_self h, List.take_set, List.set_eq_of_length_le (by simp)]
  rfl

theorem sendsIn_snoc (es : List Sent) (e : Sent) (j : Nat) (tcp : Bool) :
    sendsIn (es ++ [e]) j tcp =
      sendsIn es j tcp + (if e.server.val = j ∧ e.tcp = tcp then 1 else 0) := by
  unfold sendsIn
  rw [List.filter_append, List.length_append]
  by_cases hc : e.server.val = j ∧ e.tcp = tcp
  · obtain ⟨h1, h2⟩ := hc
    simp [h1, h2]
  · simp only [hc, ↓reduceIte]
    have : (e.server.val == j && e.tcp == tcp) = false := by
      simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
      by_cases h1 : e.server.val = j
      · exact Or.inr (fun h2 => hc ⟨h1, h2⟩)
      · exact Or.inl h1
    simp [List.filter_cons, this]

theorem rotate_frame {S A : Usize} (p : Pending S A) (server : Usize) (retry : U32) (all_in : Bool) :
    Ok (lookup.rotate p server retry all_in) (fun p' => p'.sent = p.sent ∧
      p'.sent_count = p.sent_count ∧ p'.udp_sends = p.udp_sends ∧ p'.tcp_sends = p.tcp_sends ∧
      p'.remaining = p.remaining ∧ p'.tcp = p.tcp) := by
  intro p' h
  unfold lookup.rotate at h
  ok_simp h
  obtain ⟨p1, h1, h⟩ := h
  have hp1 : p1.sent = p.sent ∧ p1.sent_count = p.sent_count ∧ p1.udp_sends = p.udp_sends ∧
      p1.tcp_sends = p.tcp_sends ∧ p1.remaining = p.remaining ∧ p1.tcp = p.tcp := by
    split at h1 <;> (rw [ok_eq_ok] at h1; subst h1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
  obtain ⟨place, -, h⟩ := h
  split at h
  · ok_simp h
    obtain ⟨a, -, i, -, a1, -, i1, -, b, -, h⟩ := h
    split at h <;> (rw [ok_eq_ok] at h; subst h; exact hp1)
  · ok_simp h
    obtain ⟨b, -, h⟩ := h
    split at h <;> (rw [ok_eq_ok] at h; subst h; exact hp1)

/-- `count_send`: one more send to `server` on the row's transport. -/
theorem count_send_spec {S A : Usize} (p : Pending S A) (server : Usize) (hs : server.val < S.val)
    (p' : Pending S A) (h : lookup.count_send p server = ok p') :
    p'.sent = p.sent ∧ p'.sent_count = p.sent_count ∧ p'.remaining = p.remaining ∧
      p'.tcp = p.tcp ∧ ∀ j (hj : j < S.val),
        (p'.udp_sends.val[j]'(by rw [p'.udp_sends.property]; exact hj)).val =
          (p.udp_sends.val[j]'(by rw [p.udp_sends.property]; exact hj)).val +
            (if j = server.val ∧ p.tcp = false then 1 else 0) ∧
        (p'.tcp_sends.val[j]'(by rw [p'.tcp_sends.property]; exact hj)).val =
          (p.tcp_sends.val[j]'(by rw [p.tcp_sends.property]; exact hj)).val +
            (if j = server.val ∧ p.tcp = true then 1 else 0) := by
  unfold lookup.count_send at h
  have hsS : server < S := (UScalar.lt_equiv _ _).mpr hs
  simp only [hsS, ↓reduceIte] at h
  cases ht : p.tcp with
  | true =>
    rw [ht] at h
    simp only [↓reduceIte] at h
    ok_simp h
    obtain ⟨i, hi, i1, hi1, a, ha, rfl⟩ := h
    obtain ⟨_, hieq⟩ := arr_index _ _ _ hi
    have hv := u32_succ hi1
    rw [hieq] at hv
    have hav := arr_update _ _ _ _ hs ha
    refine ⟨rfl, rfl, rfl, rfl, fun j hj => ⟨by simp, ?_⟩⟩
    simp only [hav]
    by_cases hjs : j = server.val
    · subst hjs; simp [hv]
    · rw [List.getElem_set_ne (Ne.symm hjs)]; simp [hjs]
  | false =>
    rw [ht] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    ok_simp h
    obtain ⟨i, hi, i1, hi1, a, ha, rfl⟩ := h
    obtain ⟨_, hieq⟩ := arr_index _ _ _ hi
    have hv := u32_succ hi1
    rw [hieq] at hv
    have hav := arr_update _ _ _ _ hs ha
    refine ⟨rfl, rfl, rfl, rfl, fun j hj => ⟨?_, by simp⟩⟩
    simp only [hav]
    by_cases hjs : j = server.val
    · subst hjs; simp [hv]
    · rw [List.getElem_set_ne (Ne.symm hjs)]; simp [hjs]

/-- A server `is_next` picks has had fewer than `retry_limit` sends on the
row's transport (`lookup::eligible`). -/
theorem is_next_elig {S A : Usize} (p : Pending S A) (server : Usize) (retry : U32) (all_in : Bool)
    (h : lookup.is_next p server retry all_in = ok true) (hs : server.val < S.val) :
    (if p.tcp then (p.tcp_sends.val[server.val]'(by rw [p.tcp_sends.property]; exact hs)).val
      else (p.udp_sends.val[server.val]'(by rw [p.udp_sends.property]; exact hs)).val) <
      retry.val := by
  unfold lookup.is_next at h
  ok_simp h
  obtain ⟨b, hb, h⟩ := h
  cases b with
  | false => simp at h
  | true =>
    unfold lookup.eligible at hb
    ok_simp hb
    obtain ⟨b1, -, hb⟩ := hb
    cases b1 with
    | true => simp at hb
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hb
      ok_simp hb
      obtain ⟨i, hi, hb⟩ := hb
      have hlt : i < retry := by simpa using hb
      have hlt' : i.val < retry.val := (UScalar.lt_equiv _ _).mp hlt
      unfold lookup.sends at hi
      have hge : ¬ server >= S := by
        intro hg; have := (UScalar.le_equiv _ _).mp hg; omega
      simp only [hge, ↓reduceIte] at hi
      cases ht : p.tcp with
      | true =>
        rw [ht] at hi
        simp only [↓reduceIte] at hi
        obtain ⟨_, hieq⟩ := arr_index _ _ _ hi
        rw [hieq] at hlt'
        simpa using hlt'
      | false =>
        rw [ht] at hi
        simp only [Bool.false_eq_true, ↓reduceIte] at hi
        obtain ⟨_, hieq⟩ := arr_index _ _ _ hi
        rw [hieq] at hlt'
        simpa using hlt'

/-- RFC 1035 7.1: `record` of a send to an eligible server keeps the row's
`RowOk`: one more entry in its record, one less unit of work, and the
counter of that server and transport one higher and still within
`retry_limit`. -/
theorem record_rowOk {S A P X : Usize} {cfg : Config P X} (p : Pending S A) (server : Usize)
    (attempt : Attempt) (delay : U64) (retry : U32) (all_in : Bool) (hrow : RowOk cfg p)
    (hS : S.val ≤ 64) (hA : cfg.work_limit.val ≤ A.val) (hs : server.val < S.val)
    (helig : (if p.tcp then (p.tcp_sends.val[server.val]'(by rw [p.tcp_sends.property]; exact hs)).val
      else (p.udp_sends.val[server.val]'(by rw [p.udp_sends.property]; exact hs)).val) <
      cfg.retry_limit.val) :
    Ok (lookup.record p server attempt delay retry all_in) (RowOk cfg) := by
  intro p' h
  have hk := record_same p server attempt delay retry all_in p' h
  unfold lookup.record at h
  ok_simp h
  obtain ⟨p1, h1, a, i, -, a1, i1, hsent, p2, h2, b, -, i2, -, i3, hi3, hfin⟩ := h
  obtain ⟨sn, hfin⟩ := arm_server_frame _ _ _ hfin
  have e1 : p'.sent = p2.sent := by rw [hfin]
  have e2 : p'.sent_count = p2.sent_count := by rw [hfin]
  have e3 : p'.udp_sends = p2.udp_sends := by rw [hfin]
  have e4 : p'.tcp_sends = p2.tcp_sends := by rw [hfin]
  have e5 : p'.remaining = i3 := by rw [hfin]
  obtain ⟨hs1, hsc1, hu1, ht1, hr1, htcp1⟩ := rotate_frame p server retry all_in p1 h1
  obtain ⟨hs2, hsc2, hr2, htcp2, hcnt2⟩ := count_send_spec _ server hs p2 h2
  simp only at hs2 hsc2 hr2 htcp2 hcnt2
  obtain ⟨hcur, hnm, hqt, hud, hw, hj⟩ := hrow
  have hrem : i3.val + 1 = p.remaining.val := by rw [u32_pred hi3, hr2, hr1]
  have hlt : p1.sent_count.val < A.val := by rw [hsc1]; omega
  have hltA : p1.sent_count < A := (UScalar.lt_equiv _ _).mpr hlt
  simp only [hltA, ↓reduceIte] at hsent
  ok_simp hsent
  obtain ⟨i4, hcast, a2, hupd, i5, hadd, hsent⟩ := hsent
  simp only [Prod.mk.injEq] at hsent
  obtain ⟨rfl, rfl⟩ := hsent
  have hcast' : i4.val = server.val := by
    simp only [lift, ok_eq_ok] at hcast
    subst hcast
    simp only [UScalar.cast_val_eq]
    apply Nat.mod_eq_of_lt
    show server.val < 2 ^ 8
    omega
  have hlen : p1.sent_count.val < p1.sent.val.length := by rw [p1.sent.property]; exact hlt
  have hav := arr_update _ _ _ _ hlt hupd
  have hsc := usize_succ hadd
  have hrec : recordOf p' = recordOf p ++ [({ server := i4, tcp := p.tcp } : Sent)] := by
    unfold recordOf
    rw [e1, e2, hs2, hsc2, hav, hsc, ← htcp1, take_set_succ _ _ _ hlen, hs1, hsc1]
  obtain ⟨hq, hc, hu⟩ := hk
  refine ⟨by rw [hc, hq, hcur], by rw [hq]; exact hnm, by rw [hq]; exact hqt, by rw [hu]; exact hud,
    ?_, fun j => ?_⟩
  · rw [e2, e5, hsc2, hsc, hsc1]
    omega
  · rw [hrec, sendsIn_snoc, sendsIn_snoc]
    simp only [hcast']
    have hjj := hj j
    refine ⟨⟨?_, ?_⟩, fun hjS => ?_⟩
    · by_cases hc1 : server.val = j ∧ p.tcp = false
      · obtain ⟨rfl, htf⟩ := hc1
        have := ((hj server.val).2 hs).1
        simp only [htf, Bool.false_eq_true, ↓reduceIte] at helig
        simp only [htf, and_self, ↓reduceIte]
        omega
      · simp only [hc1, ↓reduceIte]; exact hjj.1.1
    · by_cases hc1 : server.val = j ∧ p.tcp = true
      · obtain ⟨rfl, htf⟩ := hc1
        have := ((hj server.val).2 hs).2
        simp only [htf, ↓reduceIte] at helig
        simp only [htf, and_self, ↓reduceIte]
        omega
      · simp only [hc1, ↓reduceIte]; exact hjj.1.2
    · obtain ⟨c1, c2⟩ := hjj.2 hjS
      obtain ⟨d1, d2⟩ := hcnt2 j hjS
      simp only [e3, e4, d1, d2, hu1, ht1, htcp1, c1, c2]
      refine ⟨?_, ?_⟩
      · by_cases hjs : j = server.val
        · subst hjs; simp
        · have : ¬ server.val = j := fun h => hjs h.symm
          simp [hjs, this]
      · by_cases hjs : j = server.val
        · subst hjs; simp
        · have : ¬ server.val = j := fun h => hjs h.symm
          simp [hjs, this]

/-! ## Finishing a lookup -/

theorem clear_queries_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (slot : Usize) (h : Inv cfg d s) :
    Ok (tick.Dns.clear_queries s slot) (Inv cfg d) := by
  intro s' h'
  unfold tick.Dns.clear_queries at h'
  ok_simp h'
  obtain ⟨p, -, h'⟩ := h'
  split at h'
  · ok_simp h'
    obtain ⟨q, hq, rfl⟩ := h'
    exact h.output rfl (drop_where_good _ _ _ h.queue q hq) rfl rfl
  · rw [ok_eq_ok] at h'; subst h'; exact h

theorem remove_at_rows {T : Type} {N : Usize} (inst : core.marker.Copy T) (s : slots.Slots T N)
    (at_ : Usize) : Ok (slots.Slots.remove_at inst s at_) (fun s' => s'.rows = s.rows) := by
  intro s' h
  unfold slots.Slots.remove_at at h
  split at h
  · rw [ok_eq_ok] at h; subst h; rfl
  · split at h
    · rw [ok_eq_ok] at h; subst h; rfl
    · ok_simp h
      obtain ⟨_, -, _, -, _, -, _, -, _, -, rfl⟩ := h
      rfl

theorem finish_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (at_ : Usize) (why : Failure) (h : Inv cfg d s)
    (hwhy : why ≠ .NoData ∧ why ≠ .NameError) :
    Ok (tick.Dns.finish s at_ why) (Inv cfg d) := by
  intro s' h'
  unfold tick.Dns.finish at h'
  ok_simp h'
  obtain ⟨slot, -, h'⟩ := h'
  split at h'
  · ok_simp h'
    obtain ⟨p, -, i, -, i1, -, credits, -, sl, hsl, i2, -, q, hq, h'⟩ := h'
    have hrows := remove_at_rows _ s.lookups at_ sl hsl
    refine enqueue_inv _ (Queued.Failed p.request.handle why) ?_ hwhy s' h'
    exact h.output rfl (drop_where_good _ _ _ h.queue q hq) hrows rfl
  · rw [ok_eq_ok] at h'; subst h'; exact h

theorem timeout_ok : Failure.Timeout ≠ .NoData ∧ Failure.Timeout ≠ .NameError := by
  constructor <;> intro h <;> cases h
theorem exhausted_ok : Failure.Exhausted ≠ .NoData ∧ Failure.Exhausted ≠ .NameError := by
  constructor <;> intro h <;> cases h
theorem no_servers_ok : Failure.NoServers ≠ .NoData ∧ Failure.NoServers ≠ .NameError := by
  constructor <;> intro h <;> cases h
theorem truncated_ok : Failure.Truncated ≠ .NoData ∧ Failure.Truncated ≠ .NameError := by
  constructor <;> intro h <;> cases h
theorem edns_unavailable_ok :
    Failure.EdnsUnavailable ≠ .NoData ∧ Failure.EdnsUnavailable ≠ .NameError := by
  constructor <;> intro h <;> cases h

theorem expire_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (at_ : Usize) (h : Inv cfg d s) :
    Ok (tick.Dns.expire s at_) (fun r => Inv cfg d r.2) := by
  intro r h'
  unfold tick.Dns.expire at h'
  ok_simp h'
  obtain ⟨slot, -, h'⟩ := h'
  split at h'
  · rw [ok_eq_ok] at h'; subst h'; exact h
  · ok_simp h'
    obtain ⟨p, -, h'⟩ := h'
    split at h'
    · ok_simp h'
      obtain ⟨s1, h1, rfl⟩ := h'
      exact finish_inv s at_ _ h timeout_ok s1 h1
    · split at h'
      · ok_simp h'
        obtain ⟨s1, h1, rfl⟩ := h'
        exact finish_inv s at_ _ h exhausted_ok s1 h1
      · rw [ok_eq_ok] at h'; subst h'; exact h

/-- The fields of a state, as the tick loops return them. -/
def loopFields {L S A C Q P X : Usize} (s : Dns L S A C Q P X) :=
  (s.now, s.connection_count, s.opening_count, s.client_credits, s.draw, s.server_idle,
    s.output, s.config, s.lookups.rows, s.lookups.order, s.lookups.count, s.rtts,
    s.connections, s.opening)

theorem advance_loop_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)} :
    ∀ (s : Dns L S A C Q P X) (at_ : Usize),
      Ok (tick.Dns.advance_loop s at_)
        (fun r => Inv cfg d s → ∃ s', Inv cfg d s' ∧ r = loopFields s') := by
  apply tick.Dns.advance_loop.fixpoint_induct
    (motive := fun f => ∀ s at_, Ok (f s at_)
      (fun r => Inv cfg d s → ∃ s', Inv cfg d s' ∧ r = loopFields s'))
  · exact Ok.admissible2 (fun s _ r => Inv cfg d s → ∃ s', Inv cfg d s' ∧ r = loopFields s')
  · intro f ih s at_ r h hs
    dsimp only at h
    split at h
    · ok_simp h
      obtain ⟨b, s1, h1, h⟩ := h
      have hs1 := expire_inv s at_ hs _ h1
      split at h
      · exact ih s1 at_ r h hs1
      · ok_simp h
        obtain ⟨at1, -, h⟩ := h
        exact ih s1 at1 r h hs1
    · rw [ok_eq_ok] at h; subst h; exact ⟨s, hs, rfl⟩

theorem advance_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (elapsed : U64) (h : Inv cfg d s) :
    Ok (tick.Dns.advance s elapsed) (Inv cfg d) := by
  intro s' h'
  unfold tick.Dns.advance at h'
  ok_simp h'
  obtain ⟨i, -, i1, i2, i3, i4, o, o1, q, c, a, a1, i5, s0, a2, a3, hl, i6, a4, -, rfl⟩ := h'
  obtain ⟨s2, hs2, he⟩ := advance_loop_inv _ 0#usize _ hl (h.same rfl rfl rfl rfl)
  simp only [loopFields, Prod.mk.injEq] at he
  obtain ⟨-, -, -, -, rfl, -, rfl, rfl, rfl, -, -, -, -, -⟩ := he
  exact hs2.same rfl rfl rfl rfl

/-! ## Sending a query -/

/-- The fields of a state, as the loops that keep the lookup table whole
return them. -/
def loopFields' {L S A C Q P X : Usize} (s : Dns L S A C Q P X) :=
  (s.now, s.connection_count, s.opening_count, s.client_credits, s.draw, s.server_idle,
    s.output, s.config, s.lookups, s.rtts, s.connections, s.opening)

theorem touch_loop_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (key : U64) :
    ∀ (s : Dns L S A C Q P X) (at_ : Usize),
      Ok (tick.Dns.touch_loop s key at_)
        (fun r => Inv cfg d s → ∃ s', Inv cfg d s' ∧ r = loopFields' s') := by
  apply tick.Dns.touch_loop.fixpoint_induct key
    (motive := fun f => ∀ s at_, Ok (f s at_)
      (fun r => Inv cfg d s → ∃ s', Inv cfg d s' ∧ r = loopFields' s'))
  · exact Ok.admissible2 (fun s _ r => Inv cfg d s → ∃ s', Inv cfg d s' ∧ r = loopFields' s')
  · intro f ih s at_ r h hs
    dsimp only at h
    split at h
    · split at h
      · ok_simp h
        obtain ⟨c, -, h⟩ := h
        split at h
        · ok_simp h
          obtain ⟨c1, back, -, at1, -, h⟩ := h
          exact ih _ at1 r h (hs.same rfl rfl rfl rfl)
        · ok_simp h
          obtain ⟨at1, -, h⟩ := h
          exact ih _ at1 r h hs
      · ok_simp h
        obtain ⟨at1, -, h⟩ := h
        exact ih _ at1 r h hs
    · rw [ok_eq_ok] at h; subst h; exact ⟨s, hs, rfl⟩

theorem touch_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (route : Route) (h : Inv cfg d s) :
    Ok (tick.Dns.touch s route) (Inv cfg d) := by
  intro s' h'
  unfold tick.Dns.touch at h'
  split at h'
  · rw [ok_eq_ok] at h'; subst h'; exact h
  · ok_simp h'
    obtain ⟨i, i1, i2, i3, o, o1, q, c, sl, s1, a, a1, hl, rfl⟩ := h'
    obtain ⟨s2, hs2, he⟩ := touch_loop_inv _ s 0#usize _ hl h
    simp only [loopFields', Prod.mk.injEq] at he
    obtain ⟨-, -, -, -, rfl, -, rfl, rfl, rfl, -, -, -⟩ := he
    exact hs2.same rfl rfl rfl rfl

/-- The root name's octets are a valid domain name's. -/
theorem nameOk_root : NameOk names.Name.ROOT :=
  ⟨[], DnsQueryWire.root_valid, DnsResolverRun.root_nameOf _ _⟩

/-- The question a row's query asks: its request's, with a valid name and no
zone-transfer QTYPE. -/
theorem question_ok {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (slot : U16) (h : Inv cfg d s) :
    Ok (Dns.question s slot) (fun q => NameOk q.name ∧ q.qtype.val ≠ 252) := by
  intro q h'
  unfold Dns.question at h'
  ok_simp h'
  obtain ⟨at_, -, h'⟩ := h'
  split at h'
  · rw [ok_eq_ok] at h'; subst h'; exact ⟨nameOk_root, by decide⟩
  · ok_simp h'
    obtain ⟨row, hrow, rfl⟩ := h'
    obtain ⟨hs, rfl⟩ := rows_index _ _ _ hrow
    obtain ⟨h1, h2, h3, -⟩ := rowsOk_get h.rows at_ hs
    exact ⟨by simp only; rw [h1]; exact h2, h3⟩

theorem send_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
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
  unfold tick.Dns.send at h'
  split at h'
  · ok_simp h'
    obtain ⟨p, hp, opt, hopt, p1, back, hmut, p2, hrec, i, -, s1, htouch, i1, -, question, hq,
      nm, hnm, p3, -, h'⟩ := h'
    obtain ⟨hs, rfl⟩ := rows_index _ _ _ hp
    obtain ⟨_, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
    have hrow := rowsOk_get h.rows slot hs
    obtain ⟨ai, hnx⟩ := hnext _ hp
    have helig := is_next_elig _ server _ ai hnx hsrv
    rw [h.config] at helig
    have hrow2 := record_rowOk _ server _ _ _ _ hrow h.dims.1 h.dims.2 hsrv helig p2 hrec
    have hinv0 : Inv cfg d ({ s with client_credits := i, lookups := { s.lookups with
        rows := s.lookups.rows.set slot p2 } } : Dns L S A C Q P X) :=
      h.row slot p2 hrow2 rfl rfl rfl rfl
    have hs1 := touch_inv _ route hinv0 s1 htouch
    have hs1' : Inv cfg d { s1 with draw := none } :=
      ⟨hs1.config, hs1.cfgOk, hs1.queue, hs1.rows, (fun _ h => by cases h), hs1.dims⟩
    obtain ⟨hqn, hqt⟩ := question_ok _ i1 hs1' question hq
    -- draft-vixie-dnsext-dns0x20: the query asks the question's name in the draw's case.
    have hnmok : NameOk nm := by
      obtain ⟨n, hv, hw⟩ := hqn
      exact DnsNameWithCase.with_case_valid _ nm draw.case hnm n hv hw
    refine enqueue_inv _ _ hs1' ?_ s' h'
    refine ⟨hnmok, hqt, ?_, hdraw, hudp⟩
    intro sz hsz
    split at hopt
    · rw [ok_eq_ok] at hopt; subst hopt
      simp only [Option.some.injEq] at hsz; subst hsz
      exact hrow.2.2.2.1
    · rw [ok_eq_ok] at hopt; subst hopt; cases hsz
  · rw [ok_eq_ok] at h'; subst h'; exact h

/-! ## The UDP route a query goes on -/

/-- A UDP route from source `j` of `sources` (one of the first `count`)
with port `port`. -/
def FromSources {P : Usize} (sources : Array Endpoint P) (count : Usize) (port : U16)
    (r : Route) : Prop :=
  ∃ j, ∃ hj : j < P.val, j < count.val ∧ ∃ remote,
    r = .Udp { sources.val[j]'(by rw [sources.property]; exact hj) with port } remote

/-- A UDP route from a configured source with port `port`. -/
def FromSource {P X : Usize} (c : Config P X) (port : U16) (r : Route) : Prop :=
  FromSources c.sources c.source_count port r

theorem udp_source_loop_src {L S A C Q P X : Usize} (i : U64) (i1 i2 : Usize) (i3 : U64)
    (o : Option Draw) (o1 : Option U64) (q : fictionet_core.queue.Queue Queued Q)
    (c : Config P X) (a : Array (Pending S A) L) (a1 : Array U16 L) (i4 : Usize)
    (s : slots.Slots Rtt 1024#usize) (a2 : Array Connection C) (a3 : Array Open C)
    (id port : U16) (remote : Endpoint) (wanted : Address) :
    ∀ source, Ok (tick.Dns.udp_source_loop i i1 i2 i3 o o1 q c a a1 i4 s a2 a3 id port remote
      wanted source) (fun r => ∀ route, r = some route → FromSource c port route) := by
  apply tick.Dns.udp_source_loop.fixpoint_induct i i1 i2 i3 o o1 q c a a1 i4 s a2 a3 id port
    remote wanted (motive := fun f => ∀ source, Ok (f source)
      (fun r => ∀ route, r = some route → FromSource c port route))
  · exact Ok.admissible1 (fun _ r => ∀ route, r = some route → FromSource c port route)
  · intro f ih source r h
    dsimp only at h
    split at h
    · split at h
      · ok_simp h
        obtain ⟨frm, hfrm, b, -, h⟩ := h
        obtain ⟨hs, rfl⟩ : ∃ hs : source.val < P.val,
            frm = c.sources.val[source.val]'(by rw [c.sources.property]; exact hs) := by
          by_cases hs : source.val < P.val
          · have hl : source.val < c.sources.val.length := by rw [c.sources.property]; exact hs
            have hidx : Array.index_usize c.sources source = ok (c.sources.val[source.val]'hl) := by
              simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem hl]
            rw [hidx, ok_eq_ok] at hfrm
            exact ⟨hs, hfrm.symm⟩
          · have hl : c.sources.val.length ≤ source.val := by rw [c.sources.property]; omega
            have hidx : Array.index_usize c.sources source = fail .arrayOutOfBounds := by
              simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_none hl]
            rw [hidx] at hfrm
            exact absurd hfrm fail_not_ok
        rename_i hsc _
        split at h
        · ok_simp h
          obtain ⟨b1, -, h⟩ := h
          split at h
          · rw [ok_eq_ok] at h; subst h
            intro route hr
            simp only [Option.some.injEq] at hr
            subst hr
            exact ⟨source.val, hs, by scalar_tac, remote, rfl⟩
          · ok_simp h
            obtain ⟨s1, -, h⟩ := h
            exact ih s1 r h
        · ok_simp h
          obtain ⟨s1, -, h⟩ := h
          exact ih s1 r h
      · ok_simp h
        obtain ⟨s1, -, h⟩ := h
        exact ih s1 r h
    · rw [ok_eq_ok] at h; subst h; intro route hr; cases hr

theorem udp_source_src {L S A C Q P X : Usize} (self : Dns L S A C Q P X) (slot server : Usize)
    (id port : U16) :
    Ok (tick.Dns.udp_source self slot server id port)
      (fun r => ∀ route, r = some route → FromSource self.config port route) := by
  intro r h
  unfold tick.Dns.udp_source at h
  split at h
  · rw [ok_eq_ok] at h; subst h; intro route hr; cases hr
  · ok_simp h
    obtain ⟨p, -, remote, -, wanted, -, h⟩ := h
    exact udp_source_loop_src _ _ _ _ _ _ _ _ _ _ _ _ _ _ id port remote wanted _ r h

theorem udp_route_loop_src {L S A C Q P X : Usize} (i : U64) (i1 i2 : Usize) (i3 : U64)
    (o : Option Draw) (o1 : Option U64) (q : fictionet_core.queue.Queue Queued Q)
    (i4 : U32) (i5 : U64) (i6 : U32) (i7 : U16) (i8 i9 retry : U32) (i10 i11 : U64)
    (a : Array Endpoint P) (i12 : Usize) (a1 : Array U16 X) (i13 : Usize) (a2 : Array Address P)
    (i14 : Usize) (a3 : Array (Pending S A) L) (a4 : Array U16 L) (i15 : Usize)
    (s : slots.Slots Rtt 1024#usize) (a5 : Array Connection C) (a6 : Array Open C) (slot : Usize)
    (all_in : Bool) (id port : U16) (retry1 : U32) (count : Usize) :
    ∀ server, Ok (tick.Dns.udp_route_loop i i1 i2 i3 o o1 q i4 i5 i6 i7 i8 i9 retry i10 i11 a i12
      a1 i13 a2 i14 a3 a4 i15 s a5 a6 slot all_in id port retry1 count server)
      (fun r => ∀ srv route, r = some (srv, route) →
        FromSources a i12 port route) := by
  apply tick.Dns.udp_route_loop.fixpoint_induct i i1 i2 i3 o o1 q i4 i5 i6 i7 i8 i9 retry i10 i11
    a i12 a1 i13 a2 i14 a3 a4 i15 s a5 a6 slot all_in id port retry1 count
    (motive := fun f => ∀ server, Ok (f server)
      (fun r => ∀ srv route, r = some (srv, route) →
        FromSources a i12 port route))
  · exact Ok.admissible1 (fun _ r => ∀ srv route, r = some (srv, route) →
        FromSources a i12 port route)
  · intro f ih server r h
    dsimp only at h
    split at h
    · ok_simp h
      obtain ⟨p, -, b, -, b1, -, h⟩ := h
      split at h
      · ok_simp h
        obtain ⟨o2, ho2, h⟩ := h
        split at h
        · ok_simp h
          obtain ⟨s1, -, h⟩ := h
          exact ih s1 r h
        · rename_i route0
          rw [ok_eq_ok] at h; subst h
          intro srv route hr
          simp only [Option.some.injEq, Prod.mk.injEq] at hr
          obtain ⟨-, rfl⟩ := hr
          exact udp_source_src _ slot server id port _ ho2 route0 rfl
      · ok_simp h
        obtain ⟨s1, -, h⟩ := h
        exact ih s1 r h
    · rw [ok_eq_ok] at h; subst h; intro srv route hr; cases hr

theorem udp_route_src {L S A C Q P X : Usize} (self : Dns L S A C Q P X) (slot : Usize)
    (all_in : Bool) (id port : U16) :
    Ok (tick.Dns.udp_route self slot all_in id port)
      (fun r => ∀ srv route, r = some (srv, route) → FromSource self.config port route) := by
  intro r h
  unfold tick.Dns.udp_route at h
  ok_simp h
  obtain ⟨b, -, h⟩ := h
  split at h
  · ok_simp h
    obtain ⟨b1, -, h⟩ := h
    split at h
    · rw [ok_eq_ok] at h; subst h; intro srv route hr; cases hr
    · ok_simp h
      obtain ⟨p, -, count, -, h⟩ := h
      exact udp_route_loop_src _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        0#usize r h
  · rw [ok_eq_ok] at h; subst h; intro srv route hr; cases hr

theorem udp_route_loop_next {L S A C Q P X : Usize} (i : U64) (i1 i2 : Usize) (i3 : U64)
    (o : Option Draw) (o1 : Option U64) (q : fictionet_core.queue.Queue Queued Q)
    (i4 : U32) (i5 : U64) (i6 : U32) (i7 : U16) (i8 i9 retry : U32) (i10 i11 : U64)
    (a : Array Endpoint P) (i12 : Usize) (a1 : Array U16 X) (i13 : Usize) (a2 : Array Address P)
    (i14 : Usize) (a3 : Array (Pending S A) L) (a4 : Array U16 L) (i15 : Usize)
    (s : slots.Slots Rtt 1024#usize) (a5 : Array Connection C) (a6 : Array Open C) (slot : Usize)
    (all_in : Bool) (id port : U16) (retry1 : U32) (count : Usize) :
    ∀ server, Ok (tick.Dns.udp_route_loop i i1 i2 i3 o o1 q i4 i5 i6 i7 i8 i9 retry i10 i11 a i12
      a1 i13 a2 i14 a3 a4 i15 s a5 a6 slot all_in id port retry1 count server)
      (fun r => ∀ srv route, r = some (srv, route) → srv.val < count.val ∧
        ∀ p, Array.index_usize a3 slot = ok p → lookup.is_next p srv retry1 all_in = ok true ∧
          lookup.ready p srv i = ok true) := by
  apply tick.Dns.udp_route_loop.fixpoint_induct i i1 i2 i3 o o1 q i4 i5 i6 i7 i8 i9 retry i10 i11
    a i12 a1 i13 a2 i14 a3 a4 i15 s a5 a6 slot all_in id port retry1 count
    (motive := fun f => ∀ server, Ok (f server)
      (fun r => ∀ srv route, r = some (srv, route) → srv.val < count.val ∧
        ∀ p, Array.index_usize a3 slot = ok p → lookup.is_next p srv retry1 all_in = ok true ∧
          lookup.ready p srv i = ok true))
  · exact Ok.admissible1 (fun _ r => ∀ srv route, r = some (srv, route) → srv.val < count.val ∧
        ∀ p, Array.index_usize a3 slot = ok p → lookup.is_next p srv retry1 all_in = ok true ∧
          lookup.ready p srv i = ok true)
  · intro f ih server r h
    dsimp only at h
    split at h
    · rename_i hlt
      ok_simp h
      obtain ⟨p, hp, b, hb, b1, hb1, h⟩ := h
      cases hbb : (b && b1) with
      | true =>
        simp only [hbb, ↓reduceIte] at h
        rw [Bool.and_eq_true] at hbb
        obtain ⟨rfl, rfl⟩ := hbb
        ok_simp h
        obtain ⟨o2, -, h⟩ := h
        split at h
        · ok_simp h
          obtain ⟨s1, -, h⟩ := h
          exact ih s1 r h
        · rw [ok_eq_ok] at h; subst h
          intro srv route hr
          simp only [Option.some.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, -⟩ := hr
          refine ⟨(UScalar.lt_equiv _ _).mp hlt, fun p' hp' => ?_⟩
          rw [hp, ok_eq_ok] at hp'
          subst hp'
          exact ⟨hb, hb1⟩
      | false =>
        simp only [hbb, Bool.false_eq_true, ↓reduceIte] at h
        ok_simp h
        obtain ⟨s1, -, h⟩ := h
        exact ih s1 r h
    · rw [ok_eq_ok] at h; subst h; intro srv route hr; cases hr

theorem server_count_le {S : Usize} (l : Lookup S) (c : Usize) (h : lookup.server_count l = ok c) :
    c.val ≤ S.val := by
  unfold lookup.server_count at h
  split at h <;> (rw [ok_eq_ok] at h; subst h; scalar_tac)

/-- `udp_route` picks a server of the table that `is_next`. -/
theorem udp_route_next {L S A C Q P X : Usize} (self : Dns L S A C Q P X) (slot : Usize)
    (all_in : Bool) (id port : U16) :
    Ok (tick.Dns.udp_route self slot all_in id port)
      (fun r => ∀ srv route, r = some (srv, route) → srv.val < S.val ∧
        ∀ p, Array.index_usize self.lookups.rows slot = ok p →
          lookup.is_next p srv self.config.retry_limit all_in = ok true ∧
          lookup.ready p srv self.now = ok true) := by
  intro r h
  unfold tick.Dns.udp_route at h
  ok_simp h
  obtain ⟨b, -, h⟩ := h
  split at h
  · ok_simp h
    obtain ⟨b1, -, h⟩ := h
    split at h
    · rw [ok_eq_ok] at h; subst h; intro srv route hr; cases hr
    · ok_simp h
      obtain ⟨p, -, count, hcount, h⟩ := h
      have hc := server_count_le _ _ hcount
      intro srv route hr
      obtain ⟨h1, h2⟩ := udp_route_loop_next _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        _ _ _ _ _ _ _ _ 0#usize r h srv route hr
      exact ⟨by omega, h2⟩
  · rw [ok_eq_ok] at h; subst h; intro srv route hr; cases hr

theorem tcp_route_loop_next {L S A C Q P X : Usize} (i : U64) (i1 i2 : Usize) (i3 : U64)
    (o : Option Draw) (o1 : Option U64) (q : fictionet_core.queue.Queue Queued Q)
    (i4 : U32) (i5 : U64) (i6 : U32) (i7 : U16) (i8 i9 retry : U32) (i10 i11 : U64)
    (a : Array Endpoint P) (i12 : Usize) (a1 : Array U16 X) (i13 : Usize) (a2 : Array Address P)
    (i14 : Usize) (a3 : Array (Pending S A) L) (a4 : Array U16 L) (i15 : Usize)
    (s : slots.Slots Rtt 1024#usize) (a5 : Array Connection C) (a6 : Array Open C) (slot : Usize)
    (all_in : Bool) (id : U16) (retry1 : U32) (count : Usize) :
    ∀ server, Ok (tick.Dns.tcp_route_loop i i1 i2 i3 o o1 q i4 i5 i6 i7 i8 i9 retry i10 i11 a i12
      a1 i13 a2 i14 a3 a4 i15 s a5 a6 slot all_in id retry1 count server)
      (fun r => ∀ srv key, r = some (srv, key) → srv.val < S.val ∧
        ∀ p, Array.index_usize a3 slot = ok p → lookup.is_next p srv retry1 all_in = ok true) := by
  apply tick.Dns.tcp_route_loop.fixpoint_induct i i1 i2 i3 o o1 q i4 i5 i6 i7 i8 i9 retry i10 i11
    a i12 a1 i13 a2 i14 a3 a4 i15 s a5 a6 slot all_in id retry1 count
    (motive := fun f => ∀ server, Ok (f server)
      (fun r => ∀ srv key, r = some (srv, key) → srv.val < S.val ∧
        ∀ p, Array.index_usize a3 slot = ok p → lookup.is_next p srv retry1 all_in = ok true))
  · exact Ok.admissible1 (fun _ r => ∀ srv key, r = some (srv, key) → srv.val < S.val ∧
        ∀ p, Array.index_usize a3 slot = ok p → lookup.is_next p srv retry1 all_in = ok true)
  · intro f ih server r h
    dsimp only at h
    split at h
    · split at h
      · rename_i hlt
        ok_simp h
        obtain ⟨p, hp, b, hb, h⟩ := h
        cases b with
        | true =>
          simp only [↓reduceIte] at h
          ok_simp h
          obtain ⟨e, -, o2, -, h⟩ := h
          split at h
          · ok_simp h
            obtain ⟨s1, -, h⟩ := h
            exact ih s1 r h
          · rw [ok_eq_ok] at h; subst h
            intro srv key hr
            simp only [Option.some.injEq, Prod.mk.injEq] at hr
            obtain ⟨rfl, -⟩ := hr
            refine ⟨(UScalar.lt_equiv _ _).mp hlt, fun p' hp' => ?_⟩
            rw [hp, ok_eq_ok] at hp'
            subst hp'
            exact hb
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          ok_simp h
          obtain ⟨s1, -, h⟩ := h
          exact ih s1 r h
      · ok_simp h
        obtain ⟨s1, -, h⟩ := h
        exact ih s1 r h
    · rw [ok_eq_ok] at h; subst h; intro srv key hr; cases hr

/-- `tcp_route` picks a server of the table that `is_next`. -/
theorem tcp_route_next {L S A C Q P X : Usize} (self : Dns L S A C Q P X) (slot : Usize)
    (all_in : Bool) (id : U16) :
    Ok (tick.Dns.tcp_route self slot all_in id)
      (fun r => ∀ srv key, r = some (srv, key) → srv.val < S.val ∧
        ∀ p, Array.index_usize self.lookups.rows slot = ok p →
          lookup.is_next p srv self.config.retry_limit all_in = ok true) := by
  intro r h
  unfold tick.Dns.tcp_route at h
  ok_simp h
  obtain ⟨p, -, count, -, h⟩ := h
  exact tcp_route_loop_next _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    0#usize r h

/-- What `udp_route` chose meets `send_inv`'s UDP premises. -/
theorem udp_route_ok {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (slot : Usize) (hslot : slot.val < L.val) (all_in : Bool)
    (id port : U16) (h : Inv cfg d s) (hd : (id, port) ∈ d) (srv : Usize) (route : Route)
    (hr : tick.Dns.udp_route s slot all_in id port = ok (some (srv, route))) :
    (∃ port, (id, port) ∈ d ∧ ∀ loc rem, route = .Udp loc rem → loc.port = port) ∧
    (∀ loc rem, route = .Udp loc rem →
      Dns.QueryPortRange (portFin loc.port) ∧ portFin loc.port ∉ excludedOf cfg ∧
        Dns.Endpoint.SameFamily (epOf loc) (epOf rem) ∧ (epOf loc).addr ∈ unicastOf cfg) := by
  have hx : s.config.excluded_count.val ≤ X.val := h.config ▸ h.cfgOk.excluded
  obtain ⟨hrange, hnex, loc0, rem0, hroute, hport, hfam, -⟩ :=
    DnsEngineRetry.udp_route_rfc s slot all_in id port srv route hslot hx hr
  obtain ⟨j, hj, hjc, remote, hsrc⟩ := udp_route_src s slot all_in id port _ hr srv route rfl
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
      obtain ⟨rfl, -⟩ := hsrc
      subst hcfg
      exact h.cfgOk.own j hj hjc

theorem service_udp_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (at_ slot : Usize) (all_in : Bool) (h : Inv cfg d s) :
    Ok (tick.Dns.service_udp s at_ slot all_in) (fun r => Inv cfg d r.2) := by
  intro r h'
  unfold tick.Dns.service_udp at h'
  ok_simp h'
  obtain ⟨p, hp, o, -, h'⟩ := h'
  obtain ⟨hs, rfl⟩ := rows_index _ _ _ hp
  split at h'
  · ok_simp h'
    obtain ⟨s1, hs1, rfl⟩ := h'
    exact finish_inv s at_ _ h exhausted_ok s1 hs1
  split at h'
  · -- RFC 1035 7.2: no next server's wait has passed; the lookup waits.
    ok_simp h'
    obtain ⟨p1, back, hmut, rfl⟩ := h'
    obtain ⟨_, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
    refine h.row slot _ ?_ rfl rfl rfl rfl
    exact rowOk_of_same (rowsOk_get h.rows slot hs) ⟨rfl, rfl, rfl⟩
      (SameCount.refl' rfl rfl rfl rfl rfl)
  · split at h'
    · rw [ok_eq_ok] at h'; subst h'; exact h
    · rename_i dr hdraw
      ok_simp h'
      obtain ⟨o, ho, h'⟩ := h'
      split at h'
      · rw [ok_eq_ok] at h'; subst h'
        exact ⟨h.config, h.cfgOk, h.queue, h.rows, (fun _ h => by cases h), h.dims⟩
      · rename_i pr2
        obtain ⟨srv, route⟩ := pr2
        ok_simp h'
        obtain ⟨delay, -, s1, hs1, rfl⟩ := h'
        obtain ⟨hdr, hudp⟩ := udp_route_ok s slot hs all_in dr.id dr.port h (h.draw dr hdraw) srv
          route ho
        obtain ⟨hsrv, hnx⟩ := udp_route_next s slot all_in dr.id dr.port _ ho srv route rfl
        replace hnx := fun p hp => (hnx p hp).1
        exact send_inv s slot srv route dr delay all_in h hsrv (fun p hp => ⟨all_in, hnx p hp⟩)
          hdr hudp s1 hs1

theorem start_open_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (slot : Usize) (loc remote : Endpoint) (h : Inv cfg d s) :
    Ok (tick.Dns.start_open s slot loc remote) (Inv cfg d) := by
  intro s' h'
  unfold tick.Dns.start_open at h'
  ok_simp h'
  obtain ⟨i, c, a, hica, p, hp, i1, hi1, p1, back, hmut, i2, -, h'⟩ := h'
  have hc : c = s.config := by
    split at hica
    · ok_simp hica
      obtain ⟨_, -, _, -, _, -, hh⟩ := hica
      simp only [Prod.mk.injEq] at hh
      exact hh.2.1.symm
    · simp only [ok_eq_ok, Prod.mk.injEq] at hica
      exact hica.2.1.symm
  subst hc
  obtain ⟨hs, rfl⟩ := rows_index _ _ _ hp
  obtain ⟨_, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
  have hrow := rowsOk_get h.rows slot hs
  refine enqueue_inv _ (Queued.Connect loc remote) ?_ trivial s' h'
  refine h.row slot _ ?_ rfl rfl rfl rfl
  have hv := u32_pred hi1
  exact rowOk_of_same hrow ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, by simp only; omega⟩

theorem service_tcp_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (at_ slot : Usize) (all_in : Bool) (h : Inv cfg d s) :
    Ok (tick.Dns.service_tcp s at_ slot all_in) (fun r => Inv cfg d r.2) := by
  intro r h'
  unfold tick.Dns.service_tcp at h'
  ok_simp h'
  obtain ⟨b, -, h'⟩ := h'
  split at h'
  · split at h'
    · rw [ok_eq_ok] at h'; subst h'; exact h
    · rename_i dr hdraw
      ok_simp h'
      obtain ⟨o, ho, h'⟩ := h'
      split at h'
      · rw [ok_eq_ok] at h'; subst h'
        exact ⟨h.config, h.cfgOk, h.queue, h.rows, (fun _ h => by cases h), h.dims⟩
      · rename_i pr2
        obtain ⟨srv, key⟩ := pr2
        ok_simp h'
        obtain ⟨s1, hs1, rfl⟩ := h'
        obtain ⟨hsrv, hnx⟩ := tcp_route_next s slot all_in dr.id _ ho srv key rfl
        refine send_inv s slot srv (Route.Tcp key) dr _ all_in h hsrv
          (fun p hp => ⟨all_in, hnx p hp⟩)
          ⟨dr.port, h.draw dr hdraw, fun _ _ he => by cases he⟩ (fun _ _ he => by cases he) s1 hs1
  · ok_simp h'
    obtain ⟨p, -, choice, -, h'⟩ := h'
    split at h'
    · rw [ok_eq_ok] at h'; subst h'; exact h
    · ok_simp h'
      obtain ⟨s1, hs1, rfl⟩ := h'
      exact start_open_inv s slot _ _ h s1 hs1
    · ok_simp h'
      obtain ⟨s1, hs1, rfl⟩ := h'
      exact finish_inv s at_ _ h exhausted_ok s1 hs1

theorem service_one_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (at_ : Usize) (h : Inv cfg d s) :
    Ok (tick.Dns.service_one s at_) (fun r => Inv cfg d r.2) := by
  intro r h'
  unfold tick.Dns.service_one at h'
  ok_simp h'
  obtain ⟨slot, -, h'⟩ := h'
  split at h'
  · rw [ok_eq_ok] at h'; subst h'; exact h
  · ok_simp h'
    obtain ⟨p, -, h'⟩ := h'
    split at h'
    · rw [ok_eq_ok] at h'; subst h'; exact h
    · ok_simp h'
      obtain ⟨b, -, h'⟩ := h'
      split at h'
      · ok_simp h'
        obtain ⟨all_in, -, first, -, i, -, h'⟩ := h'
        split at h'
        · ok_simp h'
          obtain ⟨s1, hs1, rfl⟩ := h'
          exact finish_inv s at_ _ h no_servers_ok s1 hs1
        · split at h'
          · exact service_tcp_inv s at_ slot all_in h r h'
          · exact service_udp_inv s at_ slot all_in h r h'
      · rw [ok_eq_ok] at h'; subst h'; exact h

theorem service_loop_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)} :
    ∀ (s : Dns L S A C Q P X) (at_ : Usize),
      Ok (tick.Dns.service_loop s at_)
        (fun r => Inv cfg d s → ∃ s', Inv cfg d s' ∧ r = loopFields s') := by
  apply tick.Dns.service_loop.fixpoint_induct
    (motive := fun f => ∀ s at_, Ok (f s at_)
      (fun r => Inv cfg d s → ∃ s', Inv cfg d s' ∧ r = loopFields s'))
  · exact Ok.admissible2 (fun s _ r => Inv cfg d s → ∃ s', Inv cfg d s' ∧ r = loopFields s')
  · intro f ih s at_ r h hs
    dsimp only at h
    split at h
    · ok_simp h
      obtain ⟨b, s1, h1, h⟩ := h
      have hs1 := service_one_inv s at_ hs _ h1
      split at h
      · exact ih s1 at_ r h hs1
      · ok_simp h
        obtain ⟨at1, -, h⟩ := h
        exact ih s1 at1 r h hs1
    · rw [ok_eq_ok] at h; subst h; exact ⟨s, hs, rfl⟩

theorem service_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (h : Inv cfg d s) :
    Ok (tick.Dns.service s) (Inv cfg d) := by
  intro s' h'
  unfold tick.Dns.service at h'
  ok_simp h'
  obtain ⟨i, i1, i2, i3, o, o1, q, c, a, a1, i4, s0, a2, a3, hl, rfl⟩ := h'
  obtain ⟨s2, hs2, he⟩ := service_loop_inv s 0#usize _ hl h
  simp only [loopFields, Prod.mk.injEq] at he
  obtain ⟨-, -, -, -, rfl, -, rfl, rfl, rfl, -, -, -, -, -⟩ := he
  exact hs2.same rfl rfl rfl rfl

/-! ## Closing idle connections -/

theorem outstanding_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (key : U64) (h : Inv cfg d s) :
    Ok (wake.Dns.outstanding s key) (fun r => Inv cfg d r.2) := by
  intro r h'
  unfold wake.Dns.outstanding at h'
  ok_simp h'
  obtain ⟨b, -, h'⟩ := h'
  split at h'
  · rw [ok_eq_ok] at h'; subst h'; exact h
  · ok_simp h'
    obtain ⟨b1, q, hq, rfl⟩ := h'
    exact h.output rfl (queue_any_good _ _ _ h.queue _ hq) rfl rfl

theorem close_if_idle_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (at_ : Usize) (h : Inv cfg d s) :
    Ok (tick.Dns.close_if_idle s at_) (fun r => Inv cfg d r.2) := by
  intro r h'
  unfold tick.Dns.close_if_idle at h'
  split at h'
  · rw [ok_eq_ok] at h'; subst h'; exact h
  · ok_simp h'
    obtain ⟨c, -, idle, -, h'⟩ := h'
    split at h'
    · rw [ok_eq_ok] at h'; subst h'; exact h
    · ok_simp h'
      obtain ⟨i, -, h'⟩ := h'
      split at h'
      · rw [ok_eq_ok] at h'; subst h'; exact h
      · ok_simp h'
        obtain ⟨b, s1, hs1, h'⟩ := h'
        have hi1 := outstanding_inv s _ h _ hs1
        split at h'
        · rw [ok_eq_ok] at h'; subst h'; exact hi1
        · ok_simp h'
          obtain ⟨b1, -, h'⟩ := h'
          split at h'
          · ok_simp h'
            obtain ⟨i1, a, -, s2, hs2, rfl⟩ := h'
            refine enqueue_inv _ (Queued.Close c.key) ?_ trivial s2 hs2
            exact hi1.same rfl rfl rfl rfl
          · rw [ok_eq_ok] at h'; subst h'; exact hi1

theorem close_idle_loop_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)} :
    ∀ (s : Dns L S A C Q P X) (at_ : Usize),
      Ok (tick.Dns.close_idle_loop s at_)
        (fun r => Inv cfg d s → ∃ s', Inv cfg d s' ∧ r = loopFields' s') := by
  apply tick.Dns.close_idle_loop.fixpoint_induct
    (motive := fun f => ∀ s at_, Ok (f s at_)
      (fun r => Inv cfg d s → ∃ s', Inv cfg d s' ∧ r = loopFields' s'))
  · exact Ok.admissible2 (fun s _ r => Inv cfg d s → ∃ s', Inv cfg d s' ∧ r = loopFields' s')
  · intro f ih s at_ r h hs
    dsimp only at h
    split at h
    · ok_simp h
      obtain ⟨b, s1, h1, h⟩ := h
      have hs1 := close_if_idle_inv s at_ hs _ h1
      split at h
      · exact ih s1 at_ r h hs1
      · ok_simp h
        obtain ⟨at1, -, h⟩ := h
        exact ih s1 at1 r h hs1
    · rw [ok_eq_ok] at h; subst h; exact ⟨s, hs, rfl⟩

theorem close_idle_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (h : Inv cfg d s) :
    Ok (tick.Dns.close_idle s) (Inv cfg d) := by
  intro s' h'
  unfold tick.Dns.close_idle at h'
  ok_simp h'
  obtain ⟨i, i1, i2, i3, o, o1, q, c, sl, s1, a, a1, hl, rfl⟩ := h'
  obtain ⟨s2, hs2, he⟩ := close_idle_loop_inv s 0#usize _ hl h
  simp only [loopFields', Prod.mk.injEq] at he
  obtain ⟨-, -, -, -, rfl, -, rfl, rfl, rfl, -, -, -⟩ := he
  exact hs2.same rfl rfl rfl rfl

/-- `Transition.tick` keeps the invariant. -/
theorem tick_inv {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (elapsed : U64) (h : Inv cfg d s) :
    Ok (tick.Dns.tick s elapsed) (Inv cfg d) := by
  intro s' h'
  unfold tick.Dns.tick at h'
  ok_simp h'
  obtain ⟨s1, h1, s2, h2, h3⟩ := h'
  exact close_idle_inv _ (service_inv _ (advance_inv _ _ h _ h1) _ h2) _ h3

end DnsResolverInv
