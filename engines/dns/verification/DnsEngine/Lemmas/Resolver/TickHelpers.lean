import DnsEngine.Inv.Resolver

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

variable {L S A C Q P X : Usize}

/-! ## Rows -/

theorem rotate_same (p : Pending S A) (server : Usize) (retry : U32) (all_in : Bool) :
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
    obtain ⟨a, _, i, _hr29⟩ := h; obtain ⟨_, a1, _, _hr30⟩ := _hr29; obtain ⟨i1, _, b, _hr31⟩ := _hr30
    obtain ⟨-, h⟩ := _hr31
    split at h <;> (rw [ok_eq_ok] at h; subst h; exact hp1)
  · ok_simp h
    obtain ⟨b, -, h⟩ := h
    split at h <;> (rw [ok_eq_ok] at h; subst h; exact hp1)

theorem count_send_same (p : Pending S A) (server : Usize) :
    Ok (lookup.count_send p server) (SameKey p) := by
  intro p' h
  unfold lookup.count_send at h
  split at h
  · split at h
    · ok_simp h
      obtain ⟨_, _, _, _hr28⟩ := h; obtain ⟨-, _, -, rfl⟩ := _hr28
      exact ⟨rfl, rfl, rfl⟩
    · ok_simp h
      obtain ⟨_, _, _, _hr27⟩ := h; obtain ⟨-, _, -, rfl⟩ := _hr27
      exact ⟨rfl, rfl, rfl⟩
  · rw [ok_eq_ok] at h; subst h; exact ⟨rfl, rfl, rfl⟩

theorem SameKey.trans {p q r : Pending S A} (h1 : SameKey p q) (h2 : SameKey q r) :
    SameKey p r :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

/-- `arm_server` writes only the row's `server_next`. -/
theorem arm_server_frame (p : Pending S A) (server : Usize) :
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

theorem record_same (p : Pending S A) (server : Usize) (attempt : Attempt)
    (delay : U64) (retry : U32) (all_in : Bool) :
    Ok (lookup.record p server attempt delay retry all_in) (SameKey p) := by
  intro p' h
  unfold lookup.record at h
  ok_simp h
  obtain ⟨p1, h1, a, _hr22⟩ := h; obtain ⟨i, _, a1, _hr23⟩ := _hr22; obtain ⟨i1, _, p2, _hr24⟩ := _hr23
  obtain ⟨h2, b, _, _hr25⟩ := _hr24; obtain ⟨i2, _, i3, _hr26⟩ := _hr25; obtain ⟨-, hfin⟩ := _hr26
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

theorem rotate_frame (p : Pending S A) (server : Usize) (retry : U32) (all_in : Bool) :
    Ok (lookup.rotate p server retry all_in) (fun p' => p'.sent = p.sent ∧
      p'.sent_count = p.sent_count ∧ p'.udp_sends = p.udp_sends ∧ p'.tcp_sends = p.tcp_sends ∧
      p'.remaining = p.remaining ∧ p'.tcp = p.tcp) := by
  intro p' h
  unfold lookup.rotate at h
  ok_simp h
  obtain ⟨p1, h1, h⟩ := h
  have hp1 : p1.sent = p.sent ∧ p1.sent_count = p.sent_count ∧ p1.udp_sends = p.udp_sends ∧
      p1.tcp_sends = p.tcp_sends ∧ p1.remaining = p.remaining ∧ p1.tcp = p.tcp := by
    split at h1 <;> (rw [ok_eq_ok] at h1; subst h1; exact ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩⟩)
  obtain ⟨place, -, h⟩ := h
  split at h
  · ok_simp h
    obtain ⟨a, _, i, _hr19⟩ := h; obtain ⟨_, a1, _, _hr20⟩ := _hr19; obtain ⟨i1, _, b, _hr21⟩ := _hr20
    obtain ⟨-, h⟩ := _hr21
    split at h <;> (rw [ok_eq_ok] at h; subst h; exact hp1)
  · ok_simp h
    obtain ⟨b, -, h⟩ := h
    split at h <;> (rw [ok_eq_ok] at h; subst h; exact hp1)

/-- `count_send`: one more send to `server` on the row's transport. -/
structure CountSendSpec (p p' : Pending S A) (server : Usize) : Prop where
  sent : p'.sent = p.sent
  sent_count : p'.sent_count = p.sent_count
  remaining : p'.remaining = p.remaining
  tcp : p'.tcp = p.tcp
  counts : ∀ j (hj : j < S.val),
    (p'.udp_sends.val[j]'(by rw [p'.udp_sends.property]; exact hj)).val =
      (p.udp_sends.val[j]'(by rw [p.udp_sends.property]; exact hj)).val +
        (if j = server.val ∧ p.tcp = false then 1 else 0) ∧
    (p'.tcp_sends.val[j]'(by rw [p'.tcp_sends.property]; exact hj)).val =
      (p.tcp_sends.val[j]'(by rw [p.tcp_sends.property]; exact hj)).val +
        (if j = server.val ∧ p.tcp = true then 1 else 0)

theorem count_send_spec (p : Pending S A) (server : Usize) (hs : server.val < S.val)
    (p' : Pending S A) (h : lookup.count_send p server = ok p') :
    CountSendSpec p p' server := by
  unfold lookup.count_send at h
  have hsS : server < S := (UScalar.lt_equiv _ _).mpr hs
  simp only [hsS, ↓reduceIte] at h
  cases ht : p.tcp with
  | true =>
    rw [ht] at h
    simp only [↓reduceIte] at h
    ok_simp h
    obtain ⟨i, hi, i1, _hr18⟩ := h; obtain ⟨hi1, a, ha, rfl⟩ := _hr18
    obtain ⟨_, hieq⟩ := arr_index _ _ _ hi
    have hv := u32_succ hi1
    rw [hieq] at hv
    have hav := arr_update _ _ _ _ hs ha
    refine {
      sent := rfl, sent_count := rfl, remaining := rfl, tcp := by simp [ht],
      counts := fun j hj => ⟨by simp [ht], ?_⟩ }
    simp only [hav]
    by_cases hjs : j = server.val
    · subst hjs; simp [hv, ht]
    · rw [List.getElem_set_ne (Ne.symm hjs)]; simp [hjs]
  | false =>
    rw [ht] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    ok_simp h
    obtain ⟨i, hi, i1, _hr17⟩ := h; obtain ⟨hi1, a, ha, rfl⟩ := _hr17
    obtain ⟨_, hieq⟩ := arr_index _ _ _ hi
    have hv := u32_succ hi1
    rw [hieq] at hv
    have hav := arr_update _ _ _ _ hs ha
    refine {
      sent := rfl, sent_count := rfl, remaining := rfl, tcp := by simp [ht],
      counts := fun j hj => ⟨?_, by simp [ht]⟩ }
    simp only [hav]
    by_cases hjs : j = server.val
    · subst hjs; simp [hv, ht]
    · rw [List.getElem_set_ne (Ne.symm hjs)]; simp [hjs]

/-- A server `is_next` picks has had fewer than `retry_limit` sends on the
row's transport (`lookup::eligible`). -/
theorem is_next_elig (p : Pending S A) (server : Usize) (retry : U32) (all_in : Bool)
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
theorem record_rowOk {cfg : Config P X} (p : Pending S A) (server : Usize)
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
  obtain ⟨p1, h1, a, _hr12⟩ := h; obtain ⟨i, _, a1, _hr13⟩ := _hr12
  obtain ⟨i1, hsent, p2, _hr14⟩ := _hr13; obtain ⟨h2, b, _, _hr15⟩ := _hr14
  obtain ⟨i2, _, i3, _hr16⟩ := _hr15; obtain ⟨hi3, hfin⟩ := _hr16
  obtain ⟨sn, hfin⟩ := arm_server_frame _ _ _ hfin
  have e1 : p'.sent = p2.sent := by rw [hfin]
  have e2 : p'.sent_count = p2.sent_count := by rw [hfin]
  have e3 : p'.udp_sends = p2.udp_sends := by rw [hfin]
  have e4 : p'.tcp_sends = p2.tcp_sends := by rw [hfin]
  have e5 : p'.remaining = i3 := by rw [hfin]
  obtain ⟨hs1, hsc1, hu1, _hr11⟩ := rotate_frame p server retry all_in p1 h1
  obtain ⟨ht1, hr1, htcp1⟩ := _hr11
  have _hcs := count_send_spec _ server hs p2 h2
  have hs2 := _hcs.sent; have hsc2 := _hcs.sent_count; have hr2 := _hcs.remaining
  have htcp2 := _hcs.tcp; have hcnt2 := _hcs.counts
  simp only at hs2 hsc2 hr2 htcp2 hcnt2
  have _hs10 := hrow; have hcur := _hs10.current; have hnm := _hs10.name_ok; have hqt := _hs10.not_axfr
  have hud := _hs10.udp_size_le; obtain ⟨hw, hj⟩ := _hs10.count_ok
  have hrem : i3.val + 1 = p.remaining.val := by rw [u32_pred hi3, hr2, hr1]
  have hlt : p1.sent_count.val < A.val := by rw [hsc1]; omega
  have hltA : p1.sent_count < A := (UScalar.lt_equiv _ _).mpr hlt
  simp only [hltA, ↓reduceIte] at hsent
  ok_simp hsent
  obtain ⟨i4, hcast, a2, _hr9⟩ := hsent; obtain ⟨hupd, i5, hadd, hsent⟩ := _hr9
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
  -- The row `record` writes: the code's own value, read by its fields.
  obtain ⟨x, hxv, hxs, hxt⟩ : ∃ x : Sent,
      a2.val = p1.sent.val.set p1.sent_count.val x ∧ x.server = i4 ∧ x.tcp = p1.tcp :=
    ⟨_, hav, rfl, rfl⟩
  rw [htcp1] at hxt
  have hrec : recordOf p' = recordOf p ++ [x] := by
    unfold recordOf
    rw [e1, e2, hs2, hsc2, hxv, hsc, take_set_succ _ _ _ hlen, hs1, hsc1]
  obtain ⟨hq, hc, hu⟩ := hk
  refine {
    current := (by rw [hc, hq, hcur]),
    name_ok := (by rw [hq]; exact hnm),
    not_axfr := (by rw [hq]; exact hqt),
    udp_size_le := (by rw [hu]; exact hud),
    count_ok := ⟨?_, fun j => ?_⟩ }
  · rw [e2, e5, hsc2, hsc, hsc1]
    omega
  · rw [hrec, sendsIn_snoc, sendsIn_snoc]
    simp only [hxs, hxt, hcast']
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

theorem clear_queries_inv {cfg : Config P X} {d : List (U16 × U16)}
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
      obtain ⟨_, _, _, _hr6⟩ := h; obtain ⟨_, _, _, _hr7⟩ := _hr6; obtain ⟨_, _, _, _hr8⟩ := _hr7
      obtain ⟨-, rfl⟩ := _hr8
      rfl

theorem finish_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (at_ : Usize) (why : Failure) (h : Inv cfg d s)
    (hwhy : why ≠ .NoData ∧ why ≠ .NameError) :
    Ok (tick.Dns.finish s at_ why) (Inv cfg d) := by
  intro s' h'
  unfold tick.Dns.finish at h'
  ok_simp h'
  obtain ⟨slot, -, h'⟩ := h'
  split at h'
  · ok_simp h'
    obtain ⟨p, _, i, _hr2⟩ := h'; obtain ⟨_, i1, _, _hr3⟩ := _hr2; obtain ⟨credits, _, sl, _hr4⟩ := _hr3
    obtain ⟨hsl, i2, _, _hr5⟩ := _hr4; obtain ⟨q, hq, h'⟩ := _hr5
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


theorem spend_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (slot : Usize) (h : Inv cfg d s) :
    Ok (retry.Dns.spend s slot) (Inv cfg d) := by
  intro s' h'
  unfold retry.Dns.spend at h'
  ok_simp h'
  obtain ⟨row, back, hmut, h'⟩ := h'
  obtain ⟨hsl, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
  have hrow := rowsOk_get h.rows slot hsl
  split at h'
  · ok_simp h'
    obtain ⟨i, hi, i1, _hr1⟩ := h'; obtain ⟨-, rfl⟩ := _hr1
    refine h.row slot _ ?_ rfl rfl rfl rfl
    have hv := u32_pred hi
    exact rowOk_of_same hrow ⟨rfl, rfl, rfl⟩ {
      sent := rfl,
      sent_count := rfl,
      udp_sends := rfl,
      tcp_sends := rfl,
      remaining_le := (by simp only; omega) }
  · rw [ok_eq_ok] at h'; subst h'
    exact h.row slot _ hrow rfl rfl rfl rfl


end DnsResolverInv
