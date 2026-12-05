import DnsEngine.Inv.Resolver
import DnsEngine.Effect.Lib.WithRow
import DnsEngine.Effect.Lookup.Rotate
import DnsEngine.Effect.Lookup.CountSend
import DnsEngine.Effect.Lookup.ArmServer
import DnsEngine.Effect.Lookup.Record
import DnsEngine.Effect.Lookup.IsNext
import DnsEngine.Effect.Tick.ClearQueries
import DnsEngine.Effect.Tick.Finish
import DnsEngine.Effect.Slots.RemoveAt
import DnsEngine.Effect.Retry.Spend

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
  have hr : SameKey p (DnsEffect.Lookup.restarted p all_in) := by
    unfold DnsEffect.Lookup.restarted; split <;> exact ⟨rfl, rfl, rfl⟩
  cases (DnsEffect.Lookup.rotate_effect p p' server retry all_in).mp h with
  | placed => exact hr
  | unplaced => split <;> exact hr

theorem count_send_same (p : Pending S A) (server : Usize) :
    Ok (lookup.count_send p server) (SameKey p) := by
  intro p' h
  cases (DnsEffect.Lookup.count_send_effect p p' server).mp h <;> exact ⟨rfl, rfl, rfl⟩

theorem SameKey.trans {p q r : Pending S A} (h1 : SameKey p q) (h2 : SameKey q r) :
    SameKey p r :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

/-- `arm_server` writes only the row's `server_next`. -/
theorem arm_server_frame (p : Pending S A) (server : Usize) :
    Ok (lookup.arm_server p server) (fun p' => ∃ sn, p' = { p with server_next := sn }) := by
  intro p' h
  rw [DnsEffect.Lookup.arm_server_eq, ok_eq_ok] at h
  subst h
  unfold DnsEffect.Lookup.armed
  split
  · exact ⟨p.server_next, rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · exact ⟨p.server_next, rfl⟩

theorem record_same (p : Pending S A) (server : Usize) (attempt : Attempt)
    (delay : U64) (retry : U32) (all_in : Bool) :
    Ok (lookup.record p server attempt delay retry all_in) (SameKey p) := by
  intro p' h
  match (DnsEffect.Lookup.record_effect p p' server attempt delay retry all_in).mp h with
  | .mk (rot := rot) (cnt := cnt) (arm := arm) .. =>
    obtain ⟨sn, rfl⟩ := arm_server_frame _ _ _ arm
    exact (rotate_same p server retry all_in _ rot).trans
      (SameKey.trans ⟨rfl, rfl, rfl⟩ ((count_send_same _ server _ cnt).trans ⟨rfl, rfl, rfl⟩))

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

/-- What `rotate` keeps of a row: its record of transmissions, its counts,
its work left and its transport. -/
structure RotateKeeps (p p' : Pending S A) : Prop where
  sent : p'.sent = p.sent
  sent_count : p'.sent_count = p.sent_count
  udp_sends : p'.udp_sends = p.udp_sends
  tcp_sends : p'.tcp_sends = p.tcp_sends
  remaining : p'.remaining = p.remaining
  tcp : p'.tcp = p.tcp

theorem rotate_keeps (p : Pending S A) (server : Usize) (retry : U32) (all_in : Bool) :
    Ok (lookup.rotate p server retry all_in) (RotateKeeps p) := by
  intro p' h
  have k : RotateKeeps p (DnsEffect.Lookup.restarted p all_in) := by
    unfold DnsEffect.Lookup.restarted
    split <;> exact {
      sent := rfl
      sent_count := rfl
      udp_sends := rfl
      tcp_sends := rfl
      remaining := rfl
      tcp := rfl }
  have k' : RotateKeeps p { DnsEffect.Lookup.restarted p all_in with round_count := 0#usize } := {
    sent := k.sent
    sent_count := k.sent_count
    udp_sends := k.udp_sends
    tcp_sends := k.tcp_sends
    remaining := k.remaining
    tcp := k.tcp }
  cases (DnsEffect.Lookup.rotate_effect p p' server retry all_in).mp h with
  | placed =>
    exact {
      sent := k.sent
      sent_count := k.sent_count
      udp_sends := k.udp_sends
      tcp_sends := k.tcp_sends
      remaining := k.remaining
      tcp := k.tcp }
  | unplaced =>
    split
    · exact k'
    · exact k

theorem rotate_frame (p : Pending S A) (server : Usize) (retry : U32) (all_in : Bool) :
    Ok (lookup.rotate p server retry all_in) (fun p' => p'.sent = p.sent ∧
      p'.sent_count = p.sent_count ∧ p'.udp_sends = p.udp_sends ∧ p'.tcp_sends = p.tcp_sends ∧
      p'.remaining = p.remaining ∧ p'.tcp = p.tcp) := by
  intro p' h
  have k := rotate_keeps p server retry all_in p' h
  simp only [k.sent, k.sent_count, k.udp_sends, k.tcp_sends, k.remaining, k.tcp, and_self]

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
  match (DnsEffect.Lookup.count_send_effect p p' server).mp h with
  | .outside (h := hout) => omega
  | .tcp (tcp := ht) (read := read) (inc := inc) .. =>
    obtain ⟨_, hieq⟩ := arr_index _ _ _ read
    have hv := u32_succ inc
    rw [hieq] at hv
    refine {
      sent := rfl, sent_count := rfl, remaining := rfl, tcp := rfl,
      counts := fun j hj => ⟨by simp [ht], ?_⟩ }
    simp only [Std.Array.set_val_eq]
    by_cases hjs : j = server.val
    · subst hjs; simp [hv, ht]
    · rw [List.getElem_set_ne (Ne.symm hjs)]; simp [hjs]
  | .udp (udp := ht) (read := read) (inc := inc) .. =>
    obtain ⟨_, hieq⟩ := arr_index _ _ _ read
    have hv := u32_succ inc
    rw [hieq] at hv
    refine {
      sent := rfl, sent_count := rfl, remaining := rfl, tcp := rfl,
      counts := fun j hj => ⟨?_, by simp [ht]⟩ }
    simp only [Std.Array.set_val_eq]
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
  rw [DnsEffect.Lookup.is_next_eq, ok_eq_ok] at h
  unfold DnsEffect.Lookup.isNextAt DnsEffect.Lookup.eligibleAt DnsEffect.Lookup.sendsAt at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨-, hlt⟩, -⟩ := h
  have hlt' := (UScalar.lt_equiv _ _).mp hlt
  cases ht : p.tcp with
  | true =>
    simp only [ht, ↓reduceIte, List.getD, List.getElem?_eq_getElem
      (show server.val < p.tcp_sends.val.length by rw [p.tcp_sends.property]; exact hs),
      Option.getD_some] at hlt' ⊢
    exact hlt'
  | false =>
    simp only [ht, Bool.false_eq_true, ↓reduceIte, List.getD, List.getElem?_eq_getElem
      (show server.val < p.udp_sends.val.length by rw [p.udp_sends.property]; exact hs),
      Option.getD_some] at hlt' ⊢
    exact hlt'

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
  match (DnsEffect.Lookup.record_effect p p' server attempt delay retry all_in).mp h with
  | .mk (p1 := p1) (p2 := p2) (atts := atts) (ac := ac) (sents := sents) (sc := sc) (n := n)
      (r := r) (rot := rot) (log := log) (cnt := cnt) (work := work) (arm := arm) .. =>
  obtain ⟨sn, hfin⟩ := arm_server_frame _ _ _ arm
  have e1 : p'.sent = p2.sent := by rw [hfin]
  have e2 : p'.sent_count = p2.sent_count := by rw [hfin]
  have e3 : p'.udp_sends = p2.udp_sends := by rw [hfin]
  have e4 : p'.tcp_sends = p2.tcp_sends := by rw [hfin]
  have e5 : p'.remaining = r := by rw [hfin]
  have k1 := rotate_keeps p server retry all_in p1 rot
  have hs1 := k1.sent; have hsc1 := k1.sent_count; have hu1 := k1.udp_sends
  have ht1 := k1.tcp_sends; have hr1 := k1.remaining; have htcp1 := k1.tcp
  have hcs := count_send_spec _ server hs p2 cnt
  have hs2 := hcs.sent; have hsc2 := hcs.sent_count; have hr2 := hcs.remaining
  have htcp2 := hcs.tcp; have hcnt2 := hcs.counts
  simp only at hs2 hsc2 hr2 htcp2 hcnt2
  have hcur := hrow.current; have hnm := hrow.name_ok; have hqt := hrow.not_axfr
  have hud := hrow.udp_size_le; obtain ⟨hw, hj⟩ := hrow.count_ok
  have hrem : r.val + 1 = p.remaining.val := by rw [u32_pred work, hr2, hr1]
  have hlt : p1.sent_count.val < A.val := by rw [hsc1]; omega
  cases log with
  | full hf => omega
  | room _ hinc =>
  have hcast' : (DnsEffect.Lookup.sentEntry server p1.tcp).server.val = server.val := by
    simp only [DnsEffect.Lookup.sentEntry, UScalar.cast_val_eq]
    apply Nat.mod_eq_of_lt
    show server.val < 2 ^ 8
    omega
  have hlen : p1.sent_count.val < p1.sent.val.length := by rw [p1.sent.property]; exact hlt
  have hsc := usize_succ hinc
  have hxt : (DnsEffect.Lookup.sentEntry server p1.tcp).tcp = p.tcp := htcp1
  have hrec : recordOf p' = recordOf p ++ [DnsEffect.Lookup.sentEntry server p1.tcp] := by
    unfold recordOf
    rw [e1, e2, hs2, hsc2, Std.Array.set_val_eq, hsc, take_set_succ _ _ _ hlen, hs1, hsc1]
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
    simp only [hxt, hcast']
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
  match (DnsEffect.Tick.clear_queries_effect s s' slot).mp h' with
  | .none .. => exact h
  | .dropped (drop := drop) .. => exact h.output rfl (drop_where_good _ _ _ h.queue _ drop) rfl rfl

theorem remove_at_rows {T : Type} {N : Usize} (inst : core.marker.Copy T) (s : slots.Slots T N)
    (at_ : Usize) : Ok (slots.Slots.remove_at inst s at_) (fun s' => s'.rows = s.rows) :=
  fun s' h => ((DnsEffect.Slots.remove_at_effect inst s s' at_).mp h).rows

theorem finish_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (at_ : Usize) (why : Failure) (h : Inv cfg d s)
    (hwhy : why ≠ .NoData ∧ why ≠ .NameError) :
    Ok (tick.Dns.finish s at_ why) (Inv cfg d) := by
  intro s' h'
  match (DnsEffect.Tick.finish_effect s s' at_ why).mp h' with
  | .outside .. => exact h
  | .failed (row := row) (lookups := lookups) (q := q) (remove := remove) (drop := drop)
      (enqueue := enqueue) .. =>
    refine enqueue_inv _ (Queued.Failed row.request.handle why) ?_ hwhy s' enqueue
    exact h.output rfl (drop_where_good _ _ _ h.queue q drop) (remove_at_rows _ s.lookups at_ lookups remove) rfl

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


/-- A row written back with its key and its count kept keeps the invariant. -/
theorem Inv.withRow {cfg : Config P X} {d : List (U16 × U16)}
    {s : Dns L S A C Q P X} (h : Inv cfg d s) {slot : Usize} {row row' : Pending S A}
    (read : Array.index_usize s.lookups.rows slot = ok row) (hk : SameKey row row')
    (hc : SameCount row row') : Inv cfg d (DnsEffect.Lib.withRow s slot row') := by
  obtain ⟨hsl, rfl⟩ := rows_index _ _ _ read
  exact h.row slot _ (rowOk_of_same (rowsOk_get h.rows slot hsl) hk hc) rfl rfl rfl rfl

theorem spend_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (slot : Usize) (h : Inv cfg d s) :
    Ok (retry.Dns.spend s slot) (Inv cfg d) := by
  intro s' h'
  match (DnsEffect.Retry.spend_effect s s' slot).mp h' with
  | .spent (row := row) (rem := rem) (read := read) (take := take) .. =>
    have hv := u32_pred take
    have hc : SameCount row { row with remaining := rem } := {
      sent := rfl
      sent_count := rfl
      udp_sends := rfl
      tcp_sends := rfl
      remaining_le := by simp only; omega }
    exact (h.withRow (row' := { row with remaining := rem }) read ⟨rfl, rfl, rfl⟩ hc).same
      rfl rfl rfl rfl
  | .idle .. => exact h

end DnsResolverInv
