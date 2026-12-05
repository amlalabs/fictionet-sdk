import DnsEngine.Lemmas.Resolver.TickHelpers
import DnsEngine.Effect.Dns.Pushed
import DnsEngine.Effect.Lookup.Unsend
import DnsEngine.Effect.Lib.DnsUnsend
import DnsEngine.Effect.Lib.QueuedTcpQueryOn
import DnsEngine.Effect.Lib.RouteIsTcp
import DnsEngine.Effect.Lib.DnsReleaseUnsent
import DnsEngine.Effect.Queue.Len

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResolverInv

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {L S A C Q P X : Usize}

/-! ## A TCP send that never went out (`release_unsent`) -/

theorem usize_pred {x z : Usize} (h : x - 1#usize = ok z) : z.val + 1 = x.val := by
  have := UScalar.sub_equiv x 1#usize
  rw [h] at this
  simp at this
  omega

theorem sendsIn_eraseIdx (l : List Sent) (f : Nat) (hf : f < l.length) (j : Nat) (tcp : Bool) :
    sendsIn (l.eraseIdx f) j tcp + (if l[f].server.val = j ∧ l[f].tcp = tcp then 1 else 0) =
      sendsIn l j tcp := by
  have hl : l = l.take f ++ l[f] :: l.drop (f + 1) := by
    conv => lhs; rw [← List.take_append_drop f l]
    rw [List.drop_eq_getElem_cons hf]
  rw [List.eraseIdx_eq_take_drop_succ]
  conv => rhs; rw [hl]
  unfold sendsIn
  simp only [List.filter_append, List.length_append, List.filter_cons]
  by_cases hc : l[f].server.val = j ∧ l[f].tcp = tcp
  · simp [hc]; omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
    have : ¬ ((l[f].server.val == j && l[f].tcp == tcp) = true) := by
      simp only [Bool.and_eq_true, beq_iff_eq]; exact hc
    simp only [this, Bool.false_eq_true, ↓reduceIte]; omega

/-- What `lookup::unsend` does to a row: nothing, or (for a server below `S`
with a TCP send recorded) its latest TCP send to that server leaves the
record and the server's TCP count goes down by one. -/
structure Unsent (p p' : Pending S A) (server : Nat) : Prop where
  frame : ∃ sent sc ts, p' = { p with sent := sent, sent_count := sc, tcp_sends := ts }
  tcp : ∀ j (hj : j < S.val),
    (p'.tcp_sends.val[j]'(by rw [p'.tcp_sends.property]; exact hj)).val =
      (if j = server then (p.tcp_sends.val[j]'(by rw [p.tcp_sends.property]; exact hj)).val - 1
       else (p.tcp_sends.val[j]'(by rw [p.tcp_sends.property]; exact hj)).val)

/-- An entry of the log that `tcpHit` picks: a TCP send to `server`. -/
private theorem tcpHit_entry (p : Pending S A) (server k : Nat) (hkA : k < A.val)
    (hit : DnsEffect.Lookup.tcpHit p.sent.val server k = true) :
    (p.sent.val[k]'(by rw [p.sent.property]; exact hkA)).tcp = true ∧
      (p.sent.val[k]'(by rw [p.sent.property]; exact hkA)).server.val = server := by
  have hkl : k < p.sent.val.length := by rw [p.sent.property]; exact hkA
  simpa [DnsEffect.Lookup.tcpHit, List.getD, List.getElem?_eq_getElem hkl] using hit

/-- The row `unsend` writes when it takes a send back: the log without the
entry, one send fewer, the server's TCP count `n`. -/
private def unsentRow (p : Pending S A) (server c : Usize) (n : U32) : Pending S A :=
  { p with
    sent := DnsEffect.Lookup.unsent p server.val
    sent_count := c
    tcp_sends := p.tcp_sends.set server n }

theorem unsend_row {cfg : Config P X} (p : Pending S A) (server : Usize)
    (hrow : RowOk cfg p) (hA : cfg.work_limit.val ≤ A.val) :
    Ok (lookup.unsend p server) (fun p' => RowOk cfg p' ∧ Unsent p p' server.val) := by
  intro p' h
  have hc := hrow.count_ok
  have hscA : p.sent_count.val ≤ A.val := by have := hc.work; omega
  match (DnsEffect.Lookup.unsend_effect p p' server).mp h with
  | .outside (h := hge) =>
    refine ⟨hrow, { frame := ⟨p.sent, p.sent_count, p.tcp_sends, rfl⟩, tcp := fun j hj => ?_ }⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  | .keep (v := v) (h := hsS) (read := read) (miss := miss) =>
    obtain ⟨hiS, rfl⟩ := arr_index _ _ _ read
    have hcnt := hc.tcp_eq server.val hsS
    refine ⟨hrow, { frame := ⟨p.sent, p.sent_count, p.tcp_sends, rfl⟩, tcp := fun j hj => ?_ }⟩
    split
    · rename_i he; subst he
      have h0 : (p.tcp_sends.val[server.val]'(by rw [p.tcp_sends.property]; exact hiS)).val = 0 := by
        rw [not_and_or] at miss
        rcases miss with hfc | hz
        · have hnone := DnsEffect.Lookup.latestFrom_none p.sent.val A.val server.val
            p.sent_count.val p.sent_count.val (le_refl _) hfc
          rw [← hcnt]
          unfold sendsIn recordOf
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro e he
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
          simp only [List.length_take, p.sent.property] at hk
          have hkA : k < A.val := by omega
          have hkl : k < p.sent.val.length := by rw [p.sent.property]; exact hkA
          have hmiss := hnone k (by omega) hkA
          rw [List.getElem_take]
          simp only [Bool.and_eq_true, beq_iff_eq]
          rintro ⟨hs, ht⟩
          simp [DnsEffect.Lookup.tcpHit, List.getD, List.getElem?_eq_getElem hkl, hs, ht] at hmiss
        · omega
      omega
    · rfl
  | .drop (v := v) (n := n) (c := c) (h := hsS) (read := read) (found := found) (counted := counted)
      (less := less) (dec := dec) =>
    change RowOk cfg (unsentRow p server c n) ∧ Unsent p (unsentRow p server c n) server.val
    obtain ⟨hiS, rfl⟩ := arr_index _ _ _ read
    have hi1v := u32_pred less
    have hi2v := usize_pred dec
    obtain ⟨-, hfA, hhit⟩ : _ ∧ DnsEffect.Lookup.latestTcp p server.val < A.val ∧
        DnsEffect.Lookup.tcpHit p.sent.val server.val (DnsEffect.Lookup.latestTcp p server.val) =
          true :=
      DnsEffect.Lookup.latestFrom_lt p.sent.val A.val server.val p.sent_count.val
        p.sent_count.val (le_refl _) found
    obtain ⟨hft, hfs⟩ := tcpHit_entry p server.val _ hfA hhit
    have hfc' : DnsEffect.Lookup.latestTcp p server.val < p.sent_count.val := found
    -- the new record is the old one without entry `latestTcp`
    have hrec : recordOf (unsentRow p server c n) =
        (recordOf p).eraseIdx (DnsEffect.Lookup.latestTcp p server.val) := by
      unfold recordOf
      simp only [unsentRow]
      apply List.ext_getElem?
      intro k
      rw [List.getElem?_take, List.getElem?_eraseIdx, List.getElem?_take, List.getElem?_take]
      by_cases hkc : k < c.val
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hkc)]
        by_cases hkf : k < DnsEffect.Lookup.latestTcp p server.val
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hkf),
            ite_eq_left_of_eq_true _ _ (eq_true (by omega)), DnsEffect.Lookup.unsent_below p _ k hkf]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hkf),
            ite_eq_left_of_eq_true _ _ (eq_true (by omega)),
            DnsEffect.Lookup.unsent_above p _ k (by omega) (by omega) (by omega)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hkc)]
        by_cases hkf : k < DnsEffect.Lookup.latestTcp p server.val
        · omega
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hkf),
            ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    have hflen : DnsEffect.Lookup.latestTcp p server.val < (recordOf p).length := by
      unfold recordOf; simp only [List.length_take, p.sent.property]; omega
    have hfe : (recordOf p)[DnsEffect.Lookup.latestTcp p server.val]'hflen =
        p.sent.val[DnsEffect.Lookup.latestTcp p server.val]'(by
          rw [p.sent.property]; exact hfA) := by
      simp only [recordOf, List.getElem_take]
    have hsd : ∀ j t, sendsIn (recordOf (unsentRow p server c n)) j t +
        (if server.val = j ∧ true = t then 1 else 0) = sendsIn (recordOf p) j t := by
      intro j t
      rw [hrec, ← sendsIn_eraseIdx _ _ hflen j t, hfe, hft, hfs]
    have hts : ∀ j (hj : j < S.val),
        ((p.tcp_sends.set server n).val[j]'(by
          rw [(p.tcp_sends.set server n).property]; exact hj)).val =
        if j = server.val then
          (p.tcp_sends.val[j]'(by rw [p.tcp_sends.property]; exact hj)).val - 1
        else (p.tcp_sends.val[j]'(by rw [p.tcp_sends.property]; exact hj)).val := by
      intro j hj
      simp only [Std.Array.set_val_eq, List.getElem_set]
      split
      · rename_i he; subst he; rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]; omega
      · rename_i he; rw [ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm he))]
    have hF : ∀ j, sendsIn (recordOf (unsentRow p server c n)) j false =
        sendsIn (recordOf p) j false := fun j => by have := hsd j false; simpa using this
    have hT : ∀ j, sendsIn (recordOf (unsentRow p server c n)) j true +
        (if server.val = j then 1 else 0) = sendsIn (recordOf p) j true :=
      fun j => by have := hsd j true; simpa using this
    have hw := hc.work
    refine ⟨{
      current := hrow.current,
      name_ok := hrow.name_ok,
      not_axfr := hrow.not_axfr,
      udp_size_le := hrow.udp_size_le,
      count_ok := {
        work := by simp only [unsentRow]; omega, udp_le := fun j => ?_, tcp_le := fun j => ?_,
        udp_eq := fun j hjS => ?_, tcp_eq := fun j hjS => ?_ } },
      { frame := ⟨_, c, p.tcp_sends.set server n, rfl⟩, tcp := fun j hjS => hts j hjS }⟩
    · rw [hF j]; exact hc.udp_le j
    · have := hT j; have := hc.tcp_le j; omega
    · rw [hF j]; exact hc.udp_eq j hjS
    · show _ = ((p.tcp_sends.set server n).val[j]'(by
        rw [(p.tcp_sends.set server n).property]; exact hjS)).val
      rw [hts j hjS]
      have h1 := hT j; have h2 := hc.tcp_eq j hjS
      by_cases he : j = server.val
      · subst he; simp only [↓reduceIte] at h1 ⊢; omega
      · simp only [Ne.symm he, he, ↓reduceIte] at h1 ⊢; omega

/-- The handle of a TCP query on connection `key`. -/
def onKey (key : U64) : Queued → Option U64
  | .Query h (.Tcp k) _ _ _ => if k = key then some h else none
  | _ => none

theorem tcp_query_on_eq (x : Queued) (key : U64) :
    Queued.tcp_query_on x key = ok (onKey key x) := by
  apply (DnsEffect.Lib.queued_tcp_query_on_effect x key _).mpr
  cases x with
  | Query h r id q opt =>
    cases r with
    | Udp l rm => exact .offKey (DnsEffect.Lib.route_is_tcp_eq _ _)
    | Tcp k =>
      by_cases hk : k = key
      · subst hk
        simp only [onKey, ↓reduceIte]
        exact .onKey (by rw [DnsEffect.Lib.route_is_tcp_eq]; simp [DnsEffect.Lib.routeIsTcp])
      · simp only [onKey, hk, ↓reduceIte]
        exact .offKey (by rw [DnsEffect.Lib.route_is_tcp_eq]; simp [DnsEffect.Lib.routeIsTcp, hk])
  | Connect l r => exact .connect l r
  | Close k => exact .close k
  | Failed h w => exact .failed h w

/-- `Dns::unsend` writes only the lookups. -/
theorem unsend_lookups (t t' : Dns L S A C Q P X) (h : U64) (remote : Endpoint)
    (ht : Dns.unsend t h remote = ok t') : t' = { t with lookups := t'.lookups } := by
  cases (DnsEffect.Lib.dns_unsend_effect t t' h remote).mp ht <;> rfl

/-- One queued output through `release_unsent`: a TCP query on `key` gives its
lookup back the send (`Dns::unsend`), anything else changes nothing. -/
inductive Unsend1 (key : U64) (remote : Endpoint)
    (sl : slots.Slots (Pending S A) L) (x : Queued) (sl' : slots.Slots (Pending S A) L) : Prop where
  /-- An output that is no TCP query on the key leaves the lookups. -/
  | skip (miss : onKey key x = none) (same : sl' = sl)
  /-- A TCP query on the key for lookup `h` takes back that lookup's send. -/
  | unsend {h : U64} (t t' : Dns L S A C Q P X) (hit : onKey key x = some h)
      (lookups : t.lookups = sl) (run : Dns.unsend t h remote = ok t') (lookups' : t'.lookups = sl')

include C Q P X in
/-- The queued outputs `xs` through `release_unsent`, in order. -/
def Unsends (key : U64) (remote : Endpoint) :
    slots.Slots (Pending S A) L → List Queued → slots.Slots (Pending S A) L → Prop
  | sl, [], sl' => sl' = sl
  | sl, x :: xs, sl' => ∃ sl1, Unsend1 (C := C) (Q := Q) (P := P) (X := X) key remote sl x sl1 ∧ Unsends key remote sl1 xs sl'

theorem drop_take_succ {α : Type _} (x : α) (rest : List α) (n : Nat) (hn : n ≤ rest.length) :
    (rest ++ [x]).drop n ++ (rest ++ [x]).take n = (x :: rest).drop (n + 1) ++ (x :: rest).take (n + 1) := by
  rw [List.drop_append_of_le_length hn, List.take_append_of_le_length hn]
  simp

/-- A queue holding `x :: rest` with room: after the pop and the push it holds
`rest ++ [x]`. -/
private theorem pop_push_holds {q q1 q' : fictionet_core.queue.Queue Queued Q} {x : Queued}
    {rest : List Queued} {b : core.result.Result Unit Queued} {o : Option Queued}
    (hxs : QueueProofs.Holds q (x :: rest)) (pop : fictionet_core.queue.Queue.pop q = ok (o, q1))
    (push : fictionet_core.queue.Queue.push q1 x = ok (b, q')) :
    QueueProofs.Holds q' (rest ++ [x]) := by
  obtain ⟨q2, hpop, hq2⟩ := QueueProofs.pop_spec q _ hxs
  rw [pop, ok_eq_ok, Prod.mk.injEq] at hpop
  obtain ⟨-, rfl⟩ := hpop
  have hlen : rest.length < Q.val := by have := hxs.2.1; simp at this; omega
  obtain ⟨po⟩ := DnsEffect.Dns.push_named q1 rest hq2 x
  match po with
  | { r := res, q' := q3, run := hpush, pushed := hcase } =>
  rw [push, ok_eq_ok, Prod.mk.injEq] at hpush
  obtain ⟨-, rfl⟩ := hpush
  cases hcase with
  | stored _ _ h3 =>
    exact h3
  | full h3 _ _ =>
    omega

/-- What a pass of `n` places of the queue holding `xs` leaves: the state with
lookups `sl` and queue `q` only changed, the queue gone round `n` places, and
the lookups those `n` outputs give through `Unsend1`. -/
private structure Released (key : U64) (remote : Endpoint) (s s' : Dns L S A C Q P X)
    (xs : List Queued) (n : Nat) (sl : slots.Slots (Pending S A) L)
    (q : fictionet_core.queue.Queue Queued Q) : Prop where
  state : s' = { s with lookups := sl, output := q }
  holds : QueueProofs.Holds q (xs.drop n ++ xs.take n)
  unsends : Unsends (C := C) (Q := Q) (P := P) (X := X) key remote s.lookups (xs.take n) sl

/-- `release_unsent`'s pass of the queue: it goes round `left` places, each
output taken through `Unsend1`; nothing else changes. -/
private theorem release_loop_spec {key : U64} {remote : Endpoint} {s s' : Dns L S A C Q P X}
    {left : Usize} (loop : DnsEffect.Lib.DnsReleaseUnsentLoop key remote s left s') :
    ∀ xs, QueueProofs.Holds s.output xs → left.val ≤ xs.length →
      ∃ sl q, Released key remote s s' xs left.val sl q := by
  match loop with
  | .done (stop := stop) =>
    intro xs hxs _
    have h0 : left.val = 0 := by scalar_tac
    refine ⟨s.lookups, s.output, { state := rfl, holds := by simpa [h0] using hxs, unsends := ?_ }⟩
    rw [h0, List.take_zero]
    rfl
  | .empty (pop := pop) .. =>
    intro xs hxs hn
    obtain ⟨q2, hpop, -⟩ := QueueProofs.pop_spec _ _ hxs
    rw [pop, ok_eq_ok, Prod.mk.injEq] at hpop
    have hpos : 0 < left.val := by scalar_tac
    cases xs with
    | nil => simp at hn; omega
    | cons x xs' => simp at hpop
  | .other (left' := left') (item := item) (pop := pop) (skip := skip) (push := push) (next := next)
      (rest := rest) .. =>
    intro xs hxs hn
    have hl1 := usize_pred next
    obtain ⟨q2, hpop, -⟩ := QueueProofs.pop_spec _ _ hxs
    rw [pop, ok_eq_ok, Prod.mk.injEq] at hpop
    cases xs with
    | nil => simp at hpop
    | cons x xs' =>
      simp only [List.head?_cons, Option.some.injEq] at hpop
      obtain ⟨rfl, -⟩ := hpop
      have hq' := pop_push_holds hxs pop push
      rw [tcp_query_on_eq, ok_eq_ok] at skip
      obtain ⟨sl, q'', r⟩ := release_loop_spec rest (xs' ++ [item]) hq' (by simp at hn ⊢; omega)
      have hq'' := r.holds
      have hus := r.unsends
      refine ⟨sl, q'', { state := r.state, holds := ?_, unsends := ?_ }⟩
      · have he : left.val = left'.val + 1 := by omega
        rw [he, ← drop_take_succ item xs' left'.val (by simp at hn; omega)]
        exact hq''
      · have he : left.val = left'.val + 1 := by omega
        rw [List.take_append_of_le_length (by simp at hn; omega)] at hus
        rw [he, List.take_succ_cons]
        exact ⟨s.lookups, .skip skip rfl, hus⟩
  | .unsent (s1 := s1) (left' := left') (item := item) (handle := handle) (q := q) (pop := pop)
      (query := query) (unsend := unsend) (push := push) (next := next) (rest := rest) .. =>
    intro xs hxs hn
    have hl1 := usize_pred next
    obtain ⟨q2, hpop, -⟩ := QueueProofs.pop_spec _ _ hxs
    rw [pop, ok_eq_ok, Prod.mk.injEq] at hpop
    cases xs with
    | nil => simp at hpop
    | cons x xs' =>
      simp only [List.head?_cons, Option.some.injEq] at hpop
      obtain ⟨rfl, -⟩ := hpop
      have he1 := unsend_lookups _ _ handle remote unsend
      have hout : s1.output = q := by rw [he1]
      rw [hout] at push
      have hq' := pop_push_holds hxs pop push
      rw [tcp_query_on_eq, ok_eq_ok] at query
      obtain ⟨sl, q'', r⟩ := release_loop_spec rest (xs' ++ [item]) hq' (by simp at hn ⊢; omega)
      have hq'' := r.holds
      have hus := r.unsends
      refine ⟨sl, q'', { state := by rw [r.state, he1], holds := ?_, unsends := ?_ }⟩
      · have he : left.val = left'.val + 1 := by omega
        rw [he, ← drop_take_succ item xs' left'.val (by simp at hn; omega)]
        exact hq''
      · have he : left.val = left'.val + 1 := by omega
        rw [List.take_append_of_le_length (by simp at hn; omega)] at hus
        rw [he, List.take_succ_cons]
        exact ⟨s1.lookups, .unsend { s with output := q } s1 query rfl unsend rfl, hus⟩

/-- What `release_unsent` leaves when the connection `key` has the remote end
`remote`: the lookups `sl` its queued outputs `xs` give through `Unsend1`, and
the queue `q`, which holds `xs`. -/
structure ReleaseResult (s : Dns L S A C Q P X) (key : U64) (xs : List Queued) (remote : Endpoint)
    (sl : slots.Slots (Pending S A) L) (q : fictionet_core.queue.Queue Queued Q)
    (s' : Dns L S A C Q P X) : Prop where
  find : reply.connection_remote s.connections s.connection_count key = ok (some remote)
  state : s' = { s with lookups := sl, output := q }
  holds : QueueProofs.Holds q xs
  unsends : Unsends (C := C) (Q := Q) (P := P) (X := X) key remote s.lookups xs sl

/-- What `release_unsent` did: with no connection of key `key`, nothing; with
one, from remote end `remote`, what `ReleaseResult` says. -/
inductive ReleaseOutcome (s : Dns L S A C Q P X) (key : U64) (xs : List Queued) (s' : Dns L S A C Q P X) :
    Prop
  | unknown (find : reply.connection_remote s.connections s.connection_count key = ok none)
      (same : s' = s)
  | released {remote : Endpoint} {sl : slots.Slots (Pending S A) L}
      {q : fictionet_core.queue.Queue Queued Q} (result : ReleaseResult s key xs remote sl q s')

/-- `release_unsent`: the queue holds what it held, and the lookups are the
ones its queued outputs give through `Unsend1`, from the connection's remote
end; with no such connection nothing changes. -/
theorem release_unsent_spec (s : Dns L S A C Q P X) (key : U64)
    (xs : List Queued) (hxs : QueueProofs.Holds s.output xs) (s' : Dns L S A C Q P X)
    (h : Dns.release_unsent s key = ok s') :
    ReleaseOutcome s key xs s' := by
  match (DnsEffect.Lib.dns_release_unsent_effect s s' key).mp h with
  | .unknown (find := find) => exact .unknown find rfl
  | .released (remote := remote) (left := left) (find := find) (len := len) (loop := loop) .. =>
    have hlv : left.val = xs.length := by
      rw [DnsEffect.Queue.len_eq, ok_eq_ok] at len
      subst len
      exact DnsEffect.Queue.len_val _ xs hxs
    obtain ⟨sl, q, r⟩ := release_loop_spec loop xs hxs (by omega)
    have hq := r.holds
    have hus := r.unsends
    rw [hlv, List.drop_length, List.take_length, List.nil_append] at hq
    rw [hlv, List.take_length] at hus
    exact .released { find := find, state := r.state, holds := hq, unsends := hus }

end DnsResolverInv
