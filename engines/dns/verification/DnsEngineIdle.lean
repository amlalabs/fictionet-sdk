import FictionetEngineDns
import DnsProtoSpec
import Queue

/-! # DNS engine idle connection closing against `rfc/dns`

The top theorem connects the Aeneas translation of `engines/dns/src/tick.rs` and
`engines/dns/src/wake.rs` directly to `DnsProtoSpec` (RFC 7766 6.2.3).

* `close_if_idle_rfc`: `tick::Dns::close_if_idle` only closes a TCP connection
  when `wake::Dns::outstanding` is false (no queued outputs or in-flight
  transmissions: `Dns.ClientSessionIdle`, RFC 7766 6.2.3). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEngineIdle

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem bind_eq_ok {α : Type u} {β : Type v} {m : Result α} {f : α → Result β} {y : β}
    (h : Aeneas.Std.bind m f = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases hm : m with
  | ret x => rw [hm, bind_ok] at h; exact ⟨x, rfl, h⟩
  | vis e k =>
    rw [hm, bind_vis] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1
  | div =>
    rw [hm, bind_div] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1

private theorem usize_add_ok (a b : Std.Usize) (h : a.val + b.val ≤ Usize.max) :
    ∃ z : Std.Usize, a + b = ok z ∧ z.val = a.val + b.val := by
  obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := b) (by scalar_tac))
  exact ⟨z, hz, by simpa using hzv⟩

private theorem usize_sub_ok (a b : Std.Usize) (h : b.val ≤ a.val) :
    ∃ z : Std.Usize, a - b = ok z ∧ z.val = a.val - b.val := by
  obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.sub_spec (x := a) (y := b) (by scalar_tac))
  exact ⟨z, hz, by simpa using hzv.1⟩

/-- Whether a route refers to TCP connection `key`. -/
def routeIsTcp (r : Route) (key : Std.U64) : Bool :=
  match r with
  | .Udp _ _ => false
  | .Tcp own => decide (own = key)

/-- Whether a queued output refers to TCP connection `key`. -/
def queuedUsesTcp (q : Queued) (key : Std.U64) : Bool :=
  match q with
  | .Query _ r _ _ _ => routeIsTcp r key
  | _ => false

/-- Queued outputs referencing TCP connection `key`. -/
def queuedOnKey (outXs : List Queued) (key : Std.U64) : List Queued :=
  outXs.filter (fun q => queuedUsesTcp q key)

/-- Active pending lookups in `slots` (those indexed by `0 .. count - 1` with valid slot `< L`). -/
def activeLookups {S A L : Std.Usize} (lookups : slots.Slots (Pending S A) L) : List (Pending S A) :=
  (List.range lookups.count.val).filterMap fun i =>
    if hi : i < lookups.order.val.length then
      let slot := (lookups.order.val[i]'hi).val
      if hs : slot < lookups.rows.val.length then some (lookups.rows.val[slot]'hs) else none
    else none

/-- In-flight attempts across active lookups referencing TCP connection `key`. -/
def attemptsOnKey {S A L : Std.Usize} (lookups : slots.Slots (Pending S A) L) (key : Std.U64) :
    List Attempt :=
  (activeLookups lookups).flatMap fun p =>
    (p.attempts.val.take p.attempt_count.val).filter (fun a => routeIsTcp a.route key)

private theorem queue_any_loop_spec {T K : Type} {N : Std.Usize}
    (TestInst : table.Test K T) (test : K) (pred : T → Bool)
    (htest : ∀ x, TestInst.test test x = ok (pred x)) :
    ∀ (k : Nat) (left : Std.Usize) (q : fictionet_core.queue.Queue T N) (xs : List T) (found : Bool),
      left.val = k → k ≤ xs.length → QueueProofs.Holds q xs →
      ∃ q', table.queue_any_loop TestInst q test found left =
          ok (found || (xs.take k).any pred, q') ∧
        QueueProofs.Holds q' (xs.drop k ++ xs.take k) := by
  intro k
  induction k with
  | zero =>
    intro left q xs found hlv _ hh
    have hng : ¬ (left > 0#usize) := by scalar_tac
    refine ⟨q, by unfold table.queue_any_loop; simp [hng], by simpa using hh⟩
  | succ k ih =>
    intro left q xs found hlv hle hh
    cases xs with
    | nil => simp at hle
    | cons x rest =>
      have hpos : left > 0#usize := by scalar_tac
      obtain ⟨q1, hpop, hh1⟩ := QueueProofs.pop_spec q (x :: rest) hh
      obtain ⟨r, q2, hpush, hcase⟩ := QueueProofs.push_spec q1 rest hh1 x
      have hh2 : QueueProofs.Holds q2 (rest ++ [x]) := by
        rcases hcase with ⟨_, _, h⟩ | ⟨hfull, _, _⟩
        · exact h
        · have hcap := hh.2.1; simp at hcap hfull; omega
      obtain ⟨left1, hleft1, hleft1v⟩ := usize_sub_ok left 1#usize (by scalar_tac)
      obtain ⟨q', hloop, hh'⟩ := ih left1 q2 (rest ++ [x]) (found || pred x)
        (by simp at hleft1v; omega) (by simp at hle ⊢; omega) hh2
      refine ⟨q', ?_, ?_⟩
      · unfold table.queue_any_loop
        simp only [hpos, ↓reduceIte, hpop, List.head?_cons, bind_ok]
        change (do
          let (queue2, found1) ← (do
            let b ← TestInst.test test x
            let (_, queue3) ← fictionet_core.queue.Queue.push q1 x
            ok (queue3, found || b))
          let left1 ← left - 1#usize
          table.queue_any_loop TestInst queue2 test found1 left1) = _
        rw [htest x, bind_tc_ok, hpush, bind_tc_ok]
        change (do
          let __x ← ok (q2, found || pred x)
          match __x with
          | (queue2, found1) => do
            let left1 ← left - 1#usize
            table.queue_any_loop TestInst queue2 test found1 left1) = _
        rw [bind_tc_ok]
        change (do
          let left1 ← left - 1#usize
          table.queue_any_loop TestInst q2 test (found || pred x) left1) = _
        rw [hleft1, bind_tc_ok, hloop]
        congr 2
        have htake : (rest ++ [x]).take k = rest.take k := List.take_append_of_le_length (by simp at hle; omega)
        rw [htake, List.take_succ_cons, List.any_cons, Bool.or_assoc]
      · have hlenR : k ≤ rest.length := by simp at hle; omega
        have hdrop : (rest ++ [x]).drop k = rest.drop k ++ [x] := List.drop_append_of_le_length hlenR
        have htake : (rest ++ [x]).take k = rest.take k := List.take_append_of_le_length hlenR
        rw [hdrop, htake, List.append_assoc, List.singleton_append] at hh'
        simpa [List.drop_succ_cons, List.take_succ_cons] using hh'

private theorem table_queue_any_spec {T K : Type} {N : Std.Usize}
    (TestInst : table.Test K T) (test : K) (pred : T → Bool)
    (htest : ∀ x, TestInst.test test x = ok (pred x))
    (q : fictionet_core.queue.Queue T N) (xs : List T) (hh : QueueProofs.Holds q xs) :
    ∃ q', table.queue_any TestInst q test = ok (xs.any pred, q') ∧ QueueProofs.Holds q' xs := by
  unfold table.queue_any fictionet_core.queue.Queue.impl.len
  obtain ⟨q', hloop, hh'⟩ := queue_any_loop_spec TestInst test pred htest xs.length q.len q xs false
    hh.1 (le_refl _) hh
  refine ⟨q', by simp [hloop], ?_⟩
  simpa [List.drop_length, List.take_length] using hh'

private theorem table_any_onTcp_spec {A : Std.Usize} (p : Pending S A) (key : Std.U64)
    (hcnt : p.attempt_count.val ≤ A.val) :
    ∃ b, table.any table.OnTcp.Insts.Fictionet_engine_dnsTableTestAttempt p.attempts p.attempt_count key = ok b ∧
      (b = true ↔ (p.attempts.val.take p.attempt_count.val).any (fun a => routeIsTcp a.route key) = true) := by
  have hloop : ∀ (k : Nat) (at_ : Std.Usize), at_.val + k = p.attempt_count.val →
      ∃ b, table.any_loop table.OnTcp.Insts.Fictionet_engine_dnsTableTestAttempt
        p.attempts p.attempt_count key at_ = ok b ∧
        (b = true ↔ ∃ (i : Nat) (hi : i < A.val), at_.val ≤ i ∧ i < p.attempt_count.val ∧
          routeIsTcp (p.attempts.val[i]'(by rw [p.attempts.property]; exact hi)).route key = true) := by
    intro k
    induction k with
    | zero =>
      intro at_ hk
      have hge : ¬ (at_ < p.attempt_count) := by scalar_tac
      refine ⟨false, by unfold table.any_loop; simp [hge],
        ⟨fun h => (by cases h), fun ⟨i, _, h1, h2, _⟩ => by omega⟩⟩
    | succ k ih =>
      intro at_ hk
      have hlt : at_ < p.attempt_count := by scalar_tac
      have hltA : at_ < A := by scalar_tac
      have hltAv : at_.val < A.val := by scalar_tac
      have hidx : Array.index_usize p.attempts at_ =
          ok (p.attempts.val[at_.val]'(by rw [p.attempts.property]; exact hltAv)) := by
        simp [Array.index_usize, Slice.index_usize,
          List.getElem?_eq_getElem (by rw [p.attempts.property]; exact hltAv)]
      have htest : table.OnTcp.Insts.Fictionet_engine_dnsTableTestAttempt.test key
          (p.attempts.val[at_.val]'(by rw [p.attempts.property]; exact hltAv)) =
          ok (routeIsTcp (p.attempts.val[at_.val]'(by rw [p.attempts.property]; exact hltAv)).route key) := by
        unfold table.OnTcp.Insts.Fictionet_engine_dnsTableTestAttempt.test Route.is_tcp routeIsTcp
        cases (p.attempts.val[at_.val]'(by rw [p.attempts.property]; exact hltAv)).route <;> rfl
      cases hrt : routeIsTcp (p.attempts.val[at_.val]'(by rw [p.attempts.property]; exact hltAv)).route key with
      | true =>
        refine ⟨true, by unfold table.any_loop; simp [hlt, hltA, hidx, htest, hrt],
          ⟨fun _ => ⟨at_.val, hltAv, le_refl _, by omega, hrt⟩, fun _ => rfl⟩⟩
      | false =>
        obtain ⟨at1, hat1, hat1v⟩ := usize_add_ok at_ 1#usize (by scalar_tac)
        obtain ⟨b, hb, hiff⟩ := ih at1 (by simp at hat1v; omega)
        refine ⟨b, by unfold table.any_loop; simp [hlt, hltA, hidx, htest, hrt, hat1, hb], ?_⟩
        rw [hiff]
        constructor
        · rintro ⟨i, hi, h1, h2, hr⟩; exact ⟨i, hi, by simp at hat1v; omega, h2, hr⟩
        · rintro ⟨i, hi, h1, h2, hr⟩
          by_cases hia : i = at_.val
          · subst hia; rw [hrt] at hr; cases hr
          · exact ⟨i, hi, by simp at hat1v; omega, h2, hr⟩
  obtain ⟨b, hb, hiff⟩ := hloop p.attempt_count.val 0#usize (by simp)
  refine ⟨b, by unfold table.any; exact hb, ?_⟩
  rw [hiff, List.any_eq_true]
  constructor
  · rintro ⟨i, hiA, _, hic, hr⟩
    refine ⟨p.attempts.val[i]'(by rw [p.attempts.property]; exact hiA), ?_, hr⟩
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp [List.length_take, p.attempts.property]; omega, by simp [List.getElem_take]⟩
  · rintro ⟨a, ha, hr⟩
    rw [List.mem_iff_getElem] at ha
    obtain ⟨i, hi, hget⟩ := ha
    simp only [List.length_take, p.attempts.property] at hi
    have hiA : i < A.val := by omega
    simp only [List.getElem_take] at hget
    exact ⟨i, hiA, Nat.zero_le _, by omega, by rwa [hget]⟩

private theorem slots_any_onTcp_false {S A L : Std.Usize}
    (lookups : slots.Slots (Pending S A) L) (key : Std.U64)
    (hlcnt : lookups.count.val ≤ L.val)
    (hacnt : ∀ p ∈ activeLookups lookups, p.attempt_count.val ≤ A.val)
    (hfalse : slots.Slots.any (Pending.Insts.CoreMarkerCopy S A)
      (table.OnTcp.Insts.Fictionet_engine_dnsTableTestPending S A) lookups key = ok false) :
    attemptsOnKey lookups key = [] := by
  have hloop : ∀ (k : Nat) (at_ : Std.Usize), at_.val + k = lookups.count.val →
      slots.Slots.find_from_loop (table.OnTcp.Insts.Fictionet_engine_dnsTableTestPending S A)
        lookups key at_ = ok lookups.count →
      ∀ i, at_.val ≤ i → i < lookups.count.val →
        ∀ (hi : i < lookups.order.val.length) (hs : (lookups.order.val[i]'hi).val < lookups.rows.val.length),
          ((lookups.rows.val[(lookups.order.val[i]'hi).val]'hs).attempts.val.take
            (lookups.rows.val[(lookups.order.val[i]'hi).val]'hs).attempt_count.val).filter
              (fun a => routeIsTcp a.route key) = [] := by
    intro k
    induction k with
    | zero => intro at_ hk _ i h1 h2; omega
    | succ k ih =>
      intro at_ hk hfind i h1 h2 hi hs
      have hlt : at_ < lookups.count := by scalar_tac
      have hltL : at_ < L := by scalar_tac
      have hltLv : at_.val < L.val := by scalar_tac
      have hord : Array.index_usize lookups.order at_ =
          ok (lookups.order.val[at_.val]'(by rw [lookups.order.property]; exact hltLv)) := by
        simp [Array.index_usize, Slice.index_usize,
          List.getElem?_eq_getElem (by rw [lookups.order.property]; exact hltLv)]
      set slot : Std.Usize := UScalar.cast .Usize (lookups.order.val[at_.val]'(by rw [lookups.order.property]; exact hltLv))
      have hslotv : slot.val = (lookups.order.val[at_.val]'(by rw [lookups.order.property]; exact hltLv)).val := by scalar_tac
      obtain ⟨at1, hat1, hat1v⟩ := usize_add_ok at_ 1#usize (by scalar_tac)
      unfold slots.Slots.find_from_loop at hfind
      simp only [hlt, hltL, ↓reduceIte, hord, lift, bind_ok] at hfind
      by_cases hslt : slot < L
      · have hsltv : slot.val < L.val := by scalar_tac
        have hrow : Array.index_usize lookups.rows slot =
            ok (lookups.rows.val[slot.val]'(by rw [lookups.rows.property]; exact hsltv)) := by
          simp [Array.index_usize, Slice.index_usize,
            List.getElem?_eq_getElem (by rw [lookups.rows.property]; exact hsltv)]
        set p := lookups.rows.val[slot.val]'(by rw [lookups.rows.property]; exact hsltv)
        have hp_mem : p ∈ activeLookups lookups := by
          unfold activeLookups
          rw [List.mem_filterMap]
          refine ⟨at_.val, List.mem_range.mpr (by omega), ?_⟩
          have hi' : at_.val < lookups.order.val.length := by rw [lookups.order.property]; exact hltLv
          have hs' : (lookups.order.val[at_.val]'hi').val < lookups.rows.val.length := by
            rw [lookups.rows.property, ← hslotv]; exact hsltv
          simp only [hi', hs', ↓reduceDIte]
          congr 1
          simp only [p, hslotv]
        obtain ⟨b, hb, hbiff⟩ := table_any_onTcp_spec p key (hacnt p hp_mem)
        have hslt' : UScalar.cast .Usize (lookups.order.val[at_.val]'(by rw [lookups.order.property]; exact hltLv)) < L := hslt
        have hrow' : Array.index_usize lookups.rows
            (UScalar.cast .Usize (lookups.order.val[at_.val]'(by rw [lookups.order.property]; exact hltLv))) = ok p := hrow
        simp only [hslt', ↓reduceIte, hrow', bind_ok,
          table.OnTcp.Insts.Fictionet_engine_dnsTableTestPending.test, hb] at hfind
        cases b with
        | true =>
          simp only [↓reduceIte, ok.injEq] at hfind
          have := congrArg UScalar.val hfind
          omega
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, hat1, bind_ok] at hfind
          by_cases hia : i = at_.val
          · subst hia
            rw [List.filter_eq_nil_iff]
            intro a ha hrt
            have hany : (p.attempts.val.take p.attempt_count.val).any (fun a => routeIsTcp a.route key) = true := by
              rw [List.any_eq_true]; exact ⟨a, by simpa [p, hslotv] using ha, hrt⟩
            have := hbiff.mpr hany
            cases this
          · exact ih at1 (by simp at hat1v; omega) hfind i (by simp at hat1v; omega) h2 hi hs
      · have hslt' : ¬ (UScalar.cast .Usize (lookups.order.val[at_.val]'(by rw [lookups.order.property]; exact hltLv)) < L) := hslt
        simp only [hslt', ↓reduceIte, hat1, bind_ok] at hfind
        by_cases hia : i = at_.val
        · subst hia
          have : slot.val < L.val := by rw [hslotv]; simpa [lookups.rows.property] using hs
          exact absurd (by scalar_tac : slot < L) hslt
        · exact ih at1 (by simp at hat1v; omega) hfind i (by simp at hat1v; omega) h2 hi hs
  unfold slots.Slots.any slots.Slots.find slots.Slots.find_from at hfalse
  obtain ⟨idx, hfind, hres⟩ := bind_eq_ok hfalse
  rw [ok.injEq] at hres
  have hge : lookups.count.val ≤ idx.val := by
    have : ¬ (idx < lookups.count) := by
      intro h; rw [decide_eq_true h] at hres; cases hres
    scalar_tac
  have hle : idx.val ≤ lookups.count.val := by
    have hbound : ∀ (k : Nat) (at_ : Std.Usize), at_.val + k = lookups.count.val →
        ∀ r, slots.Slots.find_from_loop (table.OnTcp.Insts.Fictionet_engine_dnsTableTestPending S A)
          lookups key at_ = ok r → r.val ≤ lookups.count.val := by
      intro k
      induction k with
      | zero =>
        intro at_ hk r hr
        unfold slots.Slots.find_from_loop at hr
        have hng : ¬ (at_ < lookups.count) := by scalar_tac
        simp [hng] at hr; subst hr; exact le_refl _
      | succ k ih =>
        intro at_ hk r hr
        unfold slots.Slots.find_from_loop at hr
        have hlt : at_ < lookups.count := by scalar_tac
        have hltL : at_ < L := by scalar_tac
        simp only [hlt, hltL, ↓reduceIte] at hr
        obtain ⟨_, _, hr⟩ := bind_eq_ok hr
        obtain ⟨slot, _, hr⟩ := bind_eq_ok hr
        by_cases hslt : slot < L
        · simp only [hslt, ↓reduceIte] at hr
          obtain ⟨_, _, hr⟩ := bind_eq_ok hr
          obtain ⟨b, _, hr⟩ := bind_eq_ok hr
          cases b with
          | true => simp at hr; subst hr; omega
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hr
            obtain ⟨at1, hat1, hr⟩ := bind_eq_ok hr
            have hat1v : at1.val = at_.val + 1 := by
              obtain ⟨z, hz, hzv⟩ := usize_add_ok at_ 1#usize (by scalar_tac)
              rw [hz, ok.injEq] at hat1; subst hat1; simpa using hzv
            exact ih at1 (by omega) r hr
        · simp only [hslt, ↓reduceIte] at hr
          obtain ⟨at1, hat1, hr⟩ := bind_eq_ok hr
          have hat1v : at1.val = at_.val + 1 := by
            obtain ⟨z, hz, hzv⟩ := usize_add_ok at_ 1#usize (by scalar_tac)
            rw [hz, ok.injEq] at hat1; subst hat1; simpa using hzv
          exact ih at1 (by omega) r hr
    exact hbound lookups.count.val 0#usize (by simp) idx hfind
  have hidx_eq : idx = lookups.count := UScalar.eq_of_val_eq (by omega)
  rw [hidx_eq] at hfind
  have hnil := hloop lookups.count.val 0#usize (by simp) hfind
  unfold attemptsOnKey activeLookups
  rw [List.flatMap_eq_nil_iff]
  intro p hp
  rw [List.mem_filterMap] at hp
  obtain ⟨i, hi_rng, hsome⟩ := hp
  have hi_lt : i < lookups.count.val := List.mem_range.mp hi_rng
  split at hsome
  · rename_i hi_ord
    dsimp only at hsome
    split at hsome
    · rename_i hs_row
      simp at hsome; subst hsome
      exact hnil i (Nat.zero_le _) hi_lt hi_ord hs_row
    · cases hsome
  · cases hsome

/-- RFC 7766 3 and 6.2.3: `tick::Dns::close_if_idle` closes a TCP connection only
when `wake::Dns::outstanding` returns `false`, which guarantees that the engine's
actual output queue (`queuedOnKey`) and in-flight lookup attempts
(`attemptsOnKey`) on that connection are both empty —
satisfying `Dns.ClientSessionIdle` over the real engine state rather than empty
placeholders. -/
theorem close_if_idle_rfc {L S A C Q P X : Std.Usize}
    (self : Dns L S A C Q P X) (at_ : Std.Usize) (closed : Bool)
    (self' : Dns L S A C Q P X)
    (outXs : List Queued)
    (hOut : QueueProofs.Holds self.output outXs)
    (hlcnt : self.lookups.count.val ≤ L.val)
    (hacnt : ∀ p ∈ (List.range self.lookups.count.val).filterMap (fun i =>
        if hi : i < self.lookups.order.val.length then
          let slot := (self.lookups.order.val[i]'hi).val
          if hs : slot < self.lookups.rows.val.length then some (self.lookups.rows.val[slot]'hs) else none
        else none), p.attempt_count.val ≤ A.val)
    (hclose : tick.Dns.close_if_idle self at_ = ok (closed, self'))
    (hcl : closed = true) :
    ∃ (hltC : at_.val < C.val) (self1 : Dns L S A C Q P X),
      let key := (self.connections.val[at_.val]'(by rw [self.connections.property]; exact hltC)).key
      let qOnKey := outXs.filter fun q =>
        match q with
        | .Query _ (.Tcp k) _ _ _ => decide (k = key)
        | _ => false
      let tOnKey := ((List.range self.lookups.count.val).filterMap fun i =>
        if hi : i < self.lookups.order.val.length then
          let slot := (self.lookups.order.val[i]'hi).val
          if hs : slot < self.lookups.rows.val.length then some (self.lookups.rows.val[slot]'hs) else none
        else none).flatMap fun p =>
          (p.attempts.val.take p.attempt_count.val).filter fun a =>
            match a.route with | .Tcp k => decide (k = key) | .Udp _ _ => false
      wake.Dns.outstanding self key = ok (false, self1) ∧
      qOnKey = [] ∧ tOnKey = [] ∧
      (∀ (msgOfQ : Queued → Dns.Message) (msgOfT : Attempt → Dns.Message),
        Dns.ClientSessionIdle
          (qOnKey.map msgOfQ)
          (tOnKey.map msgOfT)) := by
  unfold tick.Dns.close_if_idle at hclose
  by_cases hge : at_ >= C
  · simp only [hge, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hclose
    rw [← hclose.1] at hcl; cases hcl
  · have hltC : at_.val < C.val := by scalar_tac
    have hidx : Array.index_usize self.connections at_ =
        ok (self.connections.val[at_.val]'(by rw [self.connections.property]; exact hltC)) := by
      simp [Array.index_usize, Slice.index_usize,
        List.getElem?_eq_getElem (by rw [self.connections.property]; exact hltC)]
    simp only [hge, ↓reduceIte, hidx, bind_ok] at hclose
    obtain ⟨idle, hidle, hclose⟩ := bind_eq_ok hclose
    by_cases hgt : idle > self.now
    · simp only [hgt, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hclose
      rw [← hclose.1] at hcl; cases hcl
    simp only [hgt, ↓reduceIte] at hclose
    obtain ⟨diff, hsub, hclose⟩ := bind_eq_ok hclose
    by_cases hact : (self.connections.val[at_.val]'(by rw [self.connections.property]; exact hltC)).activity > diff
    · simp only [hact, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hclose
      rw [← hclose.1] at hcl; cases hcl
    simp only [hact, ↓reduceIte] at hclose
    obtain ⟨⟨b, self1⟩, hout, hclose⟩ := bind_eq_ok hclose
    cases b with
    | true =>
      simp at hclose
      rw [hclose.1] at hcl; cases hcl
    | false =>
      set key := (self.connections.val[at_.val]'(by rw [self.connections.property]; exact hltC)).key
      have hout' := hout
      unfold wake.Dns.outstanding at hout'
      obtain ⟨bL, hbL, hout'⟩ := bind_eq_ok hout'
      have hLookupsFalse : bL = false := by
        cases bL
        · rfl
        · simp at hout'
      subst hLookupsFalse
      simp only [Bool.false_eq_true, ↓reduceIte] at hout'
      obtain ⟨qO, hqO, -⟩ := table_queue_any_spec
        table.Uses.Insts.Fictionet_engine_dnsTableTestQueued key
        (fun q : Queued => queuedUsesTcp q key)
        (fun q => by
          unfold table.Uses.Insts.Fictionet_engine_dnsTableTestQueued
            table.Uses.Insts.Fictionet_engine_dnsTableTestQueued.test Queued.uses Route.is_tcp
            queuedUsesTcp routeIsTcp
          cases q with
          | Query _ r _ _ _ => cases r <;> rfl
          | _ => rfl)
        self.output outXs hOut
      obtain ⟨⟨b2, qO'⟩, hqO', hout'⟩ := bind_eq_ok hout'
      rw [hqO, ok.injEq, Prod.mk.injEq] at hqO'
      obtain ⟨rfl, rfl⟩ := hqO'
      change ok (outXs.any (fun q => queuedUsesTcp q key), _) = ok (false, self1) at hout'
      rw [ok.injEq, Prod.mk.injEq] at hout'
      have hOutAny : outXs.any (fun q => queuedUsesTcp q key) = false := hout'.1
      have hOutNil : queuedOnKey outXs key = [] := by
        unfold queuedOnKey
        rw [List.filter_eq_nil_iff]
        intro x hx hpred
        have : outXs.any (fun q => queuedUsesTcp q key) = true := List.any_eq_true.mpr ⟨x, hx, hpred⟩
        rw [hOutAny] at this; cases this
      have hAttNil : attemptsOnKey self.lookups key = [] :=
        slots_any_onTcp_false self.lookups key hlcnt hacnt hbL
      have hOutNil' : (outXs.filter fun q =>
          match q with
          | .Query _ (.Tcp k) _ _ _ => decide (k = key)
          | _ => false) = [] := by
        have heq : (fun q : Queued =>
            match q with
            | .Query _ (.Tcp k) _ _ _ => decide (k = key)
            | _ => false) = (fun q => queuedUsesTcp q key) := by
          funext q; cases q with
          | Query _ r _ _ _ => cases r <;> rfl
          | _ => rfl
        rw [heq]; exact hOutNil
      have heqR : ∀ r : Route, (match r with | .Tcp k => decide (k = key) | .Udp _ _ => false) =
          routeIsTcp r key := fun r => by cases r <;> rfl
      have hAttNil' : (((List.range self.lookups.count.val).filterMap fun i =>
          if hi : i < self.lookups.order.val.length then
            let slot := (self.lookups.order.val[i]'hi).val
            if hs : slot < self.lookups.rows.val.length then some (self.lookups.rows.val[slot]'hs) else none
          else none).flatMap fun p =>
            (p.attempts.val.take p.attempt_count.val).filter fun a =>
              match a.route with | .Tcp k => decide (k = key) | .Udp _ _ => false) = [] := by
        simpa [heqR, attemptsOnKey, activeLookups] using hAttNil
      refine ⟨hltC, self1, hout, hOutNil', hAttNil', ?_⟩
      intro msgOfQ msgOfT
      exact ⟨by rw [hOutNil']; rfl, by rw [hAttNil']; rfl⟩

end DnsEngineIdle
