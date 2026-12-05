import FictionetEngineDns
import DnsEngine.Effect.Lookup.Rotate
import DnsEngine.Effect.Lookup.CountSend
import DnsEngine.Effect.Lookup.ArmServer

/-! # `lookup::record`

`sentState` for the lookup: rotate the round (`lookup::rotate`), keep the
transmission and log the send while their tables have room (`Logged`),
count the send (`lookup::count_send`), note a UDP send at the middle EDNS
size (`middleTried`), make the lookup due `delay` after the send, use one
unit of work, forget the preferred server, and arm the server's own retry
wait (`lookup::arm_server`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace DnsEffect.Lookup

variable {S A : Usize}

private theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem bind_ok_inv {α β : Type} {m : Result α} {f : α → Result β} {y : β}
    (h : (m >>= f) = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases hm : m with
  | ret x => rw [hm] at h; simp only [bind_tc_ok] at h; exact ⟨x, rfl, h⟩
  | vis e k =>
    rw [hm, bind_tc_vis] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1
  | div =>
    rw [hm, bind_tc_div] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1

/-- An entry appended to a table at `count` while it has room. -/
inductive Logged {α : Type} {n : Usize} (arr : Array α n) (count : Usize) (x : α) :
    Array α n → Usize → Prop
  | room {c : Usize} (h : count.val < n.val) (inc : count + 1#usize = ok c) :
      Logged arr count x (arr.set count x) c
  | full (h : n.val ≤ count.val) : Logged arr count x arr count

/-- The log entry of a send to `server` over TCP (`tcp`) or UDP. -/
def sentEntry (server : Usize) (tcp : Bool) : Sent :=
  { Sent.ZERO with server := UScalar.cast .U8 server, tcp := tcp }

/-- Whether the middle EDNS size was tried, after a send: a UDP send with EDNS
at an offer from 1280 to 1410 sets it. -/
def middleTried (p : Pending S A) : Bool :=
  if p.tcp then p.middle_size_tried
  else if p.edns then
    (if (1280#u16 <= p.udp_size) && (p.udp_size <= 1410#u16) then true else p.middle_size_tried)
  else p.middle_size_tried

/-- What `record` does. -/
inductive Record (p : Pending S A) (server : Usize) (attempt : Attempt) (delay : U64)
    (retry : U32) (allIn : Bool) : Pending S A → Prop
  | mk {p1 p2 p' : Pending S A} {atts : Array Attempt A} {ac : Usize} {sents : Array Sent A}
      {sc : Usize} {n : U64} {r : U32}
      (rot : lookup.rotate p server retry allIn = ok p1)
      (att : Logged p1.attempts p1.attempt_count attempt atts ac)
      (log : Logged p1.sent p1.sent_count (sentEntry server p1.tcp) sents sc)
      (cnt : lookup.count_send
        { p1 with attempts := atts, attempt_count := ac, sent := sents, sent_count := sc } server =
          ok p2)
      (due : attempt.sent + delay = ok n) (work : p2.remaining - 1#u32 = ok r)
      (arm : lookup.arm_server
        { p2 with next := n, remaining := r, middle_size_tried := middleTried p2, preferred := none }
        server = ok p') :
      Record p server attempt delay retry allIn p'

private theorem logged_ok {α : Type} {n : Usize} (arr : Array α n) (count : Usize) (x : α)
    (a : Array α n) (c : Usize) :
    (if count < n then do
        let a1 ← Array.update arr count x
        let i1 ← count + 1#usize
        ok (a1, i1)
      else ok (arr, count) : Result (Array α n × Usize)) = ok (a, c) ↔ Logged arr count x a c := by
  by_cases h : count < n
  · have hv : count.val < n.val := h
    obtain ⟨a', ha', hav⟩ := ok_of_spec (Array.update_spec arr count x (by scalar_tac))
    simp only [h, ↓reduceIte, ha', bind_ok]
    constructor
    · intro hc
      obtain ⟨c', hc', hc⟩ := bind_ok_inv hc
      rw [ok.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      rw [hav]
      exact .room hv hc'
    · intro hl
      cases hl with
      | room _ inc => rw [inc, bind_ok, hav]
      | full hf => omega
  · have hv : n.val ≤ count.val := by scalar_tac
    simp only [h, ↓reduceIte, ok.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact .full hv
    · intro hl
      cases hl with
      | room hr _ => omega
      | full _ => exact ⟨rfl, rfl⟩

private theorem middle_ok (p : Pending S A) :
    (if p.tcp then ok p.middle_size_tried
      else if p.edns then
        (if (1280#u16 <= p.udp_size) && (p.udp_size <= 1410#u16) then ok true
          else ok p.middle_size_tried)
      else ok p.middle_size_tried : Result Bool) = ok (middleTried p) := by
  unfold middleTried
  split
  · rfl
  · split
    · split <;> rfl
    · rfl

/-- The effect of `lookup::record`. -/
theorem record_effect (p p' : Pending S A) (server : Usize) (attempt : Attempt) (delay : U64)
    (retry : U32) (allIn : Bool) :
    lookup.record p server attempt delay retry allIn = ok p' ↔
      Record p server attempt delay retry allIn p' := by
  unfold lookup.record
  constructor
  · intro h
    obtain ⟨p1, hrot, h⟩ := bind_ok_inv h
    obtain ⟨⟨atts, ac⟩, hatt, h⟩ := bind_ok_inv h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨⟨sents, sc⟩, hsent, h⟩ := bind_ok_inv h
    try simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨p2, hcnt, h⟩ := bind_ok_inv h
    rw [middle_ok, bind_ok] at h
    obtain ⟨n, hn, h⟩ := bind_ok_inv h
    obtain ⟨r, hr, h⟩ := bind_ok_inv h
    have hl1 := (logged_ok p1.attempts p1.attempt_count attempt atts ac).mp hatt
    have hl2 : Logged p1.sent p1.sent_count (sentEntry server p1.tcp) sents sc := by
      apply (logged_ok p1.sent p1.sent_count (sentEntry server p1.tcp) sents sc).mp
      by_cases hlt : p1.sent_count < A
      · simp only [hlt, ↓reduceIte, lift, bind_ok] at hsent ⊢
        exact hsent
      · simp only [hlt, ↓reduceIte] at hsent ⊢
        exact hsent
    exact .mk hrot hl1 hl2 hcnt hn hr h
  · intro h
    cases h with
    | @mk p1 p2 q atts ac sents sc n r rot att log cnt due work arm =>
      rw [rot, bind_ok, (logged_ok _ _ _ _ _).mpr att, bind_ok]
      try simp only [Aeneas.Std.uncurry_apply_pair]
      have hsent := (logged_ok _ _ _ _ _).mpr log
      unfold sentEntry at hsent
      by_cases hlt : p1.sent_count < A
      · simp only [hlt, ↓reduceIte] at hsent ⊢
        simp only [lift, bind_ok]
        rw [hsent, bind_ok]
        try simp only [Aeneas.Std.uncurry_apply_pair]
        rw [cnt, bind_ok, middle_ok, bind_ok, due, bind_ok, work, bind_ok, arm]
      · simp only [hlt, ↓reduceIte] at hsent ⊢
        rw [hsent, bind_ok]
        try simp only [Aeneas.Std.uncurry_apply_pair]
        rw [cnt, bind_ok, middle_ok, bind_ok, due, bind_ok, work, bind_ok, arm]

/-- What `record` does to the send counts and the work left: one more send
to `server` over the row's transport, one unit of work used. -/
structure RecordCounts (p p' : Pending S A) (server : Usize) : Prop where
  udp : ∀ j (hj : j < S.val), (p'.udp_sends.val[j]'(by rw [p'.udp_sends.property]; exact hj)).val =
    (p.udp_sends.val[j]'(by rw [p.udp_sends.property]; exact hj)).val +
      (if j = server.val ∧ p.tcp = false then 1 else 0)
  tcp : ∀ j (hj : j < S.val), (p'.tcp_sends.val[j]'(by rw [p'.tcp_sends.property]; exact hj)).val =
    (p.tcp_sends.val[j]'(by rw [p.tcp_sends.property]; exact hj)).val +
      (if j = server.val ∧ p.tcp = true then 1 else 0)
  work : p'.remaining.val + 1 = p.remaining.val

/-- `arm_server` keeps the UDP send counts. -/
theorem armed_udp_sends (q : Pending S A) (server : Usize) :
    (armed q server).udp_sends = q.udp_sends :=
  armed_frame q server .udp_sends (by decide)

/-- `arm_server` keeps the TCP send counts. -/
theorem armed_tcp_sends (q : Pending S A) (server : Usize) :
    (armed q server).tcp_sends = q.tcp_sends :=
  armed_frame q server .tcp_sends (by decide)

/-- `arm_server` keeps the work left. -/
theorem armed_remaining (q : Pending S A) (server : Usize) :
    (armed q server).remaining = q.remaining :=
  armed_frame q server .remaining (by decide)

/-- The counts of a run of `record`: those of its `count_send`, through the
frames of `rotate` and `arm_server`. -/
theorem Record.counts {p p' : Pending S A} {server : Usize} {attempt : Attempt} {delay : U64}
    {retry : U32} {allIn : Bool} (run : Record p server attempt delay retry allIn p') :
    RecordCounts p p' server := by
  cases run with
  | @mk p1 p2 _ atts ac sents sc n r rot _ _ cnt _ work arm =>
    rw [arm_server_eq, ok.injEq] at arm
    subst arm
    have k1 := ((rotate_effect _ _ _ _ _).mp rot).keeps
    have k2 := ((count_send_effect _ _ _).mp cnt).counts
    have hr : r.val + 1 = p2.remaining.val := by
      have := UScalar.sub_equiv p2.remaining 1#u32
      rw [work] at this
      simp at this
      omega
    have e2 : p2.remaining = p.remaining := by simp only [k2.remaining, k1.remaining]
    refine { udp := fun j hj => ?_, tcp := fun j hj => ?_, work := ?_ }
    · simp only [armed_udp_sends, k2.udp j hj, k1.udp_sends, k1.tcp]
    · simp only [armed_tcp_sends, k2.tcp j hj, k1.tcp_sends, k1.tcp]
    · simp only [armed_remaining]
      rw [hr, e2]

open DnsResolverRecord in
/-- `record` keeps the request, the current name, the removed servers, the
transport, the extension and the offered size. -/
theorem Record.same {p p' : Pending S A} {server : Usize} {attempt : Attempt} {delay : U64}
    {retry : U32} {allIn : Bool} (run : Record p server attempt delay retry allIn p') :
    ∀ k, k ∉ [PendingPart.round, PendingPart.round_count, PendingPart.attempts,
      PendingPart.attempt_count, PendingPart.sent, PendingPart.sent_count, PendingPart.udp_sends,
      PendingPart.tcp_sends, PendingPart.next, PendingPart.server_next, PendingPart.remaining,
      PendingPart.middle_size_tried, PendingPart.preferred] → k.Same p p' := by
  match run with
  | .mk (p1 := p1) (p2 := p2) (atts := atts) (ac := ac) (sents := sents) (sc := sc) (n := n)
      (r := r) (rot := rot) (cnt := cnt) (arm := arm) .. =>
    rw [arm_server_eq, ok.injEq] at arm
    subst arm
    have u1 : ∀ k, k ∉ [PendingPart.attempts, PendingPart.attempt_count, PendingPart.sent,
        PendingPart.sent_count] →
        k.Same p1
          { p1 with attempts := atts, attempt_count := ac, sent := sents, sent_count := sc } := by
      pending_same
    have u2 : ∀ k, k ∉ [PendingPart.next, PendingPart.remaining, PendingPart.middle_size_tried,
        PendingPart.preferred] →
        k.Same p2
          { p2 with
            next := n, remaining := r, middle_size_tried := middleTried p2, preferred := none } := by
      pending_same
    intro k hk
    have m : ∀ l : List PendingPart, (∀ x ∈ l, x ∈ [PendingPart.round, PendingPart.round_count,
        PendingPart.attempts, PendingPart.attempt_count, PendingPart.sent, PendingPart.sent_count,
        PendingPart.udp_sends, PendingPart.tcp_sends, PendingPart.next, PendingPart.server_next,
        PendingPart.remaining, PendingPart.middle_size_tried, PendingPart.preferred]) → k ∉ l :=
      fun _ hl hm => hk (hl k hm)
    exact (((rotate_effect _ _ _ _ _).mp rot).same k (m _ (by decide))).trans
      ((u1 k (m _ (by decide))).trans
        ((((count_send_effect _ _ _).mp cnt).same k (m _ (by decide))).trans
          ((u2 k (m _ (by decide))).trans (armed_frame _ server k (m _ (by decide))))))

end DnsEffect.Lookup
