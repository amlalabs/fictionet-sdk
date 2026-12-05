import FictionetEngineDns
import DnsEngine.Effect.Lookup.Rotate
import DnsEngine.Effect.Lookup.CountSend
import DnsEngine.Effect.Lookup.ArmServer

/-! # `lookup::record`, the one place proofs read it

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

end DnsEffect.Lookup
