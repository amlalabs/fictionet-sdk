import FictionetEngineDns
import DnsEngine.Effect.Dns.Retained

/-! # `Dns::lookup_room`, the one place proofs read it

`lookup_room` says whether a new lookup may begin: fewer than `max_lookups`
live lookups, a place in the queue for its result and one more output, and
`2 * work_limit + 1` credits free. `lookup_room_answer` states it; it is the
only proof that unfolds `Dns.lookup_room`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false

namespace DnsEffect.Dns

variable {L S A C Q P X : Usize}

/-- A new lookup may begin. -/
structure LookupRoomFor (s : Dns L S A C Q P X) : Prop where
  listed : s.lookups.count.val < s.config.max_lookups.val
  queue : s.output.len.val + s.lookups.count.val + 1 < Q.val
  credits : retainedOf s + (2 * s.config.work_limit.val + 1) ≤ s.config.max_retained.val

/-- What `Dns::lookup_room` answers. -/
theorem lookup_room_answer {s : Dns L S A C Q P X} {b : Bool} (h : Dns.lookup_room s = ok b) :
    b = true ↔ LookupRoomFor s := by
  unfold Dns.lookup_room at h
  simp only [DnsEffect.Queue.len_eq, lift, bind_ok] at h
  have h0 := Library.cast_usize_u64_val s.lookups.count
  split at h
  · rw [← ok_inj h]
    exact ⟨(fun h => by cases h), fun r => by have := r.listed; scalar_tac⟩
  obtain ⟨n, hn, h⟩ := bind_ok_inv h
  obtain ⟨free, hfree, h⟩ := bind_ok_inv h
  have h1 := UScalar.add_equiv s.lookups.count 1#usize
  have h2 := UScalar.sub_equiv Q s.output.len
  rw [hn] at h1; rw [hfree] at h2
  simp only [Result.match.ok] at h1 h2
  split at h
  · rw [← ok_inj h]
    exact ⟨(fun h => by cases h), fun r => by have := r.queue; scalar_tac⟩
  obtain ⟨d, hd, h⟩ := bind_ok_inv h
  obtain ⟨c, hc, h⟩ := bind_ok_inv h
  have h3 := UScalar.mul_equiv 2#u64 (UScalar.cast .U64 s.config.work_limit)
  have h4 := UScalar.add_equiv d 1#u64
  rw [show UScalar.mul _ _ = ok d from hd] at h3; rw [hc] at h4
  simp only [Result.match.ok] at h3 h4
  split at h
  · rw [← ok_inj h]
    exact ⟨(fun h => by cases h), fun r => by have := r.credits; scalar_tac⟩
  obtain ⟨r, hr, h⟩ := bind_ok_inv h
  obtain ⟨left, hleft, h⟩ := bind_ok_inv h
  have h5 := UScalar.sub_equiv s.config.max_retained c
  rw [hleft] at h5
  simp only [Result.match.ok] at h5
  have h6 := retained_val hr
  rw [← ok_inj h, decide_eq_true_eq]
  exact ⟨fun _ => by constructor <;> scalar_tac, fun r => by have := r.credits; scalar_tac⟩

end DnsEffect.Dns
