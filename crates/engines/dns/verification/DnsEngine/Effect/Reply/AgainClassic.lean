import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind

/-! # `Dns::again_classic`, the one place proofs read it

After a failed extension from server `server`, `again_classic` asks again
without OPT (`retry_classic`, RFC 6891 section 6.2.2) when the lookup in
slot `slot` sent OPT and may go on without it, at once at that server
(`replied`); otherwise the lookup at list position `pos` ends (`finish` with
`EdnsUnavailable`). `again_classic_effect` states a run as
`AgainClassicRun`, one constructor per outcome.

This file is the only one that unfolds `reply.Dns.again_classic`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false

namespace DnsEffect.Reply

variable {L S A C Q P X : Usize}

/-- What a run of `again_classic` did. -/
inductive AgainClassicRun (s : Dns L S A C Q P X) (pos slot server : Usize) :
    reply.Taken → Dns L S A C Q P X → Prop
  | again {row : Pending S A} {s1 s' : Dns L S A C Q P X}
      (read : Array.index_usize s.lookups.rows slot = ok row)
      (on : row.edns = true) (optional : row.request.edns = .Optional)
      (classic : retry.Dns.retry_classic s slot = ok s1)
      (replied : reply.Dns.replied s1 slot server = ok s') :
      AgainClassicRun s pos slot server .Again s'
  | ended {row : Pending S A} {s' : Dns L S A C Q P X}
      (read : Array.index_usize s.lookups.rows slot = ok row)
      (stop : ¬ (row.edns = true ∧ row.request.edns = .Optional))
      (finish : tick.Dns.finish s pos Failure.EdnsUnavailable = ok s') :
      AgainClassicRun s pos slot server .Ended s'

private theorem again_classic_mode {row : Pending S A} {b : Bool}
    (h : (match row.request.edns with
      | EdnsMode.Off => ok false
      | EdnsMode.Optional => ok true
      | EdnsMode.Required => ok false : Result Bool) = ok b) :
    (row.edns && b) = true ↔ (row.edns = true ∧ row.request.edns = .Optional) := by
  cases hm : row.request.edns <;> rw [hm] at h <;> cases ok_inj h <;> simp

private theorem again_classic_of_run {s s' : Dns L S A C Q P X} {pos slot server : Usize}
    {t : reply.Taken} (run : AgainClassicRun s pos slot server t s') :
    reply.Dns.again_classic s pos slot server = ok (t, s') := by
  cases run with
  | again read on optional classic replied =>
    unfold reply.Dns.again_classic
    simp only [read, optional, on, bind_ok, Bool.and_self, ↓reduceIte, classic,
      replied]
  | @ended row s1 read stop finish =>
    unfold reply.Dns.again_classic
    simp only [read, bind_ok]
    cases hm : row.request.edns <;> cases he : row.edns <;>
      simp_all

private theorem run_of_again_classic {s s' : Dns L S A C Q P X} {pos slot server : Usize}
    {t : reply.Taken} (h : reply.Dns.again_classic s pos slot server = ok (t, s')) :
    AgainClassicRun s pos slot server t s' := by
  unfold reply.Dns.again_classic at h
  obtain ⟨row, read, h⟩ := bind_ok_inv h
  obtain ⟨b, hb, h⟩ := bind_ok_inv h
  by_cases go : row.edns = true ∧ row.request.edns = .Optional
  · have hc : (row.edns && b) = true := (again_classic_mode hb).mpr go
    simp only [hc, ↓reduceIte] at h
    obtain ⟨s1, classic, h⟩ := bind_ok_inv h
    obtain ⟨s2, replied, h⟩ := bind_ok_inv h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    exact .again read go.1 go.2 classic replied
  · have hc : (row.edns && b) = false := by
      cases hx : (row.edns && b)
      · rfl
      · exact absurd ((again_classic_mode hb).mp hx) go
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨s1, finish, h⟩ := bind_ok_inv h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    exact .ended read go finish

/-- The effect lemma of `Dns::again_classic`. -/
theorem again_classic_effect (s : Dns L S A C Q P X) (pos slot server : Usize) (t : reply.Taken)
    (s' : Dns L S A C Q P X) :
    reply.Dns.again_classic s pos slot server = ok (t, s') ↔
      AgainClassicRun s pos slot server t s' :=
  ⟨run_of_again_classic, again_classic_of_run⟩

end DnsEffect.Reply

namespace DnsEffect.Reply

variable {L S A C Q P X : Usize}

/-- `again_classic` is `retry_classic` then `replied` when the lookup sent OPT
and may go on without it, and `finish` with `EdnsUnavailable` otherwise. -/
theorem again_classic_split (s : Dns L S A C Q P X) (pos slot server : Usize)
    {row : Pending S A} (read : Array.index_usize s.lookups.rows slot = ok row) :
    (row.edns = true → row.request.edns = .Optional →
      reply.Dns.again_classic s pos slot server =
        (do let s1 ← retry.Dns.retry_classic s slot
            let s2 ← reply.Dns.replied s1 slot server
            ok (reply.Taken.Again, s2))) ∧
    (¬ (row.edns = true ∧ row.request.edns = .Optional) →
      reply.Dns.again_classic s pos slot server =
        (do let s1 ← tick.Dns.finish s pos Failure.EdnsUnavailable
            ok (reply.Taken.Ended, s1))) := by
  unfold reply.Dns.again_classic
  simp only [read, bind_ok]
  cases hm : row.request.edns <;> cases he : row.edns <;> simp

end DnsEffect.Reply
