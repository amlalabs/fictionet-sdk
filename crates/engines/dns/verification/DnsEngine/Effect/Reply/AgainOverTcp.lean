import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind

/-! # `Dns::again_over_tcp`, the one place proofs read it

After a truncated UDP reply from server `server` of the lookup at list
position `pos` (slot `slot`), `again_over_tcp` retries it over TCP at that
server (`retry_tcp`, RFC 2181 section 9, RFC 7766 section 5); a server
outside the lookup's servers ends it (`finish` with `Truncated`).
`again_over_tcp_effect` states a run as `AgainOverTcpRun`, one constructor
per outcome.

This file is the only one that unfolds `reply.Dns.again_over_tcp`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false

namespace DnsEffect.Reply

variable {L S A C Q P X : Usize}

/-- What a run of `again_over_tcp` did. -/
inductive AgainOverTcpRun (s : Dns L S A C Q P X) (pos slot server : Usize) :
    reply.Taken → Dns L S A C Q P X → Prop
  | ended {row : Pending S A} {n : Usize} {s' : Dns L S A C Q P X}
      (read : Array.index_usize s.lookups.rows slot = ok row)
      (count : lookup.server_count row.request = ok n) (outside : n ≤ server)
      (finish : tick.Dns.finish s pos Failure.Truncated = ok s') :
      AgainOverTcpRun s pos slot server .Ended s'
  | again {row : Pending S A} {n : Usize} {s' : Dns L S A C Q P X}
      (read : Array.index_usize s.lookups.rows slot = ok row)
      (count : lookup.server_count row.request = ok n) (inside : server < n)
      (tcp : retry.Dns.retry_tcp s slot server = ok s') :
      AgainOverTcpRun s pos slot server .Again s'

private theorem again_over_tcp_of_run {s s' : Dns L S A C Q P X} {pos slot server : Usize}
    {t : reply.Taken} (run : AgainOverTcpRun s pos slot server t s') :
    reply.Dns.again_over_tcp s pos slot server = ok (t, s') := by
  cases run with
  | ended read count outside finish =>
    unfold reply.Dns.again_over_tcp
    simp only [read, count, ge_iff_le, outside, finish, bind_ok, ↓reduceIte]
  | @again row n s1 read count inside tcp =>
    have out : ¬ n ≤ server := by scalar_tac
    unfold reply.Dns.again_over_tcp
    simp only [read, count, ge_iff_le, out, tcp, bind_ok, ↓reduceIte]

private theorem run_of_again_over_tcp {s s' : Dns L S A C Q P X} {pos slot server : Usize}
    {t : reply.Taken} (h : reply.Dns.again_over_tcp s pos slot server = ok (t, s')) :
    AgainOverTcpRun s pos slot server t s' := by
  unfold reply.Dns.again_over_tcp at h
  obtain ⟨row, read, h⟩ := bind_ok_inv h
  obtain ⟨n, count, h⟩ := bind_ok_inv h
  by_cases outside : n ≤ server
  · simp only [ge_iff_le, outside, ↓reduceIte] at h
    obtain ⟨s1, finish, h⟩ := bind_ok_inv h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    exact .ended read count outside finish
  · simp only [ge_iff_le, outside, ↓reduceIte] at h
    obtain ⟨s1, tcp, h⟩ := bind_ok_inv h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    exact .again read count (by scalar_tac) tcp

/-- The effect lemma of `Dns::again_over_tcp`. -/
theorem again_over_tcp_effect (s : Dns L S A C Q P X) (pos slot server : Usize) (t : reply.Taken)
    (s' : Dns L S A C Q P X) :
    reply.Dns.again_over_tcp s pos slot server = ok (t, s') ↔
      AgainOverTcpRun s pos slot server t s' :=
  ⟨run_of_again_over_tcp, again_over_tcp_of_run⟩

end DnsEffect.Reply

namespace DnsEffect.Reply

variable {L S A C Q P X : Usize}

/-- At a server of the lookup, `again_over_tcp` is `retry_tcp` there. -/
theorem again_over_tcp_inside (s : Dns L S A C Q P X) (pos slot server : Usize)
    {row : Pending S A} {n : Usize} (read : Array.index_usize s.lookups.rows slot = ok row)
    (count : lookup.server_count row.request = ok n) (inside : server < n) :
    reply.Dns.again_over_tcp s pos slot server =
      (do let s' ← retry.Dns.retry_tcp s slot server; ok (reply.Taken.Again, s')) := by
  have out : ¬ n ≤ server := by scalar_tac
  unfold reply.Dns.again_over_tcp
  simp only [read, count, ge_iff_le, out, bind_ok, ↓reduceIte]

end DnsEffect.Reply
