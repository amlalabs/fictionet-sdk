import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Queue.Len
import Library

/-! # `Dns::retained`, the one place proofs read it

`retained` adds the queued outputs, the connections, the opens and the
credits of the live lookups. `retained_val` states the sum; it is the only
proof that unfolds `Dns.retained`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false

namespace DnsEffect.Dns

variable {L S A C Q P X : Usize}

/-- The credits in use: one for each queued output, connection and open, and
those the live lookups hold. -/
def retainedOf (s : Dns L S A C Q P X) : Nat :=
  s.output.len.val + s.connection_count.val + s.opening_count.val + s.client_credits.val

/-- What `Dns::retained` answers. -/
theorem retained_val {s : Dns L S A C Q P X} {r : U64} (h : Dns.retained s = ok r) :
    r.val = retainedOf s := by
  unfold Dns.retained at h
  simp only [DnsEffect.Queue.len_eq, lift, bind_ok] at h
  obtain ⟨a, ha, h⟩ := bind_ok_inv h
  obtain ⟨b, hb, h⟩ := bind_ok_inv h
  have h1 := UScalar.add_equiv (UScalar.cast .U64 s.output.len) (UScalar.cast .U64 s.connection_count)
  have h2 := UScalar.add_equiv a (UScalar.cast .U64 s.opening_count)
  have h3 := UScalar.add_equiv b s.client_credits
  rw [ha] at h1; rw [hb] at h2; rw [h] at h3
  simp only [Result.match.ok] at h1 h2 h3
  rw [Library.cast_usize_u64_val] at h1 h2
  rw [Library.cast_usize_u64_val] at h1
  unfold retainedOf
  omega

end DnsEffect.Dns
