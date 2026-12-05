import FictionetEngineDns
import DnsEngine.Record.Resolver
import DnsEngine.Effect.Lib.WithRow
import DnsEngine.Effect.Lib.Bind

/-! # `Dns::replied`, the one place proofs read it

`replied` (RFC 1035 section 7.2 with RFC 6891 section 6.2.2): a reply from
server `server` ends its retry wait, so the lookup in slot `slot` may ask it
again at once: the row's `server_next` at `server` becomes the clock; a
server index out of range changes nothing. `replied_effect` states a run as
`RepliedRun`; it is the only proof that unfolds `reply.Dns.replied`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsResolverRecord DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Reply

variable {L S A C Q P X : Usize}

/-- What a run of `replied` did. -/
inductive RepliedRun (s : Dns L S A C Q P X) (slot server : Usize) : Dns L S A C Q P X → Prop
  | stamped {row : Pending S A} {next : Array U64 S} (inS : server < S)
      (read : Array.index_usize s.lookups.rows slot = ok row)
      (stamp : Std.Array.update row.server_next server s.now = ok next) :
      RepliedRun s slot server (withRow s slot { row with server_next := next })
  | skipped (out : ¬ server < S) : RepliedRun s slot server s

private theorem replied_of_run {s s' : Dns L S A C Q P X} {slot server : Usize}
    (run : RepliedRun s slot server s') : reply.Dns.replied s slot server = ok s' := by
  cases run with
  | stamped inS read stamp =>
    unfold reply.Dns.replied
    simp only [inS, ↓reduceIte]
    rw [rows_index_mut s slot _ read]
    simp only [bind_ok, bind_tc_ok, uncurry_apply_pair, stamp]
    rfl
  | skipped out =>
    unfold reply.Dns.replied
    simp only [out, ↓reduceIte]

private theorem run_of_replied {s s' : Dns L S A C Q P X} {slot server : Usize}
    (h : reply.Dns.replied s slot server = ok s') : RepliedRun s slot server s' := by
  unfold reply.Dns.replied at h
  by_cases inS : server < S
  · simp only [inS, ↓reduceIte] at h
    obtain ⟨⟨row0, back⟩, hmut, h⟩ := bind_ok_inv h
    obtain ⟨row, read, hmut⟩ := bind_ok_inv hmut
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hmut)
    simp only [uncurry_apply_pair] at h
    obtain ⟨next, stamp, h⟩ := bind_ok_inv h
    rw [← ok_inj h]
    exact .stamped inS read stamp
  · simp only [inS, ↓reduceIte] at h
    rw [← ok_inj h]
    exact .skipped inS

/-- The effect lemma of `Dns::replied`. -/
theorem replied_effect (s s' : Dns L S A C Q P X) (slot server : Usize) :
    reply.Dns.replied s slot server = ok s' ↔ RepliedRun s slot server s' :=
  ⟨run_of_replied, replied_of_run⟩

/-- `replied` changes the `lookups` part only. -/
theorem RepliedRun.same {s s' : Dns L S A C Q P X} {slot server : Usize}
    (run : RepliedRun s slot server s') :
    ∀ p, p ∉ [DnsPart.lookups] → p.Same s s' := by
  cases run with
  | stamped => exact withRow_same s slot _
  | skipped => intro p _; exact DnsPart.Same.refl p s

/-- `replied` runs on a slot in range. -/
@[step] theorem replied_spec (s : Dns L S A C Q P X) (slot server : Usize) (row : Pending S A)
    (read : Array.index_usize s.lookups.rows slot = ok row) :
    reply.Dns.replied s slot server ⦃ s' => RepliedRun s slot server s' ⦄ := by
  by_cases inS : server < S
  · obtain ⟨next, stamp, -⟩ := ok_of_spec
      (Std.Array.update_spec row.server_next server s.now (by scalar_tac))
    rw [replied_of_run (RepliedRun.stamped inS read stamp), WP.spec_ok]
    exact .stamped inS read stamp
  · rw [replied_of_run (RepliedRun.skipped inS), WP.spec_ok]
    exact .skipped inS

end DnsEffect.Reply
