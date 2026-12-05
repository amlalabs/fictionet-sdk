import FictionetEngineDns
import DnsEngine.Record.Resolver
import DnsEngine.Effect.Lib.WithRow
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Retry.Spend

/-! # `Dns::reduce_row`, the one place proofs read it

`reduce_row` lowers the UDP payload size of the lookup in slot `slot` to
`size` and spends one unit of its work (`spend`). `dns_reduce_row_effect`
states a run as `DnsReduceRowRun`; it is the only proof that unfolds
`Dns.reduce_row`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsResolverRecord DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Lib

variable {L S A C Q P X : Usize}

/-- A lookup row with its UDP payload size set to `size`. -/
def reducedRow (row : Pending S A) (size : U16) : Pending S A := { row with udp_size := size }

/-- What a run of `reduce_row` on slot `slot` did: the row written back with
the new size, then `spend` on it. -/
inductive DnsReduceRowRun (s : Dns L S A C Q P X) (slot : Usize) (size : U16) :
    Dns L S A C Q P X → Prop
  | run {row : Pending S A} {s' : Dns L S A C Q P X}
      (read : Array.index_usize s.lookups.rows slot = ok row)
      (spend : retry.Dns.spend (withRow s slot (reducedRow row size)) slot = ok s') :
      DnsReduceRowRun s slot size s'

private theorem dns_reduce_row_of_run {s s' : Dns L S A C Q P X} {slot : Usize} {size : U16}
    (run : DnsReduceRowRun s slot size s') : Dns.reduce_row s slot size = ok s' := by
  cases run with
  | run read spend =>
    unfold Dns.reduce_row
    rw [rows_index_mut s slot _ read]
    simp only [bind_ok, bind_tc_ok, uncurry_apply_pair]
    exact spend

private theorem dns_reduce_row_run_of {s s' : Dns L S A C Q P X} {slot : Usize} {size : U16}
    (h : Dns.reduce_row s slot size = ok s') : DnsReduceRowRun s slot size s' := by
  unfold Dns.reduce_row at h
  obtain ⟨⟨row0, back⟩, hmut, h⟩ := bind_ok_inv h
  obtain ⟨row, read, hmut⟩ := bind_ok_inv hmut
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hmut)
  simp only [uncurry_apply_pair] at h
  exact .run read h

/-- The effect lemma of `Dns::reduce_row`. -/
theorem dns_reduce_row_effect (s s' : Dns L S A C Q P X) (slot : Usize) (size : U16) :
    Dns.reduce_row s slot size = ok s' ↔ DnsReduceRowRun s slot size s' :=
  ⟨dns_reduce_row_run_of, dns_reduce_row_of_run⟩

/-- `reduce_row` changes the lookups and the credits only. -/
theorem DnsReduceRowRun.same {s s' : Dns L S A C Q P X} {slot : Usize} {size : U16}
    (run : DnsReduceRowRun s slot size s') :
    ∀ p, p ∉ [DnsPart.lookups, DnsPart.client_credits] → p.Same s s' := by
  cases run with
  | @run row _ read spend =>
    intro p hp
    have h1 := withRow_same s slot (reducedRow row size) p
      (fun hm => hp (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hm))))
    have h2 := ((DnsEffect.Retry.spend_effect _ _ slot).mp spend).same p hp
    exact h1.trans h2

/-- The reduced row: the new size, the rest kept. -/
theorem reducedRow_udp_size (row : Pending S A) (size : U16) :
    (reducedRow row size).udp_size = size := rfl

theorem reducedRow_same (row : Pending S A) (size : U16) :
    ∀ k, k ∉ [PendingPart.udp_size] → k.Same row (reducedRow row size) := by
  unfold reducedRow; pending_same

end DnsEffect.Lib
