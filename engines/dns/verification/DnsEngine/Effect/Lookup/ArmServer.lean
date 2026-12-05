import FictionetEngineDns
import DnsEngine.Record.Resolver

/-! # `lookup::arm_server`, the one place proofs read it

RFC 1035 section 7.2: after a UDP send to server `server`, the server waits
as long as the lookup does: its `server_next` becomes the lookup's `next`.
Over TCP, or for a server past the table, nothing changes (`armed`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Lookup

variable {S A : Usize}

open DnsResolverRecord

private theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

/-- The row after `arm_server`. -/
def armed (p : Pending S A) (server : Usize) : Pending S A :=
  if p.tcp then p
  else if server.val < S.val then { p with server_next := p.server_next.set server p.next } else p

/-- The effect of `lookup::arm_server`. -/
theorem arm_server_eq (p : Pending S A) (server : Usize) :
    lookup.arm_server p server = ok (armed p server) := by
  unfold lookup.arm_server armed
  cases htcp : p.tcp
  · by_cases hs : server < S
    · have hsv : server.val < S.val := hs
      obtain ⟨a, ha, hav⟩ := ok_of_spec (Array.update_spec p.server_next server p.next
        (by scalar_tac))
      simp only [Bool.false_eq_true, ↓reduceIte, hs, hsv, ha, bind_ok, hav]
    · have hsv : ¬ server.val < S.val := hs
      simp only [Bool.false_eq_true, ↓reduceIte, hs, hsv]
  · rfl

/-- `arm_server` changes only the server send times. -/
theorem armed_frame (p : Pending S A) (server : Usize) :
    ∀ k, k ∉ [PendingPart.server_next] → k.Same p (armed p server) := by
  unfold armed
  split
  · exact fun k _ => PendingPart.same_of_eq rfl k
  · split
    · pending_same
    · exact fun k _ => PendingPart.same_of_eq rfl k

end DnsEffect.Lookup
