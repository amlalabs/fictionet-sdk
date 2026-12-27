import FictionetEngineDns
import DnsEngine.Record.Resolver
import DnsEngine.Record.Resolver.WithRow
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Lib.Scalar

/-! # `Dns::remove_server`, the one place proofs read it

`remove_server` takes server `server` out of the lookup in slot `slot`
after a server fault. With no other live server the lookup ends
(`finish` with `NoServers`). Otherwise the server's bit is set in the row's
removed mask (`removeServerMark`), the server leaves the round
(`lookup::leave_round`), a new round starts when every other server was
tried, the row is due now with no preferred server (`removeServerRow`), and
one unit of work is spent (`spend`). `remove_server_effect` states a run as
`RemoveServerRun`.

This file is the only one that unfolds `retry.Dns.remove_server`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsResolverRecord DnsEffect.Lib

set_option autoImplicit false

namespace DnsEffect.Retry

variable {L S A C Q P X : Usize}

/-- The row with the bits of `bit` set in its removed mask. -/
def removeServerMark (row : Pending S A) (bit : U64) : Pending S A :=
  { row with removed := row.removed ||| bit }

/-- The row after the server left its round: a new round when every other
server was tried, due at `now`, with no preferred server. -/
def removeServerRow (row : Pending S A) (tried : Bool) (now : U64) : Pending S A :=
  { (if tried then { row with round_count := 0#usize } else row) with
    next := now, preferred := none }

/-- What a run of `remove_server` did. -/
inductive RemoveServerRun (s : Dns L S A C Q P X) (at_ slot server : Usize) :
    Dns L S A C Q P X → Prop
  | noServers {p : Pending S A} {s' : Dns L S A C Q P X}
      (read : Array.index_usize s.lookups.rows slot = ok p)
      (live : lookup.others_live p server = ok false)
      (finish : tick.Dns.finish s at_ Failure.NoServers = ok s') :
      RemoveServerRun s at_ slot server s'
  | removed {p row : Pending S A} {tried : Bool} {bit : U64} {s' : Dns L S A C Q P X}
      (read : Array.index_usize s.lookups.rows slot = ok p)
      (live : lookup.others_live p server = ok true)
      (others : lookup.others_tried p server = ok tried)
      (shift : 1#u64 <<< server = ok bit)
      (leave : lookup.leave_round (removeServerMark p bit) server = ok row)
      (spend : retry.Dns.spend (withRow s slot (removeServerRow row tried s.now)) slot = ok s') :
      RemoveServerRun s at_ slot server s'

private theorem remove_server_of_run {s s' : Dns L S A C Q P X} {at_ slot server : Usize}
    (run : RemoveServerRun s at_ slot server s') :
    retry.Dns.remove_server s at_ slot server = ok s' := by
  cases run with
  | noServers read live finish =>
    unfold retry.Dns.remove_server
    simp only [read, bind_ok, live, Bool.false_eq_true, ↓reduceIte, finish]
  | @removed p row tried bit _ read live others shift leave spend =>
    unfold retry.Dns.remove_server
    simp only [removeServerMark] at leave
    rw [array_index_mut_ok _ slot _ read]
    simp only [read, bind_ok, live, ↓reduceIte, others, uncurry_apply_pair,
      shift, lift, leave]
    cases tried with
    | true =>
      simp only [↓reduceIte, bind_ok]
      exact spend
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
      exact spend

private theorem run_of_remove_server {s s' : Dns L S A C Q P X} {at_ slot server : Usize}
    (h : retry.Dns.remove_server s at_ slot server = ok s') :
    RemoveServerRun s at_ slot server s' := by
  unfold retry.Dns.remove_server at h
  obtain ⟨p, read, h⟩ := bind_ok_inv h
  obtain ⟨b, live, h⟩ := bind_ok_inv h
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact .noServers read live h
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨tried, others, h⟩ := bind_ok_inv h
    rw [array_index_mut_ok _ slot _ read] at h
    simp only [bind_ok, uncurry_apply_pair] at h
    obtain ⟨bit, shift, h⟩ := bind_ok_inv h
    simp only [lift, bind_ok] at h
    obtain ⟨row, leave, h⟩ := bind_ok_inv h
    obtain ⟨row2, made, h⟩ := bind_ok_inv h
    have hrow2 : row2 = (if tried then { row with round_count := 0#usize } else row) := by
      cases tried with
      | true => simp only [↓reduceIte] at made ⊢; exact (ok_inj made).symm
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at made ⊢; exact (ok_inj made).symm
    subst hrow2
    exact .removed read live others shift leave h

/-- The effect lemma of `Dns::remove_server`. -/
theorem remove_server_effect (s s' : Dns L S A C Q P X) (at_ slot server : Usize) :
    retry.Dns.remove_server s at_ slot server = ok s' ↔ RemoveServerRun s at_ slot server s' :=
  ⟨run_of_remove_server, remove_server_of_run⟩

theorem removeServerMark_removed (row : Pending S A) (bit : U64) :
    (removeServerMark row bit).removed = row.removed ||| bit := rfl

theorem removeServerMark_same (row : Pending S A) (bit : U64) :
    ∀ k, k ∉ [PendingPart.removed] → k.Same row (removeServerMark row bit) := by
  unfold removeServerMark; pending_same

theorem removeServerRow_next (row : Pending S A) (tried : Bool) (now : U64) :
    (removeServerRow row tried now).next = now := rfl

theorem removeServerRow_preferred (row : Pending S A) (tried : Bool) (now : U64) :
    (removeServerRow row tried now).preferred = none := rfl

theorem removeServerRow_round_count (row : Pending S A) (tried : Bool) (now : U64) :
    (removeServerRow row tried now).round_count =
      (if tried then 0#usize else row.round_count) := by
  cases tried <;> rfl

theorem removeServerRow_same (row : Pending S A) (tried : Bool) (now : U64) :
    ∀ k, k ∉ [PendingPart.roundCount, PendingPart.next, PendingPart.preferred] →
      k.Same row (removeServerRow row tried now) := by
  cases tried <;> (unfold removeServerRow; simp only [Bool.false_eq_true, ↓reduceIte]; pending_same)

end DnsEffect.Retry

namespace DnsEffect.Retry

variable {L S A C Q P X : Usize}

/-- With no other live server, `remove_server` is `finish` with `NoServers`. -/
theorem remove_server_no_servers (s : Dns L S A C Q P X) (at_ slot server : Usize)
    {p : Pending S A} (read : Array.index_usize s.lookups.rows slot = ok p)
    (live : lookup.others_live p server = ok false) :
    retry.Dns.remove_server s at_ slot server = tick.Dns.finish s at_ Failure.NoServers := by
  unfold retry.Dns.remove_server
  simp only [read, bind_ok, live, Bool.false_eq_true, ↓reduceIte]

end DnsEffect.Retry
