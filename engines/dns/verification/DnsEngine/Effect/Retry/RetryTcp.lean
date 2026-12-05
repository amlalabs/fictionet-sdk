import FictionetEngineDns
import DnsEngine.Record.Resolver
import DnsEngine.Effect.Lib.WithRow
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Tick.ClearQueries
import DnsEngine.Effect.Retry.Restart
import DnsEngine.Effect.Retry.Spend

/-! # `Dns::retry_tcp`

`retry_tcp` (`retryTcp`, RFC 7766 section 5 after a truncated reply) asks
the lookup in slot `slot` again over TCP: `restart`, the row switched to
TCP (`retryTcpSwitched`) and written with server `server` preferred when it
is still eligible over TCP (`lookup::eligible`, `retryTcpPreferred`), then
`spend`. `retry_tcp_effect` states a run as `RetryTcpRun`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsResolverRecord DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Retry

variable {L S A C Q P X : Usize}

/-- The lookup row switched to TCP. -/
def retryTcpSwitched (row : Pending S A) : Pending S A :=
  { row with tcp := true }

/-- The preferred server after the switch: `server` when it is still
eligible, none otherwise. -/
def retryTcpPreferred (keep : Bool) (server : Usize) : Option U8 :=
  if keep then some (UScalar.cast .U8 server) else none

/-- The row `retry_tcp` writes: switched to TCP, with the preferred server
`pref`. -/
def retryTcpRow (row : Pending S A) (pref : Option U8) : Pending S A :=
  { retryTcpSwitched row with preferred := pref }

/-- What a run of `retry_tcp` on slot `slot` for server `server` did. -/
inductive RetryTcpRun (s : Dns L S A C Q P X) (slot server : Usize) : Dns L S A C Q P X → Prop
  | run {s1 s' : Dns L S A C Q P X} {row : Pending S A} {keep : Bool}
      (restart : retry.Dns.restart s slot = ok s1)
      (read : Array.index_usize s1.lookups.rows slot = ok row)
      (eligible : lookup.eligible (retryTcpSwitched row) server s1.config.retry_limit = ok keep)
      (spend : retry.Dns.spend
        (withRow s1 slot (retryTcpRow row (retryTcpPreferred keep server))) slot = ok s') :
      RetryTcpRun s slot server s'

private theorem retry_tcp_of_run {s s' : Dns L S A C Q P X} {slot server : Usize}
    (run : RetryTcpRun s slot server s') : retry.Dns.retry_tcp s slot server = ok s' := by
  match run with
  | .run (s1 := s1) (row := row) (keep := keep) (restart := restart) (read := read)
      (eligible := eligible) (spend := spend) =>
    unfold retry.Dns.retry_tcp
    simp only [retryTcpSwitched] at eligible
    rw [restart, bind_ok, rows_index_mut _ slot _ read]
    simp only [bind_ok, bind_tc_ok, uncurry_apply_pair, eligible]
    cases keep with
    | true =>
      simp only [↓reduceIte, lift, bind_ok, bind_tc_ok]
      exact spend
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, bind_tc_ok]
      exact spend

private theorem run_of_retry_tcp {s s' : Dns L S A C Q P X} {slot server : Usize}
    (h : retry.Dns.retry_tcp s slot server = ok s') : RetryTcpRun s slot server s' := by
  unfold retry.Dns.retry_tcp at h
  obtain ⟨s1, restart, h⟩ := bind_ok_inv h
  obtain ⟨⟨row0, back⟩, hmut, h⟩ := bind_ok_inv h
  obtain ⟨row, read, hmut⟩ := bind_ok_inv hmut
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hmut)
  simp only [uncurry_apply_pair] at h
  obtain ⟨keep, eligible, h⟩ := bind_ok_inv h
  obtain ⟨o, made, h⟩ := bind_ok_inv h
  have ho : o = retryTcpPreferred keep server := by
    cases keep with
    | true =>
      simp only [↓reduceIte, lift, bind_ok, bind_tc_ok] at made
      exact (ok_inj made).symm
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at made
      exact (ok_inj made).symm
  subst ho
  exact .run restart read eligible h

/-- The effect lemma of `Dns::retry_tcp`. -/
theorem retry_tcp_effect (s s' : Dns L S A C Q P X) (slot server : Usize) :
    retry.Dns.retry_tcp s slot server = ok s' ↔ RetryTcpRun s slot server s' :=
  ⟨run_of_retry_tcp, retry_tcp_of_run⟩

private theorem retry_tcp_not_mem {p q : DnsPart}
    (hp : p ∉ [DnsPart.output, DnsPart.lookups, DnsPart.client_credits])
    (hq : q = DnsPart.output ∨ q = DnsPart.lookups ∨ q = DnsPart.client_credits) :
    p ∉ [q] := by
  intro h
  apply hp
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h ⊢
  subst h
  exact hq

/-- `retry_tcp` changes the output queue, the lookups and the client credits
only. -/
theorem RetryTcpRun.same {s s' : Dns L S A C Q P X} {slot server : Usize}
    (run : RetryTcpRun s slot server s') :
    ∀ p, p ∉ [DnsPart.output, DnsPart.lookups, DnsPart.client_credits] → p.Same s s' := by
  intro p hp
  have hout : p ∉ [DnsPart.output] := retry_tcp_not_mem hp (Or.inl rfl)
  have hlook : p ∉ [DnsPart.lookups] := retry_tcp_not_mem hp (Or.inr (Or.inl rfl))
  have hspend : p ∉ [DnsPart.lookups, DnsPart.client_credits] := by
    intro h
    apply hp
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h ⊢
    exact Or.inr h
  match run with
  | .run (s1 := s1) (row := row) (keep := keep) (restart := restart) (read := read)
      (eligible := eligible) (spend := spend) =>
    have hs1 : p.Same s s1 := by
      obtain ⟨s0, row0, clear, hs1⟩ : ∃ (s0 : Dns L S A C Q P X) (row0 : Pending S A),
          tick.Dns.clear_queries s slot = ok s0 ∧ s1 = withRow s0 slot (restarted row0 s0.now) := by
        cases (restart_effect _ _ _).mp restart with
        | @run s0 row0 clear _ => exact ⟨s0, row0, clear, rfl⟩
      rw [hs1]
      exact (((DnsEffect.Tick.clear_queries_effect _ _ _).mp clear).same p hout).trans
        (withRow_same _ slot _ p hlook)
    exact hs1.trans ((withRow_same s1 slot _ p hlook).trans
      (((spend_effect _ _ _).mp spend).same p hspend))

theorem retryTcpRow_tcp (row : Pending S A) (pref : Option U8) :
    (retryTcpRow row pref).tcp = true := rfl

theorem retryTcpRow_preferred (row : Pending S A) (pref : Option U8) :
    (retryTcpRow row pref).preferred = pref := rfl

theorem retryTcpRow_same (row : Pending S A) (pref : Option U8) :
    ∀ k, k ∉ [PendingPart.tcp, PendingPart.preferred] → k.Same row (retryTcpRow row pref) := by
  unfold retryTcpRow retryTcpSwitched; pending_same

theorem retryTcpSwitched_same (row : Pending S A) :
    ∀ k, k ∉ [PendingPart.tcp] → k.Same row (retryTcpSwitched row) := by
  unfold retryTcpSwitched; pending_same

theorem retryTcpPreferred_keep (server : Usize) :
    retryTcpPreferred true server = some (UScalar.cast .U8 server) := rfl

theorem retryTcpPreferred_drop (server : Usize) : retryTcpPreferred false server = none := rfl

end DnsEffect.Retry
