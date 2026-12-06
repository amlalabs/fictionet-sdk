import FictionetEngineDns
import Dns.Facts.ProtoSpec
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Record.Resolver.WithRow
import DnsEngine.Effect.Table.Any
import DnsEngine.Effect.Tick.ClearQueries
import DnsEngine.Effect.Retry.Restart
import DnsEngine.Effect.Retry.Spend
import DnsEngine.Effect.Retry.RetryTcp
import DnsEngine.Lemmas.Resolver.Eligible

/-! # `retry::Dns::retry_tcp` against `rfc/dns`

`retry_tcp_rfc`: after a truncated UDP reply, `retry_tcp` switches the lookup
to TCP, clears its UDP transmissions in flight and makes it due at once, on a
channel whose limit (`Dns.tcpMessageLimit`) meets `Dns.TcReplyHandling`
(RFC 2181 9, RFC 7766 5). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEngineRetry

variable {L S A C Q P X : Std.Usize}

/-- RFC 2181 9 and RFC 7766 5: after a truncated UDP reply `r` (`r.header.tc = true`,
`replyLimit < Dns.tcpMessageLimit`), `retry::Dns::retry_tcp` switches the lookup in
`slot` to TCP (`row.tcp = true`), clearing in-flight UDP attempts and scheduling an
immediate retry (`next = self.now`) on a TCP channel whose limit (`Dns.tcpMessageLimit`)
satisfies `Dns.TcReplyHandling`. -/
theorem retry_tcp_rfc
    (self : Dns L S A C Q P X) (slot server : Std.Usize)
    (self1 : Dns L S A C Q P X)
    (r : Dns.Message) (replyLimit : Nat)
    (hslot_lt : slot.val < L.val)
    (hclear : tick.Dns.clear_queries self slot = ok self1)
    (hrem_pos : 0 < (self1.lookups.rows.val[slot.val]'(by rw [self1.lookups.rows.property]; exact hslot_lt)).remaining.val)
    (hcred : 2 ≤ self1.client_credits.val)
    (hlim : replyLimit < Dns.tcpMessageLimit) :
    ∃ self', retry.Dns.retry_tcp self slot server = ok self' ∧
      (self'.lookups.rows.val[slot.val]'(by rw [self'.lookups.rows.property]; exact hslot_lt)).tcp = true ∧
      (self'.lookups.rows.val[slot.val]'(by rw [self'.lookups.rows.property]; exact hslot_lt)).attempt_count = 0#usize ∧
      (self'.lookups.rows.val[slot.val]'(by rw [self'.lookups.rows.property]; exact hslot_lt)).next = self1.now ∧
      Dns.TcReplyHandling r replyLimit false
        (if (self'.lookups.rows.val[slot.val]'(by rw [self'.lookups.rows.property]; exact hslot_lt)).tcp then
          some Dns.tcpMessageLimit else none) := by
  set row0 := self1.lookups.rows.val[slot.val]'(by rw [self1.lookups.rows.property]; exact hslot_lt)
  have hread0 : Array.index_usize self1.lookups.rows slot = ok row0 :=
    DnsEffect.Table.index_live self1.lookups.rows slot hslot_lt
  have hrestart := (DnsEffect.Retry.restart_effect _ _ _).mpr (.run hclear hread0)
  have hread1 := DnsResolverRecord.withRow_index self1 slot
    (DnsEffect.Retry.restarted row0 self1.now) hslot_lt
  have helig := eligible_tcp (DnsEffect.Retry.restarted row0 self1.now) server self1.config.retry_limit
  set row2 := DnsEffect.Retry.retryTcpRow (DnsEffect.Retry.restarted row0 self1.now)
    (DnsEffect.Retry.retryTcpPreferred
      (tcpOk (DnsEffect.Retry.restarted row0 self1.now) server self1.config.retry_limit) server)
  have hread2 := DnsResolverRecord.withRow_index
    (DnsResolverRecord.withRow self1 slot (DnsEffect.Retry.restarted row0 self1.now)) slot row2 hslot_lt
  have hgt0 : row0.remaining > 0#u32 := by scalar_tac
  obtain ⟨rem1, hrem1, -⟩ := DnsEffect.Lib.ok_of_spec
    (UScalar.sub_spec (x := row0.remaining) (y := 1#u32) (by scalar_tac))
  obtain ⟨cred1, hcred1, -⟩ := DnsEffect.Lib.ok_of_spec
    (UScalar.sub_spec (x := self1.client_credits) (y := 2#u64) (by scalar_tac))
  have hspend := (DnsEffect.Retry.spend_effect _ _ _).mpr (.spent hread2 hgt0 hrem1 hcred1)
  have hrun := (DnsEffect.Retry.retry_tcp_effect _ _ _ _).mpr
    (.run hrestart hread1 helig hspend)
  obtain ⟨self', hself, hget⟩ : ∃ self' : Dns L S A C Q P X,
      retry.Dns.retry_tcp self slot server = ok self' ∧
      self'.lookups.rows.val[slot.val]'(by rw [self'.lookups.rows.property]; exact hslot_lt) =
        { row2 with remaining := rem1 } :=
    ⟨_, hrun, by simp [DnsResolverRecord.withRow, Aeneas.Std.Array.set_val_eq, List.getElem_set_self]⟩
  refine ⟨self', hself, ?_⟩
  rw [hget]
  refine ⟨rfl, rfl, rfl, ?_⟩
  show Dns.TcReplyHandling r replyLimit false (some Dns.tcpMessageLimit)
  exact ⟨Nat.le_of_lt hlim, fun n hn => by cases hn; exact le_refl _,
    fun _ => ⟨rfl, fun _ => ⟨Dns.tcpMessageLimit, rfl, hlim⟩⟩⟩

end DnsEngineRetry
