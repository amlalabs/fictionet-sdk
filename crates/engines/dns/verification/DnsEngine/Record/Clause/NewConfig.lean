import FictionetEngineDns
import Dns.Facts.ProtoSpec
import Dns.Spec.Resolver
import DnsEngine.Record.Notation

/-! # What `new_config_rfc` states, by name

`DnsEngineConfig.new_config_rfc` states what `Dns::new` checked of an
accepted configuration as one conjunction (its statement is pinned as
written). `NewConfigFields` names each fact, and `new_config_iff` says it is
that conjunction; the proof builds the statement through it. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEngineNotation

namespace DnsEngineConfig

variable {P X : Std.Usize}

/-- What `new_config_rfc` states of an accepted configuration, by name. -/
structure NewConfigFields (cfg : Config P X) : Prop where
  /-- The retransmission minimum meets `MinIntervalOk`. -/
  min_interval : Dns.Resolver.MinIntervalOk .millisecond cfg.udp_minimum.val
  /-- The no-history RTT meets `NoHistoryRttOk`. -/
  no_history : Dns.Resolver.NoHistoryRttOk .millisecond cfg.no_history.val
  /-- The UDP payload offered is at least 512 octets. -/
  udp_receive : 512 ≤ cfg.udp_receive.val
  /-- The work limit is positive. -/
  work_limit : 0 < cfg.work_limit.val
  /-- The retry limit is positive. -/
  retry_limit : 0 < cfg.retry_limit.val
  /-- Every configured source is a valid endpoint. -/
  sources : ∀ i (hi : i < P.val), i < cfg.source_count.val →
    Dns.Endpoint.Valid epOf(cfg.sources.val[i]'(by rw [cfg.sources.property]; exact hi))

/-- `NewConfigFields` is the conjunction `new_config_rfc` states. -/
theorem new_config_iff (cfg : Config P X) :
    (Dns.Resolver.MinIntervalOk .millisecond cfg.udp_minimum.val ∧
      Dns.Resolver.NoHistoryRttOk .millisecond cfg.no_history.val ∧
      512 ≤ cfg.udp_receive.val ∧
      0 < cfg.work_limit.val ∧
      0 < cfg.retry_limit.val ∧
      (∀ i (hi : i < P.val), i < cfg.source_count.val →
        Dns.Endpoint.Valid epOf(cfg.sources.val[i]'(by rw [cfg.sources.property]; exact hi)))) ↔
      NewConfigFields cfg := by
  constructor
  · rintro ⟨min_interval, no_history, udp_receive, work_limit, retry_limit, sources⟩
    exact { min_interval, no_history, udp_receive, work_limit, retry_limit, sources }
  · intro h
    exact ⟨h.min_interval, h.no_history, h.udp_receive, h.work_limit, h.retry_limit, h.sources⟩

end DnsEngineConfig
