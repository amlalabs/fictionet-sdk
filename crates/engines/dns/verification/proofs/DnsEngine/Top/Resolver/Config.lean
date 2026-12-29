import FictionetEngineDns
import Dns.Spec.Resolver
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Constants.ClockLimit
import DnsEngine.Effect.Address.IsOf
import DnsEngine.Effect.Config.UdpDelay
import DnsEngine.Effect.Dns.New
import DnsEngine.Effect.Config.TablesValid
import DnsEngine.Record.Clause.NewConfig
import DnsEngine.Record.Notation

/-! # The resolver's configuration against `rfc/dns`

* `udp_delay_rfc`: `Config::udp_delay` meets `Dns.Resolver.TimeoutOk`
  (RFC 1035 4.2.1, 7.2).
* `tables_valid_rfc`: `Config::tables_valid` asks a valid source endpoint on one
  of the host's unicast addresses (RFC 791 3.1, RFC 8200 3, RFC 1122 3.2.1.3).
* `new_config_rfc`: `Dns::new` returns `some` only when `MinIntervalOk`,
  `NoHistoryRttOk`, a UDP receive payload of at least 512, positive work and
  retry limits, and `Dns.Endpoint.Valid` for every configured source hold
  (RFC 1035 4.2.1, 7.1, 7.2, RFC 6891 6.2.3, RFC 791 3.1, RFC 8200 3). The
  proof builds the statement through its view `NewConfigFields`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEngineNotation

namespace DnsEngineConfig

variable {L S A C Q P X : Std.Usize}

/-- RFC 1035 4.2.1 and 7.2: `Config::udp_delay` computes `max(udp_minimum,
predicted + (predicted + 1) / 2)`, meeting `Dns.Resolver.TimeoutOk` for every
prediction below `CLOCK_LIMIT`. -/
theorem udp_delay_rfc (cfg : Config P X) (predicted : Std.U64)
    (hp : predicted.val < CLOCK_LIMIT.val) :
    ∃ d, Config.udp_delay cfg predicted = ok d ∧
      Dns.Resolver.TimeoutOk cfg.udp_minimum.val predicted.val d.val := by
  have hcl := DnsEffect.Lib.clock_limit_val
  have fits : DnsEffect.Lib.UdpDelayFits predicted := by
    unfold DnsEffect.Lib.UdpDelayFits; omega
  have hmin := cfg.udp_minimum.hBounds
  have hfit : DnsEffect.Lib.udpDelay cfg predicted < 2 ^ UScalarTy.U64.numBits := by
    unfold DnsEffect.Lib.udpDelay
    unfold DnsEffect.Lib.UdpDelayFits at fits
    simp only [UScalarTy.numBits] at hmin ⊢
    exact max_lt (by omega) (by omega)
  obtain ⟨d, hd, hv⟩ : ∃ d : Std.U64, Config.udp_delay cfg predicted = ok d ∧
      d.val = DnsEffect.Lib.udpDelay cfg predicted :=
    ⟨UScalar.ofNatCore _ hfit, (DnsEffect.Lib.udp_delay_effect cfg predicted _).mpr ⟨fits, UScalar.ofNatCore_val_eq _⟩,
      UScalar.ofNatCore_val_eq _⟩
  refine ⟨d, hd, ?_⟩
  unfold Dns.Resolver.TimeoutOk
  rw [hv]
  unfold DnsEffect.Lib.udpDelay
  omega

/-- RFC 791 3.1, RFC 8200 3, RFC 1122 3.2.1.3: `Config::tables_valid` holds iff every configured
source meets `Dns.Endpoint.Valid` and has one of the host's unicast addresses, whatever its port. -/
theorem tables_valid_rfc (cfg : Config P X) :
    ∃ r, Config.tables_valid cfg = ok r ∧
      (r = true ↔ ∀ e ∈ cfg.sources.val.take cfg.source_count.val,
        Dns.Endpoint.Valid epOf(e) ∧
          epOf(e).addr ∈ (cfg.unicast.val.take cfg.unicast_count.val).map (fun a => addrOf(a))) := by
  refine ⟨_, DnsEffect.Config.tables_valid_eq cfg, decide_eq_true_iff.trans
    (forall₂_congr fun e _ => and_congr ?_ ?_)⟩
  · obtain ⟨valid, call, iff⟩ := endpoint_valid_rfc e
    rw [← iff, ← DnsEffect.Lib.ok_inj ((DnsEffect.Lookup.server_valid_eq e).symm.trans call), decide_eq_true_iff]
  · simp only [List.mem_map, address_inj, exists_eq_right]
    rfl

/-- RFC 1035 4.2.1, 7.1, 7.2, RFC 6891 6.2.3, RFC 791 3.1, RFC 8200 3:
whenever `Dns::new` accepts a configuration, its retransmission minimum meets
`MinIntervalOk`, its no-history RTT meets `NoHistoryRttOk`, its UDP payload
offer is at least 512 octets, its work and retry limits are positive, and
every configured source endpoint meets `Dns.Endpoint.Valid`. -/
theorem new_config_rfc
    (cfg : Config P X) (eng : Dns L S A C Q P X)
    (hnew : Dns.new L S A C Q cfg = ok (some eng)) :
    Dns.Resolver.MinIntervalOk .millisecond cfg.udp_minimum.val ∧
    Dns.Resolver.NoHistoryRttOk .millisecond cfg.no_history.val ∧
    512 ≤ cfg.udp_receive.val ∧
    0 < cfg.work_limit.val ∧
    0 < cfg.retry_limit.val ∧
    (∀ i (hi : i < P.val), i < cfg.source_count.val →
      Dns.Endpoint.Valid epOf(cfg.sources.val[i]'(by rw [cfg.sources.property]; exact hi))) := by
  have run := (DnsEffect.Lib.dns_new_effect cfg (some eng)).mp hnew
  match run with
  | .built (checks := checks) (tables := tables) .. =>
    have hmin_ok : Dns.Resolver.MinIntervalOk .millisecond cfg.udp_minimum.val := by
      have hlo := checks.udp_minimum_lo
      have hhi := checks.udp_minimum_hi
      exact ⟨by simp [TimersSpec.TickRate.s, TimersSpec.TickRate.millisecond]; omega,
             by simp [TimersSpec.TickRate.s, TimersSpec.TickRate.millisecond]; omega⟩
    have hnh_ok : Dns.Resolver.NoHistoryRttOk .millisecond cfg.no_history.val := by
      have hlo := checks.no_history_lo
      have hhi := checks.no_history_hi
      exact ⟨by omega,
             by simp [TimersSpec.TickRate.s, TimersSpec.TickRate.millisecond]; omega⟩
    have hv := DnsEffect.Config.tables_valid_eq cfg DnsEffect.Lib.addressIsOf
      (fun e _ a _ => DnsEffect.Lib.address_is_of_eq a e)
    have hval := DnsEffect.Lib.ok_inj (tables.symm.trans hv)
    have hzp : (DnsEffect.Table.live cfg.sources cfg.source_count).any
        (fun e => decide (e.port = 0#u16)) = false := by
      cases hz : (DnsEffect.Table.live cfg.sources cfg.source_count).any
          (fun e => decide (e.port = 0#u16)) with
      | false => rfl
      | true =>
        unfold DnsEffect.Config.zeroPort at hval
        simp [hz] at hval
    refine (new_config_iff cfg).mpr
      { min_interval := hmin_ok, no_history := hnh_ok, udp_receive := checks.udp_receive,
        work_limit := checks.work_limit_pos, retry_limit := checks.retry_pos,
        sources := fun i hiP hi => ?_ }
    set e := cfg.sources.val[i]'(by rw [cfg.sources.property]; exact hiP)
    have hmemi : e ∈ DnsEffect.Table.live cfg.sources cfg.source_count := by
      unfold DnsEffect.Table.live
      rw [List.mem_iff_getElem]
      exact ⟨i, by simp [List.length_take, cfg.sources.property]; omega, by simp [e]⟩
    have hne : e.port ≠ 0#u16 := fun hz => by
      have hany : (DnsEffect.Table.live cfg.sources cfg.source_count).any
          (fun e => decide (e.port = 0#u16)) = true :=
        List.any_eq_true.mpr ⟨e, hmemi, decide_eq_true hz⟩
      rw [hzp] at hany; cases hany
    have hpos : 0 < e.port.val := by
      have : e.port.val ≠ 0 := fun h => hne (UScalar.eq_of_val_eq h)
      omega
    refine ⟨?_, hpos⟩
    cases e.wide with
    | false => left; simp [List.length_map, List.length_take, e.addr.property]
    | true => right; simp [List.length_map, List.length_take, e.addr.property]

end DnsEngineConfig
