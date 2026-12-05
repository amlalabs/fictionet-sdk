import FictionetEngineDns
import Dns.Facts.ProtoSpec
import Dns.Spec.Resolver
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Lib.Constants
import DnsEngine.Effect.Lib.EndpointValid
import DnsEngine.Effect.Lib.EndpointSameAddr
import DnsEngine.Effect.Lib.AddressIsOf
import DnsEngine.Effect.Lib.ConfigUsablePort
import DnsEngine.Effect.Lib.ConfigUdpDelay
import DnsEngine.Effect.Lib.DnsNew
import DnsEngine.Effect.Table.Any
import DnsEngine.Effect.Table.Tests
import DnsEngine.Effect.Config.TablesValid

/-! # DNS engine configuration, endpoints, ports and retry timing against `rfc/dns`

Every top theorem connects the Aeneas translation of `engines/dns/src/lib.rs`
directly to `DnsProtoSpec` and `DnsResolver` (RFC 791 3.1, RFC 1035 4.2.1/7.1/7.2,
RFC 5452 9.2, RFC 6891 6.2.3, RFC 8200 3).

* `endpoint_valid_rfc`: `Endpoint::valid` is `Dns.Endpoint.Valid`.
* `endpoint_same_addr_rfc`: `Endpoint::same_addr` is address equality in `Dns.Endpoint`,
  implying `Dns.Endpoint.SameFamily`.
* `usable_port_rfc`: `Config::usable_port` accepts `port` iff `Dns.QueryPortRange` holds
  and `port` is not in the configured excluded ports (`Dns.PortExclusionsUnavailable`).
* `udp_delay_rfc`: `Config::udp_delay` meets `Dns.Resolver.TimeoutOk` (RFC 1035 4.2.1, 7.2).
* `new_config_rfc`: `Dns::new` returns `some` only when `MinIntervalOk`, `NoHistoryRttOk`,
  UDP receive payload >= 512, positive work and retry limits, and `Dns.Endpoint.Valid`
  for every configured source hold. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEngineConfig

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {L S A C Q P X : Std.Usize}

local macro "epOf(" e:term ")" : term =>
  `(Dns.Endpoint.mk
    ((($e).addr.val.take (if ($e).wide then 16 else 4)).map (fun b : Std.U8 => UInt8.ofBitVec b.bv))
    (Fin.mk ($e).port.bv.toNat ($e).port.bv.isLt))

local macro "portOf(" p:term ")" : term =>
  `(Fin.mk ($p).bv.toNat ($p).bv.isLt)

/-! ## Helpers -/

private theorem u8_ofBitVec_inj {a b : Std.U8}
    (h : UInt8.ofBitVec a.bv = UInt8.ofBitVec b.bv) : a = b := by
  have hbv : a.bv = b.bv := congrArg UInt8.toBitVec h
  exact UScalar.eq_of_val_eq (congrArg BitVec.toNat hbv)

/-- `table::any_loop` from position `at_`, through `Table.any_loop_eq`: true
exactly when a live row from `at_` on meets `P`. -/
theorem table_any_loop_spec {T K : Type _} {N : Std.Usize}
    (inst : table.Test K T) (rows : Array T N) (count : Std.Usize) (test : K)
    (P : T → Prop) (hinst : ∀ x, ∃ b, inst.test test x = ok b ∧ (b = true ↔ P x))
    (hc : count.val ≤ N.val) :
    ∀ (k : Nat) (at_ : Std.Usize), at_.val + k = count.val →
      ∃ r, table.any_loop inst rows count test at_ = ok r ∧
        (r = true ↔ ∃ (i : Nat) (hi : i < N.val), at_.val ≤ i ∧ i < count.val ∧
          P (rows.val[i]'(by rw [rows.property]; exact hi))) := by
  classical
  have _ := hc
  intro _k at_ _hk
  have htest : ∀ x ∈ DnsEffect.Table.live rows count, inst.test test x = ok (decide (P x)) := by
    intro x _
    obtain ⟨b, hb, hiff⟩ := hinst x
    rw [hb]
    cases b with
    | false =>
      have hn : ¬ P x := fun hp => absurd (hiff.mpr hp) (by decide)
      simp [hn]
    | true => simp [hiff.mp rfl]
  have hlen : rows.val.length = N.val := rows.property
  refine ⟨_, DnsEffect.Table.any_loop_eq inst rows count test _ htest at_, ?_⟩
  rw [List.any_eq_true]
  constructor
  · rintro ⟨x, hx, hp⟩
    obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem hx
    simp only [DnsEffect.Table.live, List.length_drop, List.length_take, hlen] at hj
    simp only [DnsEffect.Table.live, List.getElem_drop, List.getElem_take] at hjx
    refine ⟨at_.val + j, by omega, ?_⟩
    refine ⟨by omega, by omega, ?_⟩
    rw [hjx]; exact of_decide_eq_true hp
  · rintro ⟨i, hi, rest⟩
    obtain ⟨h1, h2, hp⟩ := rest
    refine ⟨rows.val[i]'(by rw [hlen]; exact hi), ?_, decide_eq_true hp⟩
    rw [List.mem_iff_getElem]
    have hidx : at_.val + (i - at_.val) = i := by omega
    refine ⟨i - at_.val, ?_, ?_⟩
    · simp only [DnsEffect.Table.live, List.length_drop, List.length_take, hlen]; omega
    · simp only [DnsEffect.Table.live, List.getElem_drop, List.getElem_take, hidx]

/-! ## Top theorems against `rfc/dns` -/

/-- RFC 791 3.1, RFC 8200 3, RFC 1035 4.2.1/4.2.2: `Endpoint::valid` holds iff
the translated endpoint meets `Dns.Endpoint.Valid` (4 or 16 address octets and
a nonzero port). -/
theorem endpoint_valid_rfc (e : Endpoint) :
    ∃ r, Endpoint.valid e = ok r ∧ (r = true ↔ Dns.Endpoint.Valid epOf(e)) := by
  refine ⟨DnsEffect.Lib.endpointValid e, DnsEffect.Lib.endpoint_valid_eq e, ?_⟩
  rw [DnsEffect.Lib.endpointValid_iff]
  constructor
  · intro hp
    refine ⟨?_, hp⟩
    cases e.wide with
    | false =>
      left
      simp [List.length_map, List.length_take, e.addr.property]
    | true =>
      right
      simp [List.length_map, List.length_take, e.addr.property]
  · intro h
    exact h.2

/-- RFC 791 3.1, RFC 8200 3: `Endpoint::same_addr` checks exact address
equality (same family and same octets) in `Dns.Endpoint`, implying
`Dns.Endpoint.SameFamily`. -/
theorem endpoint_same_addr_rfc (a b : Endpoint) :
    ∃ r, Endpoint.same_addr a b = ok r ∧
      (r = true ↔ epOf(a).addr = epOf(b).addr) ∧
      (r = true → Dns.Endpoint.SameFamily epOf(a) epOf(b)) := by
  refine ⟨DnsEffect.Lib.endpointSameAddr a b, DnsEffect.Lib.endpoint_same_addr_eq a b, ?_, ?_⟩
  · rw [DnsEffect.Lib.endpointSameAddr_iff]
    show DnsEffect.Lib.endpointAddrOctets a = DnsEffect.Lib.endpointAddrOctets b ↔
      (DnsEffect.Lib.endpointAddrOctets a).map (fun b : Std.U8 => UInt8.ofBitVec b.bv) =
        (DnsEffect.Lib.endpointAddrOctets b).map (fun b : Std.U8 => UInt8.ofBitVec b.bv)
    constructor
    · intro h; rw [h]
    · intro h
      exact List.map_injective_iff.mpr (fun x y hxy => u8_ofBitVec_inj hxy) h
  · intro h
    have hw := DnsEffect.Lib.endpointSameAddr_wide h
    simp only [Dns.Endpoint.SameFamily, hw, List.length_map, List.length_take,
      a.addr.property, b.addr.property]

/-- RFC 5452 9.2: `Config::usable_port` accepts `port` iff it lies in
`Dns.QueryPortRange` (53 or >= 1024) and is not excluded, so excluded ports are
unavailable (`Dns.PortExclusionsUnavailable`). -/
theorem usable_port_rfc (cfg : Config P X) (port : Std.U16)
    (hx : cfg.excluded_count.val ≤ X.val) :
    ∃ r, Config.usable_port cfg port = ok r ∧
      (r = true ↔ Dns.QueryPortRange portOf(port) ∧
        portOf(port) ∉ (cfg.excluded.val.take cfg.excluded_count.val).map
          (fun p : Std.U16 => Fin.mk p.bv.toNat p.bv.isLt)) ∧
      Dns.PortExclusionsUnavailable
        ((cfg.excluded.val.take cfg.excluded_count.val).map
          (fun p : Std.U16 => Fin.mk p.bv.toNat p.bv.isLt))
        (fun p => ∀ q : Std.U16, portOf(q) = p → Config.usable_port cfg q = ok false) := by
  have _ := hx
  have hany : ∀ q : Std.U16,
      table.any table.PortIs.Insts.Fictionet_engine_dnsTableTestU16 cfg.excluded
        cfg.excluded_count q =
        ok ((DnsEffect.Table.live cfg.excluded cfg.excluded_count).any (fun x => decide (x = q))) :=
    fun q => DnsEffect.Table.any_eq _ _ _ _ _ (fun x _ => DnsEffect.Table.portIs_test q x)
  have hmem : ∀ q : Std.U16,
      (DnsEffect.Table.live cfg.excluded cfg.excluded_count).any (fun x => decide (x = q)) = true ↔
      portOf(q) ∈ (cfg.excluded.val.take cfg.excluded_count.val).map
        (fun p : Std.U16 => Fin.mk p.bv.toNat p.bv.isLt) := by
    intro q
    rw [List.any_eq_true, List.mem_map]
    constructor
    · rintro ⟨p, hp, hpq⟩
      exact ⟨p, hp, by rw [of_decide_eq_true hpq]⟩
    · rintro ⟨p, hp, hpq⟩
      exact ⟨p, hp, decide_eq_true (UScalar.eq_of_val_eq (congrArg Fin.val hpq))⟩
  have hrun : ∀ (q : Std.U16),
      portOf(q) ∈ (cfg.excluded.val.take cfg.excluded_count.val).map
        (fun p : Std.U16 => Fin.mk p.bv.toNat p.bv.isLt) →
      Config.usable_port cfg q = ok false := by
    intro q hq
    have hex := (hmem q).mpr hq
    rw [DnsEffect.Lib.usable_port_effect]
    by_cases hlow : q.val ≠ 53 ∧ q.val < 1024
    · exact .reserved hlow
    · have h := DnsEffect.Lib.UsablePortRun.listed (c := cfg) (port := q) (by omega) (hany q)
      rw [hex] at h
      exact h
  by_cases hlow : port.val ≠ 53 ∧ port.val < 1024
  · refine ⟨false, (DnsEffect.Lib.usable_port_effect cfg port false).mpr (.reserved hlow), ?_,
      fun p hp q hq => hrun q (hq ▸ hp)⟩
    constructor
    · intro hf; cases hf
    · rintro ⟨hrange, -⟩
      rcases hrange with h53 | hge
      · exact absurd h53 hlow.1
      · exact absurd hge (by change ¬ (1024 ≤ port.val); omega)
  · refine ⟨_, (DnsEffect.Lib.usable_port_effect cfg port _).mpr
      (.listed (by omega) (hany port)), ?_, fun p hp q hq => hrun q (hq ▸ hp)⟩
    have hrange : Dns.QueryPortRange portOf(port) := by
      by_cases h53 : port.val = 53
      · left; exact h53
      · right; change 1024 ≤ port.val; omega
    constructor
    · intro hne
      refine ⟨hrange, fun hm => ?_⟩
      have hex := (hmem port).mpr hm
      simp [hex] at hne
    · rintro ⟨-, hnm⟩
      cases hex' : (DnsEffect.Table.live cfg.excluded cfg.excluded_count).any
          (fun x => decide (x = port)) with
      | false => rfl
      | true => exact absurd ((hmem port).mp hex') hnm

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
  obtain ⟨d, hd, hv⟩ := DnsEffect.Lib.ok_of_spec (DnsEffect.Lib.udp_delay_spec cfg predicted fits)
  refine ⟨d, hd, ?_⟩
  unfold Dns.Resolver.TimeoutOk
  rw [hv]
  unfold DnsEffect.Lib.udpDelay
  omega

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
  cases run with
  | built checks tables _ _ _ _ _ =>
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
    refine ⟨hmin_ok, hnh_ok, checks.udp_receive, ?_⟩
    refine ⟨checks.work_limit_pos, checks.retry_pos, ?_⟩
    intro i hiP hi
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
