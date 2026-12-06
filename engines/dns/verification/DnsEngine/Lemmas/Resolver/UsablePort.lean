import FictionetEngineDns
import Dns.Facts.ProtoSpec
import DnsEngine.Effect.Lib.ConfigUsablePort
import DnsEngine.Effect.Table.Any
import DnsEngine.Effect.Table.Tests

/-! # `Config::usable_port` against `rfc/dns`

`usable_port_rfc`: `Config::usable_port` accepts `port` iff `Dns.QueryPortRange`
holds and `port` is not one of the configured excluded ports, so those ports
are unavailable (`Dns.PortExclusionsUnavailable`, RFC 5452 9.2). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEngineConfig

variable {P X : Std.Usize}

local macro "portOf(" p:term ")" : term =>
  `(Fin.mk ($p).bv.toNat ($p).bv.isLt)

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
  · refine ⟨false, (DnsEffect.Lib.usable_port_effect cfg port false).mpr (.reserved hlow),
      Iff.intro (fun hf => by cases hf) (fun h => ?_), fun p hp q hq => hrun q (hq ▸ hp)⟩
    rcases h.1 with h53 | hge
    · exact absurd h53 hlow.1
    · exact absurd hge (by change ¬ (1024 ≤ port.val); omega)
  · have hrange : Dns.QueryPortRange portOf(port) := by
      by_cases h53 : port.val = 53
      · left; exact h53
      · right; change 1024 ≤ port.val; omega
    refine ⟨_, (DnsEffect.Lib.usable_port_effect cfg port _).mpr
      (.listed (by omega) (hany port)), Iff.intro (fun hne => ⟨hrange, fun hm => ?_⟩) (fun h => ?_),
      fun p hp q hq => hrun q (hq ▸ hp)⟩
    · have hex := (hmem port).mpr hm
      simp [hex] at hne
    · cases hex' : (DnsEffect.Table.live cfg.excluded cfg.excluded_count).any
          (fun x => decide (x = port)) with
      | false => rfl
      | true => exact absurd ((hmem port).mp hex') h.2

end DnsEngineConfig
