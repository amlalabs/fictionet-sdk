import FictionetLayerIp
import CodecMeaning
import Library

/-! # `config_valid`, the one check of the settings

`Ip::new` calls `config_valid`, and `Ip::build` calls it through `Ip::new`. It
holds when the hop limit is positive, the reassembly timeout is positive (RFC
1122 3.3.2) and at most half of `u64::MAX`, each path MTU is held as long as
its family asks (RFC 1191 section 3, RFC 8201 section 4), the MTU is at least
`LINK_MTU_MIN` (68 octets, RFC 791 section 3.2) and `any_ip` is off.
`SettingsOk` names each fact a run that answered `true` read;
`config_valid_true` states the run as it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerConfigValid

/-- `LINK_MTU_MIN`, the smallest MTU of a link, is 68 octets. -/
theorem LINK_MTU_MIN_eq : LINK_MTU_MIN = 68#usize := by unfold LINK_MTU_MIN; rfl

/-- Half of `u64::MAX`, as the check computes it. -/
theorem half_u64 : ∃ halfU64 : U64, core.num.U64.MAX / 2#u64 = ok halfU64 ∧
    halfU64.val = U64.max / 2 := by
  obtain ⟨half, call, value⟩ := Library.ok_of_spec
    (U64.div_spec (x := core.num.U64.MAX) (y := 2#u64) (by decide))
  have max64 : core.num.U64.MAX.val = U64.max := by
    simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
  exact ⟨half, call, by rw [value, max64]; rfl⟩

/-- `reassembly_timeout_valid` takes a timeout from one millisecond to half of
`u64::MAX`. -/
theorem reassembly_timeout_valid_eq (ms : U64) :
    reassembly_timeout_valid ms = ok (decide (0 < ms.val ∧ ms.val ≤ U64.max / 2)) := by
  obtain ⟨half, call, value⟩ := half_u64
  unfold reassembly_timeout_valid
  rw [call, Std.bind_ok, ok.injEq, Bool.eq_iff_iff]
  have zero : ms = 0#u64 ↔ ms.val = 0 :=
    ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq e⟩
  have le : ms ≤ half ↔ ms.val ≤ half.val := Iff.rfl
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, zero, decide_eq_true_eq, le, value]
  omega

/-- The facts a run of `config_valid config` that answered `true` read, with
the half of `u64::MAX` it computed. -/
structure SettingsOk (config : Config) (halfU64 : U64) : Prop where
  halfU64Call : core.num.U64.MAX / 2#u64 = ok halfU64
  hopPos : config.hop_limit ≠ 0#u8
  timeoutPos : config.reassembly_timeout_ms ≠ 0#u64
  timeoutBound : config.reassembly_timeout_ms ≤ halfU64
  expiry4Lo : PATH_MTU_EXPIRY_MS ≤ config.path_mtu_expiry_ms.1
  expiry6Lo : PATH_MTU_EXPIRY_MIN6_MS ≤ config.path_mtu_expiry_ms.2
  linkMtuLo : LINK_MTU_MIN ≤ config.mtu
  notAnyIp : config.any_ip = false

/-- `config_valid` always answers. -/
theorem config_valid_total (config : Config) : ∃ valid, config_valid config = ok valid := by
  unfold config_valid
  rw [reassembly_timeout_valid_eq, Std.bind_ok]
  exact ⟨_, rfl⟩

/-- `config_valid` answers `true` exactly when its checks pass. -/
theorem config_valid_true {config : Config} :
    config_valid config = ok true ↔ ∃ halfU64, SettingsOk config halfU64 := by
  obtain ⟨half, call, _⟩ := half_u64
  have read : config_valid config = ok true ↔
      ((((config.hop_limit ≠ 0#u8 ∧ config.reassembly_timeout_ms ≠ 0#u64 ∧
        config.reassembly_timeout_ms ≤ half) ∧ PATH_MTU_EXPIRY_MS ≤ config.path_mtu_expiry_ms.1) ∧
        PATH_MTU_EXPIRY_MIN6_MS ≤ config.path_mtu_expiry_ms.2) ∧ LINK_MTU_MIN ≤ config.mtu) ∧
        config.any_ip = false := by
    unfold config_valid reassembly_timeout_valid
    rcases config.path_mtu_expiry_ms with ⟨expiry4, expiry6⟩
    rw [call]
    simp
  rw [read]
  constructor
  · rintro ⟨⟨⟨⟨⟨hopPos, timeoutPos, timeoutBound⟩, expiry4Lo⟩, expiry6Lo⟩, linkMtuLo⟩, notAnyIp⟩
    exact ⟨half,
      { halfU64Call := call, hopPos, timeoutPos, timeoutBound, expiry4Lo, expiry6Lo
        linkMtuLo, notAnyIp }⟩
  · rintro ⟨half', settings⟩
    obtain rfl : half = half' := Result.ok_injective (call.symm.trans settings.halfU64Call)
    exact ⟨⟨⟨⟨⟨settings.hopPos, settings.timeoutPos, settings.timeoutBound⟩, settings.expiry4Lo⟩,
      settings.expiry6Lo⟩, settings.linkMtuLo⟩, settings.notAnyIp⟩

end IpLayerConfigValid
