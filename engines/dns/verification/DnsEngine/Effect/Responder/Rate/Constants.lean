import FictionetEngineDns.Groups.responder_rate_RateConfig
import FictionetEngineDns.Groups.responder_rate_WINDOW_S_MAX
import FictionetEngineDns.Groups.responder_rate_SLIP_MAX
import FictionetEngineDns.Groups.responder_rate_Account

/-! # Rate-limiting constants, the one place proofs read them

The default parameters, upper bounds and empty account value of
`responder::rate`. This file is the only one that unfolds those constants. -/

open Aeneas Aeneas.Std fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Responder.Rate

theorem RESPONSES_PER_SECOND_DEFAULT_eq :
    responder.rate.RESPONSES_PER_SECOND_DEFAULT = 0#u32 := by
  unfold responder.rate.RESPONSES_PER_SECOND_DEFAULT; rfl

theorem WINDOW_S_DEFAULT_eq :
    responder.rate.WINDOW_S_DEFAULT = 15#u32 := by
  unfold responder.rate.WINDOW_S_DEFAULT; rfl

theorem WINDOW_S_MAX_eq :
    responder.rate.WINDOW_S_MAX = 3600#u32 := by
  unfold responder.rate.WINDOW_S_MAX; rfl

theorem SLIP_DEFAULT_eq :
    responder.rate.SLIP_DEFAULT = 2#u32 := by
  unfold responder.rate.SLIP_DEFAULT; rfl

theorem SLIP_MAX_eq :
    responder.rate.SLIP_MAX = 10#u32 := by
  unfold responder.rate.SLIP_MAX; rfl

theorem IPV4_PREFIX_BITS_DEFAULT_eq :
    responder.rate.IPV4_PREFIX_BITS_DEFAULT = 24#u8 := by
  unfold responder.rate.IPV4_PREFIX_BITS_DEFAULT; rfl

theorem IPV6_PREFIX_BITS_DEFAULT_eq :
    responder.rate.IPV6_PREFIX_BITS_DEFAULT = 56#u8 := by
  unfold responder.rate.IPV6_PREFIX_BITS_DEFAULT; rfl

theorem RateConfig_DEFAULT_eq :
    responder.rate.RateConfig.DEFAULT = {
      responses_per_second := 0#u32,
      window_s := 15#u32,
      slip := 2#u32,
      ipv4_prefix_bits := 24#u8,
      ipv6_prefix_bits := 56#u8 } := by
  unfold responder.rate.RateConfig.DEFAULT
  rw [RESPONSES_PER_SECOND_DEFAULT_eq, WINDOW_S_DEFAULT_eq, SLIP_DEFAULT_eq,
    IPV4_PREFIX_BITS_DEFAULT_eq, IPV6_PREFIX_BITS_DEFAULT_eq]

theorem Account_EMPTY_eq :
    responder.rate.Account.EMPTY = {
      used := false,
      «prefix» := Array.repeat 16#usize 0#u8,
      wide := false,
      balance := 0#i64,
      second := 0#u64,
      slipped := 0#u32 } := by
  unfold responder.rate.Account.EMPTY; rfl

end DnsEffect.Responder.Rate
