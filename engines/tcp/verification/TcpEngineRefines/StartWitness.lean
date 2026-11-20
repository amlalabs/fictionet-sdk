import TcpEngineRefines.Starts
import TcpEngineRefines.WorldWitness

/-! # `starts` applies: a configuration `new` accepts

`Config::default()` (the spec's default settings, lib.rs) with the sizes the
Rust tests use (8 write ranges, 160 queue entries, 1040 SACK words, a 65536
octet window, 64 places in each output queue and 64 deferred segments) is
one `valid` accepts. By `starts`, the translated `TcpConnection::new` then returns an
engine related by `Rel` to the machine's start, and that start meets
`init`: `Rel` holds at the state every run of the machine begins from, in
the world of any ISS source and pair (`start_rel`).
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp

namespace TcpEngineRefines

/-- The value `Config::default()` returns. -/
def defaultConfig : Config :=
  { nagle := true, override_timeout := 200#u64, r1 := 3#u64, r2 := some 300000#u64,
    r2_syn := 300000#u64, report_delivery := true, challenge_limit := 10#u64,
    challenge_interval := 5000#u64, offered_scale := 7#u8, send_capacity := 65535#u64,
    receive_capacity := 65535#u64, delivery_limit := 16384#u64, local_mss := 1460#u64,
    mms_r := 1480#u64, byte_counting := false, send_fraction := (1#u64, 2#u64),
    receive_fraction := (1#u64, 2#u64), timer_slack := 100#u64, ipv6 := false,
    path_mtu := 1500#u64, timestamps_enabled := true, scale_enabled := true, ts_offset := 0#u32,
    initial_rto := 1000#u64, granularity := 1#u64, ceiling := some 60000#u64,
    ecn_enabled := true, ack_mitigation := false, sack_enabled := true, diffserv := 0#u8,
    ttl := 64#u8, source_route := none, route_from_user := false, report_errors := true,
    hold_window := false, keep_alive := false, keep_idle := 7200000#u64,
    keep_interval := 75000#u64, keep_limit := 9#u64, recovery := false,
    batch_reserve := 16#usize, ack_delay := none }

theorem default_eq : Config.Insts.CoreDefaultDefault.default = ok defaultConfig := rfl

theorem default_retries : RetriesOk defaultConfig := by
  simp only [RetriesOk, defaultConfig, rttOfConfig]
  decide

/-- The sizes the Rust tests use. -/
abbrev testSizes : Storage :=
  sizes 0#u64 8#usize 160#usize 1040#usize 65536#usize 1024#usize 64#usize 64#usize 64#usize

/-- `valid` accepts the default configuration at the test sizes, with no
IP option octets. -/
theorem default_accepted : RetriesOk defaultConfig ∧ SettingsOk defaultConfig ∧
    SegmentsOk defaultConfig testSizes.option_octets.val ∧ StorageOk defaultConfig testSizes := by
  refine ⟨default_retries, ?_, ?_, ?_⟩
  · simp only [SettingsOk, defaultConfig]
    decide
  · simp only [SegmentsOk, defaultConfig, testSizes, sizes]
    decide
  · simp only [StorageOk, defaultConfig, testSizes, sizes]
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide⟩
    show (65535 : Nat) ≤ Usize.max
    scalar_tac

/-- `new` accepts the default configuration at the test sizes, in the world
of any ISS source and pair. -/
theorem default_accepts (src : TcpSpec.IssSource) (pair : TcpSpec.SocketPair) :
    Accepts (plainWorld src pair) 8#usize 160#usize 1040#usize 65536#usize 1024#usize 64#usize
      64#usize 64#usize defaultConfig :=
  (config_iff (plainWorld src pair) 64#usize 64#usize 160#usize defaultConfig testSizes rfl rfl rfl
    rfl).mp default_accepted

/-- `Rel` holds at the machine's start: the translated `TcpConnection::new` of the
default configuration returns an engine related to `startOf` of it, and
that start meets the machine's `init`, for any ISS source and pair. -/
theorem start_rel (src : TcpSpec.IssSource) (pair : TcpSpec.SocketPair) :
    ∃ s, TcpConnection.new 8#usize 160#usize 1040#usize 65536#usize 1024#usize 64#usize 64#usize 64#usize
        sliceRef sliceMut sliceClone (plainServices src pair) defaultConfig () = ok (some s) ∧
      Rel (plainWorld src pair) s
        (startOf (plainWorld src pair) 64#usize 64#usize 160#usize defaultConfig) ∧
      (TcpSpec.shell src TcpSpec.engineReserve
        (startOf (plainWorld src pair) 64#usize 64#usize 160#usize defaultConfig)).init
        (startOf (plainWorld src pair) 64#usize 64#usize 160#usize defaultConfig) :=
  (starts (plainWorld src pair) _ _ _ _ _ _ _ _ defaultConfig () trivial).1
    (default_accepts src pair)

#print axioms start_rel

end TcpEngineRefines
