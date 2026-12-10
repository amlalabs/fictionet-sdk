import FictionetLayerIp
import CodecMeaning
import Table
import IpLayer.Lemmas.Reassembles

/-! # `Ip::build`, the one place proofs read it

`build` checks a configuration and its limits (hop limit, reassembly timeout,
MTU against `buildMinMtu`, the ICMP ring, room to reassemble `buildEmtuR`
octets, `any_ip` off, valid addresses), makes the layer with `Ip.new`, adds
the IPv4 and IPv6 addresses and joins the IPv4 and IPv6 groups (four loops,
each stopping at the first refusal), and finishes with `Ip.configured`. Any
failed check, a refused address or group, or arenas too small answer `none`.

`ip_build_effect` states a run as `IpBuildRun`, with the four loops as
`BuildAdd4Run`, `BuildAdd6Run`, `BuildGroup4Run` and `BuildGroup6Run`. It is
the only proof that unfolds `Ip.build` and its loops. The constants it checks
against are read through `LENGTH_MAX_eq`, `v6_MTU_MIN_eq` and `v4_HEADER_eq`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

/-- Inductive effect relation of `Ip.build_loop0` (installing IPv4 addresses). -/
inductive BuildAdd4Run
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (addrs4 : Slice Cidr4) :
    Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Bool → Usize → Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Bool → Prop
  | done {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {ok1 : Bool} {i : Usize}
      (past : ((i < Slice.len addrs4) && ok1) = false) :
      BuildAdd4Run mem addrs4 ip ok1 i ip ok1
  | step {ip ipFinal : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
      {ok1 okFinal added : Bool} {i iNext : Usize} {c : Cidr4}
      (below : i < Slice.len addrs4)
      (entered : ok1 = true)
      (index : Slice.index_usize addrs4 i = ok c)
      (add : Host.add4 mem ip.host c = ok (added, h))
      (next : i + 1#usize = ok iNext)
      (rest : BuildAdd4Run mem addrs4 { ip with host := h } added iNext ipFinal okFinal) :
      BuildAdd4Run mem addrs4 ip ok1 i ipFinal okFinal

/-- Inductive effect relation of `Ip.build_loop1` (installing IPv6 addresses). -/
inductive BuildAdd6Run
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (addrs6 : Slice Cidr6) :
    Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Bool → Usize → Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Bool → Prop
  | done {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {ok1 : Bool} {i : Usize}
      (past : ((i < Slice.len addrs6) && ok1) = false) :
      BuildAdd6Run mem addrs6 ip ok1 i ip ok1
  | step {ip ipFinal : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
      {ok1 okFinal added : Bool} {i iNext : Usize} {c : Cidr6}
      (below : i < Slice.len addrs6)
      (entered : ok1 = true)
      (index : Slice.index_usize addrs6 i = ok c)
      (add : Host.add6 mem ip.host c = ok (added, h))
      (next : i + 1#usize = ok iNext)
      (rest : BuildAdd6Run mem addrs6 { ip with host := h } added iNext ipFinal okFinal) :
      BuildAdd6Run mem addrs6 ip ok1 i ipFinal okFinal

/-- Inductive effect relation of `Ip.build_loop2` (joining IPv4 multicast groups). -/
inductive BuildGroup4Run
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (groups4 : Slice U32) :
    Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Bool → Usize → Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Bool → Prop
  | done {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {ok1 : Bool} {i : Usize}
      (past : ((i < Slice.len groups4) && ok1) = false) :
      BuildGroup4Run mem groups4 ip ok1 i ip ok1
  | step {ip ipFinal : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
      {ok1 okFinal joined : Bool} {i iNext : Usize} {g : U32}
      (below : i < Slice.len groups4)
      (entered : ok1 = true)
      (index : Slice.index_usize groups4 i = ok g)
      (join : Host.join_group4 mem ip.host g = ok (joined, h))
      (next : i + 1#usize = ok iNext)
      (rest : BuildGroup4Run mem groups4 { ip with host := h } joined iNext ipFinal okFinal) :
      BuildGroup4Run mem groups4 ip ok1 i ipFinal okFinal

/-- Inductive effect relation of `Ip.build_loop3` (joining IPv6 multicast groups). -/
inductive BuildGroup6Run
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (groups6 : Slice U128) :
    Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Bool → Usize → Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Bool → Prop
  | done {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {ok1 : Bool} {i : Usize}
      (past : ((i < Slice.len groups6) && ok1) = false) :
      BuildGroup6Run mem groups6 ip ok1 i ip ok1
  | step {ip ipFinal : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
      {ok1 okFinal joined : Bool} {i iNext : Usize} {g : U128}
      (below : i < Slice.len groups6)
      (entered : ok1 = true)
      (index : Slice.index_usize groups6 i = ok g)
      (join : Host.join_group6 mem ip.host g = ok (joined, h))
      (next : i + 1#usize = ok iNext)
      (rest : BuildGroup6Run mem groups6 { ip with host := h } joined iNext ipFinal okFinal) :
      BuildGroup6Run mem groups6 ip ok1 i ipFinal okFinal

/-- `LENGTH_MAX`, the largest IP datagram, is 65,535 octets. -/
theorem LENGTH_MAX_eq : LENGTH_MAX = 65535#usize := by unfold LENGTH_MAX; rfl

/-- `v6::MTU_MIN`, the IPv6 minimum link MTU, is 1,280 octets. -/
theorem v6_MTU_MIN_eq : v6.MTU_MIN = 1280#usize := by unfold v6.MTU_MIN; rfl

/-- `v4::HEADER`, the IPv4 header without options, is 20 octets. -/
theorem v4_HEADER_eq : v4.HEADER = 20#usize := by
  unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl

/-- Minimum MTU enforced by `Ip.build` depending on whether `addrs6` is empty. -/
def buildMinMtu (addrs6 : Slice Cidr6) : Usize :=
  if Slice.len addrs6 = 0#usize then 576#usize else v6.MTU_MIN

/-- The minimum MTU is 576 octets without IPv6 addresses and 1,280 with them. -/
theorem buildMinMtu_val (addrs6 : Slice Cidr6) :
    (buildMinMtu addrs6).val = if addrs6.val = [] then 576 else 1280 := by
  unfold buildMinMtu
  have hlen : Slice.len addrs6 = 0#usize ↔ addrs6.val = [] := by
    constructor
    · intro h
      have hv := congrArg UScalar.val h
      simpa [Slice.len] using hv
    · intro h
      apply UScalar.eq_of_val_eq
      simp [Slice.len, h]
  by_cases he : addrs6.val = []
  · rw [ite_eq_left (hlen.mpr he), ite_eq_left he]; rfl
  · rw [ite_eq_right (fun h => he (hlen.mp h)), ite_eq_right he, v6_MTU_MIN_eq]; rfl

/-- Effective receive MTU checked against `layout.data_max + v4.HEADER`. -/
def buildEmtuR (mtu : Usize) : Usize :=
  if mtu > 576#usize then mtu else 576#usize

/-- The effective receive MTU is the larger of the MTU and 576 octets. -/
theorem buildEmtuR_val (mtu : Usize) : (buildEmtuR mtu).val = max mtu.val 576 := by
  unfold buildEmtuR
  by_cases hgt : mtu > 576#usize
  · rw [ite_eq_left hgt]
    have : 576 < mtu.val := by scalar_tac
    omega
  · rw [ite_eq_right hgt]
    have : mtu.val ≤ 576 := by scalar_tac
    have h576 : (576#usize : Usize).val = 576 := rfl
    rw [h576]; omega

/-- Witness arithmetic bounds computed during scalar checks in `Ip.build`. -/
structure BuildChecksWitness where
  halfU64 : U64
  halfUsize : Usize
  dataPlusHdr : Usize

/-- Named record of all scalar configuration and layout checks passing in `Ip.build`. -/
structure BuildChecksOk (config : Config) (limits : memory.Limits)
    (addrs6 : Slice Cidr6) (layout : memory.Layout) (w : BuildChecksWitness) : Prop where
  halfU64Call : core.num.U64.MAX / 2#u64 = ok w.halfU64
  hopPos : config.hop_limit ≠ 0#u8
  timeoutPos : config.reassembly_timeout_ms ≠ 0#u64
  timeoutBound : config.reassembly_timeout_ms ≤ w.halfU64
  expiry4Lo : PATH_MTU_EXPIRY_MS ≤ config.path_mtu_expiry_ms.1
  expiry6Lo : PATH_MTU_EXPIRY_MIN6_MS ≤ config.path_mtu_expiry_ms.2
  mtuLo : buildMinMtu addrs6 ≤ config.mtu
  mtuHi : config.mtu ≤ LENGTH_MAX
  halfUsizeCall : core.num.Usize.MAX / 2#usize = ok w.halfUsize
  messagesPos : limits.messages ≠ 0#usize
  messagesBound : limits.messages ≤ w.halfUsize
  msgBytesLo : config.mtu ≤ limits.message_bytes
  msgBytesHi : limits.message_bytes ≤ LENGTH_MAX
  layoutCall : memory.layout limits = ok layout
  dataPlusHdrCall : layout.data_max + v4.HEADER = ok w.dataPlusHdr
  slotsPos : limits.slots ≠ 0#usize
  dataFits : buildEmtuR config.mtu ≤ w.dataPlusHdr
  notAnyIp : config.any_ip = false

/-- Pure branching effect relation of `Ip::build`. -/
inductive IpBuildRun
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (config : Config) (limits : memory.Limits)
    (arenas : memory.Arenas M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (addrs4 : Slice Cidr4) (addrs6 : Slice Cidr6)
    (groups4 : Slice U32) (groups6 : Slice U128) :
    Option (Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) → Prop
  /-- A zero hop limit or reassembly timeout, a timeout past half of `u64::MAX`,
  or a path MTU expiry below the configured per-family minimum. -/
  | badTimeout {halfU64 : U64}
      (halfU64Call : core.num.U64.MAX / 2#u64 = ok halfU64)
      (bad : (((((config.hop_limit = 0#u8) || (config.reassembly_timeout_ms = 0#u64)) ||
        (config.reassembly_timeout_ms > halfU64)) ||
        (config.path_mtu_expiry_ms.1 < PATH_MTU_EXPIRY_MS)) ||
        (config.path_mtu_expiry_ms.2 < PATH_MTU_EXPIRY_MIN6_MS)) = true) :
      IpBuildRun mem config limits arenas addrs4 addrs6 groups4 groups6 none
  /-- The MTU is below `buildMinMtu` or above `LENGTH_MAX`. -/
  | badMtu {halfU64 : U64}
      (halfU64Call : core.num.U64.MAX / 2#u64 = ok halfU64)
      (hopPos : config.hop_limit ≠ 0#u8)
      (timeoutPos : config.reassembly_timeout_ms ≠ 0#u64)
      (timeoutBound : config.reassembly_timeout_ms ≤ halfU64)
      (expiry4Lo : PATH_MTU_EXPIRY_MS ≤ config.path_mtu_expiry_ms.1)
      (expiry6Lo : PATH_MTU_EXPIRY_MIN6_MS ≤ config.path_mtu_expiry_ms.2)
      (bad : ((config.mtu < buildMinMtu addrs6) || (config.mtu > LENGTH_MAX)) = true) :
      IpBuildRun mem config limits arenas addrs4 addrs6 groups4 groups6 none
  /-- No ICMP ring slot, or more than half of `usize::MAX`. -/
  | badMessages {halfU64 : U64} {halfUsize : Usize}
      (halfU64Call : core.num.U64.MAX / 2#u64 = ok halfU64)
      (hopPos : config.hop_limit ≠ 0#u8)
      (timeoutPos : config.reassembly_timeout_ms ≠ 0#u64)
      (timeoutBound : config.reassembly_timeout_ms ≤ halfU64)
      (expiry4Lo : PATH_MTU_EXPIRY_MS ≤ config.path_mtu_expiry_ms.1)
      (expiry6Lo : PATH_MTU_EXPIRY_MIN6_MS ≤ config.path_mtu_expiry_ms.2)
      (mtuLo : buildMinMtu addrs6 ≤ config.mtu)
      (mtuHi : config.mtu ≤ LENGTH_MAX)
      (halfUsizeCall : core.num.Usize.MAX / 2#usize = ok halfUsize)
      (bad : ((limits.messages = 0#usize) || (limits.messages > halfUsize)) = true) :
      IpBuildRun mem config limits arenas addrs4 addrs6 groups4 groups6 none
  /-- An ICMP ring slot is smaller than the MTU or larger than `LENGTH_MAX`. -/
  | badMessageBytes {halfU64 : U64} {halfUsize : Usize}
      (halfU64Call : core.num.U64.MAX / 2#u64 = ok halfU64)
      (hopPos : config.hop_limit ≠ 0#u8)
      (timeoutPos : config.reassembly_timeout_ms ≠ 0#u64)
      (timeoutBound : config.reassembly_timeout_ms ≤ halfU64)
      (expiry4Lo : PATH_MTU_EXPIRY_MS ≤ config.path_mtu_expiry_ms.1)
      (expiry6Lo : PATH_MTU_EXPIRY_MIN6_MS ≤ config.path_mtu_expiry_ms.2)
      (mtuLo : buildMinMtu addrs6 ≤ config.mtu)
      (mtuHi : config.mtu ≤ LENGTH_MAX)
      (halfUsizeCall : core.num.Usize.MAX / 2#usize = ok halfUsize)
      (messagesPos : limits.messages ≠ 0#usize)
      (messagesBound : limits.messages ≤ halfUsize)
      (bad : ((limits.message_bytes < config.mtu) || (limits.message_bytes > LENGTH_MAX)) = true) :
      IpBuildRun mem config limits arenas addrs4 addrs6 groups4 groups6 none
  /-- No reassembly slot, or no room to reassemble `buildEmtuR` octets. -/
  | badReasm {halfU64 : U64} {halfUsize dataPlusHdr : Usize} {layout : memory.Layout}
      (halfU64Call : core.num.U64.MAX / 2#u64 = ok halfU64)
      (hopPos : config.hop_limit ≠ 0#u8)
      (timeoutPos : config.reassembly_timeout_ms ≠ 0#u64)
      (timeoutBound : config.reassembly_timeout_ms ≤ halfU64)
      (expiry4Lo : PATH_MTU_EXPIRY_MS ≤ config.path_mtu_expiry_ms.1)
      (expiry6Lo : PATH_MTU_EXPIRY_MIN6_MS ≤ config.path_mtu_expiry_ms.2)
      (mtuLo : buildMinMtu addrs6 ≤ config.mtu)
      (mtuHi : config.mtu ≤ LENGTH_MAX)
      (halfUsizeCall : core.num.Usize.MAX / 2#usize = ok halfUsize)
      (messagesPos : limits.messages ≠ 0#usize)
      (messagesBound : limits.messages ≤ halfUsize)
      (msgBytesLo : config.mtu ≤ limits.message_bytes)
      (msgBytesHi : limits.message_bytes ≤ LENGTH_MAX)
      (layoutCall : memory.layout limits = ok layout)
      (dataPlusHdrCall : layout.data_max + v4.HEADER = ok dataPlusHdr)
      (bad : ((limits.slots = 0#usize) || (dataPlusHdr < buildEmtuR config.mtu)) = true) :
      IpBuildRun mem config limits arenas addrs4 addrs6 groups4 groups6 none
  /-- The configuration asks to accept every address. -/
  | anyIp {halfU64 : U64} {halfUsize dataPlusHdr : Usize} {layout : memory.Layout}
      (halfU64Call : core.num.U64.MAX / 2#u64 = ok halfU64)
      (hopPos : config.hop_limit ≠ 0#u8)
      (timeoutPos : config.reassembly_timeout_ms ≠ 0#u64)
      (timeoutBound : config.reassembly_timeout_ms ≤ halfU64)
      (expiry4Lo : PATH_MTU_EXPIRY_MS ≤ config.path_mtu_expiry_ms.1)
      (expiry6Lo : PATH_MTU_EXPIRY_MIN6_MS ≤ config.path_mtu_expiry_ms.2)
      (mtuLo : buildMinMtu addrs6 ≤ config.mtu)
      (mtuHi : config.mtu ≤ LENGTH_MAX)
      (halfUsizeCall : core.num.Usize.MAX / 2#usize = ok halfUsize)
      (messagesPos : limits.messages ≠ 0#usize)
      (messagesBound : limits.messages ≤ halfUsize)
      (msgBytesLo : config.mtu ≤ limits.message_bytes)
      (msgBytesHi : limits.message_bytes ≤ LENGTH_MAX)
      (layoutCall : memory.layout limits = ok layout)
      (dataPlusHdrCall : layout.data_max + v4.HEADER = ok dataPlusHdr)
      (slotsPos : limits.slots ≠ 0#usize)
      (dataFits : buildEmtuR config.mtu ≤ dataPlusHdr)
      (anyIp : config.any_ip = true) :
      IpBuildRun mem config limits arenas addrs4 addrs6 groups4 groups6 none
  /-- An address is invalid. -/
  | badAddrs {layout : memory.Layout} {w : BuildChecksWitness}
      (checks : BuildChecksOk config limits addrs6 layout w)
      (addrsValid : Ip.addrs_valid mem addrs4 addrs6 = ok false) :
      IpBuildRun mem config limits arenas addrs4 addrs6 groups4 groups6 none
  /-- The arenas are too small for the limits. -/
  | newFailed {layout : memory.Layout} {w : BuildChecksWitness}
      (checks : BuildChecksOk config limits addrs6 layout w)
      (addrsValid : Ip.addrs_valid mem addrs4 addrs6 = ok true)
      (new : Ip.new mem config limits arenas = ok none) :
      IpBuildRun mem config limits arenas addrs4 addrs6 groups4 groups6 none
  /-- An address or a group was refused. -/
  | installFailed {layout : memory.Layout} {w : BuildChecksWitness}
      {ip0 ip1 ip2 ip3 ip4 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
      {ok1 ok2 ok3 : Bool}
      (checks : BuildChecksOk config limits addrs6 layout w)
      (addrsValid : Ip.addrs_valid mem addrs4 addrs6 = ok true)
      (new : Ip.new mem config limits arenas = ok (some ip0))
      (add4 : BuildAdd4Run mem addrs4 ip0 true 0#usize ip1 ok1)
      (add6 : BuildAdd6Run mem addrs6 ip1 ok1 0#usize ip2 ok2)
      (group4 : BuildGroup4Run mem groups4 ip2 ok2 0#usize ip3 ok3)
      (group6 : BuildGroup6Run mem groups6 ip3 ok3 0#usize ip4 false) :
      IpBuildRun mem config limits arenas addrs4 addrs6 groups4 groups6 none
  /-- Every check passed and every address and group was taken. -/
  | built {layout : memory.Layout} {w : BuildChecksWitness}
      {ip0 ip1 ip2 ip3 ip4 ip5 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
      {ok1 ok2 ok3 : Bool}
      (checks : BuildChecksOk config limits addrs6 layout w)
      (addrsValid : Ip.addrs_valid mem addrs4 addrs6 = ok true)
      (new : Ip.new mem config limits arenas = ok (some ip0))
      (add4 : BuildAdd4Run mem addrs4 ip0 true 0#usize ip1 ok1)
      (add6 : BuildAdd6Run mem addrs6 ip1 ok1 0#usize ip2 ok2)
      (group4 : BuildGroup4Run mem groups4 ip2 ok2 0#usize ip3 ok3)
      (group6 : BuildGroup6Run mem groups6 ip3 ok3 0#usize ip4 true)
      (configured : Ip.configured mem ip4 = ok ip5) :
      IpBuildRun mem config limits arenas addrs4 addrs6 groups4 groups6 (some ip5)

private theorem loop0_of_run
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {addrs4 : Slice Cidr4} {ip ipFinal : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {ok1 okFinal : Bool} {i : Usize}
    (r : BuildAdd4Run mem addrs4 ip ok1 i ipFinal okFinal) :
    Ip.build_loop0 mem addrs4 ip ok1 i = ok (ipFinal, okFinal) := by
  induction r with
  | done hfalse =>
    conv_lhs => rw [Ip.build_loop0]
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
  | @step ip ipFinal h ok1 okFinal added i iNext c hlt hok hidx hadd hinc _ ih =>
    conv_lhs => rw [Ip.build_loop0]
    subst hok
    simp only [hlt, decide_true, Bool.and_self, ↓reduceIte, hidx, hadd, Std.bind_ok,
      Std.uncurry_apply_pair]
    cases added <;> simp only [↓reduceIte, Bool.false_eq_true, Std.bind_ok, hinc] <;> exact ih

private theorem loop1_of_run
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {addrs6 : Slice Cidr6} {ip ipFinal : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {ok1 okFinal : Bool} {i : Usize}
    (r : BuildAdd6Run mem addrs6 ip ok1 i ipFinal okFinal) :
    Ip.build_loop1 mem addrs6 ip ok1 i = ok (ipFinal, okFinal) := by
  induction r with
  | done hfalse =>
    conv_lhs => rw [Ip.build_loop1]
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
  | @step ip ipFinal h ok1 okFinal added i iNext c hlt hok hidx hadd hinc _ ih =>
    conv_lhs => rw [Ip.build_loop1]
    subst hok
    simp only [hlt, decide_true, Bool.and_self, ↓reduceIte, hidx, hadd, Std.bind_ok,
      Std.uncurry_apply_pair]
    cases added <;> simp only [↓reduceIte, Bool.false_eq_true, Std.bind_ok, hinc] <;> exact ih

private theorem loop2_of_run
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {groups4 : Slice U32} {ip ipFinal : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {ok1 okFinal : Bool} {i : Usize}
    (r : BuildGroup4Run mem groups4 ip ok1 i ipFinal okFinal) :
    Ip.build_loop2 mem groups4 ip ok1 i = ok (ipFinal, okFinal) := by
  induction r with
  | done hfalse =>
    conv_lhs => rw [Ip.build_loop2]
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
  | @step ip ipFinal h ok1 okFinal joined i iNext g hlt hok hidx hjoin hinc _ ih =>
    conv_lhs => rw [Ip.build_loop2]
    subst hok
    simp only [hlt, decide_true, Bool.and_self, ↓reduceIte, hidx, hjoin, Std.bind_ok,
      Std.uncurry_apply_pair]
    cases joined <;> simp only [↓reduceIte, Bool.false_eq_true, Std.bind_ok, hinc] <;> exact ih

private theorem loop3_of_run
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {groups6 : Slice U128} {ip ipFinal : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {ok1 okFinal : Bool} {i : Usize}
    (r : BuildGroup6Run mem groups6 ip ok1 i ipFinal okFinal) :
    Ip.build_loop3 mem groups6 ip ok1 i = ok (ipFinal, okFinal) := by
  induction r with
  | done hfalse =>
    conv_lhs => rw [Ip.build_loop3]
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
  | @step ip ipFinal h ok1 okFinal joined i iNext g hlt hok hidx hjoin hinc _ ih =>
    conv_lhs => rw [Ip.build_loop3]
    subst hok
    simp only [hlt, decide_true, Bool.and_self, ↓reduceIte, hidx, hjoin, Std.bind_ok,
      Std.uncurry_apply_pair]
    cases joined <;> simp only [↓reduceIte, Bool.false_eq_true, Std.bind_ok, hinc] <;> exact ih

private theorem loop0_to_run
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (addrs4 : Slice Cidr4) :
    ∀ (rem : Nat) (ip ipFinal : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ok1 okFinal : Bool) (i : Usize),
      (Slice.len addrs4).val - i.val ≤ rem →
      Ip.build_loop0 mem addrs4 ip ok1 i = ok (ipFinal, okFinal) →
      BuildAdd4Run mem addrs4 ip ok1 i ipFinal okFinal := by
  intro rem
  induction rem with
  | zero =>
    intro ip ipFinal ok1 okFinal i hrem h
    have hfalse : ((i < Slice.len addrs4) && ok1) = false := by
      have hnot : ¬ (i < Slice.len addrs4) := by scalar_tac
      simp [hnot]
    conv_lhs at h => rw [Ip.build_loop0]
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .done hfalse
  | succ k ih =>
    intro ip ipFinal ok1 okFinal i hrem h
    conv_lhs at h => rw [Ip.build_loop0]
    cases hcond : ((i < Slice.len addrs4) && ok1) with
    | false =>
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .done hcond
    | true =>
      simp only [hcond, ↓reduceIte] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨hlt, hok⟩ := hcond
      subst hok
      obtain ⟨c, hidx, h⟩ := CodecMeaning.bind_eq_ok h
      obtain ⟨⟨added, host1⟩, hadd, h⟩ := CodecMeaning.bind_eq_ok h
      have hok2 : (if added = true then ok true else ok false) = ok added := by
        cases added <;> rfl
      simp only [Std.uncurry_apply_pair, hok2, Std.bind_ok] at h
      obtain ⟨iNext, hinc, h⟩ := CodecMeaning.bind_eq_ok h
      obtain ⟨v, hv, hvv⟩ := TableProofs.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by
        have h1 : i.val < (Slice.len addrs4).val := hlt
        have h2 : (Slice.len addrs4).val ≤ Usize.max := by scalar_tac
        scalar_tac))
      rw [hv, ok.injEq] at hinc
      subst hinc
      have h1 : (1#usize : Usize).val = 1 := rfl
      exact .step hlt rfl hidx hadd hv (ih { ip with host := host1 } ipFinal added okFinal v (by omega) h)

private theorem loop1_to_run
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (addrs6 : Slice Cidr6) :
    ∀ (rem : Nat) (ip ipFinal : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ok1 okFinal : Bool) (i : Usize),
      (Slice.len addrs6).val - i.val ≤ rem →
      Ip.build_loop1 mem addrs6 ip ok1 i = ok (ipFinal, okFinal) →
      BuildAdd6Run mem addrs6 ip ok1 i ipFinal okFinal := by
  intro rem
  induction rem with
  | zero =>
    intro ip ipFinal ok1 okFinal i hrem h
    have hfalse : ((i < Slice.len addrs6) && ok1) = false := by
      have hnot : ¬ (i < Slice.len addrs6) := by scalar_tac
      simp [hnot]
    conv_lhs at h => rw [Ip.build_loop1]
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .done hfalse
  | succ k ih =>
    intro ip ipFinal ok1 okFinal i hrem h
    conv_lhs at h => rw [Ip.build_loop1]
    cases hcond : ((i < Slice.len addrs6) && ok1) with
    | false =>
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .done hcond
    | true =>
      simp only [hcond, ↓reduceIte] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨hlt, hok⟩ := hcond
      subst hok
      obtain ⟨c, hidx, h⟩ := CodecMeaning.bind_eq_ok h
      obtain ⟨⟨added, host1⟩, hadd, h⟩ := CodecMeaning.bind_eq_ok h
      have hok2 : (if added = true then ok true else ok false) = ok added := by
        cases added <;> rfl
      simp only [Std.uncurry_apply_pair, hok2, Std.bind_ok] at h
      obtain ⟨iNext, hinc, h⟩ := CodecMeaning.bind_eq_ok h
      obtain ⟨v, hv, hvv⟩ := TableProofs.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by
        have h1 : i.val < (Slice.len addrs6).val := hlt
        have h2 : (Slice.len addrs6).val ≤ Usize.max := by scalar_tac
        scalar_tac))
      rw [hv, ok.injEq] at hinc
      subst hinc
      have h1 : (1#usize : Usize).val = 1 := rfl
      exact .step hlt rfl hidx hadd hv (ih { ip with host := host1 } ipFinal added okFinal v (by omega) h)

private theorem loop2_to_run
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (groups4 : Slice U32) :
    ∀ (rem : Nat) (ip ipFinal : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ok1 okFinal : Bool) (i : Usize),
      (Slice.len groups4).val - i.val ≤ rem →
      Ip.build_loop2 mem groups4 ip ok1 i = ok (ipFinal, okFinal) →
      BuildGroup4Run mem groups4 ip ok1 i ipFinal okFinal := by
  intro rem
  induction rem with
  | zero =>
    intro ip ipFinal ok1 okFinal i hrem h
    have hfalse : ((i < Slice.len groups4) && ok1) = false := by
      have hnot : ¬ (i < Slice.len groups4) := by scalar_tac
      simp [hnot]
    conv_lhs at h => rw [Ip.build_loop2]
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .done hfalse
  | succ k ih =>
    intro ip ipFinal ok1 okFinal i hrem h
    conv_lhs at h => rw [Ip.build_loop2]
    cases hcond : ((i < Slice.len groups4) && ok1) with
    | false =>
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .done hcond
    | true =>
      simp only [hcond, ↓reduceIte] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨hlt, hok⟩ := hcond
      subst hok
      obtain ⟨g, hidx, h⟩ := CodecMeaning.bind_eq_ok h
      obtain ⟨⟨joined, host1⟩, hjoin, h⟩ := CodecMeaning.bind_eq_ok h
      have hok2 : (if joined = true then ok true else ok false) = ok joined := by
        cases joined <;> rfl
      simp only [Std.uncurry_apply_pair, hok2, Std.bind_ok] at h
      obtain ⟨iNext, hinc, h⟩ := CodecMeaning.bind_eq_ok h
      obtain ⟨v, hv, hvv⟩ := TableProofs.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by
        have h1 : i.val < (Slice.len groups4).val := hlt
        have h2 : (Slice.len groups4).val ≤ Usize.max := by scalar_tac
        scalar_tac))
      rw [hv, ok.injEq] at hinc
      subst hinc
      have h1 : (1#usize : Usize).val = 1 := rfl
      exact .step hlt rfl hidx hjoin hv (ih { ip with host := host1 } ipFinal joined okFinal v (by omega) h)

private theorem loop3_to_run
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (groups6 : Slice U128) :
    ∀ (rem : Nat) (ip ipFinal : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ok1 okFinal : Bool) (i : Usize),
      (Slice.len groups6).val - i.val ≤ rem →
      Ip.build_loop3 mem groups6 ip ok1 i = ok (ipFinal, okFinal) →
      BuildGroup6Run mem groups6 ip ok1 i ipFinal okFinal := by
  intro rem
  induction rem with
  | zero =>
    intro ip ipFinal ok1 okFinal i hrem h
    have hfalse : ((i < Slice.len groups6) && ok1) = false := by
      have hnot : ¬ (i < Slice.len groups6) := by scalar_tac
      simp [hnot]
    conv_lhs at h => rw [Ip.build_loop3]
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .done hfalse
  | succ k ih =>
    intro ip ipFinal ok1 okFinal i hrem h
    conv_lhs at h => rw [Ip.build_loop3]
    cases hcond : ((i < Slice.len groups6) && ok1) with
    | false =>
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .done hcond
    | true =>
      simp only [hcond, ↓reduceIte] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨hlt, hok⟩ := hcond
      subst hok
      obtain ⟨g, hidx, h⟩ := CodecMeaning.bind_eq_ok h
      obtain ⟨⟨joined, host1⟩, hjoin, h⟩ := CodecMeaning.bind_eq_ok h
      have hok2 : (if joined = true then ok true else ok false) = ok joined := by
        cases joined <;> rfl
      simp only [Std.uncurry_apply_pair, hok2, Std.bind_ok] at h
      obtain ⟨iNext, hinc, h⟩ := CodecMeaning.bind_eq_ok h
      obtain ⟨v, hv, hvv⟩ := TableProofs.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by
        have h1 : i.val < (Slice.len groups6).val := hlt
        have h2 : (Slice.len groups6).val ≤ Usize.max := by scalar_tac
        scalar_tac))
      rw [hv, ok.injEq] at hinc
      subst hinc
      have h1 : (1#usize : Usize).val = 1 := rfl
      exact .step hlt rfl hidx hjoin hv (ih { ip with host := host1 } ipFinal joined okFinal v (by omega) h)

private theorem is_empty_eq (s : Slice Cidr6) :
    core.slice.Slice.is_empty s = ok (decide (Slice.len s = 0#usize)) := by
  unfold core.slice.Slice.is_empty
  congr 1
  apply decide_eq_decide.mpr
  constructor
  · intro h
    apply UScalar.eq_of_val_eq
    simpa [Slice.len] using h
  · intro h
    have hv := congrArg UScalar.val h
    simpa [Slice.len] using hv

private theorem emtu_r_eq (mtu : Usize) :
    memory.emtu_r mtu = ok (buildEmtuR mtu) := by
  rw [IpLayerReassembles.emtu_r_eq]
  unfold buildEmtuR
  by_cases h : mtu > 576#usize <;> simp [h]

theorem ip_build_to_run
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (config : Config) (limits : memory.Limits)
    (arenas : memory.Arenas M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (addrs4 : Slice Cidr4) (addrs6 : Slice Cidr6)
    (groups4 : Slice U32) (groups6 : Slice U128)
    (res : Option (Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6))
    (h : Ip.build mem config limits arenas addrs4 addrs6 groups4 groups6 = ok res) :
    IpBuildRun mem config limits arenas addrs4 addrs6 groups4 groups6 res := by
  unfold Ip.build at h
  obtain ⟨halfU64, hhalf64, h⟩ := CodecMeaning.bind_eq_ok h
  rcases hexp : config.path_mtu_expiry_ms with ⟨exp4, exp6⟩
  rw [hexp] at h
  simp only [Std.uncurry_apply_pair] at h
  cases hc1 : (((((config.hop_limit = 0#u8) || (config.reassembly_timeout_ms = 0#u64)) ||
      (config.reassembly_timeout_ms > halfU64)) ||
      (exp4 < PATH_MTU_EXPIRY_MS)) ||
      (exp6 < PATH_MTU_EXPIRY_MIN6_MS)) with
  | true =>
    simp only [hc1, ↓reduceIte, ok.injEq] at h; subst h
    exact .badTimeout hhalf64 (by simpa [hexp] using hc1)
  | false =>
    simp only [hc1, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hc1
    have hhop : config.hop_limit ≠ 0#u8 := hc1.1.1.1.1
    have htoPos : config.reassembly_timeout_ms ≠ 0#u64 := hc1.1.1.1.2
    have htoLe : config.reassembly_timeout_ms ≤ halfU64 := by
      have : ¬ (halfU64.val < config.reassembly_timeout_ms.val) := hc1.1.1.2
      show config.reassembly_timeout_ms.val ≤ halfU64.val; omega
    have hexp4Lo : PATH_MTU_EXPIRY_MS ≤ config.path_mtu_expiry_ms.1 := by
      rw [hexp]
      have : ¬ (exp4.val < PATH_MTU_EXPIRY_MS.val) := hc1.1.2
      show PATH_MTU_EXPIRY_MS.val ≤ exp4.val; omega
    have hexp6Lo : PATH_MTU_EXPIRY_MIN6_MS ≤ config.path_mtu_expiry_ms.2 := by
      rw [hexp]
      have : ¬ (exp6.val < PATH_MTU_EXPIRY_MIN6_MS.val) := hc1.2
      show PATH_MTU_EXPIRY_MIN6_MS.val ≤ exp6.val; omega
    rw [is_empty_eq, Std.bind_ok] at h
    have hifMin : (if decide (Slice.len addrs6 = 0#usize) = true then ok 576#usize else ok v6.MTU_MIN) =
        ok (buildMinMtu addrs6) := by
      unfold buildMinMtu; by_cases he : Slice.len addrs6 = 0#usize <;> simp [he]
    rw [hifMin, Std.bind_ok] at h
    cases hc2 : ((config.mtu < buildMinMtu addrs6) || (config.mtu > LENGTH_MAX)) with
    | true =>
      simp only [hc2, ↓reduceIte, ok.injEq] at h; subst h
      exact .badMtu hhalf64 hhop htoPos htoLe hexp4Lo hexp6Lo hc2
    | false =>
      simp only [hc2, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hc2
      have hmtuLo : buildMinMtu addrs6 ≤ config.mtu := by
        have : ¬ (config.mtu.val < (buildMinMtu addrs6).val) := hc2.1
        show (buildMinMtu addrs6).val ≤ config.mtu.val; omega
      have hmtuHi : config.mtu ≤ LENGTH_MAX := by
        have : ¬ (LENGTH_MAX.val < config.mtu.val) := hc2.2
        show config.mtu.val ≤ LENGTH_MAX.val; omega
      obtain ⟨halfUsize, hhalfU, h⟩ := CodecMeaning.bind_eq_ok h
      cases hc3 : ((limits.messages = 0#usize) || (limits.messages > halfUsize)) with
      | true =>
        simp only [hc3, ↓reduceIte, ok.injEq] at h; subst h
        exact .badMessages hhalf64 hhop htoPos htoLe hexp4Lo hexp6Lo hmtuLo hmtuHi hhalfU hc3
      | false =>
        simp only [hc3, Bool.false_eq_true, ↓reduceIte] at h
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hc3
        have hmsgPos : limits.messages ≠ 0#usize := hc3.1
        have hmsgLe : limits.messages ≤ halfUsize := by
          have : ¬ (halfUsize.val < limits.messages.val) := hc3.2
          show limits.messages.val ≤ halfUsize.val; omega
        cases hc4 : ((limits.message_bytes < config.mtu) || (limits.message_bytes > LENGTH_MAX)) with
        | true =>
          simp only [hc4, ↓reduceIte, ok.injEq] at h; subst h
          exact .badMessageBytes hhalf64 hhop htoPos htoLe hexp4Lo hexp6Lo hmtuLo hmtuHi hhalfU hmsgPos hmsgLe hc4
        | false =>
          simp only [hc4, Bool.false_eq_true, ↓reduceIte] at h
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hc4
          have hmbLo : config.mtu ≤ limits.message_bytes := by
            have : ¬ (limits.message_bytes.val < config.mtu.val) := hc4.1
            show config.mtu.val ≤ limits.message_bytes.val; omega
          have hmbHi : limits.message_bytes ≤ LENGTH_MAX := by
            have : ¬ (LENGTH_MAX.val < limits.message_bytes.val) := hc4.2
            show limits.message_bytes.val ≤ LENGTH_MAX.val; omega
          obtain ⟨b1, hre, h⟩ := CodecMeaning.bind_eq_ok h
          obtain ⟨layout, dataPlusHdr, e, hlay, hdp, hem, rfl⟩ := IpLayerReassembles.reassembles_inv hre
          obtain rfl : e = buildEmtuR config.mtu := Result.ok_injective (hem.symm.trans (emtu_r_eq _))
          rw [IpLayerReassembles.reassembles_bool] at h
          cases hc5 : ((limits.slots = 0#usize) || (dataPlusHdr < buildEmtuR config.mtu)) with
          | true =>
            simp only [hc5, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h
            exact .badReasm hhalf64 hhop htoPos htoLe hexp4Lo hexp6Lo hmtuLo hmtuHi hhalfU hmsgPos hmsgLe
              hmbLo hmbHi hlay hdp hc5
          | false =>
            simp only [hc5, Bool.not_false, ↓reduceIte] at h
            simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hc5
            have hslotsPos : limits.slots ≠ 0#usize := hc5.1
            have hdataFits : buildEmtuR config.mtu ≤ dataPlusHdr := by
              have : ¬ (dataPlusHdr.val < (buildEmtuR config.mtu).val) := hc5.2
              show (buildEmtuR config.mtu).val ≤ dataPlusHdr.val; omega
            cases hany : config.any_ip with
            | true =>
              simp only [hany, ↓reduceIte, ok.injEq] at h; subst h
              exact .anyIp hhalf64 hhop htoPos htoLe hexp4Lo hexp6Lo hmtuLo hmtuHi hhalfU hmsgPos hmsgLe
                hmbLo hmbHi hlay hdp hslotsPos hdataFits hany
            | false =>
              simp only [hany, Bool.false_eq_true, ↓reduceIte] at h
              let w : BuildChecksWitness := { halfU64, halfUsize, dataPlusHdr }
              have hchecks : BuildChecksOk config limits addrs6 layout w := {
                halfU64Call := hhalf64
                hopPos := hhop
                timeoutPos := htoPos
                timeoutBound := htoLe
                expiry4Lo := hexp4Lo
                expiry6Lo := hexp6Lo
                mtuLo := hmtuLo
                mtuHi := hmtuHi
                halfUsizeCall := hhalfU
                messagesPos := hmsgPos
                messagesBound := hmsgLe
                msgBytesLo := hmbLo
                msgBytesHi := hmbHi
                layoutCall := hlay
                dataPlusHdrCall := hdp
                slotsPos := hslotsPos
                dataFits := hdataFits
                notAnyIp := hany
              }
              obtain ⟨b1, hvalid, h⟩ := CodecMeaning.bind_eq_ok h
              cases b1 with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h
                exact .badAddrs hchecks hvalid
              | true =>
                simp only [↓reduceIte] at h
                obtain ⟨o, hnew, h⟩ := CodecMeaning.bind_eq_ok h
                cases o with
                | none =>
                  simp only [ok.injEq] at h; subst h
                  exact .newFailed hchecks hvalid hnew
                | some ip0 =>
                  dsimp only at h
                  obtain ⟨⟨ip1, ok1⟩, hl0, h⟩ := CodecMeaning.bind_eq_ok h
                  obtain ⟨⟨ip2, ok2⟩, hl1, h⟩ := CodecMeaning.bind_eq_ok h
                  obtain ⟨⟨ip3, ok3⟩, hl2, h⟩ := CodecMeaning.bind_eq_ok h
                  obtain ⟨⟨ip4, ok4⟩, hl3, h⟩ := CodecMeaning.bind_eq_ok h
                  have hr0 := loop0_to_run mem addrs4 (Slice.len addrs4).val ip0 ip1 true ok1 0#usize (by omega) hl0
                  have hr1 := loop1_to_run mem addrs6 (Slice.len addrs6).val ip1 ip2 ok1 ok2 0#usize (by omega) hl1
                  have hr2 := loop2_to_run mem groups4 (Slice.len groups4).val ip2 ip3 ok2 ok3 0#usize (by omega) hl2
                  have hr3 := loop3_to_run mem groups6 (Slice.len groups6).val ip3 ip4 ok3 ok4 0#usize (by omega) hl3
                  cases ok4 with
                  | false =>
                    simp only [Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
                    subst h
                    exact .installFailed hchecks hvalid hnew hr0 hr1 hr2 hr3
                  | true =>
                    simp only [Std.uncurry_apply_pair, ↓reduceIte] at h
                    obtain ⟨ip5, hcfg, h⟩ := CodecMeaning.bind_eq_ok h
                    obtain rfl := Result.ok_injective h
                    exact .built hchecks hvalid hnew hr0 hr1 hr2 hr3 hcfg

private theorem build_after_checks
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (config : Config) (limits : memory.Limits)
    (arenas : memory.Arenas M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (addrs4 : Slice Cidr4) (addrs6 : Slice Cidr6)
    (groups4 : Slice U32) (groups6 : Slice U128)
    {layout : memory.Layout} {w : BuildChecksWitness}
    (hc : BuildChecksOk config limits addrs6 layout w) :
    Ip.build mem config limits arenas addrs4 addrs6 groups4 groups6 =
      (do
        let b1 ← Ip.addrs_valid mem addrs4 addrs6
        if b1 then do
          let o ← Ip.new mem config limits arenas
          match o with
          | none => ok none
          | some ip =>
            let (ip1, ok1) ← Ip.build_loop0 mem addrs4 ip true 0#usize
            let (ip2, ok2) ← Ip.build_loop1 mem addrs6 ip1 ok1 0#usize
            let (ip3, ok3) ← Ip.build_loop2 mem groups4 ip2 ok2 0#usize
            let (ip4, ok4) ← Ip.build_loop3 mem groups6 ip3 ok3 0#usize
            if ok4 then do
              let ip5 ← Ip.configured mem ip4
              ok (some ip5)
            else ok none
        else ok none) := by
  have h1 : ¬ (config.reassembly_timeout_ms > w.halfU64) := by
    have : config.reassembly_timeout_ms.val ≤ w.halfU64.val := hc.timeoutBound; scalar_tac
  have he4 : ¬ (config.path_mtu_expiry_ms.1 < PATH_MTU_EXPIRY_MS) := by
    have : PATH_MTU_EXPIRY_MS.val ≤ config.path_mtu_expiry_ms.1.val := hc.expiry4Lo; scalar_tac
  have he6 : ¬ (config.path_mtu_expiry_ms.2 < PATH_MTU_EXPIRY_MIN6_MS) := by
    have : PATH_MTU_EXPIRY_MIN6_MS.val ≤ config.path_mtu_expiry_ms.2.val := hc.expiry6Lo; scalar_tac
  have h2 : ¬ (config.mtu < buildMinMtu addrs6) := by
    have : (buildMinMtu addrs6).val ≤ config.mtu.val := hc.mtuLo; scalar_tac
  have h3 : ¬ (config.mtu > LENGTH_MAX) := by
    have : config.mtu.val ≤ LENGTH_MAX.val := hc.mtuHi; scalar_tac
  have h4 : ¬ (limits.messages > w.halfUsize) := by
    have : limits.messages.val ≤ w.halfUsize.val := hc.messagesBound; scalar_tac
  have h5 : ¬ (limits.message_bytes < config.mtu) := by
    have : config.mtu.val ≤ limits.message_bytes.val := hc.msgBytesLo; scalar_tac
  have h6 : ¬ (limits.message_bytes > LENGTH_MAX) := by
    have : limits.message_bytes.val ≤ LENGTH_MAX.val := hc.msgBytesHi; scalar_tac
  have h7 : ¬ (w.dataPlusHdr < buildEmtuR config.mtu) := by
    have : (buildEmtuR config.mtu).val ≤ w.dataPlusHdr.val := hc.dataFits; scalar_tac
  have hifMin : (if decide (Slice.len addrs6 = 0#usize) = true then ok 576#usize else ok v6.MTU_MIN) =
      ok (buildMinMtu addrs6) := by
    unfold buildMinMtu; by_cases he : Slice.len addrs6 = 0#usize <;> simp [he]
  unfold Ip.build
  rw [hc.halfU64Call, Std.bind_ok]
  rcases hexp : config.path_mtu_expiry_ms with ⟨exp4, exp6⟩
  rw [hexp] at he4 he6
  simp only [Std.uncurry_apply_pair, hc.hopPos, hc.timeoutPos, h1, he4, he6, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rw [is_empty_eq, Std.bind_ok, hifMin, Std.bind_ok]
  simp only [h2, h3, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rw [hc.halfUsizeCall, Std.bind_ok]
  simp only [hc.messagesPos, h4, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  simp only [h5, h6, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rw [IpLayerReassembles.reassembles_of_layout hc.layoutCall hc.dataPlusHdrCall (emtu_r_eq _), Std.bind_ok,
    IpLayerReassembles.reassembles_bool]
  simp only [hc.slotsPos, h7, decide_false, Bool.or_false, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
    hc.notAnyIp]
  rfl

theorem ip_build_of_run
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (config : Config) (limits : memory.Limits)
    (arenas : memory.Arenas M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (addrs4 : Slice Cidr4) (addrs6 : Slice Cidr6)
    (groups4 : Slice U32) (groups6 : Slice U128)
    (res : Option (Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6))
    (r : IpBuildRun mem config limits arenas addrs4 addrs6 groups4 groups6 res) :
    Ip.build mem config limits arenas addrs4 addrs6 groups4 groups6 = ok res := by
  have hifMin : (if decide (Slice.len addrs6 = 0#usize) = true then ok 576#usize else ok v6.MTU_MIN) =
      ok (buildMinMtu addrs6) := by
    unfold buildMinMtu; by_cases he : Slice.len addrs6 = 0#usize <;> simp [he]
  cases r with
  | badTimeout hhalf64 hbad =>
    unfold Ip.build
    rw [hhalf64, Std.bind_ok]
    rcases hexp : config.path_mtu_expiry_ms with ⟨exp4, exp6⟩
    rw [hexp] at hbad
    simp only [Std.uncurry_apply_pair, hbad, ↓reduceIte]
  | @badMtu halfU64 hhalf64 hhop htoPos htoLe hexp4Lo hexp6Lo hbad =>
    have h1 : ¬ (config.reassembly_timeout_ms > halfU64) := by
      have : config.reassembly_timeout_ms.val ≤ halfU64.val := htoLe; scalar_tac
    have he4 : ¬ (config.path_mtu_expiry_ms.1 < PATH_MTU_EXPIRY_MS) := by
      have : PATH_MTU_EXPIRY_MS.val ≤ config.path_mtu_expiry_ms.1.val := hexp4Lo; scalar_tac
    have he6 : ¬ (config.path_mtu_expiry_ms.2 < PATH_MTU_EXPIRY_MIN6_MS) := by
      have : PATH_MTU_EXPIRY_MIN6_MS.val ≤ config.path_mtu_expiry_ms.2.val := hexp6Lo; scalar_tac
    unfold Ip.build
    rw [hhalf64, Std.bind_ok]
    rcases hexp : config.path_mtu_expiry_ms with ⟨exp4, exp6⟩
    rw [hexp] at he4 he6
    simp only [Std.uncurry_apply_pair, hhop, htoPos, h1, he4, he6, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    rw [is_empty_eq, Std.bind_ok, hifMin, Std.bind_ok]
    simp only [hbad, ↓reduceIte]
  | @badMessages halfU64 halfU hhalf64 hhop htoPos htoLe hexp4Lo hexp6Lo hmtuLo hmtuHi hhalfU hbad =>
    have h1 : ¬ (config.reassembly_timeout_ms > halfU64) := by
      have : config.reassembly_timeout_ms.val ≤ halfU64.val := htoLe; scalar_tac
    have he4 : ¬ (config.path_mtu_expiry_ms.1 < PATH_MTU_EXPIRY_MS) := by
      have : PATH_MTU_EXPIRY_MS.val ≤ config.path_mtu_expiry_ms.1.val := hexp4Lo; scalar_tac
    have he6 : ¬ (config.path_mtu_expiry_ms.2 < PATH_MTU_EXPIRY_MIN6_MS) := by
      have : PATH_MTU_EXPIRY_MIN6_MS.val ≤ config.path_mtu_expiry_ms.2.val := hexp6Lo; scalar_tac
    have h2 : ¬ (config.mtu < buildMinMtu addrs6) := by
      have : (buildMinMtu addrs6).val ≤ config.mtu.val := hmtuLo; scalar_tac
    have h3 : ¬ (config.mtu > LENGTH_MAX) := by
      have : config.mtu.val ≤ LENGTH_MAX.val := hmtuHi; scalar_tac
    unfold Ip.build
    rw [hhalf64, Std.bind_ok]
    rcases hexp : config.path_mtu_expiry_ms with ⟨exp4, exp6⟩
    rw [hexp] at he4 he6
    simp only [Std.uncurry_apply_pair, hhop, htoPos, h1, he4, he6, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    rw [is_empty_eq, Std.bind_ok, hifMin, Std.bind_ok]
    simp only [h2, h3, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    rw [hhalfU, Std.bind_ok]
    simp only [hbad, ↓reduceIte]
  | @badMessageBytes halfU64 halfU hhalf64 hhop htoPos htoLe hexp4Lo hexp6Lo hmtuLo hmtuHi hhalfU hmsgPos hmsgLe hbad =>
    have h1 : ¬ (config.reassembly_timeout_ms > halfU64) := by
      have : config.reassembly_timeout_ms.val ≤ halfU64.val := htoLe; scalar_tac
    have he4 : ¬ (config.path_mtu_expiry_ms.1 < PATH_MTU_EXPIRY_MS) := by
      have : PATH_MTU_EXPIRY_MS.val ≤ config.path_mtu_expiry_ms.1.val := hexp4Lo; scalar_tac
    have he6 : ¬ (config.path_mtu_expiry_ms.2 < PATH_MTU_EXPIRY_MIN6_MS) := by
      have : PATH_MTU_EXPIRY_MIN6_MS.val ≤ config.path_mtu_expiry_ms.2.val := hexp6Lo; scalar_tac
    have h2 : ¬ (config.mtu < buildMinMtu addrs6) := by
      have : (buildMinMtu addrs6).val ≤ config.mtu.val := hmtuLo; scalar_tac
    have h3 : ¬ (config.mtu > LENGTH_MAX) := by
      have : config.mtu.val ≤ LENGTH_MAX.val := hmtuHi; scalar_tac
    have h4 : ¬ (limits.messages > halfU) := by
      have : limits.messages.val ≤ halfU.val := hmsgLe; scalar_tac
    unfold Ip.build
    rw [hhalf64, Std.bind_ok]
    rcases hexp : config.path_mtu_expiry_ms with ⟨exp4, exp6⟩
    rw [hexp] at he4 he6
    simp only [Std.uncurry_apply_pair, hhop, htoPos, h1, he4, he6, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    rw [is_empty_eq, Std.bind_ok, hifMin, Std.bind_ok]
    simp only [h2, h3, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    rw [hhalfU, Std.bind_ok]
    simp only [hmsgPos, h4, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    simp only [hbad, ↓reduceIte]
  | @badReasm halfU64 halfU layout dp hhalf64 hhop htoPos htoLe hexp4Lo hexp6Lo hmtuLo hmtuHi hhalfU hmsgPos hmsgLe hmbLo hmbHi hlay hdp hbad =>
    have h1 : ¬ (config.reassembly_timeout_ms > halfU64) := by
      have : config.reassembly_timeout_ms.val ≤ halfU64.val := htoLe; scalar_tac
    have he4 : ¬ (config.path_mtu_expiry_ms.1 < PATH_MTU_EXPIRY_MS) := by
      have : PATH_MTU_EXPIRY_MS.val ≤ config.path_mtu_expiry_ms.1.val := hexp4Lo; scalar_tac
    have he6 : ¬ (config.path_mtu_expiry_ms.2 < PATH_MTU_EXPIRY_MIN6_MS) := by
      have : PATH_MTU_EXPIRY_MIN6_MS.val ≤ config.path_mtu_expiry_ms.2.val := hexp6Lo; scalar_tac
    have h2 : ¬ (config.mtu < buildMinMtu addrs6) := by
      have : (buildMinMtu addrs6).val ≤ config.mtu.val := hmtuLo; scalar_tac
    have h3 : ¬ (config.mtu > LENGTH_MAX) := by
      have : config.mtu.val ≤ LENGTH_MAX.val := hmtuHi; scalar_tac
    have h4 : ¬ (limits.messages > halfU) := by
      have : limits.messages.val ≤ halfU.val := hmsgLe; scalar_tac
    have h5 : ¬ (limits.message_bytes < config.mtu) := by
      have : config.mtu.val ≤ limits.message_bytes.val := hmbLo; scalar_tac
    have h6 : ¬ (limits.message_bytes > LENGTH_MAX) := by
      have : limits.message_bytes.val ≤ LENGTH_MAX.val := hmbHi; scalar_tac
    unfold Ip.build
    rw [hhalf64, Std.bind_ok]
    rcases hexp : config.path_mtu_expiry_ms with ⟨exp4, exp6⟩
    rw [hexp] at he4 he6
    simp only [Std.uncurry_apply_pair, hhop, htoPos, h1, he4, he6, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    rw [is_empty_eq, Std.bind_ok, hifMin, Std.bind_ok]
    simp only [h2, h3, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    rw [hhalfU, Std.bind_ok]
    simp only [hmsgPos, h4, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    simp only [h5, h6, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    rw [IpLayerReassembles.reassembles_of_layout hlay hdp (emtu_r_eq _), Std.bind_ok,
      IpLayerReassembles.reassembles_bool]
    simp only [hbad, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  | @anyIp halfU64 halfU dp layout hhalf64 hhop htoPos htoLe hexp4Lo hexp6Lo hmtuLo hmtuHi hhalfU hmsgPos hmsgLe hmbLo hmbHi hlay hdp hslotsPos hdataFits hany =>
    have h1 : ¬ (config.reassembly_timeout_ms > halfU64) := by
      have : config.reassembly_timeout_ms.val ≤ halfU64.val := htoLe; scalar_tac
    have he4 : ¬ (config.path_mtu_expiry_ms.1 < PATH_MTU_EXPIRY_MS) := by
      have : PATH_MTU_EXPIRY_MS.val ≤ config.path_mtu_expiry_ms.1.val := hexp4Lo; scalar_tac
    have he6 : ¬ (config.path_mtu_expiry_ms.2 < PATH_MTU_EXPIRY_MIN6_MS) := by
      have : PATH_MTU_EXPIRY_MIN6_MS.val ≤ config.path_mtu_expiry_ms.2.val := hexp6Lo; scalar_tac
    have h2 : ¬ (config.mtu < buildMinMtu addrs6) := by
      have : (buildMinMtu addrs6).val ≤ config.mtu.val := hmtuLo; scalar_tac
    have h3 : ¬ (config.mtu > LENGTH_MAX) := by
      have : config.mtu.val ≤ LENGTH_MAX.val := hmtuHi; scalar_tac
    have h4 : ¬ (limits.messages > halfU) := by
      have : limits.messages.val ≤ halfU.val := hmsgLe; scalar_tac
    have h5 : ¬ (limits.message_bytes < config.mtu) := by
      have : config.mtu.val ≤ limits.message_bytes.val := hmbLo; scalar_tac
    have h6 : ¬ (limits.message_bytes > LENGTH_MAX) := by
      have : limits.message_bytes.val ≤ LENGTH_MAX.val := hmbHi; scalar_tac
    have h7 : ¬ (dp < buildEmtuR config.mtu) := by
      have : (buildEmtuR config.mtu).val ≤ dp.val := hdataFits; scalar_tac
    unfold Ip.build
    rw [hhalf64, Std.bind_ok]
    rcases hexp : config.path_mtu_expiry_ms with ⟨exp4, exp6⟩
    rw [hexp] at he4 he6
    simp only [Std.uncurry_apply_pair, hhop, htoPos, h1, he4, he6, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    rw [is_empty_eq, Std.bind_ok, hifMin, Std.bind_ok]
    simp only [h2, h3, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    rw [hhalfU, Std.bind_ok]
    simp only [hmsgPos, h4, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    simp only [h5, h6, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    rw [IpLayerReassembles.reassembles_of_layout hlay hdp (emtu_r_eq _), Std.bind_ok,
      IpLayerReassembles.reassembles_bool]
    simp only [hslotsPos, h7, decide_false, Bool.or_false, Bool.not_false, ↓reduceIte]
    simp only [hany, ↓reduceIte]
  | badAddrs hc hvalid =>
    rw [build_after_checks mem config limits arenas addrs4 addrs6 groups4 groups6 hc, hvalid, Std.bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
  | newFailed hc hvalid hnew =>
    rw [build_after_checks mem config limits arenas addrs4 addrs6 groups4 groups6 hc, hvalid, Std.bind_ok]
    simp only [↓reduceIte, hnew, Std.bind_ok]
  | installFailed hc hvalid hnew hr0 hr1 hr2 hr3 =>
    rw [build_after_checks mem config limits arenas addrs4 addrs6 groups4 groups6 hc, hvalid, Std.bind_ok]
    simp only [↓reduceIte, hnew, Std.bind_ok,
      loop0_of_run mem hr0, loop1_of_run mem hr1, loop2_of_run mem hr2, loop3_of_run mem hr3,
      Std.uncurry_apply_pair, Bool.false_eq_true]
  | built hc hvalid hnew hr0 hr1 hr2 hr3 hcfg =>
    rw [build_after_checks mem config limits arenas addrs4 addrs6 groups4 groups6 hc, hvalid, Std.bind_ok]
    simp only [↓reduceIte, hnew, Std.bind_ok,
      loop0_of_run mem hr0, loop1_of_run mem hr1, loop2_of_run mem hr2, loop3_of_run mem hr3,
      Std.uncurry_apply_pair, hcfg]

/-- Characterization of `Ip::build` in terms of `IpBuildRun`. -/
theorem ip_build_effect
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (config : Config) (limits : memory.Limits)
    (arenas : memory.Arenas M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (addrs4 : Slice Cidr4) (addrs6 : Slice Cidr6)
    (groups4 : Slice U32) (groups6 : Slice U128)
    (res : Option (Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)) :
    Ip.build mem config limits arenas addrs4 addrs6 groups4 groups6 = ok res ↔
      IpBuildRun mem config limits arenas addrs4 addrs6 groups4 groups6 res :=
  ⟨ip_build_to_run mem config limits arenas addrs4 addrs6 groups4 groups6 res,
   ip_build_of_run mem config limits arenas addrs4 addrs6 groups4 groups6 res⟩

/-- Corollary: when all four initial address/group slices are empty and all checks pass,
    `Ip.build` returns `some ipCfg` directly from `Ip.new = ok (some ip0)` and
    `Ip.configured mem ip0 = ok ipCfg`. -/
theorem ip_build_empty_of_new_and_configured
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (config : Config) (limits : memory.Limits)
    (arenas : memory.Arenas M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (addrs4 : Slice Cidr4) (addrs6 : Slice Cidr6)
    (groups4 : Slice U32) (groups6 : Slice U128)
    {layout : memory.Layout} {w : BuildChecksWitness}
    {ip0 ipCfg : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (h4 : Slice.len addrs4 = 0#usize)
    (h6 : Slice.len addrs6 = 0#usize)
    (hg4 : Slice.len groups4 = 0#usize)
    (hg6 : Slice.len groups6 = 0#usize)
    (hchecks : BuildChecksOk config limits addrs6 layout w)
    (hvalid : Ip.addrs_valid mem addrs4 addrs6 = ok true)
    (hnew : Ip.new mem config limits arenas = ok (some ip0))
    (hcfg : Ip.configured mem ip0 = ok ipCfg) :
    Ip.build mem config limits arenas addrs4 addrs6 groups4 groups6 = ok (some ipCfg) :=
  ip_build_of_run mem config limits arenas addrs4 addrs6 groups4 groups6 (some ipCfg)
    (.built hchecks hvalid hnew
      (.done (by simp [h4]))
      (.done (by simp [h6]))
      (.done (by simp [hg4]))
      (.done (by simp [hg6]))
      hcfg)

end IpEffect
