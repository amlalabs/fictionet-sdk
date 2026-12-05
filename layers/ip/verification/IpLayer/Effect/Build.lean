import FictionetLayerIp

/-! # `Ip::build`, the one place proofs read it

Effect relations characterizing the configuration validation, `Ip.new` call,
four address/group installation loops, and final `Ip.configured` call in
`Ip.build`. All callees (`memory.layout`, `Ip.addrs_valid`, `Ip.new`,
`Host.add4`, `Host.add6`, `Host.join_group4`, `Host.join_group6`,
`Ip.configured`) appear directly as premises without unfolding them. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

private theorem bind_ok_elim {α β : Type _} {m : Result α} {f : α → Result β} {y : β}
    (h : (do let x ← m; f x) = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases m with
  | ret a => exact ⟨a, rfl, by simpa only [Std.bind_ok] using h⟩
  | vis _ _ => simp at h
  | div => simp at h

private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

/-- Inductive effect relation of `Ip.build_loop0` (installing IPv4 addresses). -/
inductive BuildAdd4Run
    {M A4 A6 R4 R6 Sl Re Ms Mb : Type _}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (addrs4 : Slice Cidr4) :
    Ip M A4 A6 R4 R6 Sl Re Ms Mb → Bool → Usize → Ip M A4 A6 R4 R6 Sl Re Ms Mb → Bool → Prop
  | done {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb} {ok1 : Bool} {i : Usize} :
      ((i < Slice.len addrs4) && ok1) = false →
      BuildAdd4Run mem addrs4 ip ok1 i ip ok1
  | step {ip ipFinal : Ip M A4 A6 R4 R6 Sl Re Ms Mb} {h : Host M A4 A6 R4 R6 Sl Re Ms Mb}
      {ok1 okFinal added : Bool} {i iNext : Usize} {c : Cidr4} :
      i < Slice.len addrs4 →
      ok1 = true →
      Slice.index_usize addrs4 i = ok c →
      Host.add4 mem ip.host c = ok (added, h) →
      i + 1#usize = ok iNext →
      BuildAdd4Run mem addrs4 { ip with host := h } added iNext ipFinal okFinal →
      BuildAdd4Run mem addrs4 ip ok1 i ipFinal okFinal

/-- Inductive effect relation of `Ip.build_loop1` (installing IPv6 addresses). -/
inductive BuildAdd6Run
    {M A4 A6 R4 R6 Sl Re Ms Mb : Type _}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (addrs6 : Slice Cidr6) :
    Ip M A4 A6 R4 R6 Sl Re Ms Mb → Bool → Usize → Ip M A4 A6 R4 R6 Sl Re Ms Mb → Bool → Prop
  | done {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb} {ok1 : Bool} {i : Usize} :
      ((i < Slice.len addrs6) && ok1) = false →
      BuildAdd6Run mem addrs6 ip ok1 i ip ok1
  | step {ip ipFinal : Ip M A4 A6 R4 R6 Sl Re Ms Mb} {h : Host M A4 A6 R4 R6 Sl Re Ms Mb}
      {ok1 okFinal added : Bool} {i iNext : Usize} {c : Cidr6} :
      i < Slice.len addrs6 →
      ok1 = true →
      Slice.index_usize addrs6 i = ok c →
      Host.add6 mem ip.host c = ok (added, h) →
      i + 1#usize = ok iNext →
      BuildAdd6Run mem addrs6 { ip with host := h } added iNext ipFinal okFinal →
      BuildAdd6Run mem addrs6 ip ok1 i ipFinal okFinal

/-- Inductive effect relation of `Ip.build_loop2` (joining IPv4 multicast groups). -/
inductive BuildGroup4Run
    {M A4 A6 R4 R6 Sl Re Ms Mb : Type _}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (groups4 : Slice U32) :
    Ip M A4 A6 R4 R6 Sl Re Ms Mb → Bool → Usize → Ip M A4 A6 R4 R6 Sl Re Ms Mb → Bool → Prop
  | done {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb} {ok1 : Bool} {i : Usize} :
      ((i < Slice.len groups4) && ok1) = false →
      BuildGroup4Run mem groups4 ip ok1 i ip ok1
  | step {ip ipFinal : Ip M A4 A6 R4 R6 Sl Re Ms Mb} {h : Host M A4 A6 R4 R6 Sl Re Ms Mb}
      {ok1 okFinal joined : Bool} {i iNext : Usize} {g : U32} :
      i < Slice.len groups4 →
      ok1 = true →
      Slice.index_usize groups4 i = ok g →
      Host.join_group4 mem ip.host g = ok (joined, h) →
      i + 1#usize = ok iNext →
      BuildGroup4Run mem groups4 { ip with host := h } joined iNext ipFinal okFinal →
      BuildGroup4Run mem groups4 ip ok1 i ipFinal okFinal

/-- Inductive effect relation of `Ip.build_loop3` (joining IPv6 multicast groups). -/
inductive BuildGroup6Run
    {M A4 A6 R4 R6 Sl Re Ms Mb : Type _}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (groups6 : Slice U128) :
    Ip M A4 A6 R4 R6 Sl Re Ms Mb → Bool → Usize → Ip M A4 A6 R4 R6 Sl Re Ms Mb → Bool → Prop
  | done {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb} {ok1 : Bool} {i : Usize} :
      ((i < Slice.len groups6) && ok1) = false →
      BuildGroup6Run mem groups6 ip ok1 i ip ok1
  | step {ip ipFinal : Ip M A4 A6 R4 R6 Sl Re Ms Mb} {h : Host M A4 A6 R4 R6 Sl Re Ms Mb}
      {ok1 okFinal joined : Bool} {i iNext : Usize} {g : U128} :
      i < Slice.len groups6 →
      ok1 = true →
      Slice.index_usize groups6 i = ok g →
      Host.join_group6 mem ip.host g = ok (joined, h) →
      i + 1#usize = ok iNext →
      BuildGroup6Run mem groups6 { ip with host := h } joined iNext ipFinal okFinal →
      BuildGroup6Run mem groups6 ip ok1 i ipFinal okFinal

/-- Minimum MTU enforced by `Ip.build` depending on whether `addrs6` is empty. -/
def buildMinMtu (addrs6 : Slice Cidr6) : Usize :=
  if Slice.len addrs6 = 0#usize then 576#usize else v6.MTU_MIN

/-- Effective receive MTU checked against `layout.data_max + v4.HEADER`. -/
def buildEmtuR (mtu : Usize) : Usize :=
  if mtu > 576#usize then mtu else 576#usize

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
    {M A4 A6 R4 R6 Sl Re Ms Mb : Type _}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (config : Config) (limits : memory.Limits)
    (arenas : memory.Arenas M A4 A6 R4 R6 Sl Re Ms Mb)
    (addrs4 : Slice Cidr4) (addrs6 : Slice Cidr6)
    (groups4 : Slice U32) (groups6 : Slice U128) :
    Option (Ip M A4 A6 R4 R6 Sl Re Ms Mb) → Prop
  | badTimeout {halfU64 : U64} :
      core.num.U64.MAX / 2#u64 = ok halfU64 →
      (((config.hop_limit = 0#u8) || (config.reassembly_timeout_ms = 0#u64)) ||
        (config.reassembly_timeout_ms > halfU64)) = true →
      IpBuildRun mem config limits arenas addrs4 addrs6 groups4 groups6 none
  | badMtu {halfU64 : U64} :
      core.num.U64.MAX / 2#u64 = ok halfU64 →
      config.hop_limit ≠ 0#u8 →
      config.reassembly_timeout_ms ≠ 0#u64 →
      config.reassembly_timeout_ms ≤ halfU64 →
      ((config.mtu < buildMinMtu addrs6) || (config.mtu > LENGTH_MAX)) = true →
      IpBuildRun mem config limits arenas addrs4 addrs6 groups4 groups6 none
  | badMessages {halfU64 : U64} {halfUsize : Usize} :
      core.num.U64.MAX / 2#u64 = ok halfU64 →
      config.hop_limit ≠ 0#u8 →
      config.reassembly_timeout_ms ≠ 0#u64 →
      config.reassembly_timeout_ms ≤ halfU64 →
      buildMinMtu addrs6 ≤ config.mtu →
      config.mtu ≤ LENGTH_MAX →
      core.num.Usize.MAX / 2#usize = ok halfUsize →
      ((limits.messages = 0#usize) || (limits.messages > halfUsize)) = true →
      IpBuildRun mem config limits arenas addrs4 addrs6 groups4 groups6 none
  | badMessageBytes {halfU64 : U64} {halfUsize : Usize} :
      core.num.U64.MAX / 2#u64 = ok halfU64 →
      config.hop_limit ≠ 0#u8 →
      config.reassembly_timeout_ms ≠ 0#u64 →
      config.reassembly_timeout_ms ≤ halfU64 →
      buildMinMtu addrs6 ≤ config.mtu →
      config.mtu ≤ LENGTH_MAX →
      core.num.Usize.MAX / 2#usize = ok halfUsize →
      limits.messages ≠ 0#usize →
      limits.messages ≤ halfUsize →
      ((limits.message_bytes < config.mtu) || (limits.message_bytes > LENGTH_MAX)) = true →
      IpBuildRun mem config limits arenas addrs4 addrs6 groups4 groups6 none
  | badReasm {halfU64 : U64} {halfUsize dataPlusHdr : Usize} {layout : memory.Layout} :
      core.num.U64.MAX / 2#u64 = ok halfU64 →
      config.hop_limit ≠ 0#u8 →
      config.reassembly_timeout_ms ≠ 0#u64 →
      config.reassembly_timeout_ms ≤ halfU64 →
      buildMinMtu addrs6 ≤ config.mtu →
      config.mtu ≤ LENGTH_MAX →
      core.num.Usize.MAX / 2#usize = ok halfUsize →
      limits.messages ≠ 0#usize →
      limits.messages ≤ halfUsize →
      config.mtu ≤ limits.message_bytes →
      limits.message_bytes ≤ LENGTH_MAX →
      memory.layout limits = ok layout →
      layout.data_max + v4.HEADER = ok dataPlusHdr →
      ((limits.slots = 0#usize) || (dataPlusHdr < buildEmtuR config.mtu)) = true →
      IpBuildRun mem config limits arenas addrs4 addrs6 groups4 groups6 none
  | anyIp {halfU64 : U64} {halfUsize dataPlusHdr : Usize} {layout : memory.Layout} :
      core.num.U64.MAX / 2#u64 = ok halfU64 →
      config.hop_limit ≠ 0#u8 →
      config.reassembly_timeout_ms ≠ 0#u64 →
      config.reassembly_timeout_ms ≤ halfU64 →
      buildMinMtu addrs6 ≤ config.mtu →
      config.mtu ≤ LENGTH_MAX →
      core.num.Usize.MAX / 2#usize = ok halfUsize →
      limits.messages ≠ 0#usize →
      limits.messages ≤ halfUsize →
      config.mtu ≤ limits.message_bytes →
      limits.message_bytes ≤ LENGTH_MAX →
      memory.layout limits = ok layout →
      layout.data_max + v4.HEADER = ok dataPlusHdr →
      limits.slots ≠ 0#usize →
      buildEmtuR config.mtu ≤ dataPlusHdr →
      config.any_ip = true →
      IpBuildRun mem config limits arenas addrs4 addrs6 groups4 groups6 none
  | badAddrs {layout : memory.Layout} {w : BuildChecksWitness} :
      BuildChecksOk config limits addrs6 layout w →
      Ip.addrs_valid mem addrs4 addrs6 = ok false →
      IpBuildRun mem config limits arenas addrs4 addrs6 groups4 groups6 none
  | newFailed {layout : memory.Layout} {w : BuildChecksWitness} :
      BuildChecksOk config limits addrs6 layout w →
      Ip.addrs_valid mem addrs4 addrs6 = ok true →
      Ip.new mem config limits arenas = ok none →
      IpBuildRun mem config limits arenas addrs4 addrs6 groups4 groups6 none
  | installFailed {layout : memory.Layout} {w : BuildChecksWitness}
      {ip0 ip1 ip2 ip3 ip4 : Ip M A4 A6 R4 R6 Sl Re Ms Mb}
      {ok1 ok2 ok3 : Bool} :
      BuildChecksOk config limits addrs6 layout w →
      Ip.addrs_valid mem addrs4 addrs6 = ok true →
      Ip.new mem config limits arenas = ok (some ip0) →
      BuildAdd4Run mem addrs4 ip0 true 0#usize ip1 ok1 →
      BuildAdd6Run mem addrs6 ip1 ok1 0#usize ip2 ok2 →
      BuildGroup4Run mem groups4 ip2 ok2 0#usize ip3 ok3 →
      BuildGroup6Run mem groups6 ip3 ok3 0#usize ip4 false →
      IpBuildRun mem config limits arenas addrs4 addrs6 groups4 groups6 none
  | built {layout : memory.Layout} {w : BuildChecksWitness}
      {ip0 ip1 ip2 ip3 ip4 ip5 : Ip M A4 A6 R4 R6 Sl Re Ms Mb}
      {ok1 ok2 ok3 : Bool} :
      BuildChecksOk config limits addrs6 layout w →
      Ip.addrs_valid mem addrs4 addrs6 = ok true →
      Ip.new mem config limits arenas = ok (some ip0) →
      BuildAdd4Run mem addrs4 ip0 true 0#usize ip1 ok1 →
      BuildAdd6Run mem addrs6 ip1 ok1 0#usize ip2 ok2 →
      BuildGroup4Run mem groups4 ip2 ok2 0#usize ip3 ok3 →
      BuildGroup6Run mem groups6 ip3 ok3 0#usize ip4 true →
      Ip.configured mem ip4 = ok ip5 →
      IpBuildRun mem config limits arenas addrs4 addrs6 groups4 groups6 (some ip5)

private theorem loop0_of_run
    {M A4 A6 R4 R6 Sl Re Ms Mb : Type _}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    {addrs4 : Slice Cidr4} {ip ipFinal : Ip M A4 A6 R4 R6 Sl Re Ms Mb}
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
    {M A4 A6 R4 R6 Sl Re Ms Mb : Type _}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    {addrs6 : Slice Cidr6} {ip ipFinal : Ip M A4 A6 R4 R6 Sl Re Ms Mb}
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
    {M A4 A6 R4 R6 Sl Re Ms Mb : Type _}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    {groups4 : Slice U32} {ip ipFinal : Ip M A4 A6 R4 R6 Sl Re Ms Mb}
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
    {M A4 A6 R4 R6 Sl Re Ms Mb : Type _}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    {groups6 : Slice U128} {ip ipFinal : Ip M A4 A6 R4 R6 Sl Re Ms Mb}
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
    {M A4 A6 R4 R6 Sl Re Ms Mb : Type _}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb) (addrs4 : Slice Cidr4) :
    ∀ (rem : Nat) (ip ipFinal : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (ok1 okFinal : Bool) (i : Usize),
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
      obtain ⟨c, hidx, h⟩ := bind_ok_elim h
      obtain ⟨⟨added, host1⟩, hadd, h⟩ := bind_ok_elim h
      have hok2 : (if added = true then ok true else ok false) = ok added := by
        cases added <;> rfl
      simp only [Std.uncurry_apply_pair, hok2, Std.bind_ok] at h
      obtain ⟨iNext, hinc, h⟩ := bind_ok_elim h
      obtain ⟨v, hv, hvv⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by
        have h1 : i.val < (Slice.len addrs4).val := hlt
        have h2 : (Slice.len addrs4).val ≤ Usize.max := by scalar_tac
        scalar_tac))
      rw [hv, ok.injEq] at hinc
      subst hinc
      have h1 : (1#usize : Usize).val = 1 := rfl
      exact .step hlt rfl hidx hadd hv (ih { ip with host := host1 } ipFinal added okFinal v (by omega) h)

private theorem loop1_to_run
    {M A4 A6 R4 R6 Sl Re Ms Mb : Type _}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb) (addrs6 : Slice Cidr6) :
    ∀ (rem : Nat) (ip ipFinal : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (ok1 okFinal : Bool) (i : Usize),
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
      obtain ⟨c, hidx, h⟩ := bind_ok_elim h
      obtain ⟨⟨added, host1⟩, hadd, h⟩ := bind_ok_elim h
      have hok2 : (if added = true then ok true else ok false) = ok added := by
        cases added <;> rfl
      simp only [Std.uncurry_apply_pair, hok2, Std.bind_ok] at h
      obtain ⟨iNext, hinc, h⟩ := bind_ok_elim h
      obtain ⟨v, hv, hvv⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by
        have h1 : i.val < (Slice.len addrs6).val := hlt
        have h2 : (Slice.len addrs6).val ≤ Usize.max := by scalar_tac
        scalar_tac))
      rw [hv, ok.injEq] at hinc
      subst hinc
      have h1 : (1#usize : Usize).val = 1 := rfl
      exact .step hlt rfl hidx hadd hv (ih { ip with host := host1 } ipFinal added okFinal v (by omega) h)

private theorem loop2_to_run
    {M A4 A6 R4 R6 Sl Re Ms Mb : Type _}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb) (groups4 : Slice U32) :
    ∀ (rem : Nat) (ip ipFinal : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (ok1 okFinal : Bool) (i : Usize),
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
      obtain ⟨g, hidx, h⟩ := bind_ok_elim h
      obtain ⟨⟨joined, host1⟩, hjoin, h⟩ := bind_ok_elim h
      have hok2 : (if joined = true then ok true else ok false) = ok joined := by
        cases joined <;> rfl
      simp only [Std.uncurry_apply_pair, hok2, Std.bind_ok] at h
      obtain ⟨iNext, hinc, h⟩ := bind_ok_elim h
      obtain ⟨v, hv, hvv⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by
        have h1 : i.val < (Slice.len groups4).val := hlt
        have h2 : (Slice.len groups4).val ≤ Usize.max := by scalar_tac
        scalar_tac))
      rw [hv, ok.injEq] at hinc
      subst hinc
      have h1 : (1#usize : Usize).val = 1 := rfl
      exact .step hlt rfl hidx hjoin hv (ih { ip with host := host1 } ipFinal joined okFinal v (by omega) h)

private theorem loop3_to_run
    {M A4 A6 R4 R6 Sl Re Ms Mb : Type _}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb) (groups6 : Slice U128) :
    ∀ (rem : Nat) (ip ipFinal : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (ok1 okFinal : Bool) (i : Usize),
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
      obtain ⟨g, hidx, h⟩ := bind_ok_elim h
      obtain ⟨⟨joined, host1⟩, hjoin, h⟩ := bind_ok_elim h
      have hok2 : (if joined = true then ok true else ok false) = ok joined := by
        cases joined <;> rfl
      simp only [Std.uncurry_apply_pair, hok2, Std.bind_ok] at h
      obtain ⟨iNext, hinc, h⟩ := bind_ok_elim h
      obtain ⟨v, hv, hvv⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by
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
    (if mtu > 576#usize then ok mtu else ok 576#usize) = ok (buildEmtuR mtu) := by
  unfold buildEmtuR
  by_cases h : mtu > 576#usize <;> simp [h]

theorem ip_build_to_run
    {M A4 A6 R4 R6 Sl Re Ms Mb : Type _}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (config : Config) (limits : memory.Limits)
    (arenas : memory.Arenas M A4 A6 R4 R6 Sl Re Ms Mb)
    (addrs4 : Slice Cidr4) (addrs6 : Slice Cidr6)
    (groups4 : Slice U32) (groups6 : Slice U128)
    (res : Option (Ip M A4 A6 R4 R6 Sl Re Ms Mb))
    (h : Ip.build mem config limits arenas addrs4 addrs6 groups4 groups6 = ok res) :
    IpBuildRun mem config limits arenas addrs4 addrs6 groups4 groups6 res := by
  unfold Ip.build at h
  obtain ⟨halfU64, hhalf64, h⟩ := bind_ok_elim h
  cases hc1 : (((config.hop_limit = 0#u8) || (config.reassembly_timeout_ms = 0#u64)) ||
      (config.reassembly_timeout_ms > halfU64)) with
  | true =>
    simp only [hc1, ↓reduceIte, ok.injEq] at h; subst h
    exact .badTimeout hhalf64 hc1
  | false =>
    simp only [hc1, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hc1
    have hhop : config.hop_limit ≠ 0#u8 := hc1.1.1
    have htoPos : config.reassembly_timeout_ms ≠ 0#u64 := hc1.1.2
    have htoLe : config.reassembly_timeout_ms ≤ halfU64 := by
      have : ¬ (halfU64.val < config.reassembly_timeout_ms.val) := hc1.2
      show config.reassembly_timeout_ms.val ≤ halfU64.val; omega
    rw [is_empty_eq, Std.bind_ok] at h
    have hifMin : (if decide (Slice.len addrs6 = 0#usize) = true then ok 576#usize else ok v6.MTU_MIN) =
        ok (buildMinMtu addrs6) := by
      unfold buildMinMtu; by_cases he : Slice.len addrs6 = 0#usize <;> simp [he]
    rw [hifMin, Std.bind_ok] at h
    cases hc2 : ((config.mtu < buildMinMtu addrs6) || (config.mtu > LENGTH_MAX)) with
    | true =>
      simp only [hc2, ↓reduceIte, ok.injEq] at h; subst h
      exact .badMtu hhalf64 hhop htoPos htoLe hc2
    | false =>
      simp only [hc2, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hc2
      have hmtuLo : buildMinMtu addrs6 ≤ config.mtu := by
        have : ¬ (config.mtu.val < (buildMinMtu addrs6).val) := hc2.1
        show (buildMinMtu addrs6).val ≤ config.mtu.val; omega
      have hmtuHi : config.mtu ≤ LENGTH_MAX := by
        have : ¬ (LENGTH_MAX.val < config.mtu.val) := hc2.2
        show config.mtu.val ≤ LENGTH_MAX.val; omega
      obtain ⟨halfUsize, hhalfU, h⟩ := bind_ok_elim h
      cases hc3 : ((limits.messages = 0#usize) || (limits.messages > halfUsize)) with
      | true =>
        simp only [hc3, ↓reduceIte, ok.injEq] at h; subst h
        exact .badMessages hhalf64 hhop htoPos htoLe hmtuLo hmtuHi hhalfU hc3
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
          exact .badMessageBytes hhalf64 hhop htoPos htoLe hmtuLo hmtuHi hhalfU hmsgPos hmsgLe hc4
        | false =>
          simp only [hc4, Bool.false_eq_true, ↓reduceIte] at h
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hc4
          have hmbLo : config.mtu ≤ limits.message_bytes := by
            have : ¬ (limits.message_bytes.val < config.mtu.val) := hc4.1
            show config.mtu.val ≤ limits.message_bytes.val; omega
          have hmbHi : limits.message_bytes ≤ LENGTH_MAX := by
            have : ¬ (LENGTH_MAX.val < limits.message_bytes.val) := hc4.2
            show limits.message_bytes.val ≤ LENGTH_MAX.val; omega
          rw [emtu_r_eq, Std.bind_ok] at h
          obtain ⟨layout, hlay, h⟩ := bind_ok_elim h
          obtain ⟨dataPlusHdr, hdp, h⟩ := bind_ok_elim h
          cases hc5 : ((limits.slots = 0#usize) || (dataPlusHdr < buildEmtuR config.mtu)) with
          | true =>
            simp only [hc5, ↓reduceIte, ok.injEq] at h; subst h
            exact .badReasm hhalf64 hhop htoPos htoLe hmtuLo hmtuHi hhalfU hmsgPos hmsgLe
              hmbLo hmbHi hlay hdp hc5
          | false =>
            simp only [hc5, Bool.false_eq_true, ↓reduceIte] at h
            simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hc5
            have hslotsPos : limits.slots ≠ 0#usize := hc5.1
            have hdataFits : buildEmtuR config.mtu ≤ dataPlusHdr := by
              have : ¬ (dataPlusHdr.val < (buildEmtuR config.mtu).val) := hc5.2
              show (buildEmtuR config.mtu).val ≤ dataPlusHdr.val; omega
            cases hany : config.any_ip with
            | true =>
              simp only [hany, ↓reduceIte, ok.injEq] at h; subst h
              exact .anyIp hhalf64 hhop htoPos htoLe hmtuLo hmtuHi hhalfU hmsgPos hmsgLe
                hmbLo hmbHi hlay hdp hslotsPos hdataFits hany
            | false =>
              simp only [hany, Bool.false_eq_true, ↓reduceIte] at h
              let w : BuildChecksWitness := { halfU64, halfUsize, dataPlusHdr }
              have hchecks : BuildChecksOk config limits addrs6 layout w := {
                halfU64Call := hhalf64
                hopPos := hhop
                timeoutPos := htoPos
                timeoutBound := htoLe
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
              obtain ⟨b1, hvalid, h⟩ := bind_ok_elim h
              cases b1 with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h
                exact .badAddrs hchecks hvalid
              | true =>
                simp only [↓reduceIte] at h
                obtain ⟨o, hnew, h⟩ := bind_ok_elim h
                cases o with
                | none =>
                  simp only [ok.injEq] at h; subst h
                  exact .newFailed hchecks hvalid hnew
                | some ip0 =>
                  dsimp only at h
                  obtain ⟨⟨ip1, ok1⟩, hl0, h⟩ := bind_ok_elim h
                  obtain ⟨⟨ip2, ok2⟩, hl1, h⟩ := bind_ok_elim h
                  obtain ⟨⟨ip3, ok3⟩, hl2, h⟩ := bind_ok_elim h
                  obtain ⟨⟨ip4, ok4⟩, hl3, h⟩ := bind_ok_elim h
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
                    obtain ⟨ip5, hcfg, h⟩ := bind_ok_elim h
                    obtain rfl := Result.ok_injective h
                    exact .built hchecks hvalid hnew hr0 hr1 hr2 hr3 hcfg

private theorem build_after_checks
    {M A4 A6 R4 R6 Sl Re Ms Mb : Type _}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (config : Config) (limits : memory.Limits)
    (arenas : memory.Arenas M A4 A6 R4 R6 Sl Re Ms Mb)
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
  simp only [hc.hopPos, hc.timeoutPos, h1, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rw [is_empty_eq, Std.bind_ok, hifMin, Std.bind_ok]
  simp only [h2, h3, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rw [hc.halfUsizeCall, Std.bind_ok]
  simp only [hc.messagesPos, h4, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  simp only [h5, h6, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rw [emtu_r_eq, Std.bind_ok, hc.layoutCall, Std.bind_ok, hc.dataPlusHdrCall, Std.bind_ok]
  simp only [hc.slotsPos, h7, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hc.notAnyIp]
  rfl

theorem ip_build_of_run
    {M A4 A6 R4 R6 Sl Re Ms Mb : Type _}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (config : Config) (limits : memory.Limits)
    (arenas : memory.Arenas M A4 A6 R4 R6 Sl Re Ms Mb)
    (addrs4 : Slice Cidr4) (addrs6 : Slice Cidr6)
    (groups4 : Slice U32) (groups6 : Slice U128)
    (res : Option (Ip M A4 A6 R4 R6 Sl Re Ms Mb))
    (r : IpBuildRun mem config limits arenas addrs4 addrs6 groups4 groups6 res) :
    Ip.build mem config limits arenas addrs4 addrs6 groups4 groups6 = ok res := by
  have hifMin : (if decide (Slice.len addrs6 = 0#usize) = true then ok 576#usize else ok v6.MTU_MIN) =
      ok (buildMinMtu addrs6) := by
    unfold buildMinMtu; by_cases he : Slice.len addrs6 = 0#usize <;> simp [he]
  cases r with
  | badTimeout hhalf64 hbad =>
    unfold Ip.build
    rw [hhalf64, Std.bind_ok]
    simp only [hbad, ↓reduceIte]
  | @badMtu halfU64 hhalf64 hhop htoPos htoLe hbad =>
    have h1 : ¬ (config.reassembly_timeout_ms > halfU64) := by
      have : config.reassembly_timeout_ms.val ≤ halfU64.val := htoLe; scalar_tac
    unfold Ip.build
    rw [hhalf64, Std.bind_ok]
    simp only [hhop, htoPos, h1, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    rw [is_empty_eq, Std.bind_ok, hifMin, Std.bind_ok]
    simp only [hbad, ↓reduceIte]
  | @badMessages halfU64 halfU hhalf64 hhop htoPos htoLe hmtuLo hmtuHi hhalfU hbad =>
    have h1 : ¬ (config.reassembly_timeout_ms > halfU64) := by
      have : config.reassembly_timeout_ms.val ≤ halfU64.val := htoLe; scalar_tac
    have h2 : ¬ (config.mtu < buildMinMtu addrs6) := by
      have : (buildMinMtu addrs6).val ≤ config.mtu.val := hmtuLo; scalar_tac
    have h3 : ¬ (config.mtu > LENGTH_MAX) := by
      have : config.mtu.val ≤ LENGTH_MAX.val := hmtuHi; scalar_tac
    unfold Ip.build
    rw [hhalf64, Std.bind_ok]
    simp only [hhop, htoPos, h1, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    rw [is_empty_eq, Std.bind_ok, hifMin, Std.bind_ok]
    simp only [h2, h3, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    rw [hhalfU, Std.bind_ok]
    simp only [hbad, ↓reduceIte]
  | @badMessageBytes halfU64 halfU hhalf64 hhop htoPos htoLe hmtuLo hmtuHi hhalfU hmsgPos hmsgLe hbad =>
    have h1 : ¬ (config.reassembly_timeout_ms > halfU64) := by
      have : config.reassembly_timeout_ms.val ≤ halfU64.val := htoLe; scalar_tac
    have h2 : ¬ (config.mtu < buildMinMtu addrs6) := by
      have : (buildMinMtu addrs6).val ≤ config.mtu.val := hmtuLo; scalar_tac
    have h3 : ¬ (config.mtu > LENGTH_MAX) := by
      have : config.mtu.val ≤ LENGTH_MAX.val := hmtuHi; scalar_tac
    have h4 : ¬ (limits.messages > halfU) := by
      have : limits.messages.val ≤ halfU.val := hmsgLe; scalar_tac
    unfold Ip.build
    rw [hhalf64, Std.bind_ok]
    simp only [hhop, htoPos, h1, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    rw [is_empty_eq, Std.bind_ok, hifMin, Std.bind_ok]
    simp only [h2, h3, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    rw [hhalfU, Std.bind_ok]
    simp only [hmsgPos, h4, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    simp only [hbad, ↓reduceIte]
  | @badReasm halfU64 halfU layout dp hhalf64 hhop htoPos htoLe hmtuLo hmtuHi hhalfU hmsgPos hmsgLe hmbLo hmbHi hlay hdp hbad =>
    have h1 : ¬ (config.reassembly_timeout_ms > halfU64) := by
      have : config.reassembly_timeout_ms.val ≤ halfU64.val := htoLe; scalar_tac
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
    simp only [hhop, htoPos, h1, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    rw [is_empty_eq, Std.bind_ok, hifMin, Std.bind_ok]
    simp only [h2, h3, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    rw [hhalfU, Std.bind_ok]
    simp only [hmsgPos, h4, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    simp only [h5, h6, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    rw [emtu_r_eq, Std.bind_ok, hlay, Std.bind_ok, hdp, Std.bind_ok]
    simp only [hbad, ↓reduceIte]
  | @anyIp halfU64 halfU dp layout hhalf64 hhop htoPos htoLe hmtuLo hmtuHi hhalfU hmsgPos hmsgLe hmbLo hmbHi hlay hdp hslotsPos hdataFits hany =>
    have h1 : ¬ (config.reassembly_timeout_ms > halfU64) := by
      have : config.reassembly_timeout_ms.val ≤ halfU64.val := htoLe; scalar_tac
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
    simp only [hhop, htoPos, h1, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    rw [is_empty_eq, Std.bind_ok, hifMin, Std.bind_ok]
    simp only [h2, h3, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    rw [hhalfU, Std.bind_ok]
    simp only [hmsgPos, h4, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    simp only [h5, h6, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    rw [emtu_r_eq, Std.bind_ok, hlay, Std.bind_ok, hdp, Std.bind_ok]
    simp only [hslotsPos, h7, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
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
    {M A4 A6 R4 R6 Sl Re Ms Mb : Type _}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (config : Config) (limits : memory.Limits)
    (arenas : memory.Arenas M A4 A6 R4 R6 Sl Re Ms Mb)
    (addrs4 : Slice Cidr4) (addrs6 : Slice Cidr6)
    (groups4 : Slice U32) (groups6 : Slice U128)
    (res : Option (Ip M A4 A6 R4 R6 Sl Re Ms Mb)) :
    Ip.build mem config limits arenas addrs4 addrs6 groups4 groups6 = ok res ↔
      IpBuildRun mem config limits arenas addrs4 addrs6 groups4 groups6 res :=
  ⟨ip_build_to_run mem config limits arenas addrs4 addrs6 groups4 groups6 res,
   ip_build_of_run mem config limits arenas addrs4 addrs6 groups4 groups6 res⟩

/-- Corollary: when all four initial address/group slices are empty and all checks pass,
    `Ip.build` returns `some ipCfg` directly from `Ip.new = ok (some ip0)` and
    `Ip.configured mem ip0 = ok ipCfg`. -/
theorem ip_build_empty_of_new_and_configured
    {M A4 A6 R4 R6 Sl Re Ms Mb : Type _}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (config : Config) (limits : memory.Limits)
    (arenas : memory.Arenas M A4 A6 R4 R6 Sl Re Ms Mb)
    (addrs4 : Slice Cidr4) (addrs6 : Slice Cidr6)
    (groups4 : Slice U32) (groups6 : Slice U128)
    {layout : memory.Layout} {w : BuildChecksWitness}
    {ip0 ipCfg : Ip M A4 A6 R4 R6 Sl Re Ms Mb}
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
