import IpLayer.Effect.HostNew
import IpLayer.Top.HostAddresses
import IpLayer.Top.Multicast.CallAnswers
import LayerIpAcceptance.HostFixture

/-! # What the group calls and `Ip::addrs_valid` answer at the edges of their rules

Runs of the calls from a host in no group, and over lists of addresses, with rules that are one off
at an edge: each of those says another answer than the run. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip FictionetSpec.Ip IpLayerReports IpLayerTop

set_option autoImplicit false

namespace IpLayerAcceptance.Runs

section Groups

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

local notation "HostState" => Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6
local notation "Mem" => memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6

instance (group : BitVec 32) : Decidable (igmpReportableGroup group) := by
  unfold igmpReportableGroup MulticastWire.v4IsMulticast; infer_instance

instance (group : BitVec 128) : Decidable (mldReportableGroup group) := by
  unfold mldReportableGroup; infer_instance

/-- `Host::new` makes a host the theorem applies to. -/
example (config : Config) (owed : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (w : IpEffect.HostNewWitness A4 A6 R4 R6 P4 P6) : GroupTables (IpEffect.hostNewState config owed w) :=
  .of_none rfl rfl (by simp [IpEffect.hostNewState, reports.GroupReports.NONE])

private theorem none_left4 {due : List MulticastCall} (none : leaving4 due = []) (group : U32) :
    leaving4 (MulticastCall.reportedLast (.join4 group) due) = [] := by
  simp only [leaving4, MulticastCall.reportedLast, List.filterMap_append, List.filterMap_eq_nil_iff,
    List.append_eq_nil_iff, List.mem_filter, List.mem_singleton] at none ⊢
  exact ⟨fun call inside => none call inside.1, by rintro _ rfl; rfl⟩

private theorem none_left6 {due : List MulticastCall} (none : leaving6 due = []) (group : U128) :
    leaving6 (MulticastCall.reportedLast (.join6 group) due) = [] := by
  simp only [leaving6, MulticastCall.reportedLast, List.filterMap_append, List.filterMap_eq_nil_iff,
    List.append_eq_nil_iff, List.mem_filter, List.mem_singleton] at none ⊢
  exact ⟨fun call inside => none call inside.1, by rintro _ rfl; rfl⟩

/-- `news` are joined one after the other, each with the answer yes. -/
def Joined (mem : Mem) : List MulticastCall → HostState → HostState → Prop
  | [], host, after => after = host
  | call :: rest, host, after => ∃ next, call.onHost mem host = ok (true, next) ∧ Joined mem rest next after

private theorem joined4 (mem : Mem) (news : List U32) : ∀ {host : HostState}, GroupTables host →
    (groups4Of host ++ news).Nodup → (∀ group ∈ news, igmpReportableGroup group.bv) →
    (groups4Of host).length + news.length ≤ 8 → leaving4 (dueOf host.reports) = [] →
    ∃ after, Joined mem (news.map .join4) host after ∧ GroupTables after ∧
      leaving4 (dueOf after.reports) = [] ∧ groups4Of after = groups4Of host ++ news := by
  induction news with
  | nil => intro host tables _ _ _ none; exact ⟨host, rfl, tables, none, (List.append_nil _).symm⟩
  | cons group rest again =>
    intro host tables distinct reported room none
    rw [List.length_cons] at room
    have absent : group ∉ groups4Of host := fun held =>
      (List.nodup_append.mp distinct).2.2 group held group List.mem_cons_self rfl
    have yes := reported group List.mem_cons_self
    obtain ⟨answer, next, run, said⟩ := group_call_answers mem tables (.join4 group)
    cases answer with
    | false =>
      rcases said.refused.mp rfl with no | ⟨-, full⟩
      · exact absurd yes no
      · rw [NoPlace, none, List.length_nil] at full; omega
    | true =>
      obtain ⟨join, -⟩ := said.groups
      have value : groups4Of next = groups4Of host ++ [group] := by
        generalize groups4Of next = new at join ⊢
        cases join with
        | already _ held => exact absurd held absent
        | added _ _ _ => rfl
      obtain ⟨after, runs, last, left, groups⟩ := again (host := next) said.tables
        (by rw [value, List.append_assoc]; exact distinct)
        (fun g inside => reported g (List.mem_cons_of_mem _ inside))
        (by rw [value, List.length_append, List.length_singleton]; omega) (said.reported rfl ▸ none_left4 none _)
      exact ⟨after, ⟨next, run, runs⟩, last, left, by rw [groups, value, List.append_assoc]; rfl⟩

private theorem joined6 (mem : Mem) (news : List U128) : ∀ {host : HostState}, GroupTables host →
    1280 ≤ host.config.mtu.val → (groups6Of host ++ news).Nodup →
    (∀ group ∈ news, mldReportableGroup group.bv) → (groups6Of host).length + news.length ≤ 8 → leaving6 (dueOf host.reports) = [] →
    ∃ after, Joined mem (news.map .join6) host after ∧ GroupTables after ∧
      leaving6 (dueOf after.reports) = [] ∧ after.config = host.config ∧ groups6Of after = groups6Of host ++ news := by
  induction news with
  | nil => intro host tables _ _ _ _ none; exact ⟨host, rfl, tables, none, rfl, (List.append_nil _).symm⟩
  | cons group rest again =>
    intro host tables wide distinct reported room none
    rw [List.length_cons] at room
    have absent : group ∉ groups6Of host := fun held =>
      (List.nodup_append.mp distinct).2.2 group held group List.mem_cons_self rfl
    have yes := reported group List.mem_cons_self
    obtain ⟨answer, next, run, said⟩ := group_call_answers mem tables (.join6 group)
    cases answer with
    | false =>
      rcases said.refused.mp rfl with no | narrow | ⟨-, full⟩
      · exact absurd yes no
      · omega
      · rw [NoPlace, none, List.length_nil] at full; omega
    | true =>
      obtain ⟨join, -⟩ := said.groups
      have value : groups6Of next = groups6Of host ++ [group] := by
        generalize groups6Of next = new at join ⊢
        cases join with
        | already _ held => exact absurd held absent
        | added _ _ _ => rfl
      have config : next.config = host.config := by rw [said.others]
      obtain ⟨after, runs, last, left, same, groups⟩ := again (host := next) said.tables (by rw [config]; exact wide)
        (by rw [value, List.append_assoc]; exact distinct)
        (fun g inside => reported g (List.mem_cons_of_mem _ inside))
        (by rw [value, List.length_append, List.length_singleton]; omega) (said.reported rfl ▸ none_left6 none _)
      exact ⟨after, ⟨next, run, runs⟩, last, left, same.trans config, by rw [groups, value, List.append_assoc]; rfl⟩

/-- 239.0.0.1 to 239.0.0.8. -/
def eight4 : List U32 :=
  [0xef000001#u32, 0xef000002#u32, 0xef000003#u32, 0xef000004#u32, 0xef000005#u32, 0xef000006#u32,
    0xef000007#u32, 0xef000008#u32]

/-- ff05::1 to ff05::8. -/
def eight6 : List U128 :=
  [0xff050000000000000000000000000001#u128, 0xff050000000000000000000000000002#u128,
    0xff050000000000000000000000000003#u128, 0xff050000000000000000000000000004#u128,
    0xff050000000000000000000000000005#u128, 0xff050000000000000000000000000006#u128,
    0xff050000000000000000000000000007#u128, 0xff050000000000000000000000000008#u128]

/-- The rule for a join of an IPv4 group, with `places` places, when no group left has a report due. -/
def Refused4 (places : Nat) (host : HostState) (group : U32) : Prop :=
  ¬ igmpReportableGroup group.bv ∨ (group ∉ groups4Of host ∧ places ≤ (groups4Of host).length)

/-- The rule for a join of an IPv6 group, with `places` places, on links from `least` octets on, when no group left has a
report due. -/
def Refused6 (places least : Nat) (host : HostState) (group : U128) : Prop :=
  ¬ mldReportableGroup group.bv ∨ host.config.mtu.val < least ∨
    (group ∉ groups6Of host ∧ places ≤ (groups6Of host).length)

/-- The call on the tables answers as the call on the host. -/
private theorem on_tables {mem : Mem} {host after : HostState} {call : MulticastCall} {answer : Bool}
    (run : call.onHost mem host = ok (answer, after)) : ∃ next, call.onTables mem host = ok (answer, next) := by
  obtain ⟨⟨said, next⟩, ran, rest⟩ := Library.bind_ok_inv run
  cases said with
  | false => exact ⟨next, (Library.ok_pair_inj rest).1 ▸ ran⟩
  | true => obtain ⟨_, _, rest⟩ := Library.bind_ok_inv rest; exact ⟨next, (Library.ok_pair_inj rest).1 ▸ ran⟩

private theorem join4_said (mem : Mem) {host : HostState} (tables : GroupTables host)
    (left : leaving4 (dueOf host.reports) = []) (group : U32) (answer : Bool) (rule : answer = false ↔ Refused4 8 host group) :
    ∃ next, Host.join_group4 mem host group = ok (answer, next) := by
  obtain ⟨said, next, run, answers⟩ := group_call_answers mem tables (.join4 group)
  have full : (NoPlace group (leaving4 (dueOf host.reports)) (groups4Of host)) ↔ 8 ≤ (groups4Of host).length := by
    simp only [NoPlace, left, List.length_nil]; omega
  have same : said = false ↔ answer = false := (answers.refused.trans (by dsimp only; rw [full]; rfl)).trans rule.symm
  obtain rfl : said = answer := by cases said <;> cases answer <;> simp_all
  exact on_tables run

private theorem leave4_said (mem : Mem) {host : HostState} (tables : GroupTables host) (group : U32)
    (answer : Bool) (rule : answer = false ↔ group ∉ groups4Of host) :
    ∃ next, Host.leave_group4 mem host group = ok (answer, next) := by
  obtain ⟨said, next, run, answers⟩ := group_call_answers mem tables (.leave4 group)
  have same : said = false ↔ answer = false := answers.refused.trans rule.symm
  obtain rfl : said = answer := by cases said <;> cases answer <;> simp_all
  exact on_tables run

private theorem join6_said (mem : Mem) {host : HostState} (tables : GroupTables host)
    (left : leaving6 (dueOf host.reports) = []) (group : U128) (answer : Bool) (rule : answer = false ↔ Refused6 8 1280 host group) :
    ∃ next, Host.join_group6 mem host group = ok (answer, next) := by
  obtain ⟨said, next, run, answers⟩ := group_call_answers mem tables (.join6 group)
  have full : (NoPlace group (leaving6 (dueOf host.reports)) (groups6Of host)) ↔ 8 ≤ (groups6Of host).length := by
    simp only [NoPlace, left, List.length_nil]; omega
  have same : said = false ↔ answer = false := (answers.refused.trans (by dsimp only; rw [full]; rfl)).trans rule.symm
  obtain rfl : said = answer := by cases said <;> cases answer <;> simp_all
  exact on_tables run

private theorem leave6_said (mem : Mem) {host : HostState} (tables : GroupTables host) (group : U128)
    (answer : Bool) (rule : answer = false ↔ group ∉ groups6Of host) :
    ∃ next, Host.leave_group6 mem host group = ok (answer, next) := by
  obtain ⟨said, next, run, answers⟩ := group_call_answers mem tables (.leave6 group)
  have same : said = false ↔ answer = false := answers.refused.trans rule.symm
  obtain rfl : said = answer := by cases said <;> cases answer <;> simp_all
  exact on_tables run

/-- Eight IPv4 groups are joined, the ninth is not, one of the eight is joined again, and a leave
answers yes for one of the eight and no for the ninth. A rule of nine places says yes of the ninth. -/
theorem nine_joins4 (mem : Mem) {host : HostState} (tables : GroupTables host) (none : groups4Of host = [])
    (left : leaving4 (dueOf host.reports) = []) :
    ∃ after, Joined mem (eight4.map .join4) host after ∧
      (∃ next, Host.join_group4 mem after 0xef000009#u32 = ok (false, next)) ∧
      (∃ next, Host.join_group4 mem after 0xef000008#u32 = ok (true, next)) ∧
      (∃ next, Host.leave_group4 mem after 0xef000003#u32 = ok (true, next)) ∧
      (∃ next, Host.leave_group4 mem after 0xef000009#u32 = ok (false, next)) ∧
      ¬ Refused4 9 after 0xef000009#u32 := by
  obtain ⟨after, runs, full, left, groups⟩ := joined4 mem eight4 tables (by rw [none]; decide +kernel)
    (by decide +kernel) (by rw [none]; decide +kernel) left
  rw [none, List.nil_append] at groups
  exact ⟨after, runs, join4_said mem full left _ _ (by unfold Refused4; rw [groups]; decide +kernel),
    join4_said mem full left _ _ (by unfold Refused4; rw [groups]; decide +kernel),
    leave4_said mem full _ _ (by rw [groups]; decide +kernel),
    leave4_said mem full _ _ (by rw [groups]; decide +kernel),
    by unfold Refused4; rw [groups]; decide +kernel⟩

/-- With seven IPv4 groups joined the eighth is joined too. A rule of seven places says no. -/
theorem eighth_join4 (mem : Mem) {host : HostState} (tables : GroupTables host) (none : groups4Of host = [])
    (left : leaving4 (dueOf host.reports) = []) :
    ∃ after, Joined mem ((eight4.take 7).map .join4) host after ∧
      (∃ next, Host.join_group4 mem after 0xef000008#u32 = ok (true, next)) ∧
      Refused4 7 after 0xef000008#u32 := by
  obtain ⟨after, runs, full, left, groups⟩ := joined4 mem (eight4.take 7) tables (by rw [none]; decide +kernel)
    (by decide +kernel) (by rw [none]; decide +kernel) left
  rw [none, List.nil_append] at groups
  exact ⟨after, runs, join4_said mem full left _ _ (by unfold Refused4; rw [groups]; decide +kernel),
    by unfold Refused4; rw [groups]; decide +kernel⟩

/-- The IPv6 runs: eight joined and the ninth not, at an MTU of 1280. The rules of nine places, and of
links from 1281 octets on, say otherwise. -/
theorem nine_joins6 (mem : Mem) {host : HostState} (tables : GroupTables host) (none : groups6Of host = [])
    (left : leaving6 (dueOf host.reports) = []) (least : host.config.mtu.val = 1280) :
    ∃ after, Joined mem (eight6.map .join6) host after ∧
      (∃ next, Host.join_group6 mem after 0xff050000000000000000000000000009#u128 = ok (false, next)) ∧
      (∃ next, Host.join_group6 mem after 0xff050000000000000000000000000008#u128 = ok (true, next)) ∧
      (∃ next, Host.leave_group6 mem after 0xff050000000000000000000000000003#u128 = ok (true, next)) ∧
      (∃ next, Host.leave_group6 mem after 0xff050000000000000000000000000009#u128 = ok (false, next)) ∧
      ¬ Refused6 9 1280 after 0xff050000000000000000000000000009#u128 ∧
      Refused6 8 1281 after 0xff050000000000000000000000000008#u128 := by
  obtain ⟨after, runs, full, left, config, groups⟩ := joined6 mem eight6 tables least.ge
    (by rw [none]; decide +kernel) (by decide +kernel) (by rw [none]; decide +kernel) left
  rw [none, List.nil_append] at groups
  rw [← config] at least
  exact ⟨after, runs, join6_said mem full left _ _ (by unfold Refused6; rw [groups, least]; decide +kernel),
    join6_said mem full left _ _ (by unfold Refused6; rw [groups, least]; decide +kernel),
    leave6_said mem full _ _ (by rw [groups]; decide +kernel),
    leave6_said mem full _ _ (by rw [groups]; decide +kernel),
    by unfold Refused6; rw [groups, least]; decide +kernel,
    by unfold Refused6; rw [groups, least]; decide +kernel⟩

/-- With seven IPv6 groups joined the eighth is joined too. A rule of seven places says no. -/
theorem eighth_join6 (mem : Mem) {host : HostState} (tables : GroupTables host) (none : groups6Of host = [])
    (left : leaving6 (dueOf host.reports) = []) (least : host.config.mtu.val = 1280) :
    ∃ after, Joined mem ((eight6.take 7).map .join6) host after ∧
      (∃ next, Host.join_group6 mem after 0xff050000000000000000000000000008#u128 = ok (true, next)) ∧
      Refused6 7 1280 after 0xff050000000000000000000000000008#u128 := by
  obtain ⟨after, runs, full, left, config, groups⟩ := joined6 mem (eight6.take 7) tables least.ge
    (by rw [none]; decide +kernel) (by decide +kernel) (by rw [none]; decide +kernel) left
  rw [none, List.nil_append] at groups
  rw [← config] at least
  exact ⟨after, runs, join6_said mem full left _ _ (by unfold Refused6; rw [groups, least]; decide +kernel),
    by unfold Refused6; rw [groups, least]; decide +kernel⟩

/-- At an MTU of 1279 no IPv6 group is joined; a rule of links from 1279 octets on says ff05::1 is. -/
theorem join6_narrow (mem : Mem) {host : HostState} (tables : GroupTables host) (none : groups6Of host = [])
    (left : leaving6 (dueOf host.reports) = []) (narrow : host.config.mtu.val = 1279) :
    (∀ group, ∃ next, Host.join_group6 mem host group = ok (false, next)) ∧
      ¬ Refused6 8 1279 host 0xff050000000000000000000000000001#u128 :=
  ⟨fun group => join6_said mem tables left group false (iff_of_true rfl (.inr (.inl (by omega)))),
    by unfold Refused6; rw [none, narrow]; decide +kernel⟩

/-- The groups no host reports, and those next to them. -/
example : ¬ igmpReportableGroup 0xdfffffff#32 ∧ igmpReportableGroup 0xe0000000#32 ∧
    ¬ igmpReportableGroup 0xe0000001#32 ∧ igmpReportableGroup 0xe0000002#32 ∧
    igmpReportableGroup 0xefffffff#32 ∧ ¬ igmpReportableGroup 0xf0000000#32 := by decide

example : ¬ mldReportableGroup 0xff000000000000000000000000000002#128 ∧
    ¬ mldReportableGroup 0xff010000000000000000000000000002#128 ∧
    ¬ mldReportableGroup 0xff020000000000000000000000000001#128 ∧
    mldReportableGroup 0xff020000000000000000000000000002#128 ∧
    mldReportableGroup 0xff030000000000000000000000000001#128 ∧
    ¬ mldReportableGroup 0xfe800000000000000000000000000001#128 := by decide

end Groups

section Addresses

instance (c : Cidr4) (a : Nat) : Decidable (BroadcastOf4 c a) := by
  unfold BroadcastOf4; infer_instance

instance (all : List Cidr4) (c : Cidr4) : Decidable (NotForHosts4 all c) := by
  unfold NotForHosts4; infer_instance

instance (c : Cidr6) : Decidable (NotForHosts6 c) := by
  unfold NotForHosts6; infer_instance

private theorem valid_of {addrs4 : List Cidr4} {addrs6 : List Cidr6} (small4 : addrs4.length ≤ 4294967295)
    (small6 : addrs6.length ≤ 4294967295) (answer : Bool)
    (rule : answer = false ↔ (∃ c ∈ addrs4, NotForHosts4 addrs4 c) ∨ ∃ c ∈ addrs6, NotForHosts6 c) :
    Ip.addrs_valid testMem (slOf addrs4 small4) (slOf addrs6 small6) = ok answer := by
  obtain ⟨said, run, reads⟩ := addrs_valid_answers testMem (slOf addrs4 small4) (slOf addrs6 small6)
  have same : said = false ↔ answer = false := by
    rw [reads, rule]
    simp only [slOf, Slice.from_val]
  rw [run]
  cases said <;> cases answer <;> simp_all

/-- One IPv4 address: 10.0.0.255 with a prefix of 30, 31, 32 and 33; 192.0.2.1 with a prefix of 0 and 2
(255.255.255.255 is the broadcast address of 192.0.0.0/2); 0.0.0.1, 127.0.0.1 and 224.0.0.0. -/
example :
    Ip.addrs_valid testMem (slOf [⟨0x0a0000ff#u32, 30#u8⟩]) (slOf []) = ok false ∧
    Ip.addrs_valid testMem (slOf [⟨0x0a0000ff#u32, 31#u8⟩]) (slOf []) = ok true ∧
    Ip.addrs_valid testMem (slOf [⟨0x0a0000ff#u32, 32#u8⟩]) (slOf []) = ok true ∧
    Ip.addrs_valid testMem (slOf [⟨0x0a0000ff#u32, 33#u8⟩]) (slOf []) = ok false ∧
    Ip.addrs_valid testMem (slOf [⟨0xc0000201#u32, 0#u8⟩]) (slOf []) = ok false ∧
    Ip.addrs_valid testMem (slOf [⟨0xc0000201#u32, 2#u8⟩]) (slOf []) = ok false ∧
    Ip.addrs_valid testMem (slOf [⟨0xc0000201#u32, 3#u8⟩]) (slOf []) = ok true ∧
    Ip.addrs_valid testMem (slOf [⟨0x00000001#u32, 24#u8⟩]) (slOf []) = ok false ∧
    Ip.addrs_valid testMem (slOf [⟨0x7f000001#u32, 8#u8⟩]) (slOf []) = ok false ∧
    Ip.addrs_valid testMem (slOf [⟨0xe0000000#u32, 24#u8⟩]) (slOf []) = ok false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact valid_of _ _ _ (by decide +kernel)

/-- 10.0.0.255/32 alone, and next to 10.0.0.1/24, whose broadcast address it is. -/
example :
    Ip.addrs_valid testMem (slOf [⟨0x0a0000ff#u32, 32#u8⟩]) (slOf []) = ok true ∧
    Ip.addrs_valid testMem (slOf [⟨0x0a0000ff#u32, 32#u8⟩, ⟨0x0a000001#u32, 24#u8⟩]) (slOf []) = ok false := by
  constructor <;> exact valid_of _ _ _ (by decide +kernel)

/-- The IPv6 addresses and prefixes: ::1/128, ::2/128, ::2/129, ::2/0 and ff00::/8. -/
example :
    Ip.addrs_valid testMem (slOf []) (slOf [⟨1#u128, 128#u8⟩]) = ok false ∧
    Ip.addrs_valid testMem (slOf []) (slOf [⟨2#u128, 128#u8⟩]) = ok true ∧
    Ip.addrs_valid testMem (slOf []) (slOf [⟨2#u128, 129#u8⟩]) = ok false ∧
    Ip.addrs_valid testMem (slOf []) (slOf [⟨2#u128, 0#u8⟩]) = ok true ∧
    Ip.addrs_valid testMem (slOf []) (slOf [⟨0xff000000000000000000000000000000#u128, 8#u8⟩]) = ok false := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact valid_of _ _ _ (by decide +kernel)

/-- A rule that gives a prefix of 31 a broadcast address, or that reads each address against its own
network alone, answers otherwise than the calls above. -/
example :
    ¬ (∀ c : Cidr4, Ip.addrs_valid testMem (slOf [c] (by simp)) (slOf []) = ok true →
      ¬ (c.«prefix».val < 32 ∧ c.address.val % 2 ^ (32 - c.«prefix».val) = 2 ^ (32 - c.«prefix».val) - 1)) ∧
    ¬ (∀ a b : Cidr4, ¬ NotForHosts4 [a] a → ¬ NotForHosts4 [b] b →
      Ip.addrs_valid testMem (slOf [a, b] (by simp)) (slOf []) = ok true) := by
  constructor
  · intro rule
    exact rule ⟨0x0a0000ff#u32, 31#u8⟩ (valid_of _ _ _ (by decide +kernel)) (by decide +kernel)
  · intro rule
    have said := rule ⟨0x0a0000ff#u32, 32#u8⟩ ⟨0x0a000001#u32, 24#u8⟩ (by decide +kernel) (by decide +kernel)
    rw [valid_of _ _ false (by decide +kernel)] at said
    simp at said

end Addresses

end IpLayerAcceptance.Runs
