import IpLayer.Inv.IpInv
import PartFrame
import IpLayer.Record.Ip
import IpLayer.Record.Spec

/-! # The fields of `IpInv0` and `IpInv`, one by one

`Fld` names each field of `IpLayerSend.IpInv0`, and `InvFld` those of
`IpLayerSend.IpInv` (the fields of `IpInv0` and `holdNone`). Each has `holds`
(the field's statement, word for word), `reads` and `specReads` (the native
and RFC-state parts its statement reads), `ofInv`, and `frame`: a field holds
after any step that keeps every part it reads. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host
open IpRecord

set_option autoImplicit false
open PartFrame

namespace IpInvFrame

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- One field of `IpInv0`. -/
inductive Fld where
  | memLaws | cfgEq | cfgOk | pmax | addr4 | addr6 | groups4Len | groups4Take | groups6Len
  | groups6Take | last4 | last4Redir | redirGateway | redirStands | last6 | reasm | reasmV4Ok | owed | icmpCountHalf
  | icmpSizeMtu | icmpSizeMax | owedOk | limit | limit4 | limitLeNow | nowBelowMax | paths
  | ident4Valid | ident4Clock | ident4Deadline | sent4Ids | heldNone | anyIp | routes4Empty | routes6Empty | expiry6Min | expiry4Min | agedLe | slotsFrozen | ringFrozen
  | dataRoom | reassemblyData4 | sound | v4Live | pmtu | pmtu4 | acquiring4 | loopback | gateway4 | timeout4 | timeoutHalf | sixLen | six | sixFit
  deriving DecidableEq, Repr

/-- The `Part`s of the native record that each field reads. -/
def Fld.reads : Fld → List Part
  | .memLaws => []
  | .cfgEq => [.config]
  | .cfgOk => []
  | .pmax => [.config, .payloadMax, .linkMtu6]
  | .addr4 => [.v4, .v4Len]
  | .addr6 => [.v6, .v6Len]
  | .groups4Len => [.groups4Len]
  | .groups4Take => [.groups4Len, .groups4]
  | .groups6Len => [.groups6Len]
  | .groups6Take => [.groups6Len, .groups6]
  | .last4 => [.last4, .redirect4Set]
  | .last4Redir => [.redirect4Set, .last4]
  | .redirGateway => [.redirect4Set, .redirect4Gw]
  | .redirStands => [.redirect4Set, .redirect4Gw, .redirect4Src, .redirect4Dst]
  | .last6 => [.last6]
  | .reasm => [.reasmMemory, .reasmSlots, .reasmCount, .reasmDataMax, .reasmHolding, .reasmEarliest]
  | .reasmV4Ok => []
  | .owed => [.icmpQueue, .icmpBytes, .icmpCount, .icmpSize, .icmpStart, .icmpLen]
  | .icmpCountHalf => [.icmpCount]
  | .icmpSizeMtu => [.icmpSize]
  | .icmpSizeMax => [.icmpSize]
  | .owedOk => [.redirect4Src, .redirect4Dst, .redirect4Tos, .redirect4Set, .redirect4Gw]
  | .limit => [.limit]
  | .limit4 => [.limit4]
  | .limitLeNow => [.limit, .now]
  | .nowBelowMax => [.now]
  | .paths => [.redirect4Src, .redirect4Dst, .redirect4Tos, .redirect4Set, .redirect4Gw]
  | .ident4Valid => [.ident4]
  | .ident4Clock => [.ident4, .now]
  | .ident4Deadline => [.ident4Wake, .now]
  | .sent4Ids => [.ident4, .now]
  | .heldNone => []
  | .anyIp => []
  | .routes4Empty => [.routes4Len]
  | .routes6Empty => [.routes6Len]
  | .expiry6Min => []
  | .expiry4Min => []
  | .agedLe => [.now]
  | .slotsFrozen => [.reasmCount]
  | .ringFrozen => [.icmpCount]
  | .dataRoom => [.reasmDataMax]
  | .reassemblyData4 => [.reasmDataMax]
  | .sound => []
  | .v4Live => []
  | .pmtu => [.pmtu6, .pathMtuEntries, .hasPmtu6, .config]
  | .pmtu4 => [.pmtu4, .pathMtuEntries, .hasPmtu4, .config]
  | .acquiring4 => [.acquiring4]
  | .loopback => []
  | .gateway4 => []
  | .timeout4 => []
  | .timeoutHalf => []
  | .sixLen => [.six]
  | .six => [.six]
  | .sixFit => [.six, .addressLimits, .v6, .config]

/-- The `SpecPart`s of the RFC state that each field reads. -/
def Fld.specReads : Fld → List SpecPart
  | .memLaws => []
  | .cfgEq => []
  | .cfgOk => []
  | .pmax => [.linkMtu6]
  | .addr4 => []
  | .addr6 => []
  | .groups4Len => []
  | .groups4Take => []
  | .groups6Len => []
  | .groups6Take => []
  | .last4 => []
  | .last4Redir => []
  | .redirGateway => []
  | .redirStands => []
  | .last6 => []
  | .reasm => [.reasm]
  | .reasmV4Ok => [.reasm]
  | .owed => [.owed]
  | .icmpCountHalf => []
  | .icmpSizeMtu => []
  | .icmpSizeMax => []
  | .owedOk => [.owed]
  | .limit => [.errors6]
  | .limit4 => []
  | .limitLeNow => []
  | .nowBelowMax => []
  | .paths => [.paths]
  | .ident4Valid | .ident4Clock | .ident4Deadline => []
  | .sent4Ids => [.sent4]
  | .heldNone => [.held]
  | .anyIp => [.anyIp]
  | .routes4Empty => []
  | .routes6Empty => []
  | .expiry6Min => []
  | .expiry4Min => []
  | .agedLe => [.aged]
  | .slotsFrozen => [.slots]
  | .ringFrozen => [.ring]
  | .dataRoom => []
  | .reassemblyData4 => [.reassemblyData4]
  | .sound => [.reasm]
  | .v4Live => [.reasm]
  | .pmtu => [.paths, .pmtu6Slots, .aged]
  | .pmtu4 => [.pmtu4, .aged]
  | .acquiring4 => [.acquiring4]
  | .loopback => [.loopback]
  | .gateway4 => [.gateway4]
  | .timeout4 => [.timeout4]
  | .timeoutHalf => []
  | .sixLen => []
  | .six => [.six]
  | .sixFit => []

/-- Whether `f` reads a part in `changed` or `specChanged`. -/
def Fld.Touched (f : Fld) (changed : List Part) (specChanged : List SpecPart) : Bool :=
  touched f.reads f.specReads changed specChanged


/-- Each field's exact statement in `IpInv0`. -/
def Fld.holds (f : Fld)
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c : Config) (e4 : List Cidr4)
    (e6 : Addresses6) (g4 : List U32) (g6 : List U128) (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (q : Whole.State) : Prop :=
  match f with
  | .memLaws => MemLaws mem
  | .cfgEq => s.host.config = c
  | .cfgOk => ConfigOk c e4 e6 g4 g6
  | .pmax => PayloadMax c e4 e6 g4 g6 s q
  | .addr4 => ∃ s4, mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref s.host.v4 = ok s4 ∧
      s.host.v4_len.val ≤ s4.length ∧ s4.val.take s.host.v4_len.val = e4
  | .addr6 => ∃ s6, mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref s.host.v6 = ok s6 ∧
      s.host.v6_len.val ≤ s6.length ∧ s6.val.take s.host.v6_len.val = e6.held
  | .groups4Len => s.host.groups4_len.val ≤ 8
  | .groups4Take => s.host.groups4.val.take s.host.groups4_len.val = g4
  | .groups6Len => s.host.groups6_len.val ≤ 8
  | .groups6Take => s.host.groups6.val.take s.host.groups6_len.val = g6
  | .last4 => ∀ d nh, s.host.last4 = (d, some nh) →
      s.host.redirect4_set = false ∧
      ∀ src tos, src.val / 2 ^ 24 ≠ 0 → e4.any (fun e => decide (e.address = src)) = true →
        hop4For c e4 none src d tos = some nh
  | .last4Redir => s.host.redirect4_set = true → s.host.last4 = (0#u32, none)
  | .redirGateway => s.host.redirect4_set = true →
      bcastHop4 e4 c.gateway4 = false ∧ bcastHop4 e4 s.host.redirect4_gw = false
  | .redirStands => s.host.redirect4_set = true →
      (hostOf c e4 e6 g4 g6).onNet4 (natBytes 4 s.host.redirect4_gw.val) = true ∧
      e4.all (fun e => decide (e.address ≠ s.host.redirect4_gw)) = true ∧
      direct4 (hostOf c e4 ⟨[], []⟩ [] []) (natBytes 4 s.host.redirect4_src.val)
        (natBytes 4 s.host.redirect4_dst.val) = false
  | .last6 => ∀ src dst nh, s.host.last6 = (src, dst, some nh) →
      e6.held.any (fun e => decide (e.address = src)) = true ∧ hop6Of c.gateway6 e6 dst = some nh
  | .reasm => ReasmInv mem (hostOf c e4 e6 g4 g6) s.reasm q.reasm
  | .reasmV4Ok => ∀ k r, (k, r) ∈ q.reasm → (∃ s d p i, k = .v4 s d p i) →
      ∀ redir st, PathsInv c redir st → RedirUsable e4 c redir →
        V4ExpirableWith (hostOf c e4 e6 g4 g6) st (OwedFrameOk c e4 e6 g4 g6 redir) r
  | .owed => Owes mem s.host.icmp q.owed
  | .icmpCountHalf => s.host.icmp.count.val + s.host.icmp.count.val ≤ Usize.max
  | .icmpSizeMtu => c.mtu.val ≤ s.host.icmp.size.val
  | .icmpSizeMax => s.host.icmp.size.val ≤ 65535
  | .owedOk => ∀ f ∈ q.owed, OwedFrameOk c e4 e6 g4 g6 (redirOf s.host) f
  | .limit => LimitInv s.host.limit q.errors6
  | .limit4 => s.host.limit4.tokens.val ≤ 10
  | .limitLeNow => s.host.limit.last.val ≤ s.host.now.val
  | .nowBelowMax => s.host.now.val < U64.max
  | .paths => PathsInv c (redirOf s.host) q.paths
  | .ident4Valid => IpLayerId4.Valid s.host.ident4
  | .ident4Clock => IpLayerId4.TableAt s.host.ident4 s.host.now.val
  | .ident4Deadline => s.host.ident4_wake.val ≤ s.host.now.val + U64.max / 2
  | .sent4Ids => Ipv4IdHistory U64.max s.host.now.val (IpLayerId4.windows s.host.ident4) q.sent4
  | .heldNone => q.held = none
  | .anyIp => q.anyIp = c.any_ip
  | .routes4Empty => s.host.routes4_len = 0#usize
  | .routes6Empty => s.host.routes6_len = 0#usize
  | .expiry6Min => 300000 ≤ c.path_mtu_expiry_ms.2.val
  | .expiry4Min => 600000 ≤ c.path_mtu_expiry_ms.1.val
  | .agedLe => q.aged ≤ s.host.now.val
  | .slotsFrozen => q.slots = s.reasm.count.val
  | .ringFrozen => q.ring = s.host.icmp.count.val
  | .dataRoom => FictionetSpec.Ip.Host.limit4 (hostOf c e4 e6 g4 g6) ≤ s.reasm.data_max.val + 20 ∧
    (1280 ≤ c.mtu.val → 1460 ≤ s.reasm.data_max.val)
  | .reassemblyData4 => q.reassembly_data4 = some s.reasm.data_max.val
  | .sound => ∀ k r, (k, r) ∈ q.reasm → IpLayerRuns.Sound r
  | .v4Live => ∀ s d p i r, (Key.v4 s d p i, r) ∈ q.reasm → r.abandoned = false
  | .pmtu => Pmtu6Related mem s.host q.pmtu6Slots c.mtu.val q.aged q.paths.paths
  | .pmtu4 => Pmtu4Related mem s.host q.aged q.pmtu4
  | .acquiring4 => q.acquiring4 = (match s.host.acquiring4 with | .No => false | .OnLink => true)
  | .loopback => q.loopback = c.loopback
  | .gateway4 => q.gateway4 = RfcFormIpReading.ipGateway4 c.gateway4
  | .timeout4 => q.timeout4 = c.reassembly_timeout_ms.val
  | .timeoutHalf => c.reassembly_timeout_ms.val ≤ U64.max / 2
  | .sixLen => s.host.six.len.val ≤ 8
  | .six => SixRel s.host.six e6 c.gateway6 q.six
  | .sixFit => SixFit mem s.host

/-- Every field holds of a state satisfying `IpInv0`. -/
theorem Fld.ofInv
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config} {e4 : List Cidr4}
    {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} (h : IpInv0 mem c e4 e6 g4 g6 s q) :
    ∀ f : Fld, f.holds mem c e4 e6 g4 g6 s q := by
  intro f
  cases f with
  | memLaws => exact h.memLaws
  | cfgEq => exact h.cfgEq
  | cfgOk => exact h.cfgOk
  | pmax => exact h.pmax
  | addr4 => exact h.addr4
  | addr6 => exact h.addr6
  | groups4Len => exact h.groups4Len
  | groups4Take => exact h.groups4Take
  | groups6Len => exact h.groups6Len
  | groups6Take => exact h.groups6Take
  | last4 => exact h.last4
  | last4Redir => exact h.last4Redir
  | redirGateway => exact h.redirGateway
  | redirStands => exact h.redirStands
  | last6 => exact h.last6
  | reasm => exact h.reasm
  | reasmV4Ok => exact h.reasmV4Ok
  | owed => exact h.owed
  | icmpCountHalf => exact h.icmpCountHalf
  | icmpSizeMtu => exact h.icmpSizeMtu
  | icmpSizeMax => exact h.icmpSizeMax
  | owedOk => exact h.owedOk
  | limit => exact h.limit
  | limit4 => exact h.limit4
  | limitLeNow => exact h.limitLeNow
  | nowBelowMax => exact h.nowBelowMax
  | paths => exact h.paths
  | ident4Valid => exact h.ident4Valid
  | ident4Clock => exact h.ident4Clock
  | ident4Deadline => exact h.ident4Deadline
  | sent4Ids => exact h.sent4Ids
  | heldNone => exact h.heldNone
  | anyIp => exact h.anyIp
  | routes4Empty => exact h.routes4Empty
  | routes6Empty => exact h.routes6Empty
  | expiry6Min => exact h.expiry6Min
  | expiry4Min => exact h.expiry4Min
  | agedLe => exact h.agedLe
  | slotsFrozen => exact h.slotsFrozen
  | ringFrozen => exact h.ringFrozen
  | dataRoom => exact h.dataRoom
  | reassemblyData4 => exact h.reassemblyData4
  | sound => exact h.sound
  | v4Live => exact h.v4Live
  | pmtu => exact h.pmtu
  | pmtu4 => exact h.pmtu4
  | acquiring4 => exact h.acquiring4
  | loopback => exact h.loopback
  | gateway4 => exact h.gateway4
  | timeout4 => exact h.timeout4
  | timeoutHalf => exact h.timeoutHalf
  | sixLen => exact h.sixLen
  | six => exact h.six
  | sixFit => exact h.sixFit

/-- A field holds after a step that keeps every part it reads. -/
theorem Fld.frame (f : Fld)
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config} {e4 : List Cidr4}
    {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q q' : Whole.State}
    (ha : IpAgree f.reads s s') (hq : SpecAgree f.specReads q q')
    (h : f.holds mem c e4 e6 g4 g6 s q) : f.holds mem c e4 e6 g4 g6 s' q' := by
  cases f with
  | memLaws =>
    exact h
  | cfgEq =>
    have e0 : s'.host.config = s.host.config := ha .config (by decide)
    simp only [Fld.holds] at h ⊢
    simp only [e0]
    exact h
  | cfgOk =>
    exact h
  | pmax =>
    have e0 : s'.host.config = s.host.config := ha .config (by decide)
    have e1 : s'.host.payload_max = s.host.payload_max := ha .payloadMax (by decide)
    have e2 : s'.host.link_mtu6 = s.host.link_mtu6 := ha .linkMtu6 (by decide)
    have g0 : q'.linkMtu6 = q.linkMtu6 := hq .linkMtu6 (by decide)
    simp only [Fld.holds] at h ⊢
    exact h.frame e1 (by simp only [IpLayerPmtu.hostMtu6, e0, e2])
      (by simp only [Whole.State.cfg6, g0])
  | addr4 =>
    have e0 : s'.host.v4 = s.host.v4 := ha .v4 (by decide)
    have e1 : s'.host.v4_len = s.host.v4_len := ha .v4Len (by decide)
    simp only [Fld.holds] at h ⊢
    simp only [e0, e1]
    exact h
  | addr6 =>
    have e0 : s'.host.v6 = s.host.v6 := ha .v6 (by decide)
    have e1 : s'.host.v6_len = s.host.v6_len := ha .v6Len (by decide)
    simp only [Fld.holds] at h ⊢
    simp only [e0, e1]
    exact h
  | groups4Len =>
    have e0 : s'.host.groups4_len = s.host.groups4_len := ha .groups4Len (by decide)
    simp only [Fld.holds] at h ⊢
    simp only [e0]
    exact h
  | groups4Take =>
    have e0 : s'.host.groups4_len = s.host.groups4_len := ha .groups4Len (by decide)
    have e1 : s'.host.groups4 = s.host.groups4 := ha .groups4 (by decide)
    simp only [Fld.holds] at h ⊢
    simp only [e0, e1]
    exact h
  | groups6Len =>
    have e0 : s'.host.groups6_len = s.host.groups6_len := ha .groups6Len (by decide)
    simp only [Fld.holds] at h ⊢
    simp only [e0]
    exact h
  | groups6Take =>
    have e0 : s'.host.groups6_len = s.host.groups6_len := ha .groups6Len (by decide)
    have e1 : s'.host.groups6 = s.host.groups6 := ha .groups6 (by decide)
    simp only [Fld.holds] at h ⊢
    simp only [e0, e1]
    exact h
  | last4 =>
    have e0 : s'.host.last4 = s.host.last4 := ha .last4 (by decide)
    have e1 : s'.host.redirect4_set = s.host.redirect4_set := ha .redirect4Set (by decide)
    simp only [Fld.holds] at h ⊢
    simp only [e0, e1]
    exact h
  | last4Redir =>
    have e0 : s'.host.redirect4_set = s.host.redirect4_set := ha .redirect4Set (by decide)
    have e1 : s'.host.last4 = s.host.last4 := ha .last4 (by decide)
    simp only [Fld.holds] at h ⊢
    simp only [e0, e1]
    exact h
  | redirGateway =>
    have e0 : s'.host.redirect4_set = s.host.redirect4_set := ha .redirect4Set (by decide)
    have e1 : s'.host.redirect4_gw = s.host.redirect4_gw := ha .redirect4Gw (by decide)
    simp only [Fld.holds] at h ⊢
    simp only [e0, e1]
    exact h
  | redirStands =>
    have e0 : s'.host.redirect4_set = s.host.redirect4_set := ha .redirect4Set (by decide)
    have e1 : s'.host.redirect4_gw = s.host.redirect4_gw := ha .redirect4Gw (by decide)
    have e2 : s'.host.redirect4_src = s.host.redirect4_src := ha .redirect4Src (by decide)
    have e3 : s'.host.redirect4_dst = s.host.redirect4_dst := ha .redirect4Dst (by decide)
    simp only [Fld.holds] at h ⊢
    simp only [e0, e1, e2, e3]
    exact h
  | last6 =>
    have e0 : s'.host.last6 = s.host.last6 := ha .last6 (by decide)
    simp only [Fld.holds] at h ⊢
    simp only [e0]
    exact h
  | reasm =>
    have e0 : s'.reasm.memory = s.reasm.memory := ha .reasmMemory (by decide)
    have e1 : s'.reasm.slots = s.reasm.slots := ha .reasmSlots (by decide)
    have e2 : s'.reasm.count = s.reasm.count := ha .reasmCount (by decide)
    have e3 : s'.reasm.data_max = s.reasm.data_max := ha .reasmDataMax (by decide)
    have e4 : s'.reasm.holding = s.reasm.holding := ha .reasmHolding (by decide)
    have e5 : s'.reasm.earliest = s.reasm.earliest := ha .reasmEarliest (by decide)
    have g0 : q'.reasm = q.reasm := hq .reasm (by decide)
    have er : s'.reasm = s.reasm := reasm_ext e0 e1 e2 e3 e4 e5
    simp only [Fld.holds] at h ⊢
    simp only [g0, er]
    exact h
  | reasmV4Ok =>
    have g0 : q'.reasm = q.reasm := hq .reasm (by decide)
    simp only [Fld.holds] at h ⊢
    simp only [g0]
    exact h
  | owed =>
    have e0 : s'.host.icmp.queue = s.host.icmp.queue := ha .icmpQueue (by decide)
    have e1 : s'.host.icmp.bytes = s.host.icmp.bytes := ha .icmpBytes (by decide)
    have e2 : s'.host.icmp.count = s.host.icmp.count := ha .icmpCount (by decide)
    have e3 : s'.host.icmp.size = s.host.icmp.size := ha .icmpSize (by decide)
    have e4 : s'.host.icmp.start = s.host.icmp.start := ha .icmpStart (by decide)
    have e5 : s'.host.icmp.len = s.host.icmp.len := ha .icmpLen (by decide)
    have g0 : q'.owed = q.owed := hq .owed (by decide)
    have ei : s'.host.icmp = s.host.icmp := icmp_ext e0 e1 e2 e3 e4 e5
    simp only [Fld.holds] at h ⊢
    simp only [g0, ei]
    exact h
  | icmpCountHalf =>
    have e0 : s'.host.icmp.count = s.host.icmp.count := ha .icmpCount (by decide)
    simp only [Fld.holds] at h ⊢
    simp only [e0]
    exact h
  | icmpSizeMtu =>
    have e0 : s'.host.icmp.size = s.host.icmp.size := ha .icmpSize (by decide)
    simp only [Fld.holds] at h ⊢
    simp only [e0]
    exact h
  | icmpSizeMax =>
    have e0 : s'.host.icmp.size = s.host.icmp.size := ha .icmpSize (by decide)
    simp only [Fld.holds] at h ⊢
    simp only [e0]
    exact h
  | owedOk =>
    have e0 : s'.host.redirect4_src = s.host.redirect4_src := ha .redirect4Src (by decide)
    have e1 : s'.host.redirect4_dst = s.host.redirect4_dst := ha .redirect4Dst (by decide)
    have e2 : s'.host.redirect4_tos = s.host.redirect4_tos := ha .redirect4Tos (by decide)
    have e3 : s'.host.redirect4_set = s.host.redirect4_set := ha .redirect4Set (by decide)
    have e4 : s'.host.redirect4_gw = s.host.redirect4_gw := ha .redirect4Gw (by decide)
    have g0 : q'.owed = q.owed := hq .owed (by decide)
    have ed : redirOf s'.host = redirOf s.host := by simp only [redirOf, e0, e1, e2, e3, e4]
    simp only [Fld.holds] at h ⊢
    simp only [g0, ed]
    exact h
  | limit =>
    have e0 : s'.host.limit = s.host.limit := ha .limit (by decide)
    have g0 : q'.errors6 = q.errors6 := hq .errors6 (by decide)
    simp only [Fld.holds] at h ⊢
    simp only [e0, g0]
    exact h
  | limit4 =>
    have e0 : s'.host.limit4 = s.host.limit4 := ha .limit4 (by decide)
    simp only [Fld.holds] at h ⊢
    simp only [e0]
    exact h
  | limitLeNow =>
    have e0 : s'.host.limit = s.host.limit := ha .limit (by decide)
    have e1 : s'.host.now = s.host.now := ha .now (by decide)
    simp only [Fld.holds] at h ⊢
    simp only [e0, e1]
    exact h
  | nowBelowMax =>
    have e0 : s'.host.now = s.host.now := ha .now (by decide)
    simp only [Fld.holds] at h ⊢
    simp only [e0]
    exact h
  | paths =>
    have e0 : s'.host.redirect4_src = s.host.redirect4_src := ha .redirect4Src (by decide)
    have e1 : s'.host.redirect4_dst = s.host.redirect4_dst := ha .redirect4Dst (by decide)
    have e2 : s'.host.redirect4_tos = s.host.redirect4_tos := ha .redirect4Tos (by decide)
    have e3 : s'.host.redirect4_set = s.host.redirect4_set := ha .redirect4Set (by decide)
    have e4 : s'.host.redirect4_gw = s.host.redirect4_gw := ha .redirect4Gw (by decide)
    have g0 : q'.paths = q.paths := hq .paths (by decide)
    have ed : redirOf s'.host = redirOf s.host := by simp only [redirOf, e0, e1, e2, e3, e4]
    simp only [Fld.holds] at h ⊢
    simp only [g0, ed]
    exact h
  | ident4Valid =>
    have ids : s'.host.ident4 = s.host.ident4 := ha .ident4 (by decide)
    simp only [Fld.holds, ids] at h ⊢
    exact h
  | ident4Clock =>
    have ids : s'.host.ident4 = s.host.ident4 := ha .ident4 (by decide)
    have clock : s'.host.now = s.host.now := ha .now (by decide)
    simp only [Fld.holds, ids, clock] at h ⊢
    exact h
  | ident4Deadline =>
    have wake : s'.host.ident4_wake = s.host.ident4_wake := ha .ident4Wake (by decide)
    have clock : s'.host.now = s.host.now := ha .now (by decide)
    simp only [Fld.holds, wake, clock] at h ⊢
    exact h
  | sent4Ids =>
    have ids : s'.host.ident4 = s.host.ident4 := ha .ident4 (by decide)
    have clock : s'.host.now = s.host.now := ha .now (by decide)
    have history : q'.sent4 = q.sent4 := hq .sent4 (by decide)
    simp only [Fld.holds, ids, clock, history] at h ⊢
    exact h
  | heldNone =>
    have g0 : q'.held = q.held := hq .held (by decide)
    simp only [Fld.holds] at h ⊢
    simp only [g0]
    exact h
  | anyIp =>
    have g0 : q'.anyIp = q.anyIp := hq .anyIp (by decide)
    simp only [Fld.holds] at h ⊢
    rw [g0]
    exact h
  | routes4Empty =>
    have e0 : s'.host.routes4_len = s.host.routes4_len := ha .routes4Len (by decide)
    simp only [Fld.holds] at h ⊢
    simp only [e0]
    exact h
  | routes6Empty =>
    have e0 : s'.host.routes6_len = s.host.routes6_len := ha .routes6Len (by decide)
    simp only [Fld.holds] at h ⊢
    simp only [e0]
    exact h
  | expiry6Min =>
    exact h
  | expiry4Min =>
    exact h
  | agedLe =>
    have e0 : s'.host.now = s.host.now := ha .now (by decide)
    have g0 : q'.aged = q.aged := hq .aged (by decide)
    simp only [Fld.holds] at h ⊢
    simp only [e0, g0]
    exact h
  | slotsFrozen =>
    have e0 : s'.reasm.count = s.reasm.count := ha .reasmCount (by decide)
    have g0 : q'.slots = q.slots := hq .slots (by decide)
    simp only [Fld.holds] at h ⊢
    simp only [e0, g0]
    exact h
  | ringFrozen =>
    have e0 : s'.host.icmp.count = s.host.icmp.count := ha .icmpCount (by decide)
    have g0 : q'.ring = q.ring := hq .ring (by decide)
    simp only [Fld.holds] at h ⊢
    simp only [e0, g0]
    exact h
  | dataRoom =>
    have e0 : s'.reasm.data_max = s.reasm.data_max := ha .reasmDataMax (by decide)
    simp only [Fld.holds] at h ⊢
    simp only [e0]
    exact h
  | reassemblyData4 =>
    have e0 : s'.reasm.data_max = s.reasm.data_max := ha .reasmDataMax (by decide)
    have g0 : q'.reassembly_data4 = q.reassembly_data4 := hq .reassemblyData4 (by decide)
    simp only [Fld.holds] at h ⊢
    simpa only [e0, g0] using h
  | sound =>
    have g0 : q'.reasm = q.reasm := hq .reasm (by decide)
    simp only [Fld.holds] at h ⊢
    simp only [g0]
    exact h
  | v4Live =>
    have g0 : q'.reasm = q.reasm := hq .reasm (by decide)
    simp only [Fld.holds] at h ⊢
    simp only [g0]
    exact h
  | pmtu =>
    have cache : s'.host.pmtu6 = s.host.pmtu6 := ha .pmtu6 (by decide)
    have counts : s'.host.path_mtu_entries = s.host.path_mtu_entries := ha .pathMtuEntries (by decide)
    have active : s'.host.has_pmtu6 = s.host.has_pmtu6 := ha .hasPmtu6 (by decide)
    have conf : s'.host.config = s.host.config := ha .config (by decide)
    have slots : q'.pmtu6Slots = q.pmtu6Slots := hq .pmtu6Slots (by decide)
    have paths : q'.paths = q.paths := hq .paths (by decide)
    have aged : q'.aged = q.aged := hq .aged (by decide)
    simp only [Fld.holds, Pmtu6Related, IpLayerPmtu.Pmtu6View] at h ⊢
    simpa only [cache, counts, active, conf, slots, paths, aged] using h
  | pmtu4 =>
    have cache : s'.host.pmtu4 = s.host.pmtu4 := ha .pmtu4 (by decide)
    have counts : s'.host.path_mtu_entries = s.host.path_mtu_entries := ha .pathMtuEntries (by decide)
    have active : s'.host.has_pmtu4 = s.host.has_pmtu4 := ha .hasPmtu4 (by decide)
    have conf : s'.host.config = s.host.config := ha .config (by decide)
    have model : q'.pmtu4 = q.pmtu4 := hq .pmtu4 (by decide)
    have aged : q'.aged = q.aged := hq .aged (by decide)
    simp only [Fld.holds, Pmtu4Related, IpLayerPmtu.Pmtu4View] at h ⊢
    simpa only [cache, counts, active, conf, model, aged] using h
  | acquiring4 =>
    have e0 : s'.host.acquiring4 = s.host.acquiring4 := ha .acquiring4 (by decide)
    have g0 : q'.acquiring4 = q.acquiring4 := hq .acquiring4 (by decide)
    simp only [Fld.holds] at h ⊢
    simp only [e0, g0]
    exact h
  | loopback =>
    have g0 : q'.loopback = q.loopback := hq .loopback (by decide)
    simp only [Fld.holds] at h ⊢
    rw [g0]
    exact h
  | gateway4 =>
    have g0 : q'.gateway4 = q.gateway4 := hq .gateway4 (by decide)
    simp only [Fld.holds] at h ⊢
    rw [g0]
    exact h
  | timeout4 =>
    have g0 : q'.timeout4 = q.timeout4 := hq .timeout4 (by decide)
    simp only [Fld.holds] at h ⊢
    rw [g0]
    exact h
  | timeoutHalf =>
    exact h
  | sixLen =>
    have e0 : s'.host.six = s.host.six := ha .six (by decide)
    simp only [Fld.holds] at h ⊢
    simp only [e0]
    exact h
  | six =>
    have e0 : s'.host.six = s.host.six := ha .six (by decide)
    have g0 : q'.six = q.six := hq .six (by decide)
    simp only [Fld.holds] at h ⊢
    simp only [e0, g0]
    exact h
  | sixFit =>
    have e0 : s'.host.six = s.host.six := ha .six (by decide)
    have e1 : s'.host.address_limits = s.host.address_limits := ha .addressLimits (by decide)
    have e2 : s'.host.v6 = s.host.v6 := ha .v6 (by decide)
    have e3 : s'.host.config = s.host.config := ha .config (by decide)
    simp only [Fld.holds] at h ⊢
    obtain ⟨valid, limit, arena, mtu⟩ := h
    exact ⟨by rw [e0]; exact valid, by rw [e0, e1]; exact limit,
      by rw [e0, e2]; exact arena, by rw [e0, e3]; exact mtu⟩

/-- One field of `IpInv`: a field of `IpInv0`, or `holdNone`. -/
inductive InvFld where
  | base (f : Fld)
  | holdNone
  deriving DecidableEq, Repr

/-- The `Part`s of the native record that each field reads. -/
def InvFld.reads : InvFld → List Part
  | .base f => f.reads
  | .holdNone => [.reasmHolding, .reasmCount]

/-- The `SpecPart`s of the RFC state that each field reads. -/
def InvFld.specReads : InvFld → List SpecPart
  | .base f => f.specReads
  | .holdNone => []

/-- Whether `f` reads a part in `changed` or `specChanged`. -/
def InvFld.Touched (f : InvFld) (changed : List Part) (specChanged : List SpecPart) : Bool :=
  touched f.reads f.specReads changed specChanged


/-- Each field's exact statement in `IpInv`. -/
def InvFld.holds (f : InvFld)
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c : Config) (e4 : List Cidr4)
    (e6 : Addresses6) (g4 : List U32) (g6 : List U128) (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (q : Whole.State) : Prop :=
  match f with
  | .base f => f.holds mem c e4 e6 g4 g6 s q
  | .holdNone => s.reasm.holding = s.reasm.count

/-- Every field holds of a state satisfying `IpInv`. -/
theorem InvFld.ofInv
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config} {e4 : List Cidr4}
    {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} (h : IpInv mem c e4 e6 g4 g6 s q) :
    ∀ f : InvFld, f.holds mem c e4 e6 g4 g6 s q := by
  intro f
  cases f with
  | base f => exact Fld.ofInv h.toIpInv0 f
  | holdNone => exact h.holdNone

/-- A field holds after a step that keeps every part it reads. -/
theorem InvFld.frame (f : InvFld)
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config} {e4 : List Cidr4}
    {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q q' : Whole.State}
    (ha : IpAgree f.reads s s') (hq : SpecAgree f.specReads q q')
    (h : f.holds mem c e4 e6 g4 g6 s q) : f.holds mem c e4 e6 g4 g6 s' q' := by
  cases f with
  | base f => exact Fld.frame f ha hq h
  | holdNone =>
    have e0 : s'.reasm.holding = s.reasm.holding := ha .reasmHolding (by decide)
    have e1 : s'.reasm.count = s.reasm.count := ha .reasmCount (by decide)
    simp only [InvFld.holds] at h ⊢
    simp only [e0, e1]
    exact h

end IpInvFrame
