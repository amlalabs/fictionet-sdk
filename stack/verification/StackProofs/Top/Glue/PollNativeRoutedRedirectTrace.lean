import StackProofs.Top.Glue.PollNativeRoutedArrivalV4Redirect
import StackProofs.Top.Glue.PollPublicFullRangeApplications
import StackProofs.Top.Glue.PollEntryIpNativeMinMtuInit
import IpLayer.Lemmas.Queue.SlotPush

/-! Concrete native IPv4 Redirect trace with zero default router
(`c.gateway4 = 0#u32`) and two installed static IPv4 routes
(`198.51.100.0/24 → 10.0.0.1` and `203.0.113.0/24 → 10.0.0.3`) on local subnet
`10.0.0.2/24`, exercising actual `v4.deliver`, `v4.handle_redirect`,
`Host.next_hop4_for_at`, `Host.settle_owed`, and `icmp.Icmp.push` across:
1. Static-route Redirect acceptance with `IpNativeRoutedInv` and `¬ PathsInv`,
2. Rejection of a non-matching sender when the active Redirect outranks static routing,
3. Same-key Redirect update without eviction,
4. Different-key Redirect eviction with independent fallback to Route A plus
   Stage 1 / Stage 2 rerouting of nonempty owed frames,
5. Still-owed (`LeftOwed`) delivery leaving the active Redirect untouched. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4 IpLayerReroute IpLayerRedirect IpLayerFrontFitting IpLayerBuild
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

section RoutedRedirectTrace

abbrev traceR : Usize := 7172#usize
abbrev traceMB : Usize := 6000#usize

/-- Concrete host configuration with no default IPv4 router (`gateway4 = 0#u32`). -/
def traceCfg : Config := initStackIpConfig 1500#usize false

def traceSelf : U32 := 0x0a000002#u32
def traceCidr : Cidr4 := { address := traceSelf, «prefix» := 24#u8 }
def traceE4 : List Cidr4 := [traceCidr]

def traceRtrA : U32 := 0x0a000001#u32
def traceRtrB : U32 := 0x0a000003#u32
def traceGw1 : U32 := 0x0a000004#u32
def traceGw2 : U32 := 0x0a000005#u32
def traceGw3 : U32 := 0x0a000006#u32
def traceGwBad : U32 := 0x0a000007#u32
def traceDstA : U32 := 0xc6336409#u32
def traceDstB : U32 := 0xcb007109#u32

def traceRouteA : routes.Route4 :=
  { «prefix» := 0xc6336400#u32, prefix_len := 24#u8, gateway := traceRtrA, expires_at := core.num.U64.MAX }
def traceRouteB : routes.Route4 :=
  { «prefix» := 0xcb007100#u32, prefix_len := 24#u8, gateway := traceRtrB, expires_at := core.num.U64.MAX }
def traceR4 : List routes.Route4 := [traceRouteA, traceRouteB]
def traceKeyA : PathKey := redirectPathKey traceSelf traceDstA 0#u8
def traceKeyB : PathKey := redirectPathKey traceSelf traceDstB 0#u8
private def u8Of (n : Nat) : U8 := UScalar.ofNatCore (n % 256) (Nat.mod_lt _ (by decide))
private def be32U8 (x : U32) : List U8 :=
  [u8Of (x.val / 16777216), u8Of (x.val / 65536), u8Of (x.val / 256), u8Of x.val]

/-- Concrete 56-byte IPv4 ICMPv4 Redirect packet (code 1, host redirect) with
explicit IPv4 header checksum and ICMPv4 checksum. -/
def mkTraceRedirectPkt4 (src gw qdst : U32) (ipSumHi ipSumLo icmpSumHi icmpSumLo : U8) : Slice U8 :=
  Slice.from
    ([0x45#u8, 0#u8, 0#u8, 56#u8, 0#u8, 0#u8, 0#u8, 0#u8, 64#u8, 1#u8, ipSumHi, ipSumLo] ++
      be32U8 src ++ be32U8 traceSelf ++
      [5#u8, 1#u8, icmpSumHi, icmpSumLo] ++ be32U8 gw ++
      [0x45#u8, 0#u8, 0#u8, 28#u8, 0#u8, 0#u8, 0#u8, 0#u8, 64#u8, 17#u8, 0#u8, 0#u8] ++
      be32U8 traceSelf ++ be32U8 qdst ++
      [0#u8, 53#u8, 0#u8, 53#u8, 0#u8, 8#u8, 0#u8, 0#u8]) (by simp [be32U8]; scalar_tac)

/-- Concrete 28-byte IPv4 UDP datagram bytes for owed-frame rerouting tests. -/
def mkTraceOwedBytes4 (dst : U32) : List U8 :=
  [0x45#u8, 0#u8, 0#u8, 28#u8, 0#u8, 0#u8, 0#u8, 0#u8, 64#u8, 17#u8, 0#u8, 0#u8] ++
  be32U8 traceSelf ++ be32U8 dst ++
  [0#u8, 53#u8, 0#u8, 53#u8, 0#u8, 8#u8, 0#u8, 0#u8]

/-- Concrete owed frame on `(traceSelf, dst, 0)` with next-hop `hop`. -/
def mkTraceOwedFrame4 (dst hop : U32) : StackBoundary.Frame :=
  ⟨natBytes 4 hop.val, wire (mkTraceOwedBytes4 dst), 0⟩

def tracePkt1 : Slice U8 := mkTraceRedirectPkt4 traceRtrA traceGw1 traceDstA 0x66#u8 0xc3#u8 0x37#u8 0x1c#u8
def tracePkt2 : Slice U8 := mkTraceRedirectPkt4 traceRtrA traceGwBad traceDstA 0x66#u8 0xc3#u8 0x37#u8 0x19#u8
def tracePkt3 : Slice U8 := mkTraceRedirectPkt4 traceGw1 traceGw2 traceDstA 0x66#u8 0xc0#u8 0x37#u8 0x1b#u8
def tracePkt4 : Slice U8 := mkTraceRedirectPkt4 traceRtrB traceGw3 traceDstB 0x66#u8 0xc1#u8 0x25#u8 0x4d#u8

private structure TracePktFacts (p : Slice U8) (src gw qdst : U32) : Prop where
  wf : WellFormed4 (wire p.val)
  whole : Whole4 (wire p.val)
  clean : Clean4 (wire p.val)
  no_sr : (options4 (wire p.val)).any sourceRoute = false
  addr : Addressed4 (hostOf traceCfg traceE4 [] [] []) (wire p.val) .unicast
  proto : v4Protocol (wire p.val) = 1
  src_eq : v4Src (wire p.val) = src.val
  len8 : 8 ≤ (payload4 (wire p.val)).length
  csum : ChecksumVerifies (payload4 (wire p.val))
  t5 : byteAt (payload4 (wire p.val)) 0 = 5
  code1 : byteAt (payload4 (wire p.val)) 1 = 1
  len28 : 28 ≤ (payload4 (wire p.val)).length
  gw_eq : be32 (payload4 (wire p.val)) 4 = gw.val
  qlen20 : 20 ≤ ((payload4 (wire p.val)).drop 8).length
  qver4 : v4Version ((payload4 (wire p.val)).drop 8) = 4
  qihl5 : 5 ≤ v4Ihl ((payload4 (wire p.val)).drop 8)
  qhl_le : v4HeaderLen ((payload4 (wire p.val)).drop 8) ≤ ((payload4 (wire p.val)).drop 8).length
  qsrc_eq : source4 ((payload4 (wire p.val)).drop 8) = natBytes 4 traceSelf.val
  qdst_eq : v4Dst ((payload4 (wire p.val)).drop 8) = qdst.val
  qtos_eq : v4Tos ((payload4 (wire p.val)).drop 8) = 0

private theorem trace_lpm4_dstA (now : Nat) (hnow : now < core.num.U64.MAX.val) (sg : Option U32)
    (h : LongestPrefixRoute4 (traceR4.map toSpecRoute4) traceDstA.bv now (sg.map UScalar.bv)) : sg = some traceRtrA := by
  have hA : routeMatches4 now traceDstA.bv (toSpecRoute4 traceRouteA) := by
    unfold routeMatches4 toSpecRoute4 traceRouteA traceDstA traceRtrA; exact ⟨hnow, by decide, by decide, by decide⟩
  have hB : ¬ routeMatches4 now traceDstA.bv (toSpecRoute4 traceRouteB) := by
    rintro ⟨_, _, _, hm⟩; revert hm; unfold toSpecRoute4 traceRouteB traceDstA; decide
  cases sg with
  | none =>
    simp only [Option.map_none, LongestPrefixRoute4, List.map_cons, List.map_nil, traceR4] at h
    exact False.elim (h (toSpecRoute4 traceRouteA) (by simp) hA)
  | some g =>
    simp only [Option.map_some, LongestPrefixRoute4, List.map_cons, List.map_nil, traceR4] at h
    obtain ⟨r, hr, hmatch, hgw, _⟩ := h; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact congrArg some (UScalar.eq_of_val_eq (by simpa [toSpecRoute4, traceRouteA] using congrArg BitVec.toNat hgw.symm))
    · exact False.elim (hB hmatch)

private theorem trace_lpm4_dstB (now : Nat) (hnow : now < core.num.U64.MAX.val) (sg : Option U32)
    (h : LongestPrefixRoute4 (traceR4.map toSpecRoute4) traceDstB.bv now (sg.map UScalar.bv)) : sg = some traceRtrB := by
  have hA : ¬ routeMatches4 now traceDstB.bv (toSpecRoute4 traceRouteA) := by
    rintro ⟨_, _, _, hm⟩; revert hm; unfold toSpecRoute4 traceRouteA traceDstB; decide
  have hB : routeMatches4 now traceDstB.bv (toSpecRoute4 traceRouteB) := by
    unfold routeMatches4 toSpecRoute4 traceRouteB traceDstB traceRtrB; exact ⟨hnow, by decide, by decide, by decide⟩
  cases sg with
  | none =>
    simp only [Option.map_none, LongestPrefixRoute4, List.map_cons, List.map_nil, traceR4] at h
    exact False.elim (h (toSpecRoute4 traceRouteB) (by simp) hB)
  | some g =>
    simp only [Option.map_some, LongestPrefixRoute4, List.map_cons, List.map_nil, traceR4] at h
    obtain ⟨r, hr, hmatch, hgw, _⟩ := h; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact False.elim (hA hmatch)
    · exact congrArg some (UScalar.eq_of_val_eq (by simpa [toSpecRoute4, traceRouteB] using congrArg BitVec.toNat hgw.symm))

private theorem trace_on_net (gw : U32)
    (h : gw = traceGw1 ∨ gw = traceGw2 ∨ gw = traceGw3 ∨ gw = traceGwBad) :
    ∃ l, (hostOf traceCfg traceE4 [] [] []).local4 l = true ∧
      sameNet4 (hostOf traceCfg traceE4 [] [] []) l (natBytes 4 gw.val) = true := by
  refine ⟨natBytes 4 traceSelf.val, by dsimp only [hostOf, traceE4, traceCidr, traceSelf]; decide, ?_⟩
  rcases h with rfl | rfl | rfl | rfl <;>
    (dsimp only [hostOf, traceE4, traceCidr, traceSelf, traceGw1, traceGw2, traceGw3, traceGwBad]; decide)

private theorem trace_not_bcast (gw : U32)
    (h : gw = traceGw1 ∨ gw = traceGw2 ∨ gw = traceGw3 ∨ gw = traceGwBad ∨ gw = traceRtrA ∨ gw = traceRtrB) :
    bcastHop4 traceE4 gw = false := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only [bcastHop4, traceE4, traceCidr, traceSelf, traceGw1, traceGw2, traceGw3, traceGwBad, traceRtrA, traceRtrB]; decide)

private theorem trace_remote_dstA :
    direct4 (hostOf traceCfg traceE4 [] [] []) (natBytes 4 traceSelf.val) (natBytes 4 traceDstA.val) = false := by
  dsimp only [direct4, hostOf, traceCfg, traceE4, traceCidr, traceSelf, traceDstA]; decide

private theorem trace_remote_dstB :
    direct4 (hostOf traceCfg traceE4 [] [] []) (natBytes 4 traceSelf.val) (natBytes 4 traceDstB.val) = false := by
  dsimp only [direct4, hostOf, traceCfg, traceE4, traceCidr, traceSelf, traceDstB]; decide

private theorem trace_nativeConfigOk : NativeConfigOk traceCfg traceE4 [] [] [] :=
  { mtu_ge := by decide, mtu_le := by decide, hop_limit_pos := by decide
    reassembly_timeout_pos := by decide, any_ip_off := by decide
    addrs4_ok := fun x hx => by
      simp only [traceE4, List.mem_singleton] at hx; subst hx
      exact { prefix_le := by decide, net_ne_zero := by decide, net_ne_loopback := by decide
              net_below_multicast := by decide
              directed_ne_max := fun _ => by dsimp only [directed, traceCidr, traceSelf]; decide
              not_directed := fun f hf _ => by
                simp only [traceE4, List.mem_singleton] at hf; subst hf
                dsimp only [directed, traceCidr, traceSelf]; decide }
    addrs6_ok := (fun _ h => nomatch h), groups4_ok := (fun _ h => nomatch h), groups6_ok := (fun _ h => nomatch h) }

private theorem trace_pkt_facts (p : Slice U8) (src gw qdst : U32)
    (hp : (p = tracePkt1 ∧ src = traceRtrA ∧ gw = traceGw1 ∧ qdst = traceDstA) ∨
          (p = tracePkt2 ∧ src = traceRtrA ∧ gw = traceGwBad ∧ qdst = traceDstA) ∨
          (p = tracePkt3 ∧ src = traceGw1 ∧ gw = traceGw2 ∧ qdst = traceDstA) ∨
          (p = tracePkt4 ∧ src = traceRtrB ∧ gw = traceGw3 ∧ qdst = traceDstB)) :
    TracePktFacts p src gw qdst := by
  rcases hp with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    dsimp only [WellFormed4, Whole4, Clean4, optionsFault4, routeOpen4, Addressed4, ChecksumVerifies,
      hostOf, traceCfg, initStackIpConfig, traceE4, traceCidr, tracePkt1, tracePkt2, tracePkt3, tracePkt4,
      mkTraceRedirectPkt4, traceRtrA, traceRtrB, traceGw1, traceGw2, traceGw3, traceGwBad,
      traceDstA, traceDstB, traceSelf, be32U8, u8Of]
    decide +kernel

private theorem trace_hop4_none_dstA :
    hop4WithStatic traceCfg traceE4 none (some traceRtrA) traceSelf traceDstA 0#u8 = some traceRtrA := by decide +kernel
private theorem trace_hop4_redir3_dstB :
    hop4WithStatic traceCfg traceE4 (some (traceSelf, traceDstA, 0#u8, traceGw2)) (some traceRtrB) traceSelf traceDstB 0#u8 = some traceRtrB := by decide +kernel
private theorem trace_hop4_redir4_dstA :
    hop4WithStatic traceCfg traceE4 (some (traceSelf, traceDstB, 0#u8, traceGw3)) (some traceRtrA) traceSelf traceDstA 0#u8 = some traceRtrA := by decide +kernel
private theorem trace_hop4_redir1_dstA (sg : Option U32) :
    hop4WithStatic traceCfg traceE4 (some (traceSelf, traceDstA, 0#u8, traceGw1)) sg traceSelf traceDstA 0#u8 = some traceGw1 := by
  unfold hop4WithStatic; rw [trace_remote_dstA]; dsimp only
  simp only [Bool.false_eq_true, ↓reduceIte, true_and]
  unfold gatewayHop4; rw [trace_not_bcast traceGw1 (Or.inl rfl)]; rfl

/-- Unconditional concrete native initial state with zero default router
(`traceCfg.gateway4 = 0#u32`), local address `10.0.0.2/24`, and two live
static IPv4 routes (`198.51.100.0/24 → 10.0.0.1`, `203.0.113.0/24 → 10.0.0.3`),
constructed from `standard_ethernet_interface_witness`. -/
theorem trace_initial_routed_inv
    (sources : fictionet_layer_link.Sources) (ports : fictionet_core.entropy.PortSource) (now : time.Instant) :
    ∃ (s0 : StackDriven.IpState traceR traceMB) (q0 : Whole.State),
      IpNativeRoutedInv traceCfg traceE4 [] traceR4 [] [] [] s0 q0 ∧
      s0.host.config = traceCfg ∧ traceCfg.gateway4 = 0#u32 ∧
      s0.host.now = 0#u64 ∧ q0.aged = 0 ∧ q0.owed = [] ∧ q0.paths.routes = [] ∧
      redirOf s0.host = none ∧ s0.host.icmp.len = 0#usize ∧ s0.host.icmp.count = 4#usize := by
  obtain ⟨driver, ifaceS, hcaps, hnew, _, hmtu⟩ := standard_ethernet_interface_witness sources ports now
  obtain ⟨mtu, loopback, hmtuVal, _, _, _, hnow, _, _, _, _, hinv0, _, _⟩ :=
    ip_native_evolved_inv_of_iface_new driver (some standardEthMac) sources ports () () now ifaceS hnew
  have f := iface_new_initial_facts driver (some standardEthMac) sources ports () () now ifaceS hnew
  obtain ⟨caps', _, _, mtu', _, _, limits, ip0, ipCfg, hcaps', _, _, _, _, _, _, hmtuVal',
    hlimEq, _, hipNew, hipCfg, hipEq, hcfgEq, _⟩ := f.readback
  have hcapsEq : caps' = ⟨.Ethernet, 1514#usize, false⟩ := Result.ok_injective (hcaps'.symm.trans hcaps)
  have hmtu' : mtu' = 1500#usize := UScalar.eq_of_val_eq (by rw [← hmtuVal', hmtu]; rfl)
  have hmtu0 : mtu = 1500#usize := UScalar.eq_of_val_eq (by rw [← hmtuVal, hmtu]; rfl)
  have hcfgS : ifaceS.stack.ip.host.config = traceCfg := by rw [hcfgEq, hmtu', hcapsEq]; rfl
  have hloopF : loopback = false := by
    have h1 : initStackIpConfig mtu loopback = traceCfg := hinv0.cfgEq.symm.trans hcfgS
    simpa [initStackIpConfig, traceCfg] using congrArg Config.loopback h1
  subst hmtu0; subst hloopF
  have hlimMsg : limits.messages = 4#usize := by
    unfold StackDifftest.configuredIpLimits at hlimEq
    rw [StackDifftest.standard_message, bind_ok, StackDifftest.standard_data, bind_ok] at hlimEq
    obtain ⟨lim0, hlim0, _⟩ := StackDifftest.standard_limits_valid
    rw [hlim0, Result.ok.injEq] at hlimEq; rw [← hlimEq]
    unfold fictionet_layer_ip.memory.Limits.new fictionet_layer_ip.icmp.QUEUE fictionet_layer_ip.reasm.SLOTS at hlim0
    rw [Result.ok.injEq] at hlim0; rw [← hlim0]
  have hicmpCount : ifaceS.stack.ip.host.icmp.count = 4#usize := by
    have hnewRun := (IpEffect.ip_new_effect (ipMem traceR traceMB) (initStackIpConfig 1500#usize false) limits
      (StackEffect.stackIpArenas traceR traceMB) (some ip0)).mp (by rw [hmtu', hcapsEq] at hipNew; exact hipNew)
    generalize hmade : (some ip0 : Option (StackEffect.StackIp traceR traceMB)) = made at hnewRun
    cases hnewRun with
    | invalid _ => cases hmade
    | unfit _ _ _ => cases hmade
    | @created need owed hostState reasmState ip _ layoutCall _ icmpNew hostNew _ hostEq _ =>
      have hip : ip0 = ip := Option.some.inj hmade
      obtain ⟨_, lay⟩ := (IpEffect.layout_effect limits need).mp layoutCall
      obtain ⟨_, rI⟩ := (IpEffect.icmp_new_effect (ipMem traceR traceMB) _ _ need owed).mp icmpNew
      obtain ⟨_, rH⟩ := (IpEffect.host_new_effect (ipMem traceR traceMB) _ _ _ _ _ _ _ hostState).mp hostNew
      obtain ⟨_, rC⟩ := (IpEffect.configured_effect (ipMem traceR traceMB) ip0 ipCfg).mp hipCfg
      rw [hipEq, rC.outEq]; dsimp [IpEffect.clearedHost]
      rw [hip, hostEq, rH.outEq]; dsimp [IpEffect.hostNewState]
      rw [rI.countEq, lay.messagesEq, hlimMsg]
  let q0 := initialWholeState ifaceS.stack.ip.reasm.count.val ifaceS.stack.ip.host.icmp.count.val
    ifaceS.stack.ip.host.path_mtu_entries.1.val ifaceS.stack.ip.host.path_mtu_entries.2.val
    (some ifaceS.stack.ip.reasm.data_max.val) (RfcFormIpReading.ipSixOf 0#u128 [])
  let v4Arr : Array Cidr4 4#usize := Array.make 4#usize [traceCidr, NO_CIDR4, NO_CIDR4, NO_CIDR4]
  let r4Arr : Array routes.Route4 8#usize :=
    Array.make 8#usize [traceRouteA, traceRouteB, routes.NO_ROUTE4, routes.NO_ROUTE4,
      routes.NO_ROUTE4, routes.NO_ROUTE4, routes.NO_ROUTE4, routes.NO_ROUTE4]
  let s0 : StackDriven.IpState traceR traceMB :=
    { ifaceS.stack.ip with host := { ifaceS.stack.ip.host with
        v4 := v4Arr, v4_len := 1#usize, routes4 := r4Arr, routes4_len := 2#usize,
        redirect4_set := false, last4 := (0#u32, none), last4_until := core.num.U64.MAX } }
  have hinvR0 : IpNativeRoutedInv traceCfg traceE4 [] traceR4 [] [] [] s0 q0 :=
    { memLaws := hinv0.memLaws, cfgEq := hinv0.cfgEq, cfgOk := trace_nativeConfigOk
      pmax := { payload4 := hinv0.pmax.payload4, payload6 := hinv0.pmax.payload6, mtu6_eq := hinv0.pmax.mtu6_eq, mtu6_floor := hinv0.pmax.mtu6_floor, mtu6_le := hinv0.pmax.mtu6_le }
      addr4 := ⟨v4Arr.to_slice, rfl, by simp [s0, v4Arr, Array.to_slice], rfl⟩, addr6 := hinv0.addr6
      groups4Len := hinv0.groups4Len, groups4Take := hinv0.groups4Take, groups6Len := hinv0.groups6Len, groups6Take := hinv0.groups6Take
      last4 := (fun _ _ h => by simp [s0] at h), last4Redir := (fun _ => rfl), redirGateway := (fun h => by simp [s0] at h)
      routeCache := ⟨fun _ => rfl, hinv0.routeCache.last6_valid⟩, reasm := (by obtain ⟨rc, hto, hri⟩ := hinv0.reasm; exact ⟨rc, hto, hri⟩)
      owed := hinv0.owed, icmpCountHalf := hinv0.icmpCountHalf, icmpSizeMtu := hinv0.icmpSizeMtu, icmpSizeMax := hinv0.icmpSizeMax, owedWire := hinv0.owedWire
      limit := hinv0.limit, limit4 := hinv0.limit4, limitLeNow := hinv0.limitLeNow, nowBelowMax := hinv0.nowBelowMax
      paths := {
        failed := hinv0.paths.failed, learned := hinv0.paths.learned
        entries6 := (fun _ h => nomatch h), entries4 := (fun _ h => nomatch h)
        inForce := fun _ _ _ _ h => by simp [s0, redirOf] at h }
      ident4Valid := hinv0.ident4Valid, ident4Clock := hinv0.ident4Clock, ident4Deadline := hinv0.ident4Deadline, sent4Ids := hinv0.sent4Ids, heldNone := hinv0.heldNone
      anyIpOff := hinv0.anyIpOff, routes4Len := by simp [s0], routes4Take := rfl, routes6Len := hinv0.routes6Len, routes6Take := hinv0.routes6Take
      expiry6Min := hinv0.expiry6Min, expiry4Min := hinv0.expiry4Min, agedLe := hinv0.agedLe, slotsFrozen := hinv0.slotsFrozen, ringFrozen := hinv0.ringFrozen
      dataRoom := hinv0.dataRoom, reassemblyData4 := hinv0.reassemblyData4, sound := hinv0.sound, v4Live := hinv0.v4Live
      pmtu := hinv0.pmtu, pmtu4 := hinv0.pmtu4, acquiring4 := hinv0.acquiring4, sixLen := hinv0.sixLen, six := hinv0.six, sixValid := hinv0.sixValid, holdNone := hinv0.holdNone }
  have hlen0 : s0.host.icmp.len = 0#usize := UScalar.eq_of_val_eq (by
    have := hinvR0.owed.frames_len; change q0.owed.length = s0.host.icmp.len.val at this; simpa [q0, initialWholeState] using this.symm)
  exact ⟨s0, q0, hinvR0, hcfgS, rfl, hnow, rfl, rfl, rfl, rfl, hlen0, hicmpCount⟩

/-- Push a concrete 28-byte IPv4 frame on `(traceSelf, dst, 0)` with next-hop
`hop` into `s.host.icmp` via `IpLayerQueue.slot_push`, preserving `IpNativeRoutedInv`. -/
theorem trace_push_owed4 {s : StackDriven.IpState traceR traceMB} {q : Whole.State}
    (hinv : IpNativeRoutedInv traceCfg traceE4 [] traceR4 [] [] [] s q)
    (hlt : s.host.icmp.len.val < s.host.icmp.count.val) (dst hop : U32) :
    ∃ icmp',
      Owes (ipMem traceR traceMB) icmp' (q.owed ++ [mkTraceOwedFrame4 dst hop]) ∧
      icmp'.count = s.host.icmp.count ∧ icmp'.size = s.host.icmp.size ∧
      icmp'.len.val = q.owed.length + 1 ∧
      IpNativeRoutedInv traceCfg traceE4 [] traceR4 [] [] []
        { s with host := { s.host with icmp := icmp' } }
        { q with owed := q.owed ++ [mkTraceOwedFrame4 dst hop] } := by
  obtain ⟨sl, back, hsp⟩ := slot_push (ipMem traceR traceMB) hinv.memLaws s.host.icmp q.owed hinv.owed hinv.icmpCountHalf hlt
  have hsz28 : 28 ≤ s.host.icmp.size.val := by have := hinv.icmpSizeMtu; change 1500 ≤ s.host.icmp.size.val at this; omega
  have hblen : (mkTraceOwedBytes4 dst).length = 28 := by unfold mkTraceOwedBytes4 be32U8; simp
  let pad : List U8 := mkTraceOwedBytes4 dst ++ List.replicate (s.host.icmp.size.val - 28) 0#u8
  have hpadLen : pad.length = s.host.icmp.size.val := by simp [pad, hblen]; omega
  let s' : Slice U8 := Slice.from pad (by have := hinv.icmpSizeMax; rw [hpadLen]; scalar_tac)
  have hwb := hsp.write_back s' (by simpa [s', Slice.from_val] using hpadLen)
  obtain ⟨icmp', hpush⟩ := hwb.push 28#usize (.V4 (core.num.U32.to_be_bytes hop)) hsz28
  have htake : s'.val.take 28 = mkTraceOwedBytes4 dst := by rw [show s'.val = pad from Slice.from_val _ _]; simp [pad, hblen]
  have howes : Owes (ipMem traceR traceMB) icmp' (q.owed ++ [mkTraceOwedFrame4 dst hop]) := by
    have ho : Owes (ipMem traceR traceMB) icmp' (q.owed ++ [⟨addrOf (.V4 (core.num.U32.to_be_bytes hop)), wire (s'.val.take 28), 0⟩]) := hpush.owes
    rw [htake, (addrOf_v4 hop).2] at ho; exact ho
  have hinv' : IpNativeRoutedInv traceCfg traceE4 [] traceR4 [] [] [] { s with host := { s.host with icmp := icmp' } } { q with owed := q.owed ++ [mkTraceOwedFrame4 dst hop] } :=
    { hinv with
      pmax := hinv.pmax.frame rfl rfl rfl, owed := howes
      routeCache := ⟨hinv.routeCache.last4_empty, hinv.routeCache.last6_valid⟩
      icmpCountHalf := by show icmp'.count.val + icmp'.count.val ≤ _; rw [hpush.count_eq]; exact hinv.icmpCountHalf
      icmpSizeMtu := by show traceCfg.mtu.val ≤ icmp'.size.val; rw [hpush.size_eq]; exact hinv.icmpSizeMtu
      icmpSizeMax := by show icmp'.size.val ≤ 65535; rw [hpush.size_eq]; exact hinv.icmpSizeMax
      owedWire := fun f hf => by
        rcases List.mem_append.mp hf with hf0 | hf1
        · exact hinv.owedWire f hf0
        · simp only [List.mem_singleton] at hf1; subst hf1
          exact ⟨by show (wire (mkTraceOwedBytes4 dst)).length ≤ 1500; rw [wire_length, hblen]; omega, rfl⟩
      ringFrozen := by show q.ring = icmp'.count.val; rw [hpush.count_eq]; exact hinv.ringFrozen }
  exact ⟨icmp', howes, hpush.count_eq, hpush.size_eq, by rw [← howes.frames_len]; simp, hinv'⟩

private theorem trace_owed_onPath4_A (hop : U32) : OnPath4 (mkTraceOwedFrame4 traceDstA hop) traceKeyA :=
  ⟨by change 20 ≤ (wire (mkTraceOwedBytes4 traceDstA)).length; decide,
   by change byteAt (wire (mkTraceOwedBytes4 traceDstA)) 0 / 16 = 4; decide,
   by change Whole.key4 (wire (mkTraceOwedBytes4 traceDstA)) = traceKeyA; unfold Whole.key4 mkTraceOwedBytes4 traceKeyA redirectPathKey traceSelf traceDstA be32U8 u8Of; decide⟩

private theorem trace_owed_not_onPath4_A_B (hop : U32) : ¬ OnPath4 (mkTraceOwedFrame4 traceDstA hop) traceKeyB := fun h =>
  (by unfold Whole.key4 mkTraceOwedBytes4 traceKeyB redirectPathKey traceSelf traceDstA traceDstB be32U8 u8Of; decide :
    Whole.key4 (wire (mkTraceOwedBytes4 traceDstA)) ≠ traceKeyB) h.2.2

private theorem trace_owed_onPath4_B (hop : U32) : OnPath4 (mkTraceOwedFrame4 traceDstB hop) traceKeyB :=
  ⟨by change 20 ≤ (wire (mkTraceOwedBytes4 traceDstB)).length; decide,
   by change byteAt (wire (mkTraceOwedBytes4 traceDstB)) 0 / 16 = 4; decide,
   by change Whole.key4 (wire (mkTraceOwedBytes4 traceDstB)) = traceKeyB; unfold Whole.key4 mkTraceOwedBytes4 traceKeyB redirectPathKey traceSelf traceDstB be32U8 u8Of; decide⟩

private theorem trace_owed_not_onPath4_B_A (hop : U32) : ¬ OnPath4 (mkTraceOwedFrame4 traceDstB hop) traceKeyA := fun h =>
  (by unfold Whole.key4 mkTraceOwedBytes4 traceKeyA redirectPathKey traceSelf traceDstA traceDstB be32U8 u8Of; decide :
    Whole.key4 (wire (mkTraceOwedBytes4 traceDstB)) ≠ traceKeyA) h.2.2

private theorem trace_no_outTooBig_of_short_owed {qA qB : Whole.State} {es : List Whole.Ev}
    (hr : Machines.Rfc.Runs (· = qA) (Whole.Step (hostOf traceCfg traceE4 [] [] []) ipChoices) es qB)
    (hall : ∀ ev ∈ es, (∃ t1 k4 k6, ev = .age t1 k4 k6) ∨ (∃ t1 f1, ev = .outTooBig t1 f1))
    (hlt : ∀ x ∈ qA.owed, x.bytes.length < 40) :
    (∀ x ∈ qB.owed, x.bytes.length < 40) ∧ (∀ t1 f1, .outTooBig t1 f1 ∉ es) := by
  induction hr with
  | nil h0 => subst h0; exact ⟨hlt, by simp⟩
  | snoc hpre hst ih =>
    rename_i es0 qm qn e0
    obtain ⟨hltm, hnom⟩ := ih (fun ev hm => hall ev (List.mem_append_left _ hm))
    rcases hall e0 (List.mem_append_right _ (List.mem_singleton_self _)) with ⟨_, _, _, rfl⟩ | ⟨t1, f1, rfl⟩
    · cases hst; rename_i _ hr
      exact ⟨by rw [hr.2]; exact hltm, fun t2 f2 hm => (List.mem_append.mp hm).elim (hnom t2 f2) (by simp)⟩
    · obtain ⟨_, hf0⟩ := step_out_too_big_facts hst
      have hltf := hltm f1 (by rw [hf0.owed_head]; exact List.mem_cons_self)
      have hge40 : f1.bytes.length ≥ 40 := (of_decide_eq_true hf0.is_ipv6).1
      omega

private theorem trace_accepted_fields {p : Slice U8} {src gw qdst : U32}
    {s : StackDriven.IpState traceR traceMB} {q : Whole.State} {h' : StackHost traceR traceMB}
    {st' : HostPaths} {owed' : List StackBoundary.Frame} {sg : Option U32}
    {qs qd gw0 : U32} {qt : U8}
    (pf : TracePktFacts p src gw qdst)
    (acc : RoutedRedirect4Accepted traceCfg traceE4 [] traceR4 [] [] [] s q (wire p.val) src h' st' owed' sg qs qd qt gw0) :
    qs = traceSelf ∧ qd = qdst ∧ qt = 0#u8 ∧ gw0 = gw := by
  have h1 : qs = traceSelf := UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) (acc.qsrc_eq.symm.trans pf.qsrc_eq))
  have h2 : qd = qdst := UScalar.eq_of_val_eq (acc.qdst_eq.symm.trans pf.qdst_eq)
  have h3 : qt = 0#u8 := UScalar.eq_of_val_eq (acc.qtos_eq.symm.trans pf.qtos_eq)
  have h4 : gw0 = gw := UScalar.eq_of_val_eq (acc.gw_eq.trans pf.gw_eq)
  exact ⟨h1, h2, h3, h4⟩

private theorem trace_no_left (h : StackHost traceR traceMB) (hz : h.icmp.len.val = 0) :
    ¬ LeftOwed (ipMem traceR traceMB) h 0#u64 := by
  rintro ⟨_, active, _, ring, _, _, hff, hpos⟩
  have hng : ¬ (h.icmp.len > 0#usize) := by show ¬ 0 < h.icmp.len.val; omega
  have hloop : icmp.Icmp.front_fitting_loop (ipMem traceR traceMB) h.icmp active h.payload_max.2
      (core.cmp.impls.OrdU64.max 0#u64 h.now) h.config.path_mtu_expiry_ms.2 =
      ok (none, h.icmp.queue, h.icmp.bytes, h.icmp.count, h.icmp.size, h.icmp.start, h.icmp.len) := by
    rw [icmp.Icmp.front_fitting_loop]; simp only [hng, ↓reduceIte]
  unfold icmp.Icmp.front_fitting at hff
  change (do let (o, t, t1, i, i1, i2, i3) ← icmp.Icmp.front_fitting_loop (ipMem traceR traceMB) h.icmp active h.payload_max.2 (core.cmp.impls.OrdU64.max 0#u64 h.now) h.config.path_mtu_expiry_ms.2; ok (o, { queue := t, bytes := t1, count := i, size := i1, start := i2, len := i3 })) = ok (_, ring) at hff
  rw [hloop, bind_ok] at hff
  have hring : h.icmp.len = ring.len := congrArg (fun p => p.2.len) (Result.ok_injective hff)
  rw [← hring] at hpos; omega

private theorem trace_taken_of {p : Slice U8} {src gw qdst : U32} (pf : TracePktFacts p src gw qdst) :
    ∃ hdr, v4.taken_ingress p = ok (some hdr) ∧ TakenPost p hdr ∧ hdr.source = src ∧ hdr.protocol = 1#u8 := by
  obtain ⟨ot, hot, htk⟩ := ok_of_spec (taken_ingress_spec p)
  cases ot with
  | none => exact False.elim (htk ⟨pf.wf, pf.clean, pf.no_sr⟩)
  | some hdr => exact ⟨hdr, hot, htk.1, UScalar.eq_of_val_eq (htk.1.source_eq.trans pf.src_eq), UScalar.eq_of_val_eq (htk.1.protocol_eq.trans pf.proto)⟩

private theorem trace_step_1
    (sources : fictionet_layer_link.Sources) (ports : fictionet_core.entropy.PortSource) (now : time.Instant) :
    ∃ (s0 : StackDriven.IpState traceR traceMB) (q0 : Whole.State) (h1 : StackHost traceR traceMB)
      (q1 : Whole.State) (hdr1 : fictionet_proto_ip.ipv4.Header),
      IpNativeRoutedInv traceCfg traceE4 [] traceR4 [] [] [] s0 q0 ∧ traceCfg.gateway4 = 0#u32 ∧
      v4.deliver (ipMem traceR traceMB) s0.host 0#u64 hdr1 { cast := .Ours, link := .Unicast } tracePkt1 = ok (.Done, h1) ∧
      redirOf h1 = some (traceSelf, traceDstA, 0#u8, traceGw1) ∧
      q1.paths = routedRedirectPaths q0.paths traceKeyA traceGw1 ∧
      IpNativeRoutedInv traceCfg traceE4 [] traceR4 [] [] [] { s0 with host := h1 } q1 ∧
      ¬ PathsInv traceCfg (redirOf h1) q1.paths ∧ (traceR4 = [] ∨ NoStaleRoute4 (redirOf h1) q1.paths) ∧
      h1.now.val = 0 ∧ q1.aged = 0 ∧ q1.owed = [] ∧ h1.icmp.len.val = 0 ∧ q1.ring = q0.ring ∧ s0.host.icmp.count = 4#usize ∧
      v4.taken_ingress tracePkt1 = ok (some hdr1) ∧ TakenPost tracePkt1 hdr1 ∧ hdr1.protocol = 1#u8 := by
  obtain ⟨s0, q0, hinv0, _, hgw0, hnow0, haged0, howed0, hroutes0, hred0, hlen0, hcnt0⟩ := trace_initial_routed_inv sources ports now
  have hns0 : traceR4 = [] ∨ NoStaleRoute4 (redirOf s0.host) q0.paths := Or.inr (fun _ h _ => by rw [hroutes0] at h; cases h)
  have hnorm0 : callNow 0#u64 = 0#u64 := UScalar.eq_of_val_eq (by rw [callNow_val]; decide)
  have hzero_lt : (0 : Nat) < core.num.U64.MAX.val := by decide
  have pf1 := trace_pkt_facts tracePkt1 traceRtrA traceGw1 traceDstA (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
  obtain ⟨hdr1, htk1, htp1, hsrc1, hp1⟩ := trace_taken_of pf1
  obtain ⟨hs1, st1, _, h1, hset1, hdel1, hres1⟩ :=
    native_v4_deliver_redirect_routed hinv0 rfl hns0 0#u64 hnorm0 (by rw [hnow0, haged0]; rfl) .Unicast tracePkt1 hdr1 htk1
      pf1.wf pf1.whole pf1.clean pf1.addr htp1.header_len_eq htp1.total_len_eq htp1.source_eq htp1.protocol_eq hp1
      htp1.meaning pf1.len8 pf1.csum pf1.t5 .Ours
  have hst1_eq : hs1 = s0.host ∧ st1 = q0 := hset1.unchanged (by
    by_contra hne; have := hset1.dropped hne; rw [hlen0] at this; exact Nat.not_lt_zero _ this)
  obtain ⟨host1a, _, _, _, paths1, owed1, hnow1a, hred1a, _, _, hred1, _, _, hnow1, hinv1, hns1, _⟩ :=
    hres1.resolve_left (fun hl => trace_no_left s0.host (by rw [hlen0]; rfl) hl.2)
  have hnow1a_z : host1a.now.val = 0 := by rw [hnow1a, hnow0]; rfl
  have hnow1_z : h1.now.val = 0 := by rw [hnow1, hnow0]; rfl
  obtain ⟨_, _, _, _, hacc1⟩ := hred1.outcome.resolve_left (fun ⟨_, _, _, hna⟩ => hna ⟨pf1.len28, by rw [pf1.code1]; decide,
    pf1.qlen20, pf1.qver4, pf1.qihl5, pf1.qhl_le, traceSelf, traceDstA, traceGw1, 0#u8,
    pf1.gw_eq.symm, pf1.qsrc_eq, pf1.qdst_eq, pf1.qtos_eq,
    trace_on_net traceGw1 (Or.inl rfl), trace_not_bcast traceGw1 (Or.inl rfl), trace_remote_dstA,
    fun hlpm => by rw [hred1a, hred0, trace_lpm4_dstA _ (by rw [hnow1a_z]; exact hzero_lt) _ hlpm, hsrc1]; exact trace_hop4_none_dstA⟩)
  obtain ⟨h1s, h1d, h1t, h1g⟩ := trace_accepted_fields pf1 (by rw [hsrc1] at hacc1; exact hacc1)
  have hred1_eq : redirOf h1 = some (traceSelf, traceDstA, 0#u8, traceGw1) := by rw [hacc1.host_redir, h1s, h1d, h1t, h1g]
  have hpaths1_eq : paths1 = routedRedirectPaths q0.paths traceKeyA traceGw1 := by rw [hacc1.paths_eq, hst1_eq.2, h1s, h1d, h1t, h1g]; rfl
  have howed1_eq : owed1 = [] := (hred1.rerouted_empty_owed (by rw [hst1_eq.2]; exact howed0)).1
  let q1 : Whole.State := { st1 with paths := paths1, owed := owed1 }
  have hnot_paths1 : ¬ PathsInv traceCfg (redirOf h1) q1.paths := by rw [hred1_eq]; exact not_pathsInv_of_zero_default_redirect hgw0
  have hlen1 : h1.icmp.len.val = 0 := by have := hinv1.owed.frames_len; rw [show q1.owed = [] from howed1_eq] at this; exact this.symm
  have haged1 : q1.aged = 0 := by change st1.aged = 0; rw [hst1_eq.2, haged0]
  have hq1_ring : q1.ring = q0.ring := by change st1.ring = q0.ring; rw [hst1_eq.2]
  exact ⟨s0, q0, h1, q1, hdr1, hinv0, hgw0, hdel1, hred1_eq, hpaths1_eq, hinv1, hnot_paths1, hns1,
    hnow1_z, haged1, howed1_eq, hlen1, hq1_ring, hcnt0, htk1, htp1, hp1⟩

private theorem trace_steps_1_to_3
    (sources : fictionet_layer_link.Sources) (ports : fictionet_core.entropy.PortSource) (now : time.Instant) :
    ∃ (s0 : StackDriven.IpState traceR traceMB) (q0 : Whole.State)
      (h1 h2 h3 : StackHost traceR traceMB) (q1 q3 : Whole.State) (hdr1 hdr2 hdr3 : fictionet_proto_ip.ipv4.Header),
      IpNativeRoutedInv traceCfg traceE4 [] traceR4 [] [] [] s0 q0 ∧ traceCfg.gateway4 = 0#u32 ∧
      v4.deliver (ipMem traceR traceMB) s0.host 0#u64 hdr1 { cast := .Ours, link := .Unicast } tracePkt1 = ok (.Done, h1) ∧
      redirOf h1 = some (traceSelf, traceDstA, 0#u8, traceGw1) ∧ q1.paths = routedRedirectPaths q0.paths traceKeyA traceGw1 ∧
      IpNativeRoutedInv traceCfg traceE4 [] traceR4 [] [] [] { s0 with host := h1 } q1 ∧ ¬ PathsInv traceCfg (redirOf h1) q1.paths ∧
      v4.deliver (ipMem traceR traceMB) h1 0#u64 hdr2 { cast := .Ours, link := .Unicast } tracePkt2 = ok (.Done, h2) ∧
      redirOf h2 = some (traceSelf, traceDstA, 0#u8, traceGw1) ∧
      (∃ h2Pre msg2, wire msg2.val = payload4 (wire tracePkt2.val) ∧
        v4.handle_redirect (ipMem traceR traceMB) h2Pre traceRtrA msg2 = ok h2Pre ∧ h2 = h2Pre) ∧
      v4.deliver (ipMem traceR traceMB) h1 0#u64 hdr3 { cast := .Ours, link := .Unicast } tracePkt3 = ok (.Done, h3) ∧
      redirOf h3 = some (traceSelf, traceDstA, 0#u8, traceGw2) ∧ q3.paths = routedRedirectPaths q1.paths traceKeyA traceGw2 ∧
      IpNativeRoutedInv traceCfg traceE4 [] traceR4 [] [] [] { s0 with host := h3 } q3 ∧
      (traceR4 = [] ∨ NoStaleRoute4 (redirOf h3) q3.paths) ∧
      h3.now.val = 0 ∧ q3.aged = 0 ∧ q3.owed = [] ∧ h3.icmp.len.val = 0 ∧ h3.icmp.count = 4#usize ∧
      v4.taken_ingress tracePkt1 = ok (some hdr1) ∧ TakenPost tracePkt1 hdr1 ∧ hdr1.protocol = 1#u8 := by
  obtain ⟨s0, q0, h1, q1, hdr1, hinv0, hgw0, hdel1, hred1_eq, hpaths1_eq, hinv1', hnot_paths1, hns1,
    hnow1_z, haged1, howed1_eq, hlen1, hq1_ring, hcnt0, htk1, htp1, hp1⟩ := trace_step_1 sources ports now
  have hnorm0 : callNow 0#u64 = 0#u64 := UScalar.eq_of_val_eq (by rw [callNow_val]; decide)
  have pf2 := trace_pkt_facts tracePkt2 traceRtrA traceGwBad traceDstA (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))
  have pf3 := trace_pkt_facts tracePkt3 traceGw1 traceGw2 traceDstA (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))
  obtain ⟨hdr2, htk2, htp2, hsrc2, hp2⟩ := trace_taken_of pf2
  obtain ⟨hdr3, htk3, htp3, hsrc3, hp3⟩ := trace_taken_of pf3
  obtain ⟨_, st2, _, h2, _, hdel2, hres2⟩ :=
    native_v4_deliver_redirect_routed hinv1' rfl hns1 0#u64 hnorm0 (by rw [haged1, hnow1_z])
      .Unicast tracePkt2 hdr2 htk2 pf2.wf pf2.whole pf2.clean pf2.addr htp2.header_len_eq htp2.total_len_eq
      htp2.source_eq htp2.protocol_eq hp2 htp2.meaning pf2.len8 pf2.csum pf2.t5 .Ours
  obtain ⟨host2a, msg2, _, _, paths2, owed2, _, hred2a, _, hmsg2, hred2, _, _, _, _, _, _⟩ :=
    hres2.resolve_left (fun hl => trace_no_left h1 hlen1 hl.2)
  have hrej2 : h2 = host2a := by
    rcases hred2.outcome with ⟨he1, _⟩ | ⟨_, _, _, _, hacc2⟩
    · exact he1
    · exfalso; obtain ⟨h2s, h2d, h2t, _⟩ := trace_accepted_fields pf2 (by rw [hsrc2] at hacc2; exact hacc2)
      have hhe := hacc2.lookup.hop_eq; rw [h2s, h2d, h2t, hred2a, hred1_eq, hsrc2, trace_hop4_redir1_dstA] at hhe
      exact (by decide : traceRtrA ≠ traceGw1) (Option.some.inj hhe)
  obtain ⟨hs3, st3, _, h3, hset3, hdel3, hres3⟩ :=
    native_v4_deliver_redirect_routed hinv1' rfl hns1 0#u64 hnorm0 (by rw [haged1, hnow1_z])
      .Unicast tracePkt3 hdr3 htk3 pf3.wf pf3.whole pf3.clean pf3.addr htp3.header_len_eq htp3.total_len_eq
      htp3.source_eq htp3.protocol_eq hp3 htp3.meaning pf3.len8 pf3.csum pf3.t5 .Ours
  have hst3_eq : hs3 = h1 ∧ st3 = q1 := hset3.unchanged (by
    by_contra hne; have := hset3.dropped hne; rw [hlen1] at this; exact Nat.not_lt_zero _ this)
  obtain ⟨_, _, _, _, paths3, owed3, _, hred3a, _, _, hred3, _, _, hnow3, hinv3, hns3, _⟩ :=
    hres3.resolve_left (fun hl => trace_no_left h1 hlen1 hl.2)
  have hnow3_z : h3.now.val = 0 := by rw [hnow3, hnow1_z]; rfl
  obtain ⟨_, _, _, _, hacc3⟩ := hred3.outcome.resolve_left (fun ⟨_, _, _, hna⟩ => hna ⟨pf3.len28, by rw [pf3.code1]; decide,
    pf3.qlen20, pf3.qver4, pf3.qihl5, pf3.qhl_le, traceSelf, traceDstA, traceGw2, 0#u8,
    pf3.gw_eq.symm, pf3.qsrc_eq, pf3.qdst_eq, pf3.qtos_eq,
    trace_on_net traceGw2 (Or.inr (Or.inl rfl)), trace_not_bcast traceGw2 (Or.inr (Or.inl rfl)), trace_remote_dstA,
    fun _ => by rw [hred3a, hred1_eq, hsrc3]; exact trace_hop4_redir1_dstA _⟩)
  obtain ⟨h3s, h3d, h3t, h3g⟩ := trace_accepted_fields pf3 (by rw [hsrc3] at hacc3; exact hacc3)
  have hred3_eq : redirOf h3 = some (traceSelf, traceDstA, 0#u8, traceGw2) := by rw [hacc3.host_redir, h3s, h3d, h3t, h3g]
  have hpaths3_eq : paths3 = routedRedirectPaths q1.paths traceKeyA traceGw2 := by rw [hacc3.paths_eq, hst3_eq.2, h3s, h3d, h3t, h3g]; rfl
  have howed3_eq : owed3 = [] := (hred3.rerouted_empty_owed (by rw [hst3_eq.2]; exact howed1_eq)).1
  let q3 : Whole.State := { st3 with paths := paths3, owed := owed3 }
  have hinv3' : IpNativeRoutedInv traceCfg traceE4 [] traceR4 [] [] [] { s0 with host := h3 } q3 := by
    dsimp only at hinv3; exact hinv3
  have hlen3 : h3.icmp.len.val = 0 := by have := hinv3'.owed.frames_len; rw [show q3.owed = [] from howed3_eq] at this; exact this.symm
  have haged3 : q3.aged = 0 := by change st3.aged = 0; rw [hst3_eq.2, haged1]
  have hcnt3 : h3.icmp.count = 4#usize := UScalar.eq_of_val_eq (by
    have h1r := hinv3'.ringFrozen; have h0r := hinv0.ringFrozen
    have hq3_ring : q3.ring = q0.ring := by change st3.ring = q0.ring; rw [hst3_eq.2, hq1_ring]
    rw [← h1r, hq3_ring, h0r, hcnt0])
  exact ⟨s0, q0, h1, h2, h3, q1, q3, hdr1, hdr2, hdr3, hinv0, hgw0, hdel1, hred1_eq, hpaths1_eq, hinv1', hnot_paths1,
    hdel2, by rw [hrej2, hred2a, hred1_eq], ⟨host2a, msg2, hmsg2, by rw [← hsrc2]; exact hred2.run.trans (congrArg ok hrej2), hrej2⟩,
    hdel3, hred3_eq, hpaths3_eq, hinv3', hns3, hnow3_z, haged3, howed3_eq, hlen3, hcnt3, htk1, htp1, hp1⟩

/-- Complete concrete 5-step native IPv4 Redirect trace with zero default router
(`traceCfg.gateway4 = 0#u32`) and nonempty static routes `traceR4 = [Route A, Route B]`. -/
theorem routed_redirect4_concrete_native_trace
    (sources : fictionet_layer_link.Sources) (ports : fictionet_core.entropy.PortSource) (now : time.Instant) :
    ∃ (s0 : StackDriven.IpState traceR traceMB) (q0 : Whole.State)
      (h1 h2 h3 h4 h4Owed h5 : StackHost traceR traceMB) (q1 q3 q4 : Whole.State)
      (hdr1 hdr2 hdr3 hdr4 : fictionet_proto_ip.ipv4.Header)
      (owed4 : List StackBoundary.Frame) (s3Owed s4Owed : StackDriven.IpState traceR traceMB),
      IpNativeRoutedInv traceCfg traceE4 [] traceR4 [] [] [] s0 q0 ∧ traceCfg.gateway4 = 0#u32 ∧
      v4.deliver (ipMem traceR traceMB) s0.host 0#u64 hdr1 { cast := .Ours, link := .Unicast } tracePkt1 = ok (.Done, h1) ∧
      redirOf h1 = some (traceSelf, traceDstA, 0#u8, traceGw1) ∧
      q1.paths = routedRedirectPaths q0.paths traceKeyA traceGw1 ∧
      IpNativeRoutedInv traceCfg traceE4 [] traceR4 [] [] [] { s0 with host := h1 } q1 ∧
      ¬ PathsInv traceCfg (redirOf h1) q1.paths ∧
      v4.deliver (ipMem traceR traceMB) h1 0#u64 hdr2 { cast := .Ours, link := .Unicast } tracePkt2 = ok (.Done, h2) ∧
      redirOf h2 = some (traceSelf, traceDstA, 0#u8, traceGw1) ∧
      (∃ h2Pre msg2, wire msg2.val = payload4 (wire tracePkt2.val) ∧
        v4.handle_redirect (ipMem traceR traceMB) h2Pre traceRtrA msg2 = ok h2Pre ∧ h2 = h2Pre) ∧
      v4.deliver (ipMem traceR traceMB) h1 0#u64 hdr3 { cast := .Ours, link := .Unicast } tracePkt3 = ok (.Done, h3) ∧
      redirOf h3 = some (traceSelf, traceDstA, 0#u8, traceGw2) ∧
      q3.paths = routedRedirectPaths q1.paths traceKeyA traceGw2 ∧
      IpNativeRoutedInv traceCfg traceE4 [] traceR4 [] [] [] { s0 with host := h3 } q3 ∧
      v4.deliver (ipMem traceR traceMB) h3 0#u64 hdr4 { cast := .Ours, link := .Unicast } tracePkt4 = ok (.Done, h4) ∧
      redirOf h4 = some (traceSelf, traceDstB, 0#u8, traceGw3) ∧
      q4.paths.route traceKeyA = none ∧
      q4.paths.route traceKeyB = some ⟨traceKeyB, natBytes 4 traceGw3.val⟩ ∧
      Host.next_hop4_for_at (ipMem traceR traceMB) { h3 with redirect4_set := false } traceSelf traceDstA 0#u8 h3.now = ok (some traceRtrA) ∧
      FirstHopWithStatic (hostOf traceCfg traceE4 [] [] []) traceR4 [] q4.paths h3.now.val traceKeyA (natBytes 4 traceRtrA.val) ∧
      IpNativeRoutedInv traceCfg traceE4 [] traceR4 [] [] [] { s0 with host := h4 } q4 ∧
      (∃ msg4, wire msg4.val = payload4 (wire tracePkt4.val) ∧
        v4.handle_redirect (ipMem traceR traceMB) s3Owed.host traceRtrB msg4 = ok h4Owed ∧
        owed4 = [mkTraceOwedFrame4 traceDstA traceRtrA, mkTraceOwedFrame4 traceDstB traceGw3] ∧
        ReroutedWithStatic (hostOf traceCfg traceE4 [] [] []) traceR4 [] q4.paths s3Owed.host.now.val
          [mkTraceOwedFrame4 traceDstA traceGw2, mkTraceOwedFrame4 traceDstB traceRtrB] owed4 ∧
        IpNativeRoutedInv traceCfg traceE4 [] traceR4 [] [] [] { s3Owed with host := h4Owed }
          { q3 with paths := q4.paths, owed := owed4 }) ∧
      v4.deliver (ipMem traceR traceMB) s4Owed.host 0#u64 hdr1 { cast := .Ours, link := .Unicast } tracePkt1 = ok (.Done, h5) ∧
      h5 = s4Owed.host ∧ LeftOwed (ipMem traceR traceMB) s4Owed.host 0#u64 ∧
      redirOf h5 = some (traceSelf, traceDstB, 0#u8, traceGw3) := by
  obtain ⟨s0, q0, h1, h2, h3, q1, q3, hdr1, hdr2, hdr3, hinv0, hgw0, hdel1, hred1_eq, hpaths1_eq, hinv1', hnot_paths1,
    hdel2, hred2_eq, hrej2, hdel3, hred3_eq, hpaths3_eq, hinv3', hns3, hnow3_z, haged3, howed3_eq, hlen3, hcnt3, htk1, htp1, hp1⟩ :=
    trace_steps_1_to_3 sources ports now
  have hnorm0 : callNow 0#u64 = 0#u64 := UScalar.eq_of_val_eq (by rw [callNow_val]; decide)
  have hzero_lt : (0 : Nat) < core.num.U64.MAX.val := by decide
  have pf1 := trace_pkt_facts tracePkt1 traceRtrA traceGw1 traceDstA (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
  have pf4 := trace_pkt_facts tracePkt4 traceRtrB traceGw3 traceDstB (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)))
  obtain ⟨hdr4, htk4, htp4, hsrc4, hp4⟩ := trace_taken_of pf4
  -- Step 4a: different-key eviction (keyA evicted, keyB -> 10.0.0.6) + independent Route A fallback
  obtain ⟨hs4, st4, _, h4, hset4, hdel4, hres4⟩ :=
    native_v4_deliver_redirect_routed hinv3' rfl hns3 0#u64 hnorm0 (by rw [haged3, hnow3_z])
      .Unicast tracePkt4 hdr4 htk4 pf4.wf pf4.whole pf4.clean pf4.addr htp4.header_len_eq htp4.total_len_eq
      htp4.source_eq htp4.protocol_eq hp4 htp4.meaning pf4.len8 pf4.csum pf4.t5 .Ours
  have hst4_eq : hs4 = h3 ∧ st4 = q3 := hset4.unchanged (by
    by_contra hne; have := hset4.dropped hne; rw [hlen3] at this; exact Nat.not_lt_zero _ this)
  obtain ⟨host4a, msg4, _, _, paths4, owed4_e, hnow4a, hred4a, _, hmsg4, hred4, _, _, hnow4, hinv4, _, _⟩ :=
    hres4.resolve_left (fun hl => trace_no_left h3 hlen3 hl.2)
  have hnow4a_z : host4a.now.val = 0 := by rw [hnow4a, hnow3_z]; rfl
  have hnow4_z : h4.now.val = 0 := by rw [hnow4, hnow3_z]; rfl
  obtain ⟨_, _, _, _, hacc4⟩ := hred4.outcome.resolve_left (fun ⟨_, _, _, hna⟩ => hna ⟨pf4.len28, by rw [pf4.code1]; decide,
    pf4.qlen20, pf4.qver4, pf4.qihl5, pf4.qhl_le, traceSelf, traceDstB, traceGw3, 0#u8,
    pf4.gw_eq.symm, pf4.qsrc_eq, pf4.qdst_eq, pf4.qtos_eq,
    trace_on_net traceGw3 (Or.inr (Or.inr (Or.inl rfl))), trace_not_bcast traceGw3 (Or.inr (Or.inr (Or.inl rfl))), trace_remote_dstB,
    fun hlpm => by rw [hred4a, hred3_eq, trace_lpm4_dstB _ (by rw [hnow4a_z]; exact hzero_lt) _ hlpm, hsrc4]; exact trace_hop4_redir3_dstB⟩)
  obtain ⟨h4s, h4d, h4t, h4g⟩ := trace_accepted_fields pf4 (by rw [hsrc4] at hacc4; exact hacc4)
  have hred4_eq : redirOf h4 = some (traceSelf, traceDstB, 0#u8, traceGw3) := by rw [hacc4.host_redir, h4s, h4d, h4t, h4g]
  have hpaths4_eq : paths4 = routedRedirectPaths q3.paths traceKeyB traceGw3 := by rw [hacc4.paths_eq, hst4_eq.2, h4s, h4d, h4t, h4g]; rfl
  let q4 : Whole.State := { st4 with paths := paths4, owed := owed4_e }
  have hinv4' : IpNativeRoutedInv traceCfg traceE4 [] traceR4 [] [] [] { s0 with host := h4 } q4 := by
    dsimp only at hinv4; exact hinv4
  have haged4 : q4.aged = 0 := by change st4.aged = 0; rw [hst4_eq.2, haged3]
  have hevicted4_A : q4.paths.route traceKeyA = none := by
    show paths4.route traceKeyA = none; rw [hpaths4_eq]
    exact routedRedirectPaths_route_v4_miss rfl (redirectPathKey_ne_of_v4 (by decide))
  have hinstalled4_B : q4.paths.route traceKeyB = some ⟨traceKeyB, natBytes 4 traceGw3.val⟩ := by
    show paths4.route traceKeyB = _; rw [hpaths4_eq]; exact routedRedirectPaths_route_hit _ _ _
  have hfallbackA : Host.next_hop4_for_at (ipMem traceR traceMB) { h3 with redirect4_set := false } traceSelf traceDstA 0#u8 h3.now = ok (some traceRtrA) ∧
      FirstHopWithStatic (hostOf traceCfg traceE4 [] [] []) traceR4 [] q4.paths h3.now.val traceKeyA (natBytes 4 traceRtrA.val) := by
    obtain ⟨addrs, hread, hle, hsame⟩ := hinv3'.addr4
    obtain ⟨sgA, hlpmA, hspecA⟩ := next_hop4_for_at_static_spec (ipMem traceR traceMB) { h3 with redirect4_set := false } addrs
      h3.routes4.to_slice hread hle rfl traceSelf traceDstA 0#u8 h3.now
      (.of_off _ (show h3.config.any_ip = false by rw [hinv3'.cfgEq]; rfl) _)
    obtain ⟨hopA, hrunA, hexactA⟩ := ok_of_spec hspecA
    have htakeA : h3.routes4.to_slice.val.take h3.routes4_len.val = traceR4 := by simpa only [Array.val_to_slice, liveRoutes4] using hinv3'.routes4Take
    rw [htakeA] at hlpmA; have hsgA_eq := trace_lpm4_dstA _ (by rw [hnow3_z]; exact hzero_lt) _ hlpmA; subst hsgA_eq
    rw [hinv3'.cfgEq, hsame] at hexactA
    have hhopA_eq : hopA = some traceRtrA := hexactA.trans trace_hop4_none_dstA
    refine ⟨by rw [hrunA, hhopA_eq], ?_⟩
    have hhopA_h4 : hop4WithStatic traceCfg traceE4 (redirOf h4) (some traceRtrA) traceSelf traceDstA 0#u8 = some traceRtrA := by
      rw [hred4_eq]; exact trace_hop4_redir4_dstA
    have hnow34 : h4.now.val = h3.now.val := by rw [hnow4_z, hnow3_z]
    rw [← hnow34]
    exact firstHopWithStatic_of_hop4WithStatic_routed hinv4'.paths hinv4'.redirUsable (hred4.no_stale (by rw [hred4a, hst4_eq.2]; exact hns3))
      (by rw [hnow34]; exact hlpmA) hhopA_h4
  -- Step 4b: nonempty owed-frame Stage 1 (keyA -> 10.0.0.1) + Stage 2 (keyB -> 10.0.0.6) rerouting
  obtain ⟨icmpA, _, hcntA, _, hlenA, hinv3A⟩ := trace_push_owed4 hinv3' (by rw [hlen3, hcnt3]; decide) traceDstA traceGw2
  obtain ⟨icmpAB, _, _, _, _, hinv3AB⟩ := trace_push_owed4 hinv3A
    (by rw [hlenA, hcntA, hcnt3, howed3_eq]; decide) traceDstB traceRtrB
  let s3Owed : StackDriven.IpState traceR traceMB := { s0 with host := { h3 with icmp := icmpAB } }
  have hq3_owed_eq : { q3 with owed := (q3.owed ++ [mkTraceOwedFrame4 traceDstA traceGw2]) ++ [mkTraceOwedFrame4 traceDstB traceRtrB] } =
      { q3 with owed := [mkTraceOwedFrame4 traceDstA traceGw2, mkTraceOwedFrame4 traceDstB traceRtrB] } := by
    have : (q3.owed ++ [mkTraceOwedFrame4 traceDstA traceGw2]) ++ [mkTraceOwedFrame4 traceDstB traceRtrB] =
        [mkTraceOwedFrame4 traceDstA traceGw2, mkTraceOwedFrame4 traceDstB traceRtrB] := by rw [howed3_eq]; rfl
    rw [this]
  have hinv3Owed : IpNativeRoutedInv traceCfg traceE4 [] traceR4 [] [] [] s3Owed
      { q3 with owed := [mkTraceOwedFrame4 traceDstA traceGw2, mkTraceOwedFrame4 traceDstB traceRtrB] } := by
    rw [← hq3_owed_eq]; exact hinv3AB
  have h8m4 : 8 ≤ msg4.length := by have := pf4.len8; rw [← hmsg4, wire_length] at this; exact this
  obtain ⟨d4, hdm4, hdp4⟩ := htp4.meaning
  obtain ⟨h4Owed, _, st4O, owed4, _, hred4O⟩ :=
    native_v4_handle_redirect_routed hinv3Owed rfl hns3 (wire tracePkt4.val) pf4.wf pf4.whole pf4.clean pf4.proto
      .unicast pf4.addr d4 hdm4 hdp4 traceRtrB pf4.src_eq.symm msg4 hmsg4 h8m4 pf4.csum pf4.t5 0
  obtain ⟨_, _, _, _, hacc4O⟩ := hred4O.outcome.resolve_left (fun ⟨_, _, _, hna⟩ => hna ⟨pf4.len28, by rw [pf4.code1]; decide,
    pf4.qlen20, pf4.qver4, pf4.qihl5, pf4.qhl_le, traceSelf, traceDstB, traceGw3, 0#u8,
    pf4.gw_eq.symm, pf4.qsrc_eq, pf4.qdst_eq, pf4.qtos_eq,
    trace_on_net traceGw3 (Or.inr (Or.inr (Or.inl rfl))), trace_not_bcast traceGw3 (Or.inr (Or.inr (Or.inl rfl))), trace_remote_dstB,
    fun hlpm => by
      change hop4WithStatic traceCfg traceE4 (redirOf h3) _ _ _ _ = _
      rw [hred3_eq, trace_lpm4_dstB _ (by rw [hnow3_z]; exact hzero_lt) _ hlpm]; exact trace_hop4_redir3_dstB⟩)
  obtain ⟨h4Os, h4Od, h4Ot, h4Og⟩ := trace_accepted_fields pf4 hacc4O
  have hst4O_eq : st4O = q4.paths := by rw [hacc4O.paths_eq, h4Os, h4Od, h4Ot, h4Og]; exact hpaths4_eq.symm
  have howed4_eq : owed4 = [mkTraceOwedFrame4 traceDstA traceRtrA, mkTraceOwedFrame4 traceDstB traceGw3] := by
    rcases hacc4O.eviction_and_owed with ⟨hsame, _⟩ | ⟨oldS, oldD, oldT, oldR, sgE, backO, hev, howO⟩
    · exfalso; have := hsame traceSelf traceDstA 0#u8 traceGw2 hred3_eq; rw [h4Od] at this; exact (by decide : traceDstA ≠ traceDstB) this.2.1
    · have hpr := hev.prior_redir; change redirOf h3 = _ at hpr; rw [hred3_eq, Option.some.injEq] at hpr
      obtain ⟨rfl, rfl, rfl, rfl⟩ : traceSelf = oldS ∧ traceDstA = oldD ∧ 0#u8 = oldT ∧ traceGw2 = oldR :=
        ⟨congrArg Prod.fst hpr, congrArg (fun x => x.2.1) hpr, congrArg (fun x => x.2.2.1) hpr, congrArg (fun x => x.2.2.2) hpr⟩
      have hsgE_eq := trace_lpm4_dstA _ (by rw [hnow3_z]; exact hzero_lt) _ hev.longest; subst hsgE_eq
      have hback_eq : backO = some traceRtrA := hev.fallback_eq.trans trace_hop4_none_dstA
      subst hback_eq; rw [howO, h4Os, h4Od, h4Ot, h4Og]
      dsimp only [Option.elim, List.map_cons, List.map_nil]
      change [rerouteFrame traceKeyB (natBytes 4 traceGw3.val) (rerouteFrame traceKeyA (natBytes 4 traceRtrA.val) (mkTraceOwedFrame4 traceDstA traceGw2)),
        rerouteFrame traceKeyB (natBytes 4 traceGw3.val) (rerouteFrame traceKeyA (natBytes 4 traceRtrA.val) (mkTraceOwedFrame4 traceDstB traceRtrB))] = _
      rw [rerouteFrame_of _ _ _ (trace_owed_onPath4_A traceGw2), rerouteFrame_of_not _ _ _ (trace_owed_not_onPath4_B_A traceRtrB)]
      change [rerouteFrame traceKeyB (natBytes 4 traceGw3.val) (mkTraceOwedFrame4 traceDstA traceRtrA),
        rerouteFrame traceKeyB (natBytes 4 traceGw3.val) (mkTraceOwedFrame4 traceDstB traceRtrB)] = _
      rw [rerouteFrame_of_not _ _ _ (trace_owed_not_onPath4_A_B traceRtrA), rerouteFrame_of _ _ _ (trace_owed_onPath4_B traceRtrB)]
      rfl
  -- Step 5: still-owed (LeftOwed) delivery leaves active Redirect untouched
  have hcnt4 : h4.icmp.count = 4#usize := UScalar.eq_of_val_eq (by
    have h1r := hinv4'.ringFrozen; have h3r := hinv3'.ringFrozen
    have hq4_ring : q4.ring = q3.ring := by change st4.ring = q3.ring; rw [hst4_eq.2]
    rw [← h1r, hq4_ring, h3r, hcnt3])
  have hlen4 : h4.icmp.len.val = 0 := by
    have := hinv4'.owed.frames_len; have hnil4 := (hred4.rerouted_empty_owed (by rw [hst4_eq.2]; exact howed3_eq)).1
    rw [show q4.owed = [] from hnil4] at this; exact this.symm
  obtain ⟨icmp5, _, _, _, hlen5, hinv4Owed⟩ := trace_push_owed4 hinv4' (by rw [hlen4, hcnt4]; decide) traceDstA traceRtrA
  let s4Owed : StackDriven.IpState traceR traceMB := { s0 with host := { h4 with icmp := icmp5 } }
  have hns4 : traceR4 = [] ∨ NoStaleRoute4 (redirOf s4Owed.host) q4.paths := hred4.no_stale (by rw [hred4a, hst4_eq.2]; exact hns3)
  obtain ⟨hs5, st5, pre5, h5, hset5, hdel5, hres5⟩ :=
    native_v4_deliver_redirect_routed hinv4Owed rfl hns4 0#u64 hnorm0 (by change q4.aged = h4.now.val; rw [haged4, hnow4_z])
      .Unicast tracePkt1 hdr1 htk1 pf1.wf pf1.whole pf1.clean pf1.addr htp1.header_len_eq htp1.total_len_eq
      htp1.source_eq htp1.protocol_eq hp1 htp1.meaning pf1.len8 pf1.csum pf1.t5 .Ours
  have hpre5_nil : pre5 = [] := by
    rcases hset5.eventsShape with hnil | ⟨keep4, keep6, drops, hne, heq⟩
    · exact hnil
    · exfalso; cases drops with
      | nil => exact hne rfl
      | cons fd rest =>
        have hmem : Whole.Ev.outTooBig (max (0#u64 : U64).val s4Owed.host.now.val) fd ∈ pre5 := by
          rw [heq]; exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨fd, List.mem_cons_self, rfl⟩)
        have hall : ∀ ev ∈ pre5, (∃ t1 k4 k6, ev = .age t1 k4 k6) ∨ (∃ t1 f1, ev = .outTooBig t1 f1) := by
          intro ev hm; rw [heq] at hm
          rcases List.mem_cons.mp hm with rfl | hmp
          · exact Or.inl ⟨_, _, _, rfl⟩
          · obtain ⟨f1, _, rfl⟩ := List.mem_map.mp hmp; exact Or.inr ⟨_, _, rfl⟩
        exact (trace_no_outTooBig_of_short_owed hset5.runs hall (fun x hx => by
          have hnil4 : q4.owed = [] := (hred4.rerouted_empty_owed (by rw [hst4_eq.2]; exact howed3_eq)).1
          change x ∈ q4.owed ++ [mkTraceOwedFrame4 traceDstA traceRtrA] at hx
          rw [hnil4, List.nil_append, List.mem_singleton] at hx; subst hx
          show (wire (mkTraceOwedBytes4 traceDstA)).length < 40; decide)).2 _ _ hmem
  have hs5_eq : hs5 = s4Owed.host ∧ st5 = { q4 with owed := q4.owed ++ [mkTraceOwedFrame4 traceDstA traceRtrA] } :=
    hset5.unchanged hpre5_nil
  have hleft5 : LeftOwed (ipMem traceR traceMB) s4Owed.host 0#u64 := hset5.left (by rw [hs5_eq.1]; show 0 < icmp5.len.val; omega)
  have hh5_eq : h5 = s4Owed.host := by
    rcases hres5 with ⟨heq, _⟩ | ⟨_, _, _, _, _, _, _, _, hempty, _⟩
    · exact heq.trans hs5_eq.1
    · rw [hs5_eq.2] at hempty; simp at hempty
  exact ⟨s0, q0, h1, h2, h3, h4, h4Owed, h5, q1, q3, q4, hdr1, hdr2, hdr3, hdr4, owed4, s3Owed, s4Owed,
    hinv0, hgw0, hdel1, hred1_eq, hpaths1_eq, hinv1', hnot_paths1, hdel2, hred2_eq, hrej2,
    hdel3, hred3_eq, hpaths3_eq, hinv3',
    hdel4, hred4_eq, hevicted4_A, hinstalled4_B, hfallbackA.1, hfallbackA.2, hinv4',
    ⟨msg4, hmsg4, hred4O.run, howed4_eq, by rw [← hst4O_eq]; exact hred4O.rerouted_static,
      by rw [← hst4O_eq]; exact hred4O.inv⟩,
    hdel5, hh5_eq, hleft5, by rw [hh5_eq]; exact hred4_eq⟩

end RoutedRedirectTrace

#print axioms trace_initial_routed_inv
#print axioms trace_push_owed4
#print axioms routed_redirect4_concrete_native_trace

end StackGlue.Poll
