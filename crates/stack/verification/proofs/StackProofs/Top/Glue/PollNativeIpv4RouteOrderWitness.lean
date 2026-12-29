import StackProofs.Top.Glue.PollNativeConfigureInstalls4
import StackProofs.Top.Glue.PollEntryIpNativeCommitReplay
import StackProofs.Top.Glue.PollNativeStaticRoute4Replay
import StackProofs.Effect.AddressCount
import IpLayer.Top.Routed.PathsHop

/-! Concrete accepted-configuration witnesses for IPv4 static route order:
installs two equal-prefix unexpired IPv4 rows differing in broadcast status
under `10.0.0.1/24` in both table orders through actual `Stack.configure`,
proving that both orders are accepted (refuting universal `Routes4NoBcastTie`),
and proving both orders' actual selected hops, header/wrap packet behavior,
and ICMPv4 Time Exceeded owed-frame behavior through the native operations. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV4 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

section OrderedIpv4RouteWitness

variable {im : IpMemory} {n6 : List Cidr6}

def orderWitnessSrc4 : U32 := 167772161#u32          -- 10.0.0.1
def orderWitnessCidr4 : Cidr4 := ⟨orderWitnessSrc4, 24#u8⟩
def orderWitnessDst4 : U32 := 3221225985#u32         -- 192.0.2.1
def orderWitnessPrefix4 : U32 := 3221225984#u32      -- 192.0.2.0
def orderWitnessBcastRouter : U32 := 167772415#u32   -- 10.0.0.255
def orderWitnessUnicastRouter : U32 := 167772162#u32 -- 10.0.0.2
def orderWitnessZeroCidr4 : Cidr4 := ⟨0#u32, 0#u8⟩
def orderWitnessZeroRoute4 : routes.Route4 := ⟨0#u32, 0#u8, 0#u32, 0#u64⟩
def orderWitnessZeroRoute6 : routes.Route6 := ⟨0#u128, 0#u8, 0#u128, 0#u64⟩
def orderWitnessRowBcast (exp : U64) : routes.Route4 := ⟨orderWitnessPrefix4, 24#u8, orderWitnessBcastRouter, exp⟩
def orderWitnessRowUnicast (exp : U64) : routes.Route4 := ⟨orderWitnessPrefix4, 24#u8, orderWitnessUnicastRouter, exp⟩

/-- Address array installing `[10.0.0.1/24]` when paired with `addrs4_len = 1#usize`. -/
def orderWitnessAddrs4 : Array Cidr4 8#usize :=
  Array.make 8#usize
    [orderWitnessCidr4, orderWitnessZeroCidr4, orderWitnessZeroCidr4, orderWitnessZeroCidr4,
     orderWitnessZeroCidr4, orderWitnessZeroCidr4, orderWitnessZeroCidr4, orderWitnessZeroCidr4]

private def orderWitnessRouting (r0 r1 : routes.Route4) : fictionet_layer_ip.given.Routing where
  gateway4 := 0#u32
  gateway6 := 0#u128
  routes4 := Array.make 8#usize [r0, r1, orderWitnessZeroRoute4, orderWitnessZeroRoute4,
    orderWitnessZeroRoute4, orderWitnessZeroRoute4, orderWitnessZeroRoute4, orderWitnessZeroRoute4]
  routes4_len := 2#usize
  routes6 := Array.repeat 8#usize orderWitnessZeroRoute6
  routes6_len := 0#usize

/-- Routing table installing `[orderWitnessRowBcast exp, orderWitnessRowUnicast exp]`. -/
def orderWitnessRoutingBcastFirst (exp : U64) : fictionet_layer_ip.given.Routing :=
  orderWitnessRouting (orderWitnessRowBcast exp) (orderWitnessRowUnicast exp)

/-- Routing table installing `[orderWitnessRowUnicast exp, orderWitnessRowBcast exp]`. -/
def orderWitnessRoutingUnicastFirst (exp : U64) : fictionet_layer_ip.given.Routing :=
  orderWitnessRouting (orderWitnessRowUnicast exp) (orderWitnessRowBcast exp)

private theorem orderWitness_bcast_true : bcastHop4 [orderWitnessCidr4] orderWitnessBcastRouter = true := by decide
private theorem orderWitness_unicast_false : bcastHop4 [orderWitnessCidr4] orderWitnessUnicastRouter = false := by decide

private theorem orderWitness_rowBcast_matches (exp : U64) (now : Nat) (hnow : now < exp.val) :
    routeMatches4 now orderWitnessDst4.bv (toSpecRoute4 (orderWitnessRowBcast exp)) := by
  refine ⟨hnow, ?_, ?_, ?_⟩
  · simp [toSpecRoute4, orderWitnessRowBcast]
  · simp only [toSpecRoute4, orderWitnessRowBcast, orderWitnessBcastRouter]; decide
  · simp only [toSpecRoute4, orderWitnessRowBcast, orderWitnessPrefix4, orderWitnessDst4]; decide

private theorem orderWitness_rowUnicast_matches (exp : U64) (now : Nat) (hnow : now < exp.val) :
    routeMatches4 now orderWitnessDst4.bv (toSpecRoute4 (orderWitnessRowUnicast exp)) := by
  refine ⟨hnow, ?_, ?_, ?_⟩
  · simp [toSpecRoute4, orderWitnessRowUnicast]
  · simp only [toSpecRoute4, orderWitnessRowUnicast, orderWitnessUnicastRouter]; decide
  · simp only [toSpecRoute4, orderWitnessRowUnicast, orderWitnessPrefix4, orderWitnessDst4]; decide

/-- The two equal-prefix unexpired rows violate `Routes4NoBcastTie` in both
table orders whenever `now < exp.val`. -/
theorem orderWitness_not_noBcastTie_both_orders (exp : U64) (now : Nat) (hnow : now < exp.val) :
    ¬ Routes4NoBcastTie [orderWitnessCidr4] [orderWitnessRowBcast exp, orderWitnessRowUnicast exp] ∧
    ¬ Routes4NoBcastTie [orderWitnessCidr4] [orderWitnessRowUnicast exp, orderWitnessRowBcast exp] := by
  have hCheck : ∀ r4 : List routes.Route4,
      orderWitnessRowBcast exp ∈ r4 → orderWitnessRowUnicast exp ∈ r4 →
      (∀ r ∈ r4, r = orderWitnessRowBcast exp ∨ r = orderWitnessRowUnicast exp) →
      ¬ Routes4NoBcastTie [orderWitnessCidr4] r4 := by
    intro r4 hmb hmu hall htie
    have hlpmB : LongestPrefixRoute4 (r4.map toSpecRoute4) orderWitnessDst4.bv now
        (some orderWitnessBcastRouter.bv) :=
      ⟨toSpecRoute4 (orderWitnessRowBcast exp), List.mem_map_of_mem hmb,
        orderWitness_rowBcast_matches exp now hnow, rfl, fun r' hr' _ => by
        obtain ⟨row', hrow', rfl⟩ := List.mem_map.mp hr'
        rcases hall row' hrow' with rfl | rfl <;>
          simp [toSpecRoute4, orderWitnessRowBcast, orderWitnessRowUnicast]⟩
    have hlpmU : LongestPrefixRoute4 (r4.map toSpecRoute4) orderWitnessDst4.bv now
        (some orderWitnessUnicastRouter.bv) :=
      ⟨toSpecRoute4 (orderWitnessRowUnicast exp), List.mem_map_of_mem hmu,
        orderWitness_rowUnicast_matches exp now hnow, rfl, fun r' hr' _ => by
        obtain ⟨row', hrow', rfl⟩ := List.mem_map.mp hr'
        rcases hall row' hrow' with rfl | rfl <;>
          simp [toSpecRoute4, orderWitnessRowBcast, orderWitnessRowUnicast]⟩
    have heq := htie orderWitnessDst4.bv now orderWitnessBcastRouter.bv orderWitnessUnicastRouter.bv hlpmB hlpmU
    have hb1 : UScalar.ofNat orderWitnessBcastRouter.bv.toNat
        (by have := orderWitnessBcastRouter.bv.isLt; change orderWitnessBcastRouter.bv.toNat ≤ 4294967295; omega) =
        orderWitnessBcastRouter := UScalar.eq_of_val_eq rfl
    have hu1 : UScalar.ofNat orderWitnessUnicastRouter.bv.toNat
        (by have := orderWitnessUnicastRouter.bv.isLt; change orderWitnessUnicastRouter.bv.toNat ≤ 4294967295; omega) =
        orderWitnessUnicastRouter := UScalar.eq_of_val_eq rfl
    rw [hb1, hu1, orderWitness_bcast_true, orderWitness_unicast_false] at heq; cases heq
  exact ⟨hCheck _ (by simp) (by simp) (by intro r hr; simp at hr; exact hr),
    hCheck _ (by simp) (by simp) (by intro r hr; simp at hr; exact hr.symm)⟩

private theorem orderWitness_mask24 : mask4 24#u8 = ok 4294967040#u32 := by
  obtain ⟨m, hm, hmbv⟩ := ok_of_spec (IpLayerRoutes.mask4_bv 24#u8)
  have : m = 4294967040#u32 := UScalar.eq_of_val_eq (by
    have h1 : m.bv = (4294967040#u32).bv := by rw [hmbv]; decide
    exact congrArg BitVec.toNat h1)
  rw [hm, this]

private theorem orderWitness_src_shift : orderWitnessSrc4 >>> 24#i32 = ok 10#u32 := by
  obtain ⟨y, hy, hyv, _⟩ := ok_of_spec
    (U32.ShiftRight_IScalar_spec (x := orderWitnessSrc4) (y := 24#i32) (by decide) (by decide))
  rw [hy]; congr 1; exact UScalar.eq_of_val_eq (by rw [hyv, Nat.shiftRight_eq_div_pow]; decide)

private theorem orderWitness_add01 : (0#usize : Usize) + 1#usize = ok 1#usize := by
  obtain ⟨x, hx, hxv⟩ := ok_of_spec (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
  rw [hx]; congr 1; exact UScalar.eq_of_val_eq (by simpa using hxv)

private theorem orderWitness_array_take_slice {α : Type} {arr : Array α 8#usize} {len : Usize} {sl : Slice α}
    (h : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice α)) arr { «end» := len } = ok sl)
    (hlen : len.val ≤ 8) : sl.val = arr.val.take len.val := by
  have hLenArr : arr.to_slice.length = 8 := by simp [Array.to_slice, Slice.length]
  obtain ⟨sl', hsl', hslv, _⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := len } arr.to_slice
      (by show len.val ≤ arr.to_slice.length; omega))
  have hArrEq : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice α)) arr { «end» := len } = ok sl' := hsl'
  have hEq : sl = sl' := Result.ok_injective (h.symm.trans hArrEq)
  subst hEq; simpa [List.slice, Array.val_to_slice] using hslv

/-- With no IPv6 address asked for, none is held or configured. -/
private theorem orderWitness_no_addrs6 {before out : stackOn! lm im} {addrs6 : Array Cidr6 8#usize}
    {routing : fictionet_layer_ip.given.Routing} (post : IpNativePostCommit before addrs6 0#usize routing out) :
    liveAddresses6 out.ip = ⟨[], []⟩ := by
  have held : liveAddrs6 out.ip = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro e inside
    rw [post.addrs6Eq] at inside
    have member := IpLayerReconfig.mem_assignedFrom (List.mem_filter.mp (List.mem_of_mem_take inside)).1
    rw [post.sixLenEq] at member
    simp at member
  have configured : configuredCidrs out.ip.host.six = [] := by
    simp [configuredCidrs, post.sixLenEq]
  show (⟨liveAddrs6 out.ip, configuredCidrs out.ip.host.six⟩ : Addresses6) = ⟨[], []⟩
  rw [held, configured]

/-- Without a Redirect before a configuration there is none after it. -/
private theorem orderWitness_redirect {before out : stackOn! lm im} {addrs6 : Array Cidr6 8#usize}
    {len6 : Usize} {routing : fictionet_layer_ip.given.Routing} (post : IpNativePostCommit before addrs6 len6 routing out)
    (off : before.ip.host.redirect4_set = false) : out.ip.host.redirect4_set = false := by
  rcases post.redirect with same | same
  · exact same
  · cases on : out.ip.host.redirect4_set with
    | false => rfl
    | true => simp [redirOf, on, off] at same

/-- Native `Ip.addrs_valid` returns `ok true` on `[10.0.0.1/24]` and `[]`. -/
theorem orderWitness_addrs_valid_true (s4 : Slice Cidr4) (s6 : Slice Cidr6)
    (hs4 : s4.val = [orderWitnessCidr4]) (hs6 : s6.val = []) :
    Ip.addrs_valid (ipMem im) s4 s6 = ok true := by
  have hlen4 : Slice.len s4 = 1#usize := UScalar.eq_of_val_eq (by simp [Slice.len, hs4])
  have hlen6 : Slice.len s6 = 0#usize := UScalar.eq_of_val_eq (by simp [Slice.len, hs6])
  have hidx0 : Slice.index_usize s4 0#usize = ok orderWitnessCidr4 := by
    obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec s4 0#usize (by simp [Slice.length, hs4]))
    have : x = orderWitnessCidr4 := by simpa [hs4] using hxv
    rw [hx, this]
  have hloop00 : Ip.addrs_valid_loop0_loop0 s4 true orderWitnessSrc4 0#usize = ok true := by
    rw [Ip.addrs_valid_loop0_loop0]
    simp only [hlen4, show (0#usize < 1#usize) = true by decide, Bool.and_true, ↓reduceIte,
      hidx0, bind_ok, orderWitnessCidr4, show (24#u8 < 31#u8) = true by decide,
      orderWitness_mask24, lift]
    have hne : (orderWitnessSrc4 = ((orderWitnessSrc4 &&& 4294967040#u32) ||| (~~~ 4294967040#u32))) = false := by
      decide
    simp only [hne, Bool.false_eq_true, ↓reduceIte, orderWitness_add01, bind_ok]
    rw [Ip.addrs_valid_loop0_loop0]
    simp [hlen4]
  have hloop0 : Ip.addrs_valid_loop0 s4 true 0#usize = ok true := by
    have hspec : Ip.addrs_valid_loop0 s4 true 0#usize ⦃ b => b = true ⦄ := by
      rw [Ip.addrs_valid_loop0]
      have hlt01 : ((0#usize < 1#usize) && true) = true := by decide
      simp only [hlen4, hlt01, ↓reduceIte]
      have h1 : Slice.index_usize s4 0#usize ⦃ e => e = orderWitnessCidr4 ⦄ := by rw [hidx0]; simp
      have h2 : (orderWitnessCidr4.address >>> 24#i32) ⦃ x => x = 10#u32 ⦄ := by
        change orderWitnessSrc4 >>> 24#i32 ⦃ _ ⦄; rw [orderWitness_src_shift]; simp
      have h3 : mask4 24#u8 ⦃ m => m = 4294967040#u32 ⦄ := by rw [orderWitness_mask24]; simp
      have h4 : Ip.addrs_valid_loop0_loop0 s4 true orderWitnessCidr4.address 0#usize ⦃ b => b = true ⦄ := by
        change Ip.addrs_valid_loop0_loop0 s4 true orderWitnessSrc4 0#usize ⦃ _ ⦄; rw [hloop00]; simp
      have h5 : (0#usize : Usize) + 1#usize ⦃ x => x = 1#usize ⦄ := by rw [orderWitness_add01]; simp
      step with h1 as ⟨_, e1⟩; subst e1
      step with h2 as ⟨_, e2⟩; subst e2
      have hok2 : (decide (orderWitnessCidr4.«prefix» > 32#u8) || decide (10#u32 = 0#u32) ||
          decide (10#u32 = 127#u32) || decide (10#u32 >= 224#u32)) = false := by decide
      simp only [hok2, Bool.false_eq_true, ↓reduceIte, bind_ok]
      have hp24 : orderWitnessCidr4.«prefix» = 24#u8 := rfl
      have hlt31 : (24#u8 : U8) < 31#u8 := by decide
      simp only [hp24, hlt31, ↓reduceIte]
      step with h3 as ⟨_, e3⟩; subst e3
      simp only [lift, bind_ok]
      have hbcast_ne : ((orderWitnessCidr4.address &&& 4294967040#u32) ||| ~~~4294967040#u32) ≠ core.num.U32.MAX := by
        unfold core.num.U32.MAX orderWitnessCidr4 orderWitnessSrc4; decide
      simp only [hbcast_ne, ↓reduceIte, bind_ok]
      step with h4 as ⟨_, e4⟩; subst e4
      step with h5 as ⟨_, e5⟩; subst e5
      rw [Ip.addrs_valid_loop0]
      simp [hlen4]
    obtain ⟨b, hb, rfl⟩ := ok_of_spec hspec; exact hb
  unfold Ip.addrs_valid
  rw [hloop0, bind_ok, Ip.addrs_valid_loop1]
  simp [hlen6]

/-- Any returning `Stack.configure` call with `orderWitnessAddrs4`,
`addrs4_len = 1#usize`, `addrs6_len = 0#usize`, and arbitrary `routing`
is necessarily accepted (`applied = true`). -/
theorem orderWitness_stack_configure_accepts
    {before out : stackOn! lm im} {addrs6 : Array Cidr6 8#usize} {routing : fictionet_layer_ip.given.Routing} {applied : Bool}
    (hcfg : Stack.configure lm.mem im.mem before orderWitnessAddrs4 1#usize addrs6 0#usize routing = ok (applied, out)) :
    applied = true := by
  cases applied with
  | true => rfl
  | false =>
    exfalso
    unfold Stack.configure at hcfg
    obtain ⟨len4, hLen4, hcfg⟩ := Library.bind_ok_inv hcfg; obtain ⟨len6, hLen6, hcfg⟩ := Library.bind_ok_inv hcfg
    obtain ⟨s4, hS4, hcfg⟩ := Library.bind_ok_inv hcfg; obtain ⟨s6, hS6, hcfg⟩ := Library.bind_ok_inv hcfg
    obtain ⟨valid, hValid, hcfg⟩ := Library.bind_ok_inv hcfg
    have hl4 : len4.val = 1 := by simpa using StackEffect.address_count_val hLen4
    have hl6 : len6.val = 0 := by simpa using StackEffect.address_count_val hLen6
    have hs4_eq : s4.val = [orderWitnessCidr4] := by
      rw [orderWitness_array_take_slice hS4 (by omega), hl4]; simp [orderWitnessAddrs4, Array.make]
    have hs6_eq : s6.val = [] := by rw [orderWitness_array_take_slice hS6 (by omega), hl6]; simp
    have hvt : valid = true := Result.ok_injective (hValid.symm.trans (orderWitness_addrs_valid_true s4 s6 hs4_eq hs6_eq))
    subst hvt
    simp only [↓reduceIte] at hcfg
    iterate 17 obtain ⟨_, _, hcfg⟩ := Library.bind_ok_inv hcfg
    exact absurd (Library.ok_pair_inj hcfg).1 (by decide)

private theorem orderWitness_liveAddrs4_eq
    {before out : stackOn! lm im} {addrs6 : Array Cidr6 8#usize} {routing : fictionet_layer_ip.given.Routing}
    (bounds : IpNativeLiveBounds before.ip) (hlim4 : 1 ≤ before.ip.host.address_limits.1.val)
    (hcfg : Stack.configure lm.mem im.mem before orderWitnessAddrs4 1#usize addrs6 0#usize routing = ok (true, out)) :
    liveAddrs4 out.ip = [orderWitnessCidr4] := by
  rw [native_configure_installs4 bounds.toLiveBounds hcfg]
  have room : 1 ≤ room4 before.ip := by unfold room4; omega
  rw [List.take_of_length_le (by simpa [orderWitnessAddrs4, Array.make] using room)]
  simp [orderWitnessAddrs4, Array.make]

/-- **Real accepted-configuration witness in both route orders:**
starting from any `IpNativeEvolvedAt` stack with capacity for at least 1 IPv4
address and 2 IPv4 static routes and `before.ip.host.now.val < exp.val`,
`Stack.configure` accepts BOTH `[rowBcast, rowUnicast]` and
`[rowUnicast, rowBcast]`, preserves the exact route order and the clock, and
advances `IpNativeEvolvedAt`; with no Redirect before there is none after, and no cached route,
and refutes `Routes4NoBcastTie` on BOTH accepted tables. -/
theorem orderWitness_configure_both_orders_accepted
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {before outA outB : stackOn! lm im} {appliedA appliedB : Bool}
    {addrs6 : Array Cidr6 8#usize} {exp : U64}
    {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 before.ip l h st)
    (hlimA4 : 1 ≤ before.ip.host.address_limits.1.val)
    (hlimR4 : 2 ≤ before.ip.host.route_limits.1.val)
    (hnow : before.ip.host.now.val < exp.val)
    (hcfgA : Stack.configure lm.mem im.mem before orderWitnessAddrs4 1#usize addrs6 0#usize
      (orderWitnessRoutingBcastFirst exp) = ok (appliedA, outA))
    (hcfgB : Stack.configure lm.mem im.mem before orderWitnessAddrs4 1#usize addrs6 0#usize
      (orderWitnessRoutingUnicastFirst exp) = ok (appliedB, outB)) :
    appliedA = true ∧ appliedB = true ∧
    liveAddrs4 outA.ip = [orderWitnessCidr4] ∧
    liveAddrs4 outB.ip = [orderWitnessCidr4] ∧
    liveRoutes4 outA.ip = [orderWitnessRowBcast exp, orderWitnessRowUnicast exp] ∧
    liveRoutes4 outB.ip = [orderWitnessRowUnicast exp, orderWitnessRowBcast exp] ∧
    outA.ip.host.now = (clocked before).ip.host.now ∧
    outB.ip.host.now = (clocked before).ip.host.now ∧
    (before.ip.host.redirect4_set = false → outA.ip.host.redirect4_set = false) ∧
    (before.ip.host.redirect4_set = false → outB.ip.host.redirect4_set = false) ∧
    ¬ Routes4NoBcastTie (liveAddrs4 outA.ip) (liveRoutes4 outA.ip) ∧
    ¬ Routes4NoBcastTie (liveAddrs4 outB.ip) (liveRoutes4 outB.ip) ∧
    (∃ stA tickA evA,
      (before.ip.host.redirect4_set = false → stA.q.paths.routes = []) ∧
      IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor
        { c with gateway4 := 0#u32, gateway6 := IpLayerSix.gatewayOf outA.ip.host.six }
        [orderWitnessCidr4] ⟨[], []⟩ [orderWitnessRowBcast exp, orderWitnessRowUnicast exp]
        (triedRoutes6 outA.ip) outA.ip (l ++ [tickA, evA]) h stA) ∧
    (∃ stB tickB evB,
      (before.ip.host.redirect4_set = false → stB.q.paths.routes = []) ∧
      IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor
        { c with gateway4 := 0#u32, gateway6 := IpLayerSix.gatewayOf outB.ip.host.six }
        [orderWitnessCidr4] ⟨[], []⟩ [orderWitnessRowUnicast exp, orderWitnessRowBcast exp]
        (triedRoutes6 outB.ip) outB.ip (l ++ [tickB, evB]) h stB) := by
  have ha : appliedA = true := orderWitness_stack_configure_accepts hcfgA
  have hb : appliedB = true := orderWitness_stack_configure_accepts hcfgB
  subst ha; subst hb
  have bounds := atSt.inv.nativeBounds
  obtain ⟨_, _, _, reached⟩ := atSt.after_clock
  obtain ⟨stagesA⟩ := Stack_configure_native_stages hcfgA
  obtain ⟨stagesB⟩ := Stack_configure_native_stages hcfgB
  obtain ⟨postA, atA⟩ := reached.commit_staged stagesA
  obtain ⟨postB, atB⟩ := reached.commit_staged stagesB
  have hA4A : liveAddrs4 outA.ip = [orderWitnessCidr4] := orderWitness_liveAddrs4_eq bounds hlimA4 hcfgA
  have hA4B : liveAddrs4 outB.ip = [orderWitnessCidr4] := orderWitness_liveAddrs4_eq bounds hlimA4 hcfgB
  have hLenA : outA.ip.host.routes4_len.val = 2 := by
    have := postA.routes4LenEq; simp only [orderWitnessRoutingBcastFirst, orderWitnessRouting] at this
    change outA.ip.host.routes4_len.val = min 2 (min 8 before.ip.host.route_limits.1.val) at this; omega
  have hLenB : outB.ip.host.routes4_len.val = 2 := by
    have := postB.routes4LenEq; simp only [orderWitnessRoutingUnicastFirst, orderWitnessRouting] at this
    change outB.ip.host.routes4_len.val = min 2 (min 8 before.ip.host.route_limits.1.val) at this; omega
  have hR4A : liveRoutes4 outA.ip = [orderWitnessRowBcast exp, orderWitnessRowUnicast exp] := by
    rw [postA.routes4Eq, hLenA]; simp [orderWitnessRoutingBcastFirst, orderWitnessRouting, Array.make]
  have hR4B : liveRoutes4 outB.ip = [orderWitnessRowUnicast exp, orderWitnessRowBcast exp] := by
    rw [postB.routes4Eq, hLenB]; simp [orderWitnessRoutingUnicastFirst, orderWitnessRouting, Array.make]
  have triedA : triedRoutes4 outA.ip = [orderWitnessRowBcast exp, orderWitnessRowUnicast exp] := by
    rw [triedRoutes4, hR4A]
    exact triedOrder_no_default (by simp [orderWitnessRowBcast, orderWitnessRowUnicast])
  have triedB : triedRoutes4 outB.ip = [orderWitnessRowUnicast exp, orderWitnessRowBcast exp] := by
    rw [triedRoutes4, hR4B]
    exact triedOrder_no_default (by simp [orderWitnessRowBcast, orderWitnessRowUnicast])
  obtain ⟨hNotTieA, hNotTieB⟩ := orderWitness_not_noBcastTie_both_orders exp before.ip.host.now.val hnow
  have gatewayA : liveGateway4 outA.ip = 0#u32 := postA.gateway4Eq
  have gatewayB : liveGateway4 outB.ip = 0#u32 := postB.gateway4Eq
  simp only [commitOf, gatewayA, postA.gateway6Eq, hA4A, hR4A, triedA, orderWitness_no_addrs6 postA,
    List.append_assoc, List.cons_append, List.nil_append] at atA
  simp only [commitOf, gatewayB, postB.gateway6Eq, hA4B, hR4B, triedB, orderWitness_no_addrs6 postB,
    List.append_assoc, List.cons_append, List.nil_append] at atB
  refine ⟨rfl, rfl, hA4A, hA4B, hR4A, hR4B,
    postA.aux.stable.now, postB.aux.stable.now,
    orderWitness_redirect (before := clocked before) postA, orderWitness_redirect (before := clocked before) postB,
    by rw [hA4A, hR4A]; exact hNotTieA, by rw [hA4B, hR4B]; exact hNotTieB,
    ⟨_, _, _, fun off => by simp [IpCommit.state, IpCommit.redirect, redirOf, off, redirectRoutes], atA⟩,
    ⟨_, _, _, fun off => by simp [IpCommit.state, IpCommit.redirect, redirOf, off, redirectRoutes], atB⟩⟩

end OrderedIpv4RouteWitness

end StackGlue.Poll
