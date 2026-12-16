import StackProofs.Top.Glue.PollEntryIpConfiguredFirstHop
import StackProofs.Top.Glue.PollNativeIpv4RouteOrder
import StackProofs.Top.Glue.PollEntryIpNativeCommitReplay
import StackProofs.Top.Glue.PollNativeStaticRoute4WrapReplay
import StackProofs.Effect.AddressCount

/-! Concrete accepted-configuration witnesses for IPv4 static route order:
installs two equal-prefix unexpired IPv4 rows differing in broadcast status
under `10.0.0.1/24` in both table orders through actual `Stack.configure`,
proving that both orders are accepted (refuting universal `Routes4NoBcastTie`),
and proving both orders' actual selected hops, header/wrap packet behavior,
and ICMPv4 Time Exceeded owed-frame behavior through the native operations. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV4 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

section OrderedIpv4RouteWitness

variable {R MB : Usize}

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

private def orderWitnessRouting (r0 r1 : routes.Route4) : Routing where
  gateway4 := 0#u32
  gateway6 := 0#u128
  routes4 := Array.make 8#usize [r0, r1, orderWitnessZeroRoute4, orderWitnessZeroRoute4,
    orderWitnessZeroRoute4, orderWitnessZeroRoute4, orderWitnessZeroRoute4, orderWitnessZeroRoute4]
  routes4_len := 2#usize
  routes6 := Array.repeat 8#usize orderWitnessZeroRoute6
  routes6_len := 0#usize

/-- Routing table installing `[orderWitnessRowBcast exp, orderWitnessRowUnicast exp]`. -/
def orderWitnessRoutingBcastFirst (exp : U64) : Routing :=
  orderWitnessRouting (orderWitnessRowBcast exp) (orderWitnessRowUnicast exp)

/-- Routing table installing `[orderWitnessRowUnicast exp, orderWitnessRowBcast exp]`. -/
def orderWitnessRoutingUnicastFirst (exp : U64) : Routing :=
  orderWitnessRouting (orderWitnessRowUnicast exp) (orderWitnessRowBcast exp)

private theorem orderWitness_bcast_true : bcastHop4 [orderWitnessCidr4] orderWitnessBcastRouter = true := by decide
private theorem orderWitness_unicast_false : bcastHop4 [orderWitnessCidr4] orderWitnessUnicastRouter = false := by decide

private theorem orderWitness_not_direct (c : Config) :
    direct4 (hostOf c [orderWitnessCidr4] [] [] [])
      (natBytes 4 orderWitnessSrc4.val) (natBytes 4 orderWitnessDst4.val) = false := by
  unfold direct4 connected4 sameNet4 broadcastTo4 hostOf RfcFormIpReading.ipHostOf
  dsimp only [orderWitnessCidr4, orderWitnessSrc4, orderWitnessDst4]
  decide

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

private theorem u32_from_to_be_bytes (x : U32) :
    core.num.U32.from_be_bytes (core.num.U32.to_be_bytes x) = x :=
  UScalar.eq_of_val_eq (by
    rw [u32_from_be_bytes_val, u32_to_be_bytes_wire, beNat_natBytes]
    exact Nat.mod_eq_of_lt (by simpa [UScalarTy.numBits] using x.hBounds))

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

private theorem orderWitness_dst_shift : orderWitnessDst4 >>> 24#i32 = ok 192#u32 := by
  obtain ⟨y, hy, hyv, _⟩ := ok_of_spec
    (U32.ShiftRight_IScalar_spec (x := orderWitnessDst4) (y := 24#i32) (by decide) (by decide))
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

private theorem orderWitness_holds_src
    {c : Config} {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeEvolvedInv c [orderWitnessCidr4] [] r4 r6 g4 g6 s q) :
    Host.holds4 (ipMem R MB) s.host orderWitnessSrc4 = ok true := by
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  obtain ⟨b, hb, hbeq⟩ := ok_of_spec (holds4_spec (ipMem R MB) s.host s4 hs4 hs4le orderWitnessSrc4)
  rw [hb, hbeq, hs4eq]; simp [orderWitnessCidr4]

/-- With no IPv6 address asked for, none is installed. -/
private theorem orderWitness_no_addrs6 {before out : Stack R MB} {addrs6 : Array Cidr6 8#usize}
    {routing : Routing} (post : IpNativePostCommit before addrs6 0#usize routing out) :
    liveAddrs6 out.ip = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro e inside
  rw [post.addrs6Eq] at inside
  have member := IpLayerReconfig.mem_assignedFrom (List.mem_filter.mp (List.mem_of_mem_take inside)).1
  rw [post.sixLenEq] at member
  simp at member

/-- Without a Redirect before a configuration there is none after it. -/
private theorem orderWitness_redirect {before out : Stack R MB} {addrs6 : Array Cidr6 8#usize}
    {len6 : Usize} {routing : Routing} (post : IpNativePostCommit before addrs6 len6 routing out)
    (off : before.ip.host.redirect4_set = false) : out.ip.host.redirect4_set = false := by
  rcases post.redirect with same | same
  · exact same
  · cases on : out.ip.host.redirect4_set with
    | false => rfl
    | true => simp [redirOf, on, off] at same

/-- Native `Ip.addrs_valid` returns `ok true` on `[10.0.0.1/24]` and `[]`. -/
theorem orderWitness_addrs_valid_true (s4 : Slice Cidr4) (s6 : Slice Cidr6)
    (hs4 : s4.val = [orderWitnessCidr4]) (hs6 : s6.val = []) :
    Ip.addrs_valid (ipMem R MB) s4 s6 = ok true := by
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
    {before out : Stack R MB} {addrs6 : Array Cidr6 8#usize} {routing : Routing} {applied : Bool}
    (hcfg : Stack.configure before orderWitnessAddrs4 1#usize addrs6 0#usize routing = ok (applied, out)) :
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
    obtain ⟨_, _, hcfg⟩ := Library.bind_ok_inv hcfg; obtain ⟨_, _, hcfg⟩ := Library.bind_ok_inv hcfg; obtain ⟨_, _, hcfg⟩ := Library.bind_ok_inv hcfg
    obtain ⟨_, _, hcfg⟩ := Library.bind_ok_inv hcfg; obtain ⟨_, _, hcfg⟩ := Library.bind_ok_inv hcfg; obtain ⟨_, _, hcfg⟩ := Library.bind_ok_inv hcfg
    obtain ⟨_, _, hcfg⟩ := Library.bind_ok_inv hcfg; obtain ⟨_, _, hcfg⟩ := Library.bind_ok_inv hcfg; obtain ⟨_, _, hcfg⟩ := Library.bind_ok_inv hcfg
    obtain ⟨_, _, hcfg⟩ := Library.bind_ok_inv hcfg; obtain ⟨_, _, hcfg⟩ := Library.bind_ok_inv hcfg; obtain ⟨_, _, hcfg⟩ := Library.bind_ok_inv hcfg
    exact Bool.noConfusion (Prod.mk.inj (Result.ok_injective hcfg)).1

private theorem orderWitness_liveAddrs4_eq
    {before out : Stack R MB} {addrs6 : Array Cidr6 8#usize} {routing : Routing}
    (bounds : IpNativeLiveBounds before.ip) (hlim4 : 1 ≤ before.ip.host.address_limits.1.val)
    (hcfg : Stack.configure before orderWitnessAddrs4 1#usize addrs6 0#usize routing = ok (true, out)) :
    liveAddrs4 out.ip = [orderWitnessCidr4] := by
  obtain ⟨⟨steps⟩, -, -, -, -⟩ := stack_configure_factor hcfg
  rcases steps with ⟨len4, _, _, _, _, host1, _, _, _, _, _, _, _,
    host2, ip1, ip2, _, hLen4, _, _, _, _, _, hLoop1, _, _, _, _, hRoutes, hConfigured, hConfigure6, _, _, _, hIpEq⟩
  have hl4 : len4 = 1#usize := UScalar.eq_of_val_eq (by simpa using StackEffect.address_count_val hLen4)
  subst hl4
  rw [Stack.configure_loop1] at hLoop1
  simp only [show (0#usize < 1#usize) by decide, ↓reduceIte] at hLoop1
  have hidx0 : Array.index_usize orderWitnessAddrs4 0#usize = ok orderWitnessCidr4 := by
    obtain ⟨x, hx, hxv⟩ := ok_of_spec (Array.index_usize_spec orderWitnessAddrs4 0#usize (by scalar_tac))
    rw [hx, show x = orderWitnessCidr4 by simpa [orderWitnessAddrs4, Array.make] using hxv]
  rw [hidx0, bind_ok] at hLoop1
  obtain ⟨⟨added, host01⟩, hadd, hLoop1a⟩ := Library.bind_ok_inv hLoop1
  have hb0 := (apply_clearAddrs4_exact bounds.toLiveBounds).2.2.2.2.2.2.2.2.2
  obtain ⟨added', ip01, hadd', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hAddT, _, hAddMust⟩ :=
    apply_add4_exact hb0 orderWitnessCidr4
  have hEqAdd := Prod.mk.inj (Result.ok_injective (hadd.symm.trans hadd'))
  have hHost01Eq : host01 = ip01.host := hEqAdd.2
  have hMustTrue : added' = true := hAddMust (by show (0#usize).val < 4; decide)
    (by change 0 < before.ip.host.address_limits.1.val; omega)
    (fun sl hsl => orderWitness_addrs_valid_true sl (Array.to_slice (Std.Array.empty Cidr6))
      (by simpa [liveAddrs4] using hsl) (by simp [Array.val_to_slice, Std.Array.empty]))
  have hAddedTrue : added = true := hEqAdd.1.trans hMustTrue
  subst hAddedTrue
  have hLive01 : host01.v4.val.take host01.v4_len.val = [orderWitnessCidr4] := by
    rw [hHost01Eq]; simpa [liveAddrs4] using (hAddT hMustTrue).1
  obtain ⟨⟨host02, _, _, _⟩, hif, hLoop1b⟩ := Library.bind_ok_inv hLoop1a
  have hhost02 : host02 = host01 := by
    simp only [↓reduceIte] at hif
    obtain ⟨⟨h_, _, _⟩, hif2, hret⟩ := Library.bind_ok_inv hif
    have hh0 : host02 = h_ := (Prod.mk.inj (Result.ok_injective hret)).1.symm
    simp only [orderWitnessCidr4, show (24#u8 < 31#u8) by decide, ↓reduceIte] at hif2
    obtain ⟨_, _, hif2⟩ := Library.bind_ok_inv hif2
    obtain ⟨⟨_, _⟩, _, hif2⟩ := Library.bind_ok_inv hif2
    have hh1 : h_ = host01 := (Prod.mk.inj (Result.ok_injective hif2)).1.symm
    exact hh0.trans hh1
  subst hhost02
  obtain ⟨_, _, hLoop1c⟩ := Library.bind_ok_inv hLoop1b
  obtain ⟨i1, hi1, hLoop1d⟩ := Library.bind_ok_inv hLoop1c
  have hi1_eq : i1 = 1#usize := Result.ok_injective (hi1.symm.trans orderWitness_add01)
  subst hi1_eq
  rw [Stack.configure_loop1] at hLoop1d
  simp only [show ¬ (1#usize < 1#usize) by decide, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hLoop1d
  obtain ⟨rfl, -, -, -⟩ := hLoop1d
  have hrk := install_routes_keeps hRoutes
  have hcfk : ip1.host.v4 = host2.v4 ∧ ip1.host.v4_len = host2.v4_len := by
    unfold Ip.configured at hConfigured
    obtain ⟨⟨_, _⟩, _, hConfigured⟩ := Library.bind_ok_inv hConfigured; obtain ⟨_, _, hConfigured⟩ := Library.bind_ok_inv hConfigured
    obtain ⟨⟨_, _⟩, _, hConfigured⟩ := Library.bind_ok_inv hConfigured; obtain ⟨_, _, hConfigured⟩ := Library.bind_ok_inv hConfigured
    obtain ⟨⟨_, _⟩, _, hConfigured⟩ := Library.bind_ok_inv hConfigured
    have := Result.ok_injective hConfigured; subst this; exact ⟨rfl, rfl⟩
  have hc6k := ip_configure6_keeps hConfigure6
  unfold liveAddrs4
  rw [hIpEq, hc6k.2.1, hc6k.2.2.1, hcfk.1, hcfk.2, hrk.2.2.1, hrk.2.2.2.1]
  exact hLive01

/-- **Real accepted-configuration witness in both route orders:**
starting from any `IpNativeEvolvedAt` stack with capacity for at least 1 IPv4
address and 2 IPv4 static routes and `before.ip.host.now.val < exp.val`,
`Stack.configure` accepts BOTH `[rowBcast, rowUnicast]` and
`[rowUnicast, rowBcast]`, preserves the exact route order and the clock, and
advances `IpNativeEvolvedAt`; with no Redirect before there is none after, and no cached route,
and refutes `Routes4NoBcastTie` on BOTH accepted tables. -/
theorem orderWitness_configure_both_orders_accepted
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {before outA outB : Stack R MB} {appliedA appliedB : Bool}
    {addrs6 : Array Cidr6 8#usize} {exp : U64}
    {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 before.ip l h st)
    (hlimA4 : 1 ≤ before.ip.host.address_limits.1.val)
    (hlimR4 : 2 ≤ before.ip.host.route_limits.1.val)
    (hnow : before.ip.host.now.val < exp.val)
    (hcfgA : Stack.configure before orderWitnessAddrs4 1#usize addrs6 0#usize
      (orderWitnessRoutingBcastFirst exp) = ok (appliedA, outA))
    (hcfgB : Stack.configure before orderWitnessAddrs4 1#usize addrs6 0#usize
      (orderWitnessRoutingUnicastFirst exp) = ok (appliedB, outB)) :
    appliedA = true ∧ appliedB = true ∧
    liveAddrs4 outA.ip = [orderWitnessCidr4] ∧
    liveAddrs4 outB.ip = [orderWitnessCidr4] ∧
    liveRoutes4 outA.ip = [orderWitnessRowBcast exp, orderWitnessRowUnicast exp] ∧
    liveRoutes4 outB.ip = [orderWitnessRowUnicast exp, orderWitnessRowBcast exp] ∧
    outA.ip.host.now = before.ip.host.now ∧
    outB.ip.host.now = before.ip.host.now ∧
    (before.ip.host.redirect4_set = false → outA.ip.host.redirect4_set = false) ∧
    (before.ip.host.redirect4_set = false → outB.ip.host.redirect4_set = false) ∧
    ¬ Routes4NoBcastTie (liveAddrs4 outA.ip) (liveRoutes4 outA.ip) ∧
    ¬ Routes4NoBcastTie (liveAddrs4 outB.ip) (liveRoutes4 outB.ip) ∧
    (∃ stA evA,
      (before.ip.host.redirect4_set = false → stA.q.paths.routes = []) ∧
      IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor
        { c with gateway4 := 0#u32, gateway6 := IpLayerSix.gatewayOf outA.ip.host.six }
        [orderWitnessCidr4] [] [orderWitnessRowBcast exp, orderWitnessRowUnicast exp]
        (liveRoutes6 outA.ip) outA.ip (l ++ [evA]) h stA) ∧
    (∃ stB evB,
      (before.ip.host.redirect4_set = false → stB.q.paths.routes = []) ∧
      IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor
        { c with gateway4 := 0#u32, gateway6 := IpLayerSix.gatewayOf outB.ip.host.six }
        [orderWitnessCidr4] [] [orderWitnessRowUnicast exp, orderWitnessRowBcast exp]
        (liveRoutes6 outB.ip) outB.ip (l ++ [evB]) h stB) := by
  have ha : appliedA = true := orderWitness_stack_configure_accepts hcfgA
  have hb : appliedB = true := orderWitness_stack_configure_accepts hcfgB
  subst ha; subst hb
  have bounds := atSt.inv.nativeBounds
  obtain ⟨postA, atA⟩ := atSt.commit_step hcfgA
  obtain ⟨postB, atB⟩ := atSt.commit_step hcfgB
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
  obtain ⟨hNotTieA, hNotTieB⟩ := orderWitness_not_noBcastTie_both_orders exp before.ip.host.now.val hnow
  have gatewayA : liveGateway4 outA.ip = 0#u32 := postA.gateway4Eq
  have gatewayB : liveGateway4 outB.ip = 0#u32 := postB.gateway4Eq
  simp only [commitOf, gatewayA, postA.gateway6Eq, hA4A, hR4A, orderWitness_no_addrs6 postA] at atA
  simp only [commitOf, gatewayB, postB.gateway6Eq, hA4B, hR4B, orderWitness_no_addrs6 postB] at atB
  refine ⟨rfl, rfl, hA4A, hA4B, hR4A, hR4B,
    postA.aux.stable.2.2.2.2.1, postB.aux.stable.2.2.2.2.1,
    orderWitness_redirect postA, orderWitness_redirect postB,
    by rw [hA4A, hR4A]; exact hNotTieA, by rw [hA4B, hR4B]; exact hNotTieB,
    ⟨_, _, fun off => by simp [IpCommit.state, IpCommit.redirect, redirOf, off, redirectRoutes], atA⟩,
    ⟨_, _, fun off => by simp [IpCommit.state, IpCommit.redirect, redirOf, off, redirectRoutes], atB⟩⟩

/-- **Order A (`[rowBcast, rowUnicast]`) native effects:**
proves earliest-index lookup selects `10.0.0.255` at index `0`, native
`next_hop4_for_at` refuses it with `ok none` (matching `¬ ∃ hop, OrderedFirstHopWithStatic`
while unordered `FirstHopWithStatic` still admits row `1`!), `Host.header_for`
returns `ok (.Never .NoRoute)` with full operative `IpNativeHeaderClause` (ZERO
`Routes4NoBcastTie`), and `v4.send` (ICMPv4 Time Exceeded) queues zero owed frames
explicitly by `.hopRefused` (distinct from oversize silence and ring full). -/
theorem orderWitness_bcast_first_native_effects
    {c₀ c : Config} {e4₀ : List Cidr4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    {exp : U64} (hnow : s.host.now.val < exp.val)
    (hredir : s.host.redirect4_set = false) (hpaths : st.q.paths.routes = [])
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c [orderWitnessCidr4] []
      [orderWitnessRowBcast exp, orderWitnessRowUnicast exp] r6 s l h st) :
    let r4 := [orderWitnessRowBcast exp, orderWitnessRowUnicast exp]
    let k : PathKey := ⟨false, natBytes 4 orderWitnessSrc4.val, natBytes 4 orderWitnessDst4.val, 0⟩
    OrderedRoute4Winner r4 orderWitnessDst4.bv s.host.now.val 0 (orderWitnessRowBcast exp) ∧
    routes.lookup4 s.host.routes4.to_slice s.host.routes4_len orderWitnessDst4 s.host.now =
      ok (some orderWitnessBcastRouter) ∧
    Host.next_hop4_for_at (ipMem R MB) s.host orderWitnessSrc4 orderWitnessDst4 0#u8 s.host.now = ok none ∧
    (¬ ∃ hop, OrderedFirstHopWithStatic (hostOf c [orderWitnessCidr4] [] st.groups4 st.groups6) r4 r6 st.q.paths s.host.now.val k hop) ∧
    (∃ hop, FirstHopWithStatic (hostOf c [orderWitnessCidr4] [] st.groups4 st.groups6) r4 r6 st.q.paths s.host.now.val k hop) ∧
    (∀ (rq : IpSend U32 Unit),
      rq.source = .V4 (core.num.U32.to_be_bytes orderWitnessSrc4) →
      rq.destination = .V4 (core.num.U32.to_be_bytes orderWitnessDst4) →
      rq.tos = 0#u8 → (rq.hop_limit.getD c.hop_limit).val ≠ 0 →
      Host.header_for (ipMem R MB) s.host rq = ok (.Never .NoRoute) ∧
      IpNativeHeaderClause c₀ e4₀ g4 g6 six₀ ctor s l h rq) ∧
    (∀ (data : Slice U8),
      (wire data.val).length ≥ 20 ∧ v4Version (wire data.val) = 4 ∧
        v4Ihl (wire data.val) ≥ 5 ∧ (wire data.val).length ≥ v4HeaderLen (wire data.val) →
      28 + data.length ≤ c.mtu.val →
      s.host.icmp.len.val < s.host.icmp.count.val →
      ∃ h', v4.send (ipMem R MB) s.host (orderWitnessSrc4, orderWitnessDst4) (.V4TimeExceeded 1#u8) data = ok h' ∧
        h'.icmp.len = s.host.icmp.len ∧
        OrderedTimeExceededOutcome c [orderWitnessCidr4] [] r4 r6 st.groups4 st.groups6 s st.q
          orderWitnessSrc4 orderWitnessDst4 data h' []) := by
  let r4 := [orderWitnessRowBcast exp, orderWitnessRowUnicast exp]
  let k : PathKey := ⟨false, natBytes 4 orderWitnessSrc4.val, natBytes 4 orderWitnessDst4.val, 0⟩
  have hWin : OrderedRoute4Winner r4 orderWitnessDst4.bv s.host.now.val 0 (orderWitnessRowBcast exp) := by
    refine ⟨by simp [r4], rfl, orderWitness_rowBcast_matches exp s.host.now.val hnow, ?_, ?_⟩
    · intro j hj _
      match j with
      | 0 => simp [r4, orderWitnessRowBcast]
      | 1 => simp [r4, orderWitnessRowBcast, orderWitnessRowUnicast]
      | n + 2 => simp [r4] at hj
    · intro j hj; omega
  have hOrd : OrderedRoute4Match r4 orderWitnessDst4.bv s.host.now.val (some orderWitnessBcastRouter) :=
    ⟨0, orderWitnessRowBcast exp, hWin, rfl⟩
  obtain ⟨sel, tableRun, hOrd', nhRun⟩ :=
    ipNative_next_hop4_at_ordered_lookup atSt.inv orderWitnessSrc4 orderWitnessDst4 0#u8 s.host.now
  have hsel : sel = some orderWitnessBcastRouter := hOrd'.unique hOrd
  subst hsel
  have hredNone : redirOf s.host = none := by simp [redirOf, hredir]
  have hHopNone : hop4WithStatic c [orderWitnessCidr4] (redirOf s.host) (some orderWitnessBcastRouter)
      orderWitnessSrc4 orderWitnessDst4 0#u8 = none := by
    unfold hop4WithStatic
    simp only [orderWitness_not_direct c, Bool.false_eq_true, ↓reduceIte, hredNone]
    change gatewayHop4 [orderWitnessCidr4] orderWitnessBcastRouter = none
    simp [gatewayHop4, orderWitness_bcast_true]
  rw [hHopNone] at nhRun
  have hNoStale : NoStaleRoute4 (redirOf s.host) st.q.paths := noStaleRoute4_nil _ _ hpaths
  have hRedirUsable : RedirUnicast [orderWitnessCidr4] (redirOf s.host) := fun _ _ _ _ hr => by
    rw [hredNone] at hr; cases hr
  have hNoOrd : ¬ ∃ hop, OrderedFirstHopWithStatic (hostOf c [orderWitnessCidr4] [] st.groups4 st.groups6) r4 r6 st.q.paths s.host.now.val k hop :=
    not_orderedFirstHopWithStatic_of_orderedHop4_none atSt.inv.paths hRedirUsable (Or.inr hNoStale) hOrd hHopNone
  have hYesUnord : ∃ hop, FirstHopWithStatic (hostOf c [orderWitnessCidr4] [] st.groups4 st.groups6) r4 r6 st.q.paths s.host.now.val k hop := by
    refine ⟨natBytes 4 orderWitnessUnicastRouter.val, .static4 orderWitnessUnicastRouter.bv rfl ?_ ?_ ?_ ?_⟩
    · simp only [direct, Bool.false_eq_true, ↓reduceIte]; rw [direct4_indep]; exact orderWitness_not_direct c
    · intro e he; unfold HostPaths.route at he; rw [hpaths] at he; simp at he
    · rw [addr4_natBytes]
      refine ⟨toSpecRoute4 (orderWitnessRowUnicast exp), by simp [r4],
        orderWitness_rowUnicast_matches exp s.host.now.val hnow, rfl, ?_⟩
      intro r' hr' _
      simp only [r4, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl <;>
        simp [toSpecRoute4, orderWitnessRowBcast, orderWitnessRowUnicast]
    · exact legal_of_not_bcastHop4 c [orderWitnessCidr4] [] st.groups4 st.groups6 k rfl orderWitnessUnicastRouter orderWitness_unicast_false
  refine ⟨hWin, tableRun, nhRun, hNoOrd, hYesUnord, ?_, ?_⟩
  · intro rq hsrc hdst htos httl
    have hfb_src := u32_from_to_be_bytes orderWitnessSrc4
    have hfb_dst := u32_from_to_be_bytes orderWitnessDst4
    have hcached : IpEffect.cachedHop4 s.host.last4 orderWitnessDst4 = none := by
      simp [IpEffect.cachedHop4, atSt.inv.routeCache.last4_empty]
    have hhdr4 : fictionet_layer_ip.Host.header4 (ipMem R MB) s.host rq orderWitnessSrc4 orderWitnessDst4 none = ok (.Never .NoRoute) := by
      obtain ⟨entries, pmtuView, _, _, _⟩ := atSt.inv.pmtu4
      obtain ⟨most, hmost, _⟩ := IpLayerPmtu.payload_max4_native (ipMem R MB) s.host entries pmtuView orderWitnessDst4
      unfold fictionet_layer_ip.Host.header4; rw [hmost, bind_ok]; unfold header_to; simp [bind_ok]
    have hhdr : Host.header_for (ipMem R MB) s.host rq = ok (.Never .NoRoute) := by
      apply (IpEffect.header_for_effect (ipMem R MB) s.host rq (.Never .NoRoute)).mpr
      have httl_ne : IpEffect.ttl4 s.host rq ≠ 0#u8 := by
        unfold IpEffect.ttl4; rw [atSt.inv.cfgEq]; intro hz; exact httl (congrArg UScalar.val hz)
      exact .held hdst hsrc httl_ne (by rw [hfb_src]; exact orderWitness_src_shift) (by decide)
        (by rw [hfb_src]; exact orderWitness_holds_src atSt.inv)
        (.routed (by rw [hfb_dst]; exact orderWitness_dst_shift) (by decide) (by decide)
          (.lookup (Or.inr (by rw [hfb_dst]; exact hcached)) (by rw [hfb_src, hfb_dst, htos]; exact nhRun))
          .none (by rw [hfb_src, hfb_dst]; exact hhdr4))
    obtain ⟨_, _, _, hclause⟩ := ipNativeEvolvedAt_header_noRoute_v4_ordered atSt (Or.inr hNoStale) hdst hhdr
    exact ⟨hhdr, hclause⟩
  · intro data hq hfit hroom
    have hmtu_le := (nativeConfigOk_mtu4_ge_68 atSt.inv.cfgOk).2
    have h4g : 4294967295 ≤ Usize.max := by scalar_tac
    obtain ⟨h', owe, hrun, _, hout⟩ :=
      native_v4_send_time_exceeded_ordered_outcome atSt.inv orderWitnessSrc4 orderWitnessDst4 data hq (by omega)
    cases hout with
    | nativeSilence _ _ hbig => omega
    | ringFull _ _ hfull => omega
    | hopRefused howe hsame sel' tbl' ord' noH noFH =>
      subst howe
      exact ⟨h', hrun, hsame, .hopRefused rfl hsame sel' tbl' ord' noH noFH⟩
    | queued sel' nh _ _ _ _ tbl' ord' hopEq _ _ _ _ _ _ _ _ _ =>
      have : sel' = some orderWitnessBcastRouter := ord'.unique hOrd
      subst this; rw [hHopNone] at hopEq; cases hopEq

/-- **Order B (`[rowUnicast, rowBcast]`) native effects:**
proves earliest-index lookup selects `10.0.0.2` at index `0`, native
`next_hop4_for_at` returns `ok (some 10.0.0.2)` (satisfying `OrderedFirstHopWithStatic`),
`Host.header_for` returns `ok (.Now hd)` with `hd.requested.next_hop = .V4 (bytes 10.0.0.2)`
and `(ipLayer R MB).wrap` emits the exact packet preserving payload bytes, and
`v4.send` (ICMPv4 Time Exceeded) queues exactly 1 owed frame with next-hop `10.0.0.2`,
exact wire length `28 + data.length`, `Carries4`, `Icmp4Encodes`, and `OrderedFirstHopWithStatic`. -/
theorem orderWitness_unicast_first_native_effects
    {c₀ c : Config} {e4₀ : List Cidr4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    {exp : U64} (hnow : s.host.now.val < exp.val)
    (hredir : s.host.redirect4_set = false) (hpaths : st.q.paths.routes = [])
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c [orderWitnessCidr4] []
      [orderWitnessRowUnicast exp, orderWitnessRowBcast exp] r6 s l h st) :
    let r4 := [orderWitnessRowUnicast exp, orderWitnessRowBcast exp]
    let k : PathKey := ⟨false, natBytes 4 orderWitnessSrc4.val, natBytes 4 orderWitnessDst4.val, 0⟩
    OrderedRoute4Winner r4 orderWitnessDst4.bv s.host.now.val 0 (orderWitnessRowUnicast exp) ∧
    routes.lookup4 s.host.routes4.to_slice s.host.routes4_len orderWitnessDst4 s.host.now =
      ok (some orderWitnessUnicastRouter) ∧
    Host.next_hop4_for_at (ipMem R MB) s.host orderWitnessSrc4 orderWitnessDst4 0#u8 s.host.now =
      ok (some orderWitnessUnicastRouter) ∧
    OrderedFirstHopWithStatic (hostOf c [orderWitnessCidr4] [] st.groups4 st.groups6) r4 r6 st.q.paths s.host.now.val
      k (natBytes 4 orderWitnessUnicastRouter.val) ∧
    (∀ (rq : IpSend U32 Unit) (most : U32) (now : U64) (out : Slice U8),
      rq.source = .V4 (core.num.U32.to_be_bytes orderWitnessSrc4) →
      rq.destination = .V4 (core.num.U32.to_be_bytes orderWitnessDst4) →
      rq.tos = 0#u8 → (rq.hop_limit.getD c.hop_limit).val ≠ 0 →
      IpEffect.Ready4 (ipMem R MB) s.host rq orderWitnessSrc4 orderWitnessDst4 →
      Host.payload_max4 (ipMem R MB) s.host orderWitnessDst4 = ok most →
      rq.payload.val ≤ most.val → out.length = 20 + rq.payload.val →
      (∃ hd, Host.header_for (ipMem R MB) s.host rq = ok (.Now hd) ∧
        hd.len = 20#usize ∧
        hd.requested.next_hop = .V4 (core.num.U32.to_be_bytes orderWitnessUnicastRouter)) ∧
      (∃ (s' : StackDriven.IpState R MB) (out' : Slice U8) (dg : Ipv4Datagram),
        (ipLayer R MB).wrap s now rq out = ok (s', out') ∧
        out'.length = out.length ∧ out'.val.drop 20 = out.val.drop 20 ∧
        s'.host.now.val = max (callTime now) s.host.now.val ∧
        StaticRouteSendReplay
          (hostConfigWithStatic (hostOf c [orderWitnessCidr4] [] st.groups4 st.groups6) (some orderWitnessUnicastRouter) none)
          st.q none false
          (.send4 s'.host.now.val 0 (sendOf rq (wire (out.val.drop 20)))
            (.sent (natBytes 4 orderWitnessUnicastRouter.val) [dg])
            [⟨addrOf (.V4 (core.num.U32.to_be_bytes orderWitnessUnicastRouter)), wire out'.val, rq.tos.val⟩] .sent)
          { st.q with sent4 := st.q.sent4 ++ [(s'.host.now.val, dg)] })) ∧
    (∀ (data : Slice U8),
      (wire data.val).length ≥ 20 ∧ v4Version (wire data.val) = 4 ∧
        v4Ihl (wire data.val) ≥ 5 ∧ (wire data.val).length ≥ v4HeaderLen (wire data.val) →
      28 + data.length ≤ c.mtu.val →
      s.host.icmp.len.val < s.host.icmp.count.val →
      ∃ h' f dg,
        v4.send (ipMem R MB) s.host (orderWitnessSrc4, orderWitnessDst4) (.V4TimeExceeded 1#u8) data = ok h' ∧
        h'.icmp.len.val = s.host.icmp.len.val + 1 ∧
        f.nextHop = natBytes 4 orderWitnessUnicastRouter.val ∧
        f.bytes.length = 28 + data.length ∧ f.tos = 0 ∧
        Carries4 dg f ∧ Ipv4Whole dg ∧
        dg.header.src = orderWitnessSrc4.bv ∧ dg.header.dst = orderWitnessDst4.bv ∧
        Icmp4Encodes (.timeExceeded 1 (wire data.val)) dg.payload ∧
        OrderedFirstHopWithStatic (hostOf c [orderWitnessCidr4] [] st.groups4 st.groups6) r4 r6 st.q.paths s.host.now.val
          k (natBytes 4 orderWitnessUnicastRouter.val)) := by
  let r4 := [orderWitnessRowUnicast exp, orderWitnessRowBcast exp]
  let k : PathKey := ⟨false, natBytes 4 orderWitnessSrc4.val, natBytes 4 orderWitnessDst4.val, 0⟩
  have hWin : OrderedRoute4Winner r4 orderWitnessDst4.bv s.host.now.val 0 (orderWitnessRowUnicast exp) := by
    refine ⟨by simp [r4], rfl, orderWitness_rowUnicast_matches exp s.host.now.val hnow, ?_, ?_⟩
    · intro j hj _
      match j with
      | 0 => simp [r4, orderWitnessRowUnicast]
      | 1 => simp [r4, orderWitnessRowUnicast, orderWitnessRowBcast]
      | n + 2 => simp [r4] at hj
    · intro j hj; omega
  have hOrd : OrderedRoute4Match r4 orderWitnessDst4.bv s.host.now.val (some orderWitnessUnicastRouter) :=
    ⟨0, orderWitnessRowUnicast exp, hWin, rfl⟩
  obtain ⟨sel, tableRun, hOrd', nhRun⟩ :=
    ipNative_next_hop4_at_ordered_lookup atSt.inv orderWitnessSrc4 orderWitnessDst4 0#u8 s.host.now
  have hsel : sel = some orderWitnessUnicastRouter := hOrd'.unique hOrd
  subst hsel
  have hredNone : redirOf s.host = none := by simp [redirOf, hredir]
  have hHopSome : hop4WithStatic c [orderWitnessCidr4] (redirOf s.host) (some orderWitnessUnicastRouter)
      orderWitnessSrc4 orderWitnessDst4 0#u8 = some orderWitnessUnicastRouter := by
    unfold hop4WithStatic
    simp only [orderWitness_not_direct c, Bool.false_eq_true, ↓reduceIte, hredNone]
    change gatewayHop4 [orderWitnessCidr4] orderWitnessUnicastRouter = some orderWitnessUnicastRouter
    simp [gatewayHop4, orderWitness_unicast_false]
  rw [hHopSome] at nhRun
  have hNoStale : NoStaleRoute4 (redirOf s.host) st.q.paths := noStaleRoute4_nil _ _ hpaths
  have hRedirUsable : RedirUnicast [orderWitnessCidr4] (redirOf s.host) := fun _ _ _ _ hr => by
    rw [hredNone] at hr; cases hr
  have hOrdFH : OrderedFirstHopWithStatic (hostOf c [orderWitnessCidr4] [] st.groups4 st.groups6) r4 r6 st.q.paths
      s.host.now.val k (natBytes 4 orderWitnessUnicastRouter.val) :=
    orderedFirstHopWithStatic_of_orderedHop4_some atSt.inv.paths hRedirUsable (Or.inr hNoStale) hOrd hHopSome
  refine ⟨hWin, tableRun, nhRun, hOrdFH, ?_, ?_⟩
  · intro rq most now out hsrc hdst htos httl hready hmost hfits houtSz
    have hfb_src := u32_from_to_be_bytes orderWitnessSrc4
    have hfb_dst := u32_from_to_be_bytes orderWitnessDst4
    have hcached : IpEffect.cachedHop4 s.host.last4 orderWitnessDst4 = none := by
      simp [IpEffect.cachedHop4, atSt.inv.routeCache.last4_empty]
    constructor
    · have httl_ne : IpEffect.ttl4 s.host rq ≠ 0#u8 := by
        unfold IpEffect.ttl4; rw [atSt.inv.cfgEq]; intro hz; exact httl (congrArg UScalar.val hz)
      obtain ⟨entries, pmtuView, _, _, _⟩ := atSt.inv.pmtu4
      obtain ⟨most', hmost', hmostVal⟩ := IpLayerPmtu.payload_max4_native (ipMem R MB) s.host entries pmtuView orderWitnessDst4
      have hmeq : most = most' := Result.ok_injective (hmost.symm.trans hmost')
      have hmtu_le := (nativeConfigOk_mtu4_ge_68 atSt.inv.cfgOk).2
      have hmost_le : most.val ≤ 65535 := by
        rw [hmeq, hmostVal, atSt.inv.pmax.payload4]; split <;> omega
      have hadd_ok : 20 + rq.payload.val ≤ U32.max := by
        have : (65555 : Nat) ≤ U32.max := by simp [U32.max, U32.numBits]
        omega
      obtain ⟨bytesU, hbytes_op, _⟩ := ok_of_spec (U32.add_spec (x := 20#u32) (y := rq.payload) hadd_ok)
      have hlen20 : fictionet_interface_datagrams.length 20#usize = ok 20#u32 := by
        obtain ⟨l20, hl20, hl20v⟩ := IpLayerDatagramLength.length_val 20#usize
        have : l20 = 20#u32 := UScalar.eq_of_val_eq (by simpa using hl20v)
        rw [hl20, this]
      have hhdr_to : header_to rq v4.HEADER most (some (.V4 (core.num.U32.to_be_bytes orderWitnessUnicastRouter))) =
          ok (.Now { len := 20#usize,
                     requested := { next_hop := .V4 (core.num.U32.to_be_bytes orderWitnessUnicastRouter),
                                    bytes := bytesU, tos := rq.tos },
                     least := 0#usize }) := by
        unfold header_to v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN
        have hngt : ¬ (rq.payload > most) := by show ¬ (rq.payload.val > most.val); omega
        simp only [hngt, ↓reduceIte, hlen20, bind_ok, hbytes_op]
      have hhdr4 := IpEffect.header4_now (ipMem R MB) hmost hhdr_to hready
      refine ⟨{ len := 20#usize,
                requested := { next_hop := .V4 (core.num.U32.to_be_bytes orderWitnessUnicastRouter),
                               bytes := bytesU, tos := rq.tos },
                least := 0#usize }, ?_, rfl, rfl⟩
      apply (IpEffect.header_for_effect (ipMem R MB) s.host rq _).mpr
      exact .held hdst hsrc httl_ne (by rw [hfb_src]; exact orderWitness_src_shift) (by decide)
        (by rw [hfb_src]; exact orderWitness_holds_src atSt.inv)
        (.routed (by rw [hfb_dst]; exact orderWitness_dst_shift) (by decide) (by decide)
          (.lookup (Or.inr (by rw [hfb_dst]; exact hcached)) (by rw [hfb_src, hfb_dst, htos]; exact nhRun))
          (.some (addrOf_v4 orderWitnessUnicastRouter).1)
          (by rw [hfb_src, hfb_dst]; exact hhdr4))
    · obtain ⟨s', out', dg, hwrap, hlen, hdrop, hclk, _, _, _, _, hrep⟩ :=
        ipNative_route4_wrap_replay atSt.inv atSt.aged hsrc hdst httl
          (by rw [hfb_src]; decide) (by rw [hfb_src]; decide)
          (by rw [hfb_dst]; decide) (by rw [hfb_dst]; decide)
          (by rw [hfb_src, hfb_dst]; exact hready)
          (by rw [hfb_dst]; exact tableRun)
          (by rw [hfb_src, hfb_dst, htos]; exact nhRun)
          (by rw [hfb_dst]; exact hmost) hfits now out houtSz
      rcases hrep with ⟨_, hpEq, hsr⟩ | ⟨_, _, _, _, hred', _⟩
      · dsimp only at hpEq hsr
        rw [hpEq] at hsr
        rw [hredNone] at hsr
        exact ⟨s', out', dg, hwrap, hlen, hdrop, hclk, hsr⟩
      · rw [hredNone] at hred'; cases hred'
  · intro data hq hfit hroom
    have hmtu_le := (nativeConfigOk_mtu4_ge_68 atSt.inv.cfgOk).2
    have h4g : 4294967295 ≤ Usize.max := by scalar_tac
    obtain ⟨h', owe, hrun, _, hout⟩ :=
      native_v4_send_time_exceeded_ordered_outcome atSt.inv orderWitnessSrc4 orderWitnessDst4 data hq (by omega)
    cases hout with
    | nativeSilence _ _ hbig => omega
    | ringFull _ _ hfull => omega
    | hopRefused _ _ sel' _ ord' noH _ =>
      have : sel' = some orderWitnessUnicastRouter := ord'.unique hOrd
      subst this; rw [hHopSome] at noH; cases noH
    | queued sel' nh f dg _ hinc _ ord' hopEq _ hfnh hflen hftos hcar hwh hsrc hdst henc =>
      have : sel' = some orderWitnessUnicastRouter := ord'.unique hOrd
      subst this; rw [hHopSome, Option.some.injEq] at hopEq; subst hopEq
      exact ⟨h', f, dg, hrun, hinc, hfnh, hflen, hftos, hcar, hwh, hsrc, hdst, henc, hOrdFH⟩

end OrderedIpv4RouteWitness

#print axioms orderWitness_not_noBcastTie_both_orders
#print axioms orderWitness_addrs_valid_true
#print axioms orderWitness_stack_configure_accepts
#print axioms orderWitness_configure_both_orders_accepted
#print axioms orderWitness_bcast_first_native_effects
#print axioms orderWitness_unicast_first_native_effects

end StackGlue.Poll
