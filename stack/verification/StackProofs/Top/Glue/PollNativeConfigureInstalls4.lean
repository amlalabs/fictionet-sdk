import StackProofs.Top.Glue.PollConfigureAsked4
import StackProofs.Effect.Stack.ConfigureLoops
import IpLayer.Top.HostAddresses
import StackProofs.Effect.ArrayPrefix
import StackProofs.Top.Glue.PollEntryIpConfigNative
import StackProofs.Top.Glue.PollEntryRoutesFactor
import StackProofs.Top.Glue.PollNativeRetainedConfigureReadback
import StackProofs.Top.Glue.PollNativeConfigureGateway

/-! # The IPv4 addresses an accepted configuration installs

IP takes the first requested IPv4 addresses it has room for, at most four, and the broadcasts for Link are those
of the networks IP took. The proof reads the named stages of the native call. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip IpLayerHost

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- How many IPv4 addresses IP has room for. -/
def room4 (ip : StackDriven.IpState R MB) : Nat := min 4 ip.host.address_limits.1.val

/-- `add4` refuses when IP is full. -/
private theorem add4_full {ip : StackDriven.IpState R MB} {cidr : Cidr4} {added host'}
    (full : room4 ip ≤ ip.host.v4_len.val)
    (run : Host.add4 (StackEffect.Tx.ipMem R MB) ip.host cidr = ok (added, host')) : added = false := by
  unfold Host.add4 at run
  obtain ⟨⟨places, back⟩, borrowed, run⟩ := Library.bind_ok_inv run
  have size : places.length = 4 := by
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_inj borrowed)
    simp [Slice.length]
  simp only [uncurry_apply_pair] at run
  have refused : (decide (ip.host.v4_len ≥ Slice.len places) ||
      decide (ip.host.v4_len ≥ ip.host.address_limits.1)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    unfold room4 at full
    by_cases less : 4 ≤ ip.host.address_limits.1.val
    · left
      change (Slice.len places).val ≤ ip.host.v4_len.val
      rw [Slice.len_val, size]; omega
    · right
      change ip.host.address_limits.1.val ≤ ip.host.v4_len.val
      omega
  have run := (ite_eq_left refused).symm.trans run
  exact (Library.ok_pair_inj run).1.symm

private theorem good_front {l : List Cidr4} (good : ∀ e ∈ l, Addr4Ok l e) (n : Nat) :
    ∀ e ∈ l.take n, Addr4Ok (l.take n) e := fun e h =>
  let g := good e (List.mem_of_mem_take h)
  { g with not_directed := fun f hf => g.not_directed f (List.mem_of_mem_take hf) }

/-- The broadcast addresses of the networks in `rows`, in order. A prefix of 31 or 32 has none (RFC 3021). -/
def directedOf (rows : List Cidr4) : List (BitVec 32) :=
  (rows.filter (·.prefix.val < 31)).map directed

/-- The broadcasts noted are those of the addresses IP took. -/
private theorem round_notes {rows rows1 : Array U32 4#usize} {count count1 : Usize} {cidr : Cidr4} {added : Bool}
    {held : List Cidr4} (room : added = true → held.length < 4)
    (noted : (rows.val.take count.val).map (·.bv) = directedOf held)
    (run : StackEffect.noteBroadcast cidr added rows count = ok (rows1, count1)) :
    (rows1.val.take count1.val).map (·.bv) = directedOf (if added then held ++ [cidr] else held) := by
  cases added with
  | false =>
    rw [StackEffect.noteBroadcast, ite_eq_right (by simp)] at run
    cases Library.ok_inj run
    exact noted
  | true =>
    by_cases wide : cidr.prefix.val < 31
    · have four : rows.val.length = 4 := rows.property
      have few : count.val < 4 := by
        have sizes := congrArg List.length noted
        have most := List.length_filter_le (fun c : Cidr4 => decide (c.prefix.val < 31)) held
        rw [directedOf, List.length_map, List.length_map, List.length_take, four] at sizes
        have := room rfl
        omega
      rw [StackEffect.noteBroadcast, ite_eq_left ⟨rfl, wide, few⟩] at run
      obtain ⟨m, mask, value⟩ := Library.ok_of_spec (mask4_spec cidr.prefix)
      rw [mask, Std.bind_ok] at run
      obtain ⟨_, write, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, step, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      obtain ⟨_, again, wrote⟩ := Library.ok_of_spec (Array.update_spec rows count (cidr.address ||| ~~~m) (by simpa using few))
      obtain rfl := Library.ok_inj (write.symm.trans again)
      rw [ite_eq_left rfl, Library.add_val step, wrote, directedOf, List.filter_append, List.map_append, ← directedOf, ← noted]
      have joined : (cidr.address ||| ~~~m).bv = directed cidr := by
        change m.bv = RfcFormIpReading.ipMask4 cidr.prefix.val at value
        change cidr.address.bv ||| ~~~m.bv = RfcFormIpReading.ipDirected _ _
        rw [RfcFormIpReading.ipDirected, ← value]
        ext i
        simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not]
        cases cidr.address.bv[i] <;> cases m.bv[i] <;> rfl
      simp [wide, List.take_add_one, List.take_set_of_le, four, few, joined]
    · rw [StackEffect.noteBroadcast, ite_eq_right fun all => wide all.2.1] at run
      cases Library.ok_inj run
      simpa [directedOf, wide] using noted

private theorem configure_loop1_installs {addrs4 : Array Cidr4 8#usize} {len4 kept i cnt cnt' : Usize} {floor : Nat}
    (fits : len4.val ≤ 8) (good : ∀ e ∈ addrs4.val.take len4.val, Addr4Ok (addrs4.val.take len4.val) e)
    {ip : StackDriven.IpState R MB} {host host' : StackHost R MB} {link link' : StackDriven.LinkState}
    {bcasts bcasts' : Array U32 4#usize} (same : ip.host = host) (bounds : IpLiveBounds ip floor)
    (live : liveAddrs4 ip = (addrs4.val.take len4.val).take (min i.val (room4 ip)))
    (noted : (bcasts.val.take cnt.val).map (·.bv) = directedOf (liveAddrs4 ip))
    (run : Stack.configure_loop1 addrs4 len4 host link kept bcasts cnt i = ok (host', link', bcasts', cnt')) :
    liveAddrs4 { ip with host := host' } = (addrs4.val.take len4.val).take (room4 ip) ∧
      (bcasts'.val.take cnt'.val).map (·.bv) = directedOf ((addrs4.val.take len4.val).take (room4 ip)) := by
  have whole : (addrs4.val.take len4.val).length = len4.val := by
    rw [List.length_take, show addrs4.val.length = 8 from addrs4.property]; omega
  replace run := StackEffect.configure_loop1_rounds.mp run
  induction run generalizing ip with
  | done last =>
    subst same
    change liveAddrs4 ip = _ ∧ _
    have past := Nat.le_of_not_lt last
    rw [noted, live]
    refine (fun same => ⟨same, congrArg directedOf same⟩) ?_
    by_cases more : len4.val ≤ room4 ip
    · exact (List.take_of_length_le (by omega)).trans (List.take_of_length_le (by omega)).symm
    · rw [Nat.min_eq_right (by omega)]
  | @round _ _ _ _ _ _ _ _ _ _ _ _ _ _ i next c host1 inRange read add note _ _ _ step _ ih =>
    subst same
    have lt : i.val < len4.val := inRange
    have nextVal : next.val = i.val + 1 := Library.add_val step
    have held : ip.host.v4_len.val = (liveAddrs4 ip).length := by
      have : ip.host.v4.val.length = 4 := ip.host.v4.property
      have := bounds.v4Len
      unfold liveAddrs4; rw [List.length_take]; omega
    have front : (addrs4.val.take len4.val).take (i.val + 1) = (addrs4.val.take len4.val).take i.val ++ [c] := by
      rw [List.take_add_one, List.getElem?_take_of_lt lt, index_usize_read read]; rfl
    obtain ⟨added1, ip1, add1, _, _, bounds1, _, _, _, _, _, _, _, _, _, _, _, _, _, limits, _, yes, no, room⟩ :=
      apply_add4_exact bounds c
    obtain ⟨rfl, hostEq⟩ := Prod.mk.inj (Library.ok_inj (add1.symm.trans add))
    subst hostEq
    let ipNext : StackDriven.IpState R MB := { ip with host := ip1.host }
    have boundsNext : IpLiveBounds ipNext floor :=
      ⟨bounds1.memLaws, bounds1.v4Len, bounds1.v6Len, bounds1.routes4Len, bounds1.routes6Len, bounds1.sixLen,
        bounds1.mtuGe, bounds1.mtuLe, bounds1.mtu6Ge, bounds1.mtu6Le, bounds1.icmpCountHalf⟩
    have roomNext : room4 ipNext = room4 ip := by
      unfold room4; change min 4 ip1.host.address_limits.1.val = _; rw [limits]
    have liveNext : liveAddrs4 ipNext = liveAddrs4 ip1 := rfl
    have after : liveAddrs4 ipNext = (addrs4.val.take len4.val).take (min next.val (room4 ipNext)) := by
      rw [liveNext, roomNext, nextVal]
      by_cases space : i.val < room4 ip
      · rw [Nat.min_eq_left (by omega)] at live ⊢
        have count : ip.host.v4_len.val = i.val := by rw [held, live, List.length_take]; omega
        have fits4 : i.val < 4 ∧ i.val < ip.host.address_limits.1.val := by unfold room4 at space; omega
        have taken := room (by omega) (by omega) fun sl value => by
          obtain ⟨b, run, reads⟩ := Library.ok_of_spec
            (addrs_valid_spec (StackEffect.Tx.ipMem R MB) sl (Array.to_slice (Std.Array.empty Cidr6)))
          rw [run, reads.mpr ⟨by rw [value, live, ← front]; exact good_front good _,
            by simp [Array.to_slice, Std.Array.empty]⟩]
        rw [(yes taken).1, live, front]
      · have refused := add4_full (by rw [held, live, List.length_take]; omega) add
        rw [no refused, live, Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
    have notedNext := round_notes (held := liveAddrs4 ip) (fun taken => by
      by_contra full
      have := add4_full (by unfold room4; omega) add
      rw [taken] at this
      cases this) noted note
    have rest := ih (ip := ipNext) rfl boundsNext after (by
      rw [notedNext, liveNext]
      cases added1 with
      | true => rw [(yes rfl).1]; rfl
      | false => rw [no rfl]; rfl)
    rw [roomNext] at rest
    exact rest

private theorem address_count_val {n len : Usize} (run : address_count n = ok len) : len.val = min n.val 8 := by
  unfold address_count at run
  obtain ⟨most, mostRun, run⟩ := Library.bind_ok_inv run
  have eight : most.val = 8 := by
    unfold fictionet_layer_ip.given.IFACE_MAX_ADDR_COUNT at mostRun
    have := Library.mul_val mostRun
    rw [this]; simp [ADDRESSES]
  by_cases less : n < most
  · have : n.val < most.val := less
    rw [ite_eq_left less] at run
    rw [← Library.ok_inj run]; omega
  · have : ¬ n.val < most.val := less
    rw [ite_eq_right less] at run
    rw [← Library.ok_inj run]; omega

/-- Taking the learned Redirect out keeps the bounds of IP and its room for addresses. -/
private theorem configure_taken_bounds {before : Stack R MB} {taken : StackHost R MB} {learned : Option Redirect4}
    {floor : Nat} (bounds : IpLiveBounds before.ip floor)
    (run : Host.take_redirect4 (StackEffect.Tx.ipMem R MB) before.ip.host before.last_now = ok (learned, taken)) :
    IpLiveBounds { before.ip with host := taken } floor ∧ room4 { before.ip with host := taken } = room4 before.ip := by
  have read := native_configure_take_redirect4_readback
    (before := before) (after := { before with ip := { before.ip with host := taken } }) run
  rcases read with ⟨_, _, same⟩ | ⟨_, same, _⟩ <;>
    (dsimp only at same
     subst same
     exact ⟨⟨bounds.memLaws, bounds.v4Len, bounds.v6Len, bounds.routes4Len, bounds.routes6Len, bounds.sixLen,
       bounds.mtuGe, bounds.mtuLe, bounds.mtu6Ge, bounds.mtu6Le, bounds.icmpCountHalf⟩, rfl⟩)

/-- The stages after the IPv4 addresses are installed keep them. -/
private theorem NativeStackConfigureStages.keeps_v4_after_install {before out : Stack R MB}
    {addrs4 : Array Cidr4 8#usize} {n4 : Usize} {addrs6 : Array Cidr6 8#usize} {n6 : Usize} {routing : fictionet_layer_ip.given.Routing}
    (stages : NativeStackConfigureStages before addrs4 n4 addrs6 n6 routing out) :
    out.ip.host.v4 = stages.hostV4.v4 ∧ out.ip.host.v4_len = stages.hostV4.v4_len := by
  have ipEq := stages.returned_layers.2.1
  obtain ⟨_, _, routed, routedLen, _⟩ := install_routes_keeps stages.routes
  obtain ⟨_, configured, configuredLen, _⟩ := ip_configured_keeps stages.configureIp
  obtain ⟨_, six, sixLen, _⟩ := ip_configure6_keeps stages.configure6
  have keep := keep_redirect4_host_readback stages.keepConfigured
  have kept : stages.gw.kept.v4 = stages.configured.host.v4 ∧
      stages.gw.kept.v4_len = stages.configured.host.v4_len := by
    rcases keep with same | ⟨_, _, _, _, _, _, _, same⟩ <;>
      (have slots := congrArg Host.v4 same
       have count := congrArg Host.v4_len same
       exact ⟨slots, count⟩)
  have recheck := native_revalidate_owed_host_frame
    (before := { before with ip := { stages.configured with host := stages.gw.kept } })
    (after := { before with ip := stages.gatewaySet }) stages.recheckKept
  have rechecked4 := congrArg Host.v4 recheck
  have rechecked4Len := congrArg Host.v4_len recheck
  rw [ipEq]
  exact ⟨six.trans (rechecked4.trans (kept.1.trans (configured.trans routed))),
    sixLen.trans (rechecked4Len.trans (kept.2.trans (configuredLen.trans routedLen)))⟩

/-- The IPv4 addresses `Stack.configure` reads are the first `n4` of the list, at most all eight. -/
private theorem configure_front4 {addrs4 : Array Cidr4 8#usize} {n4 len : Usize} (count : address_count n4 = ok len) :
    len.val ≤ 8 ∧ addrs4.val.take len.val = addrs4.val.take n4.val := by
  have size : addrs4.val.length = 8 := addrs4.property
  have count := address_count_val count
  refine ⟨by omega, ?_⟩
  by_cases less : n4.val ≤ 8
  · rw [count, Nat.min_eq_left less]
  · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]

section Stages

variable {before out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {n4 : Usize} {addrs6 : Array Cidr6 8#usize}
  {n6 : Usize} {routing : fictionet_layer_ip.given.Routing}

private theorem NativeStackConfigureStages.good4 (stages : NativeStackConfigureStages before addrs4 n4 addrs6 n6 routing out) :
    ∀ e ∈ addrs4.val.take n4.val, Addr4Ok (addrs4.val.take n4.val) e := by
  have size : addrs4.val.length = 8 := addrs4.property
  obtain ⟨small, front⟩ := configure_front4 (addrs4 := addrs4) stages.length4
  obtain ⟨answer, validRun, good⟩ :=
    Library.ok_of_spec (addrs_valid_spec (StackEffect.Tx.ipMem R MB) stages.valid4 stages.valid6)
  obtain rfl := Library.ok_inj (validRun.symm.trans stages.valid)
  have good := (good.mp rfl).1
  rwa [StackEffect.prefix_val stages.prefix4, front] at good

/-- `Stack.configure` accepts no IPv4 address a host may not hold. -/
theorem native_configure_valid4 (ran : Stack.configure before addrs4 n4 addrs6 n6 routing = ok (true, out)) :
    ∀ e ∈ addrs4.val.take n4.val, Addr4Ok (addrs4.val.take n4.val) e :=
  let ⟨stages⟩ := Stack_configure_native_stages ran
  stages.good4

/-- The same in the numbers of the addresses. -/
theorem native_configure_held4
    (ran : Stack.configure before addrs4 n4 addrs6 n6 routing = ok (true, out)) :
    ∀ c ∈ addrs4.val.take n4.val, ¬ IpLayerTop.NotForHosts4 (addrs4.val.take n4.val) c := fun c held =>
  (IpLayerTop.addr4Ok_iff _ c).mp (native_configure_valid4 ran c held)

/-- An accepted `Stack.configure` gives IP the first requested IPv4 addresses it has room for, and has their
broadcasts for Link. -/
theorem NativeStackConfigureStages.installs4 {floor : Nat}
    (stages : NativeStackConfigureStages before addrs4 n4 addrs6 n6 routing out) (bounds : IpLiveBounds before.ip floor) :
    liveAddrs4 out.ip = (addrs4.val.take n4.val).take (room4 before.ip) ∧
      stages.broadcastSlice.val.map (·.bv) = directedOf ((addrs4.val.take n4.val).take (room4 before.ip)) := by
  have good := stages.good4
  obtain ⟨small, front⟩ := configure_front4 (addrs4 := addrs4) stages.length4
  rw [← front] at good
  have taken := configure_taken_bounds bounds stages.takeRedirect
  obtain ⟨_, _, _, _, _, _, _, _, _, clearedBounds⟩ := apply_clearAddrs4_exact taken.1
  obtain ⟨installed, noted⟩ := configure_loop1_installs small good
    (ip := { before.ip with host := { stages.hostTaken with v4_len := 0#usize } }) rfl clearedBounds (by
      rw [show (0#usize : Usize).val = 0 from rfl, Nat.zero_min]; rfl) rfl stages.address4
  have room : room4 { before.ip with host := { stages.hostTaken with v4_len := 0#usize } } = room4 before.ip := taken.2
  have kept := stages.keeps_v4_after_install
  rw [front, room] at installed noted
  exact ⟨by rw [← installed, liveAddrs4, kept.1, kept.2]; rfl, by rw [StackEffect.prefix_val stages.broadcastPrefix]; exact noted⟩

/-- The same of the native call. -/
theorem native_configure_installs4 {floor : Nat} (bounds : IpLiveBounds before.ip floor)
    (ran : Stack.configure before addrs4 n4 addrs6 n6 routing = ok (true, out)) :
    liveAddrs4 out.ip = (addrs4.val.take n4.val).take (room4 before.ip) :=
  let ⟨stages⟩ := Stack_configure_native_stages ran
  (stages.installs4 bounds).1

end Stages

#print axioms NativeStackConfigureStages.installs4
#print axioms native_configure_valid4
#print axioms native_configure_installs4

end StackGlue.Poll
