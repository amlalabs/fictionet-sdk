import IpLayer.Top.HostAddresses
import StackProofs.Top.Glue.PollEntryIpConfigNative
import StackProofs.Top.Glue.PollEntryRoutesFactor
import StackProofs.Top.Glue.PollNativeRetainedConfigureReadback
import StackProofs.Top.Glue.PollNativeConfigureGateway

/-! # The IPv4 addresses an accepted configuration installs

IP takes the first requested IPv4 addresses it has room for, at most four. The
proof reads the named stages of the native call. -/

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

private theorem configure_loop1_installs {addrs4 : Array Cidr4 8#usize} {len4 : Usize} {floor : Nat}
    (fits : len4.val ≤ 8) (good : ∀ e ∈ addrs4.val.take len4.val, Addr4Ok (addrs4.val.take len4.val) e) :
    ∀ (i : Usize) (ip : StackDriven.IpState R MB) (link : StackDriven.LinkState) (bcasts : Array U32 4#usize)
      (cnt : Usize) (r : StackHost R MB × StackDriven.LinkState × Array U32 4#usize × Usize),
      IpLiveBounds ip floor → liveAddrs4 ip = (addrs4.val.take len4.val).take (min i.val (room4 ip)) →
      Stack.configure_loop1 addrs4 len4 ip.host link bcasts cnt i = ok r →
      liveAddrs4 { ip with host := r.1 } = (addrs4.val.take len4.val).take (room4 ip) := by
  intro i
  generalize distance : len4.val - i.val = n
  induction n using Nat.strong_induction_on generalizing i with
  | _ n ih =>
  subst n
  intro ip link bcasts cnt r bounds live run
  have size : addrs4.val.length = 8 := addrs4.property
  have whole : (addrs4.val.take len4.val).length = len4.val := by rw [List.length_take]; omega
  rw [Stack.configure_loop1.eq_def] at run
  by_cases inRange : i < len4
  · have lt : i.val < len4.val := inRange
    rw [ite_eq_left inRange] at run
    obtain ⟨cidr, read, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨added, host1⟩, add, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨host2, bcasts1, cnt1, cidr1⟩, inner, run⟩ := Library.bind_ok_inv run
    have same : host2 = host1 := by
      cases added with
      | false => exact (Prod.mk.inj (Library.ok_inj inner)).1.symm
      | true =>
        simp only [↓reduceIte] at inner
        obtain ⟨⟨h0, _, _⟩, sub, inner⟩ := Library.bind_ok_inv inner
        have h0Eq : h0 = host1 := by
          split at sub
          · obtain ⟨_, _, sub⟩ := Library.bind_ok_inv sub
            obtain ⟨⟨_, _⟩, _, sub⟩ := Library.bind_ok_inv sub
            exact (Prod.mk.inj (Library.ok_inj sub)).1.symm
          · exact (Prod.mk.inj (Library.ok_inj sub)).1.symm
        exact (Prod.mk.inj (Library.ok_inj inner)).1.symm.trans h0Eq
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨link1, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨next, added', run⟩ := Library.bind_ok_inv run
    have nextVal : next.val = i.val + 1 := Library.add_val added'
    obtain ⟨c, cRun, cVal⟩ := Library.ok_of_spec (Array.index_usize_spec addrs4 i (by simp; omega))
    obtain rfl := Library.ok_inj (cRun.symm.trans read)
    have held : ip.host.v4_len.val = (liveAddrs4 ip).length := by
      have : ip.host.v4.val.length = 4 := ip.host.v4.property
      have := bounds.v4Len
      unfold liveAddrs4; rw [List.length_take]; omega
    have front : (addrs4.val.take len4.val).take (i.val + 1) = (addrs4.val.take len4.val).take i.val ++ [c] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), List.getElem_take, cVal]; rfl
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
    subst same
    have := ih _ (by omega) next rfl ipNext link1 bcasts1 cnt1 r boundsNext after run
    rw [roomNext] at this
    exact this
  · rw [ite_eq_right inRange] at run
    cases Library.ok_inj run
    change liveAddrs4 ip = _
    have : ¬ i.val < len4.val := inRange
    rw [live]
    by_cases more : len4.val ≤ room4 ip
    · exact (List.take_of_length_le (by omega)).trans (List.take_of_length_le (by omega)).symm
    · rw [Nat.min_eq_right (by omega)]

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

/-- `Stack.configure` accepts no IPv4 address a host may not hold. -/
theorem native_configure_valid4 {before out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {n4 : Usize}
    {addrs6 : Array Cidr6 8#usize} {n6 : Usize} {routing : fictionet_layer_ip.given.Routing}
    (ran : Stack.configure before addrs4 n4 addrs6 n6 routing = ok (true, out)) :
    ∀ e ∈ addrs4.val.take n4.val, Addr4Ok (addrs4.val.take n4.val) e := by
  obtain ⟨stages⟩ := Stack_configure_native_stages ran
  have size : addrs4.val.length = 8 := addrs4.property
  obtain ⟨small, front⟩ := configure_front4 (addrs4 := addrs4) stages.length4
  have slice : stages.valid4.val = addrs4.val.take stages.len4.val := by
    obtain ⟨sl, run, value, _⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := stages.len4 } (Array.to_slice addrs4)
        (by simp [Array.to_slice, Slice.length]; omega))
    have same : sl = stages.valid4 := Library.ok_inj (run.symm.trans stages.prefix4)
    rw [← same]
    simpa [List.slice, Array.val_to_slice] using value
  obtain ⟨answer, validRun, good⟩ :=
    Library.ok_of_spec (addrs_valid_spec (StackEffect.Tx.ipMem R MB) stages.valid4 stages.valid6)
  obtain rfl := Library.ok_inj (validRun.symm.trans stages.valid)
  have good := (good.mp rfl).1
  rwa [slice, front] at good

/-- The same in the numbers of the addresses. -/
theorem native_configure_held4 {before out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {n4 : Usize}
    {addrs6 : Array Cidr6 8#usize} {n6 : Usize} {routing : fictionet_layer_ip.given.Routing}
    (ran : Stack.configure before addrs4 n4 addrs6 n6 routing = ok (true, out)) :
    ∀ c ∈ addrs4.val.take n4.val, ¬ IpLayerTop.NotForHosts4 (addrs4.val.take n4.val) c := fun c held =>
  (IpLayerTop.addr4Ok_iff _ c).mp (native_configure_valid4 ran c held)

/-- An accepted `Stack.configure` gives IP the first requested IPv4 addresses it has room for. -/
theorem native_configure_installs4 {before out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {n4 : Usize}
    {addrs6 : Array Cidr6 8#usize} {n6 : Usize} {routing : fictionet_layer_ip.given.Routing} {floor : Nat}
    (bounds : IpLiveBounds before.ip floor)
    (ran : Stack.configure before addrs4 n4 addrs6 n6 routing = ok (true, out)) :
    liveAddrs4 out.ip = (addrs4.val.take n4.val).take (room4 before.ip) := by
  have good := native_configure_valid4 ran
  obtain ⟨stages⟩ := Stack_configure_native_stages ran
  obtain ⟨small, front⟩ := configure_front4 (addrs4 := addrs4) stages.length4
  rw [← front] at good
  have taken := configure_taken_bounds bounds stages.takeRedirect
  obtain ⟨_, _, _, _, _, _, _, _, _, clearedBounds⟩ := apply_clearAddrs4_exact taken.1
  have installed := configure_loop1_installs small good 0#usize
    { before.ip with host := { stages.hostTaken with v4_len := 0#usize } } _ _ _ _ clearedBounds (by
      rw [show (0#usize : Usize).val = 0 from rfl, Nat.zero_min]; rfl) stages.address4
  have kept := stages.keeps_v4_after_install
  have held : liveAddrs4 out.ip = stages.hostV4.v4.val.take stages.hostV4.v4_len.val := by
    unfold liveAddrs4; rw [kept.1, kept.2]
  rw [held]
  refine Eq.trans ?_ (installed.trans ?_)
  · rfl
  · rw [front]
    congr 1
    exact taken.2

#print axioms native_configure_valid4
#print axioms native_configure_installs4

end StackGlue.Poll
