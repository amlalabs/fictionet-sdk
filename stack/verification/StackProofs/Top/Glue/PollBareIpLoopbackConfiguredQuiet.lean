import StackProofs.Top.Glue.PollNativeGivenSetters
import StackProofs.Top.Glue.PollBareIpLoopbackConfigure
import StackProofs.Effect.Stack.Configure
import StackProofs.Effect.Stack.FreshIp

/-! # Quiet bare-IP loopback stack invariant for poll execution

Reads back the full quiet bare-IP loopback stack invariant
(`BareIpLoopbackStackQuiet`) from the actual `InterfaceOf.new` and
`InterfaceOf.configure` calls on `192.0.2.1/32` (MTU 1500), together with
auxiliary config-generation bit lemmas reused across polls. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.Tx (ipMem linkMem)

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => (6000#usize)

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

/-- Quiet bare-IP loopback stack invariant on `192.0.2.1/32` (MTU 1500)
preserved across bare-IP loopback TCP polls. -/
structure BareIpLoopbackStackQuiet (s : Stack R0 MB0) : Prop where
  medium : s.link.medium = .Ip
  lastNow : s.last_now = 0#u64
  linkOwedLen : s.link.owed_len = 0#usize
  linkOwedUpLen : s.link.owed_up_len = 0#usize
  linkNow : s.link.now = 0#u64
  linkDue : s.link_due = core.num.U64.MAX
  linkDueField : s.link.due = core.num.U64.MAX
  linkArpDue : s.link.arp_due = core.num.U64.MAX
  linkReceiveLimit : s.link.receive_limit = core.num.Usize.MAX
  linkDeviceMtu : s.link.device_mtu = 1500#u32
  ipHostNow : s.ip.host.now = 0#u64
  ipHasPmtu4 : s.ip.host.has_pmtu4 = false
  ipHasPmtu6 : s.ip.host.has_pmtu6 = false
  ipIdent4Wake : s.ip.host.ident4_wake = 0#u64
  ipIcmpLen : s.ip.host.icmp.len = 0#usize
  ipRoutes4Len : s.ip.host.routes4_len = 0#usize
  ipRoutes6Len : s.ip.host.routes6_len = 0#usize
  ipV4Len : s.ip.host.v4_len = 1#usize
  ipV4Head : s.ip.host.v4.val[0]? = some bareIpLoopbackCidr
  ipV6Len : s.ip.host.v6_len = 0#usize
  ipPayloadMax4 : s.ip.host.payload_max.1 = 1480#u32
  ipHopLimit : s.ip.host.config.hop_limit = 64#u8
  ipLoopback : s.ip.host.config.loopback = true
  ipRedirect4Set : s.ip.host.redirect4_set = false
  ipWantWake : s.ip.host.want_wake = core.num.U64.MAX
  ipReasmEarliest : s.ip.reasm.earliest = core.num.U64.MAX
  ipSixSync : s.ip.host.six.changes = s.generation
  configGenNz : s.config_gen ≠ 0#u64
  configGenNoAux : (s.config_gen &&& 9223372036854775808#u64) = 0#u64
  sourcesEq : s.sources = (bareIpLoopbackCidr.address, 0#u128)
  sizesEq : s.sizes = (1480#usize, 1460#usize)
  last4Ok : s.ip.host.last4 = (0#u32, none) ∨
    s.ip.host.last4 = (bareIpLoopbackCidr.address, some bareIpLoopbackCidr.address)

private theorem aux_gen_bit_eq : AUX_GEN_BIT = ok 9223372036854775808#u64 := by
  unfold AUX_GEN_BIT
  obtain ⟨v, hv, hval, _⟩ := Library.ok_of_spec
    (U64.ShiftLeft_IScalar_spec (x := 1#u64) (y := 63#i32) (by decide) (by decide))
  rw [hv]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [hval, show U64.size = 18446744073709551616 by scalar_tac, show (1#u64).val = 1 from rfl,
    show (63#i32).toNat = 63 from rfl,
    show (9223372036854775808#u64).val = 9223372036854775808 from rfl]
  decide

private theorem bv_and_not_of_and_zero {w : Nat} (x m : BitVec w) (h : x &&& m = 0#w) :
    x &&& ~~~m = x := by
  have hDist : (x &&& ~~~m) ||| (x &&& m) = x &&& (~~~m ||| m) :=
    (BitVec.and_or_distrib_left (x := x) (y := ~~~m) (z := m)).symm
  rw [h, BitVec.or_zero, BitVec.or_comm, BitVec.or_not_self, BitVec.and_allOnes] at hDist
  exact hDist

theorem tcp_loopback_aux_gen_set_false_of_clear (g : U64)
    (hClear : (g &&& 9223372036854775808#u64) = 0#u64) :
    facade.aux_gen_set g false = ok g := by
  unfold facade.aux_gen_set
  rw [ite_eq_right (by decide), aux_gen_bit_eq, Std.bind_ok]
  simp only [lift, Std.bind_ok, ok.injEq]
  apply UScalar.eq_of_val_eq
  let gb : BitVec 64 := g.bv
  let mb : BitVec 64 := (9223372036854775808#u64).bv
  have h0 : (g &&& 9223372036854775808#u64).val = 0 := congrArg UScalar.val hClear
  have hbv : gb &&& mb = 0#64 := BitVec.eq_of_toNat_eq h0
  change (gb &&& ~~~mb).toNat = gb.toNat
  rw [bv_and_not_of_and_zero gb mb hbv]

theorem tcp_loopback_has_aux_flag_false_of_clear (g : U64)
    (hClear : (g &&& 9223372036854775808#u64) = 0#u64) :
    facade.has_aux_flag g = ok false := by
  unfold facade.has_aux_flag
  rw [aux_gen_bit_eq, Std.bind_ok]
  simp only [lift, Std.bind_ok, hClear]
  rfl

private theorem stack_copied_gen_facts {s out : Stack R0 MB0}
    (hCopy : Stack.copied s = ok out) :
    out.generation = s.ip.host.six.changes ∧
    out.config_gen ≠ 0#u64 ∧
    (out.config_gen &&& 9223372036854775808#u64) = 0#u64 := by
  unfold Stack.copied at hCopy
  obtain ⟨c, hc, hCopy⟩ := Library.bind_ok_inv hCopy
  have hcEq : c = s.ip.host.six := by
    unfold Host.configured6 at hc; exact (Result.ok_injective hc).symm
  subst hcEq
  obtain ⟨⟨v4, v6⟩, _, hCopy⟩ := Library.bind_ok_inv hCopy
  obtain ⟨_, _, hCopy⟩ := Library.bind_ok_inv hCopy
  obtain ⟨_, _, hCopy⟩ := Library.bind_ok_inv hCopy
  obtain ⟨_, _, hCopy⟩ := Library.bind_ok_inv hCopy
  obtain ⟨_, _, hCopy⟩ := Library.bind_ok_inv hCopy
  obtain ⟨_, _, hCopy⟩ := Library.bind_ok_inv hCopy
  obtain ⟨_, _, hCopy⟩ := Library.bind_ok_inv hCopy
  obtain ⟨_, _, hCopy⟩ := Library.bind_ok_inv hCopy
  obtain ⟨_, _, hCopy⟩ := Library.bind_ok_inv hCopy
  obtain ⟨_, _, hCopy⟩ := Library.bind_ok_inv hCopy
  obtain ⟨_, _, hCopy⟩ := Library.bind_ok_inv hCopy
  obtain ⟨_, _, hCopy⟩ := Library.bind_ok_inv hCopy
  obtain ⟨_, _, hCopy⟩ := Library.bind_ok_inv hCopy
  obtain ⟨_, _, hCopy⟩ := Library.bind_ok_inv hCopy
  obtain ⟨_, _, hCopy⟩ := Library.bind_ok_inv hCopy
  obtain ⟨_, _, hCopy⟩ := Library.bind_ok_inv hCopy
  obtain ⟨_, _, hCopy⟩ := Library.bind_ok_inv hCopy
  obtain ⟨_, _, hCopy⟩ := Library.bind_ok_inv hCopy
  obtain ⟨_, _, hCopy⟩ := Library.bind_ok_inv hCopy
  obtain ⟨i11, _, hCopy⟩ := Library.bind_ok_inv hCopy
  obtain ⟨i12, hi12, hCopy⟩ := Library.bind_ok_inv hCopy
  simp only [lift] at hi12
  obtain rfl := Result.ok_injective hi12
  rw [aux_gen_bit_eq, Std.bind_ok] at hCopy
  simp only [lift, Std.bind_ok] at hCopy
  obtain rfl := Result.ok_injective hCopy
  let b11 : BitVec 64 := i11.bv
  let b1 : BitVec 64 := (1#u64).bv
  let mb : BitVec 64 := (9223372036854775808#u64).bv
  let xb : BitVec 64 := (b11 ||| b1) &&& ~~~mb
  refine ⟨rfl, ?_, ?_⟩
  · intro h0
    have hVal : xb = 0#64 := BitVec.eq_of_toNat_eq (congrArg UScalar.val h0)
    have hLsb : xb.getLsbD 0 = true := by
      simp [xb, b1, mb]
    rw [hVal] at hLsb; cases hLsb
  · apply UScalar.eq_of_val_eq
    change (xb &&& mb).toNat = 0
    have hZ : xb &&& mb = 0#64 := by
      dsimp only [xb]
      rw [BitVec.and_assoc, BitVec.and_comm (~~~mb) mb, BitVec.and_not_self,
        show (0 : BitVec 64) = 0#64 from rfl, BitVec.and_zero]
    rw [hZ]; rfl

private theorem payload_limits_1500 :
    payload_limits 1500#usize = ok (1480#u32, 1460#u32) := by
  have hSub : (LENGTH_MAX - 20#usize : Result Usize) = ok 65515#usize := by
    unfold LENGTH_MAX
    obtain ⟨v, hv, hvv⟩ := Library.ok_of_spec (Usize.sub_spec (x := 65535#usize) (y := 20#usize) (by scalar_tac))
    rwa [show v = 65515#usize from UScalar.eq_of_val_eq (by simpa using hvv)] at hv
  have hSat4 : core.num.Usize.saturating_sub 1500#usize 20#usize = 1480#usize :=
    UScalar.eq_of_val_eq (by rw [CodecMeaning.usize_sat_sub_val]; decide)
  have hSat6 : core.num.Usize.saturating_sub 1500#usize 40#usize = 1460#usize :=
    UScalar.eq_of_val_eq (by rw [CodecMeaning.usize_sat_sub_val]; decide)
  have hU32Max : core.num.U32.MAX = 4294967295#u32 :=
    UScalar.eq_of_val_eq (by unfold core.num.U32.MAX U32.rMax; decide)
  have hLen4 : fictionet_interface_datagrams.length 1480#usize = ok 1480#u32 := by
    unfold fictionet_interface_datagrams.length
    rw [hU32Max,
      show lift (UScalar.cast .Usize 4294967295#u32) = ok (UScalar.cast .Usize 4294967295#u32) from rfl,
      Std.bind_ok, ite_eq_right (by intro hGt; scalar_tac)]
    congr 1; exact UScalar.eq_of_val_eq (by scalar_tac)
  have hLen6 : fictionet_interface_datagrams.length 1460#usize = ok 1460#u32 := by
    unfold fictionet_interface_datagrams.length
    rw [hU32Max,
      show lift (UScalar.cast .Usize 4294967295#u32) = ok (UScalar.cast .Usize 4294967295#u32) from rfl,
      Std.bind_ok, ite_eq_right (by intro hGt; scalar_tac)]
    congr 1; exact UScalar.eq_of_val_eq (by scalar_tac)
  unfold payload_limits v4.HEADER v6.HEADER
    fictionet_proto_ip.ipv4.HEADER_MIN fictionet_proto_ip.ipv6.HEADER
  simp only [lift, Std.bind_ok, hSub, hSat4, hSat6,
    show (1480#usize : Usize) < 65515#usize by decide,
    show (1460#usize : Usize) < LENGTH_MAX by unfold LENGTH_MAX; decide,
    ↓reduceIte, hLen4, hLen6]

private theorem empty_slice_prefix {α : Type} {n : Usize} (a : Array α n) :
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice α)) a { «end» := 0#usize } =
      ok (initEmptySlice α) := by
  obtain ⟨part, run, value⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := 0#usize }
      a.to_slice (by simp [Slice.length, Array.val_to_slice]))
  change core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := 0#usize } a.to_slice = _
  rw [run]; congr 1; apply Slice.ext; rw [value.1]; simp [initEmptySlice, List.slice]

private theorem address_count_small (c : Usize) (h : c < 8#usize) :
    address_count c = ok c := by
  have hMax : fictionet_layer_ip.given.IFACE_MAX_ADDR_COUNT = ok 8#usize := by
    unfold fictionet_layer_ip.given.IFACE_MAX_ADDR_COUNT ADDRESSES
    obtain ⟨v, hv, hvv⟩ := Library.ok_of_spec (Usize.mul_spec (x := 2#usize) (y := 4#usize) (by scalar_tac))
    rw [hv]; congr 1; exact UScalar.eq_of_val_eq (by simpa using hvv)
  unfold address_count
  simp only [hMax, Std.bind_ok, h, ↓reduceIte]

/-- Zero-millisecond timestamp for deterministic initial poll execution. -/
def loopbackZeroInstant : time.Instant := { micros := 0#i64 }

theorem loopback_zero_instant_ms : microsToMsVal loopbackZeroInstant.micros = 0 := by
  decide

/-- Read the quiet stack facts directly from the native IPv4 loopback
interface construction, independently of the size of its socket arena. -/
theorem bare_ip_loopback_configured_interface_quiet
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource)
    (stamp : time.Instant) (before after : iface.InterfaceOf 7172#usize 6000#usize)
    (newCall : iface.InterfaceOf.new 7172#usize 6000#usize bareIpLoopbackDevice none sources ports
      ⟨[], none⟩ stamp = ok (some before, ⟨[], none⟩))
    (setIpAddrsCall : iface.InterfaceOf.set_ip_addrs before bareIpLoopbackCidrs = ok (true, after))
    (deviceMtu : after.cx.device_ip_mtu = 1500#u32)
    (mediumIp : after.stack.link.medium = .Ip)
    (sources4 : after.stack.sources = (bareIpLoopbackCidr.address, 0#u128))
    (stackSizes : after.stack.sizes = (1480#usize, 1460#usize))
    (v4Head : after.stack.ip.host.v4.val[0]? = some bareIpLoopbackCidr)
    (v4Len : after.stack.ip.host.v4_len = 1#usize)
    (hZeroMs : microsToMsVal stamp.micros = 0) :
    BareIpLoopbackStackQuiet after.stack ∧ after.now = stamp ∧ after.changed = false := by
  have hInit := iface_new_initial_facts bareIpLoopbackDevice none sources ports _ _ stamp before newCall
  have hLastNow0 : before.stack.last_now = 0#u64 := by
    have hNew := newCall
    unfold iface.InterfaceOf.new at hNew
    obtain ⟨caps0, _, h⟩ := Library.bind_ok_inv hNew
    obtain ⟨⟨med0, addr0, _⟩, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨mtu1, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨initMs, hInstMs, h⟩ := Library.bind_ok_inv h
    obtain ⟨oStack, hStackNew, h⟩ := Library.bind_ok_inv h
    cases oStack with
    | none =>
      cases (Prod.mk.inj (Result.ok_injective h)).1
    | some st0 =>
      obtain ⟨st1, hSetLb, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      have hSome := (Prod.mk.inj (Result.ok_injective h)).1
      have hStEq : before.stack = st1 :=
        congrArg iface.InterfaceOf.stack (Option.some.inj hSome).symm
      rw [hStEq]
      have hMicros : fictionet_core.clock.micros_to_ms stamp.micros = ok initMs := by
        unfold iface.instant_to_ms time.Instant.total_micros at hInstMs
        simpa only [Std.bind_ok] using hInstMs
      obtain ⟨msSpec, hMsEq, hMsVal, _⟩ := micros_to_ms_spec stamp.micros
      have hInitZero : initMs = 0#u64 := by
        have hEq : msSpec = initMs := Result.ok_injective (hMsEq.symm.trans hMicros)
        subst hEq
        exact UScalar.eq_of_val_eq (by rw [hMsVal, hZeroMs]; rfl)
      have hParts := stack_new_set_loopback_parts med0 addr0 mtu1 sources initMs caps0.loopback hStackNew hSetLb
      exact hParts.2.1.trans hInitZero
  obtain ⟨caps, medium, mac, n, arenas, link0, limits, ip0, ipCfg, capRead, linkOf, _,
    linkNew, _, linkZero, _, mtuVal, limitsRead, _, ipNew, cfgRun, ipEq, _, _⟩ := hInit.readback
  have capEq : caps = ⟨.Ip, 1500#usize, true⟩ := (Result.ok_injective capRead).symm
  subst caps
  have hMtu0 : before.cx.device_ip_mtu = 1500#u32 := by
    obtain ⟨addressing, mid, hCfg, hMid⟩ : ∃ addressing mid,
        iface.InterfaceOf.configure before addressing = ok (true, mid) ∧ after.cx.device_ip_mtu = mid.cx.device_ip_mtu := by
      rcases set_ip_addrs_run setIpAddrsCall with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, addressing, mid, _, configured, -, rfl⟩
      · cases h
      · cases h
      · exact ⟨addressing, mid, configured, rfl⟩
    rw [hMid] at deviceMtu
    unfold iface.InterfaceOf.configure at hCfg
    obtain ⟨⟨b, sCfg⟩, _, hCfg⟩ := Library.bind_ok_inv hCfg
    dsimp only at hCfg
    cases b with
    | false => cases (Prod.mk.inj (Result.ok_injective hCfg)).1
    | true =>
      have hEq := congrArg (fun x => x.2.cx.device_ip_mtu) (Result.ok_injective hCfg)
      rw [← deviceMtu, ← hEq]
  have nEq : n = 1500#usize := UScalar.eq_of_val_eq (mtuVal.symm.trans (congrArg UScalar.val hMtu0))
  subst n
  obtain ⟨_, linkCall⟩ := linkOf
  have medEq : medium = .Ip := (congrArg Prod.fst (Result.ok_injective linkCall)).symm
  have hLink0Eq : before.stack.link = link0 := linkZero hLastNow0
  have hNb : link0.neighbours.val = List.replicate 8 fictionet_layer_link.NO_NEIGHBOUR :=
    (link_new_initial_fields arenas medium mac sources before.cx.device_ip_mtu link0 linkNew).2.2.2.2.2.1
  have hLinkFields :
      link0.medium = .Ip ∧ link0.device_mtu = 1500#u32 ∧
      link0.receive_limit = core.num.Usize.MAX ∧
      link0.addresses_len = 0#usize ∧ link0.broadcasts_len = 0#usize ∧
      link0.neighbours_used = 0#usize ∧ link0.nd.own_len = 0#usize ∧
      link0.owed_len = 0#usize ∧ link0.owed_up_len = 0#usize ∧
      link0.now = 0#u64 ∧ link0.due = core.num.U64.MAX ∧ link0.arp_due = core.num.U64.MAX := by
    match LinkEffect.link_new_to_run linkMem fictionet_layer_link.memory.Config.DEFAULT
        arenas medium mac sources before.cx.device_ip_mtu (some link0) linkNew with
    | .created (ndCall := hnd) (fields := lf) .. =>
      obtain ⟨_, ndRun⟩ := LinkEffect.nd_new_to_run linkMem sources.nd sources.dad
        arenas.own arenas.neighbours6 arenas.routers6 arenas.destinations6
        before.cx.device_ip_mtu _ hnd
      exact ⟨lf.mediumEq.trans medEq, lf.deviceMtuEq.trans hMtu0, lf.receiveLimitEq,
        lf.addressesLenEq, lf.broadcastsLenEq, lf.neighboursUsedEq,
        by rw [lf.ndEq]; exact ndRun.ownLenEq, lf.owedLenEq, lf.owedUpLenEq,
        lf.nowEq, lf.dueEq, lf.arpDueEq⟩
  obtain ⟨_, cfgWitness⟩ := IpEffect.configured_to_run (ipMem R0 MB0) ip0 ipCfg cfgRun
  have hIp0Fields :
      before.stack.ip.host.now = 0#u64 ∧
      before.stack.ip.host.has_pmtu4 = false ∧
      before.stack.ip.host.has_pmtu6 = false ∧
      before.stack.ip.host.ident4_wake = 0#u64 ∧
      before.stack.ip.host.icmp.len = 0#usize ∧
      before.stack.ip.host.routes4_len = 0#usize ∧
      before.stack.ip.host.routes6_len = 0#usize ∧
      before.stack.ip.host.v4_len = 0#usize ∧
      before.stack.ip.host.v6_len = 0#usize ∧
      before.stack.ip.host.address_limits.1 = 4#usize ∧
      before.stack.ip.host.link_mtu6 = 0#u32 ∧
      before.stack.ip.host.last4 = (0#u32, none) ∧
      before.stack.ip.host.last4_until = core.num.U64.MAX ∧
      before.stack.ip.host.last6 = (0#u128, 0#u128, none) ∧
      before.stack.ip.host.last6_until = core.num.U64.MAX ∧
      before.stack.ip.host.six.len = 0#usize ∧
      before.stack.ip.host.six.gateway = 0#u128 ∧
      before.stack.ip.host.six.router = 0#u128 ∧
      before.stack.ip.host.redirect4_set = false ∧
      before.stack.ip.host.want_wake = core.num.U64.MAX ∧
      before.stack.ip.reasm.earliest = core.num.U64.MAX ∧
      before.stack.ip.host.config = initStackIpConfig 1500#usize true := by
    obtain ⟨_, _, hLim⟩ := Library.bind_ok_inv limitsRead
    obtain ⟨_, _, hLim⟩ := Library.bind_ok_inv hLim
    have hLim4 : limits.addresses4 = 4#usize := by
      unfold memory.Limits.new at hLim; rw [← Result.ok_injective hLim]; unfold ADDRESSES; rfl
    cases (IpEffect.ip_new_effect (ipMem R0 MB0) _ _ _ _).mp ipNew with
    | created _ hLay _ icmpNew hostNew reasmNew hostEq reasmEq _ _ _ =>
      obtain ⟨_, lay⟩ := IpEffect.layout_to_run _ _ hLay
      obtain ⟨_, host⟩ := (IpEffect.host_new_effect (ipMem R0 MB0) _ _ _ _ _ _ _ _).mp hostNew
      obtain ⟨_, owed⟩ := (IpEffect.icmp_new_effect (ipMem R0 MB0) _ _ _ _).mp icmpNew
      have hReasmEarliest : ip0.reasm.earliest = core.num.U64.MAX := by
        unfold reasm.Reassembly.new at reasmNew
        obtain ⟨⟨_, _⟩, _, r1⟩ := Library.bind_ok_inv reasmNew
        obtain ⟨_, _, r2⟩ := Library.bind_ok_inv r1
        obtain ⟨_, _, r3⟩ := Library.bind_ok_inv r2
        rw [reasmEq, ← Result.ok_injective r3]
      rw [ipEq, cfgWitness.outEq, hostEq, host.outEq]
      simp [IpEffect.clearedHost, IpEffect.hostNewState, owed.lenEq, NO_CONFIGURED6,
        initStackIpConfig, lay.addresses4Eq, hLim4, hReasmEarliest]
  let s := before.stack
  let broadcasts := Array.repeat 4#usize 0#u32
  obtain ⟨hostPlaces, linkPlaces, installed, hostHead, _⟩ :=
    bare_ip_loopback_install_address s.ip.host link0 broadcasts hIp0Fields.2.2.2.2.2.2.2.1
      (by rw [hIp0Fields.2.2.2.2.2.2.2.2.2.1]; decide) hLinkFields.2.2.2.1 hNb
  let h : StackHost R0 MB0 := { s.ip.host with v4 := hostPlaces, v4_len := 1#usize }
  let link1 : LinkLayerState.ArrayLink :=
    { link0 with addresses := linkPlaces, addresses_len := 1#usize, arp_due := core.num.U64.MAX }
  let ip1 : StackEffect.StackIp R0 MB0 := { s.ip with host := h }
  obtain ⟨wCfg, configuredIp, applyConfig⟩ := standard_ip_configured ip1
    (by change s.ip.host.config.mtu = _; rw [hIp0Fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; rfl)
    hIp0Fields.2.2.2.2.2.2.2.2.2.2.1
  have hP4Max : wCfg.p4 = 1480#u32 := by
    have hP := applyConfig.payload4Call
    change payload_limits s.ip.host.config.mtu = ok (wCfg.p4, wCfg.p4Unused) at hP
    rw [hIp0Fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2] at hP
    change payload_limits 1500#usize = ok (wCfg.p4, wCfg.p4Unused) at hP
    rw [payload_limits_1500] at hP
    exact (congrArg Prod.fst (Result.ok_injective hP)).symm
  let ip6Out : StackEffect.StackIp R0 MB0 :=
    { configuredIp with host := { configuredIp.host with six :=
      { configuredIp.host.six with changes := core.num.U64.wrapping_add configuredIp.host.six.changes 1#u64 } } }
  let beforeCopy : Stack R0 MB0 := { s with ip := ip6Out, link := link1 }
  have hOne : beforeCopy.ip.host.v4_len = 1#usize := by
    change configuredIp.host.v4_len = _; rw [applyConfig.outEq]; rfl
  have hSixEmpty : beforeCopy.ip.host.v6_len = 0#usize := by
    change configuredIp.host.v6_len = _; rw [applyConfig.outEq]; exact hIp0Fields.2.2.2.2.2.2.2.2.1
  have hHead : beforeCopy.ip.host.v4.val[0]? = some bareIpLoopbackCidr := by
    change configuredIp.host.v4.val[0]? = _; rw [applyConfig.outEq]; exact hostHead
  obtain ⟨out, copied, _, _, _, _, copyIp, copyLink, _, copyNow, _⟩ :=
    bare_ip_loopback_copy_address beforeCopy hOne hSixEmpty hHead
  obtain ⟨hCopyGen, hCopyCfgNz, hCopyCfgNoAux⟩ := stack_copied_gen_facts copied
  let next : Stack R0 MB0 :=
    if out.link.due < out.link.arp_due then { out with link_due := out.link.due }
    else { out with link_due := out.link.arp_due }
  have hCfgRun : Stack.configure s bareIpLoopbackAddressing.v4 bareIpLoopbackAddressing.n4
      bareIpLoopbackAddressing.v6 bareIpLoopbackAddressing.n6 bareIpLoopbackAddressing.routing =
      ok (true, next) := by
    have n4 : bareIpLoopbackAddressing.n4 = 1#usize := rfl
    have n6 : bareIpLoopbackAddressing.n6 = 0#usize := by unfold bareIpLoopbackAddressing iface.Addressing.NONE; rfl
    have routing : bareIpLoopbackAddressing.routing = fictionet_layer_ip.given.Routing.NONE := by
      unfold bareIpLoopbackAddressing iface.Addressing.NONE; rfl
    have hostReset : ({ s.ip.host with v4_len := 0#usize } : StackHost R0 MB0) = s.ip.host := by
      rw [← hIp0Fields.2.2.2.2.2.2.2.1]
    have noBcast := set_ipv4_broadcasts_noop_on_fresh link1 hLinkFields.2.2.2.2.1 hNb
      hLinkFields.2.2.2.2.2.1 rfl (initEmptySlice U32) rfl
    have gw : ({ h with config := { h.config with gateway4 := fictionet_layer_ip.given.Routing.NONE.gateway4 } } : StackHost R0 MB0) = h := by
      have z : fictionet_layer_ip.given.Routing.NONE.gateway4 = 0#u32 := by unfold fictionet_layer_ip.given.Routing.NONE; rfl
      rw [z, ← show h.config.gateway4 = 0#u32 by change s.ip.host.config.gateway4 = _; rw [hIp0Fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; rfl]
    have emptyRt := install_routes_none_id h hIp0Fields.2.2.2.2.2.1 hIp0Fields.2.2.2.2.2.2.1
      hIp0Fields.2.2.2.2.2.2.2.2.2.2.2.1 hIp0Fields.2.2.2.2.2.2.2.2.2.2.2.2.1
      hIp0Fields.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hIp0Fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have ip6 : Ip.configure6 (ipMem R0 MB0) configuredIp s.last_now (initEmptySlice Cidr6) fictionet_layer_ip.given.Routing.NONE.gateway6 =
        ok ip6Out := by
      rw [show fictionet_layer_ip.given.Routing.NONE.gateway6 = 0#u128 from by unfold fictionet_layer_ip.given.Routing.NONE; rfl]
      apply ip_configure6_empty_on_empty
      · rw [applyConfig.outEq]; exact hIp0Fields.2.2.2.2.2.2.2.2.1
      · rw [applyConfig.outEq]; exact hIp0Fields.2.2.2.2.1
      · rw [applyConfig.outEq]; change s.ip.host.config.gateway6 = _; rw [hIp0Fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; rfl
      · rw [applyConfig.outEq]; rfl
      · rw [applyConfig.outEq]; rfl
      · rw [applyConfig.outEq]; exact hIp0Fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · rw [applyConfig.outEq]; exact hIp0Fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · rw [applyConfig.outEq]; exact hIp0Fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hc0 : Stack.configure_loop0 s.link = ok
        (s.link.medium, s.link.receive_limit, s.link.device_mtu, s.link.address, s.link.addresses,
         s.link.addresses_len, s.link.ipv4_broadcasts, s.link.broadcasts_capacity, s.link.broadcasts_len,
         s.link.neighbours, s.link.neighbours_used, s.link.neighbour_hint, s.link.keep_ms,
         s.link.unreachable_ms, s.link.resolution_serial, s.link.nd, s.link.owed, s.link.owed_start,
         s.link.owed_len, s.link.owed_up, s.link.owed_up_start, s.link.owed_up_len,
         s.link.upward_notices, s.link.now, s.link.due, s.link.arp_due, s.link.deferred,
         s.link.last_deferral, s.link.prior_deferral) := by
      rw [StackEffect.configure_loop0_eq, hLink0Eq, hLinkFields.2.2.2.1]; simp
    have hc2 : Stack.configure_loop2 bareIpLoopbackAddressing.v6 s.last_now 0#usize link1 0#usize = ok
        (link1.medium, link1.receive_limit, link1.device_mtu, link1.address, link1.addresses,
         link1.addresses_len, link1.ipv4_broadcasts, link1.broadcasts_capacity, link1.broadcasts_len,
         link1.neighbours, link1.neighbours_used, link1.neighbour_hint, link1.keep_ms,
         link1.unreachable_ms, link1.resolution_serial, link1.nd.own, link1.nd.own_len,
         link1.nd.cache, link1.nd.routers, link1.nd.base_reachable_ms, link1.nd.reachable_ms,
         link1.nd.retrans_ms, link1.nd.cur_hop_limit, link1.nd.link_mtu, link1.nd.dad_transmits,
         link1.nd.solicitations, link1.nd.solicit_at, link1.nd.random, link1.nd.nonces,
         link1.nd.generation, link1.nd.router_told, link1.nd.router_next, link1.nd.dests,
         link1.nd.enabled, link1.nd.enabled_at, link1.nd.rs_delay, link1.nd.last_rs,
         link1.nd.ns_unheld, link1.nd.dest_next, link1.owed, link1.owed_start, link1.owed_len,
         link1.owed_up, link1.owed_up_start, link1.owed_up_len, link1.upward_notices, link1.now,
         link1.due, link1.arp_due, link1.deferred, link1.last_deferral, link1.prior_deferral) := by
      rw [StackEffect.configure_loop2_eq]; simp [link1, hLinkFields.2.2.2.2.2.2.1]
    have hc3 : Stack.configure_loop3 bareIpLoopbackAddressing.v6 s.last_now 0#usize link1 0#usize = ok link1 := by
      rw [StackEffect.configure_loop3_eq]; simp
    have hSync : Stack.sync_link_due out = ok next := by
      rw [StackEffect.sync_link_due_eq]; dsimp only [next]; split <;> rfl
    obtain ⟨v4, hPfx, hVal⟩ := Library.bind_ok_inv (bare_ip_loopback_address_valid R0 MB0)
    rw [StackEffect.configure_eq, n4, n6, routing]
    refine thenOk (address_count_small _ (by decide)) (thenOk (address_count_small _ (by decide)) ?_)
    refine thenOk (by rwa [n4] at hPfx) (thenOk (empty_slice_prefix _) (thenOk hVal ?_))
    simp only [↓reduceIte]
    refine thenOk (take_redirect4_unset s.ip s.last_now hIp0Fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ?_
    refine thenOk hc0 ?_
    rw [hostReset, show s.link = link0 from hLink0Eq]
    have inst1 := installed; rw [n4] at inst1
    refine thenOk inst1 ?_
    refine thenOk (empty_slice_prefix broadcasts) (thenOk noBcast (thenOk hc2 (thenOk hc3 ?_)))
    rw [gw]
    exact thenOk emptyRt (thenOk (IpEffect.configured_of_run _ _ _ applyConfig)
      (thenOk rfl (thenOk (revalidate_empty_owed configuredIp s.last_now .V4
        (by rw [applyConfig.outEq]; exact hIp0Fields.2.2.2.2.1))
      (thenOk (empty_slice_prefix _) (thenOk ip6 (thenOk copied (thenOk hSync rfl)))))))
  let cx1 := { before.cx with addressing := bareIpLoopbackAddressing }
  obtain ⟨given, hIface1Eq⟩ : ∃ given, after =
      { before with cx := { cx1 with given_addrs := given }, changed := false, stack := next } := by
    have hCall : iface.InterfaceOf.configure before bareIpLoopbackAddressing =
        ok (true, { before with cx := cx1, changed := false, stack := next }) := by
      unfold iface.InterfaceOf.configure; exact thenOk hCfgRun rfl
    obtain ⟨given, hSet⟩ := bare_ip_loopback_set_ip_addrs (iface_new_given_routes newCall) hCall
    exact ⟨given, congrArg Prod.snd (Result.ok_injective (setIpAddrsCall.symm.trans hSet))⟩
  have hDueMax : out.link.due = core.num.U64.MAX ∧ out.link.arp_due = core.num.U64.MAX := by
    rw [copyLink]; exact ⟨hLinkFields.2.2.2.2.2.2.2.2.2.2.1, rfl⟩
  have hNextEq : next = { out with link_due := core.num.U64.MAX } := by
    dsimp only [next]; rw [hDueMax.1, hDueMax.2]; split <;> rfl
  have hStEq : after.stack = { out with link_due := core.num.U64.MAX } := by
    rw [hIface1Eq, hNextEq]
  refine ⟨{
    medium := mediumIp
    lastNow := by rw [hStEq]; change out.last_now = _; rw [copyNow]; exact hLastNow0
    linkOwedLen := by rw [hStEq]; change out.link.owed_len = _; rw [copyLink]; exact hLinkFields.2.2.2.2.2.2.2.1
    linkOwedUpLen := by rw [hStEq]; change out.link.owed_up_len = _; rw [copyLink]; exact hLinkFields.2.2.2.2.2.2.2.2.1
    linkNow := by rw [hStEq]; change out.link.now = _; rw [copyLink]; exact hLinkFields.2.2.2.2.2.2.2.2.2.1
    linkDue := by rw [hStEq]
    linkDueField := by rw [hStEq]; exact hDueMax.1
    linkArpDue := by rw [hStEq]; exact hDueMax.2
    linkReceiveLimit := by rw [hStEq]; change out.link.receive_limit = _; rw [copyLink]; exact hLinkFields.2.2.1
    linkDeviceMtu := by rw [hStEq]; change out.link.device_mtu = _; rw [copyLink]; exact hLinkFields.2.1
    ipHostNow := by rw [hStEq]; change out.ip.host.now = _; rw [copyIp]; change configuredIp.host.now = _; rw [applyConfig.outEq]; exact hIp0Fields.1
    ipHasPmtu4 := by rw [hStEq]; change out.ip.host.has_pmtu4 = _; rw [copyIp]; change configuredIp.host.has_pmtu4 = _; rw [applyConfig.outEq]; exact hIp0Fields.2.1
    ipHasPmtu6 := by rw [hStEq]; change out.ip.host.has_pmtu6 = _; rw [copyIp]; change configuredIp.host.has_pmtu6 = _; rw [applyConfig.outEq]; exact hIp0Fields.2.2.1
    ipIdent4Wake := by rw [hStEq]; change out.ip.host.ident4_wake = _; rw [copyIp]; change configuredIp.host.ident4_wake = _; rw [applyConfig.outEq]; exact hIp0Fields.2.2.2.1
    ipIcmpLen := by rw [hStEq]; change out.ip.host.icmp.len = _; rw [copyIp]; change configuredIp.host.icmp.len = _; rw [applyConfig.outEq]; exact hIp0Fields.2.2.2.2.1
    ipRoutes4Len := by rw [hStEq]; change out.ip.host.routes4_len = _; rw [copyIp]; change configuredIp.host.routes4_len = _; rw [applyConfig.outEq]; exact hIp0Fields.2.2.2.2.2.1
    ipRoutes6Len := by rw [hStEq]; change out.ip.host.routes6_len = _; rw [copyIp]; change configuredIp.host.routes6_len = _; rw [applyConfig.outEq]; exact hIp0Fields.2.2.2.2.2.2.1
    ipV4Len := v4Len
    ipV4Head := v4Head
    ipV6Len := by rw [hStEq]; change out.ip.host.v6_len = _; rw [copyIp]; exact hSixEmpty
    ipPayloadMax4 := by rw [hStEq]; change out.ip.host.payload_max.1 = _; rw [copyIp]; change configuredIp.host.payload_max.1 = _; rw [applyConfig.outEq]; exact hP4Max
    ipHopLimit := by rw [hStEq]; change out.ip.host.config.hop_limit = _; rw [copyIp]; change configuredIp.host.config.hop_limit = _; rw [applyConfig.outEq]; change s.ip.host.config.hop_limit = _; rw [hIp0Fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; rfl
    ipLoopback := by rw [hStEq]; change out.ip.host.config.loopback = _; rw [copyIp]; change configuredIp.host.config.loopback = _; rw [applyConfig.outEq]; change s.ip.host.config.loopback = _; rw [hIp0Fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; rfl
    ipRedirect4Set := by rw [hStEq]; change out.ip.host.redirect4_set = _; rw [copyIp]; change configuredIp.host.redirect4_set = _; rw [applyConfig.outEq]; rfl
    ipWantWake := by rw [hStEq]; change out.ip.host.want_wake = _; rw [copyIp]; change configuredIp.host.want_wake = _; rw [applyConfig.outEq]; exact hIp0Fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    ipReasmEarliest := by rw [hStEq]; change out.ip.reasm.earliest = _; rw [copyIp]; change configuredIp.reasm.earliest = _; rw [applyConfig.outEq]; exact hIp0Fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    ipSixSync := by rw [hStEq]; change out.ip.host.six.changes = out.generation; rw [copyIp, hCopyGen]
    configGenNz := by rw [hStEq]; exact hCopyCfgNz
    configGenNoAux := by rw [hStEq]; exact hCopyCfgNoAux
    sourcesEq := sources4
    sizesEq := stackSizes
    last4Ok := Or.inl (by rw [hStEq]; change out.ip.host.last4 = _; rw [copyIp]; change configuredIp.host.last4 = _; rw [applyConfig.outEq]; rfl)
  }, by rw [hIface1Eq]; exact hInit.nowEq, by rw [hIface1Eq]⟩

#print axioms BareIpLoopbackStackQuiet
#print axioms tcp_loopback_aux_gen_set_false_of_clear
#print axioms tcp_loopback_has_aux_flag_false_of_clear
#print axioms bare_ip_loopback_configured_interface_quiet

end StackGlue.Poll
