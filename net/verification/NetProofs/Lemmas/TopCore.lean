import IpLayer.Effect.Configured
import RfcFormTcpInPlace
import FictionetStack
import StackProofs.Effect.SetLoopback
import NetProofs.Lemmas.Facade
import NetProofs.Lemmas.InstallRoutes
import StackForm
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import IpLayer.Top.Pads
import IpLayer.Top.Rfc.Reasm6Delivers
import UdpLayer.Top.CallForm
import TcpLayer.Top.CallForm.OwedEncodes
import TcpLayer.Top.CallForm.PseudoHeaderOnesSumSwap
import TcpLayer.Top.CallForm.ReportClosed
import TcpLayer.Top.CallForm.TcpMeetsRfc
import TcpLayer.Lemmas.Phases.PrepareStep
import TcpLayer.Lemmas.Handshake.DeviceMss
import LinkLayer.Effect.Header
import TcpLayer.Top.Phases.PhaseFourTimers
import TcpLayer.Top.Assembly.Discharges.ArrivePhaseOnePlus
import TcpLayer.Top.Assembly.Discharges.RowEmitPlusResidualOfMinimal
import TcpLayer.Top.Assembly.Discharges.TcpMeetsRfcDischarged
import TcpLayer.Top.Assembly.Discharges.TimerRowUnsentPlusOfMinimal
import IpLayer.Effect.Build
import IpLayer.Effect.HostNew
import IpLayer.Effect.IcmpNew
import IpLayer.Effect.MemoryLayout
import IpLayer.Effect.New
import StackProofs.Effect.Stack.Configure6
import StackProofs.Effect.Stack.Configure6Loop
import StackProofs.Effect.Stack.New
import StackProofs.Effect.Stack.Configure
import StackProofs.Effect.Stack.ConfigureLoops
import StackProofs.Effect.Stack.SyncLinkDue
import StackProofs.Lemmas.IpLimits

/-! # Core bridges & parameterized stack proofs for `fictionet-net` (`NetTopCore`)

Proves every constructor decomposition, storage law, seam lemma, `sizedDown`
upgrade, `StackOnTime` combinator, and four-layer `StackMeetsRfc` /
`StackOnTime` join needed by `NetTop` (`net_meets_rfc`, `net_on_time`,
`net_meets_rfc_open`, `net_on_time_open`), parameterized only on the link
layer's `MeetsRfc` producer (`LinkMeetsRfcProducer`, matching
`LinkLayerNdBridge.link_meets_rfc` definitionally):

1. **`Stack.new` constructor decomposition (`stack_new_parts`)**: any state
   `st` accepted by `Stack.new medium address mtu sources 0` (with RFC-valid MTU
   `ipv4MinReassembly ≤ mtu ≤ MESSAGE_MAX`) has `st.link` equal to the exact
   output of `Link.new` on `LinkConfig.DEFAULT` and `st.ip` equal to the exact
   output of `Ip.build` on `Config.new mtu` with empty initial address/group
   slices.
2. **Seam compatibility (`ipBackUp_eq_pairBack`, `meetsRfc_sizedDown_of_down`)**:
   proves `RfcFormIpReading.ipBackUp = pairBack Udp.Host.udpBack`,
   `TcpProtoSpec.HostCalls.tcpBack = Udp.Host.udpBack`, and upgrades any
   `NoUnit`-above transport `MeetsRfc` whose `Reading.down` records
   `rq.payload.val = octets.length` (`udpReading`, `tcpReading`, `tcpReadingN`)
   to `sizedDown := fun rd n => n = rd.payload.val` with zero layer-crate edits.
3. **Whole-stack safety & timeliness (`net_meets_rfc_of_link`,
   `net_on_time_of_link`, `net_meets_rfc_open_of_link`,
   `net_on_time_open_of_link`)**: proves `StackMeetsRfc` and `StackOnTime` over
   the four-layer stack assembled from `Stack.new`, TCP, and UDP. -/

open Aeneas Aeneas.Std Result
open fictionet_stack
open scoped TcpLayerTop

set_option autoImplicit false

namespace NetTopCore

/-! ## Basic monadic and list helpers -/

private theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private abbrev bind_eq_ok_elim := @TcpLayerArrive.bind_ok_inv

private theorem forall2_snoc_left {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {x : α} {ys : List β},
      List.Forall₂ R (xs ++ [x]) ys → ∃ y, R x y
  | [], x, _, h => by
    cases h with
    | cons hxy _ => exact ⟨_, hxy⟩
  | _ :: xs, x, _, h => by
    cases h with
    | cons _ htail => exact forall2_snoc_left htail

/-! ## 1. `IpArena` storage laws and `Stack.new` constructor decomposition -/

abbrev LinkMem :=
  fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32

abbrev ArrayLink :=
  fictionet_layer_link.Link fictionet_layer_link.memory.Arrays
    (Std.Array U32 4#usize) (Std.Array fictionet_layer_link.Neighbour 8#usize)
    (Std.Array fictionet_layer_link.nd.Own 4#usize)
    (Std.Array fictionet_layer_link.nd.Neighbour6 8#usize)
    (Std.Array fictionet_layer_link.nd.Router6 2#usize) (Std.Array fictionet_layer_link.nd.Dest6 8#usize)
    (Std.Array fictionet_layer_link.Owed 8#usize)
    (Std.Array fictionet_layer_link.OwedUp 32#usize)

abbrev ArrayLinkArenas :=
  fictionet_layer_link.memory.Arenas fictionet_layer_link.memory.Arrays
    (Std.Array U32 4#usize) (Std.Array fictionet_layer_link.Neighbour 8#usize)
    (Std.Array fictionet_layer_link.nd.Own 4#usize)
    (Std.Array fictionet_layer_link.nd.Neighbour6 8#usize)
    (Std.Array fictionet_layer_link.nd.Router6 2#usize) (Std.Array fictionet_layer_link.nd.Dest6 8#usize)
    (Std.Array fictionet_layer_link.Owed 8#usize)
    (Std.Array fictionet_layer_link.OwedUp 32#usize)

abbrev IpMem :=
  IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661

abbrev ArrayIp :=
  fictionet_layer_ip.Ip IpArena
    (Std.Array fictionet_layer_ip.Cidr4 4#usize)
    (Std.Array fictionet_layer_ip.Cidr6 4#usize)
    (Std.Array fictionet_layer_ip.routes.Route4 8#usize)
    (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
    (Std.Array fictionet_layer_ip.reasm.Slot 4#usize)
    (Std.Array U8 40940#usize)
    (Std.Array fictionet_layer_ip.icmp.Message 2#usize)
    (Std.Array U8 3000#usize) (Std.Array fictionet_layer_ip.PathMtu4 61#usize) (Std.Array fictionet_layer_ip.Pmtu6 61#usize)

abbrev ArrayIpArenas :=
  fictionet_layer_ip.memory.Arenas IpArena
    (Std.Array fictionet_layer_ip.Cidr4 4#usize)
    (Std.Array fictionet_layer_ip.Cidr6 4#usize)
    (Std.Array fictionet_layer_ip.routes.Route4 8#usize)
    (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
    (Std.Array fictionet_layer_ip.reasm.Slot 4#usize)
    (Std.Array U8 40940#usize)
    (Std.Array fictionet_layer_ip.icmp.Message 2#usize)
    (Std.Array U8 3000#usize) (Std.Array fictionet_layer_ip.PathMtu4 61#usize) (Std.Array fictionet_layer_ip.Pmtu6 61#usize)

/-- Empty slice helper for `Ip.build` initial address and multicast group lists. -/
def emptySlice (α : Type) : Slice α :=
  Slice.from [] (by simp)

/-- Fixed zeroed `IpArenas` constructed inside `fictionet_stack.ip_layer`. -/
def stackIpArenas : ArrayIpArenas :=
  { addresses4 := Std.Array.repeat 4#usize fictionet_layer_ip.NO_CIDR4
    addresses6 := Std.Array.repeat 4#usize fictionet_layer_ip.NO_CIDR6
    routes4 := Std.Array.repeat 8#usize fictionet_layer_ip.routes.NO_ROUTE4
    routes6 := Std.Array.repeat 8#usize fictionet_layer_ip.routes.NO_ROUTE6
    slots := Std.Array.repeat 4#usize fictionet_layer_ip.reasm.FREE
    reassembly := Std.Array.repeat 40940#usize 0#u8
    messages := Std.Array.repeat 2#usize fictionet_layer_ip.icmp.NO_MESSAGE
    message_bytes := Std.Array.repeat 3000#usize 0#u8
    path_mtu4 := Std.Array.repeat 61#usize fictionet_layer_ip.NO_PMTU4
    path_mtu6 := Std.Array.repeat 61#usize fictionet_layer_ip.NO_PMTU6 }

/-- Fixed `Limits` constructed inside `fictionet_stack.ip_layer`. -/
def stackIpLimits : fictionet_layer_ip.memory.Limits :=
  { addresses4 := 4#usize
    addresses6 := 4#usize
    routes4 := 8#usize
    routes6 := 8#usize
    slots := 4#usize
    data_max := 8984#usize
    messages := 2#usize
    message_bytes := 1500#usize
    path_mtu_entries := (fictionet_layer_ip.PMTU4_SLOTS, fictionet_layer_ip.PMTU6_SLOTS) }

/-- Initial IP configuration after applying the device capability. -/
def stackIpConfig (mtu : Usize) (loopback : Bool) : fictionet_layer_ip.Config :=
  { gateway4 := 0#u32
    gateway6 := 0#u128
    hop_limit := 64#u8
    mtu := mtu
    path_mtu_expiry_ms := (fictionet_layer_ip.PATH_MTU_EXPIRY_MS, fictionet_layer_ip.PATH_MTU_EXPIRY_MS)
    reassembly_timeout_ms := 60000#u64
    any_ip := false, loopback }

/-- What `Link::new` leaves in the parts the configured start reads: no
IPv4 address or broadcast, no neighbour row in use, no IPv6 address or
router, nothing owed up, the clock at 0 and no ARP timer. -/
theorem link_new_initial_fields
    (arenas : ArrayLinkArenas) (medium : fictionet_layer_link.Medium)
    (address : Std.Array U8 6#usize) (sources : fictionet_layer_link.Sources)
    (deviceMtu : U32) (link : ArrayLink)
    (hnew : fictionet_layer_link.Link.new LinkMem fictionet_layer_link.memory.Config.DEFAULT
      arenas medium address sources deviceMtu = ok (some link)) :
    link.addresses_len = 0#usize ∧
    link.broadcasts_len = 0#usize ∧
    link.neighbours.val = List.replicate 8 fictionet_layer_link.NO_NEIGHBOUR ∧
    link.neighbours_used = 0#usize ∧
    link.nd.own_len = 0#usize ∧
    link.nd.routers.val = List.replicate 2 fictionet_layer_link.nd.NO_ROUTER6 ∧
    link.owed_up_len = 0#usize ∧
    link.now = 0#u64 ∧
    link.arp_due = core.num.U64.MAX := by
  unfold fictionet_layer_link.Link.new at hnew
  obtain ⟨l, _, hnew⟩ := bind_eq_ok_elim hnew
  obtain ⟨bfit, _, hnew⟩ := bind_eq_ok_elim hnew
  obtain ⟨maxMtu, _, hnew⟩ := bind_eq_ok_elim hnew
  split at hnew
  · simp at hnew
  · obtain ⟨b1, _, hnew⟩ := bind_eq_ok_elim hnew
    obtain ⟨i0, _, hnew⟩ := bind_eq_ok_elim hnew
    obtain ⟨i1, _, hnew⟩ := bind_eq_ok_elim hnew
    obtain ⟨i2, _, hnew⟩ := bind_eq_ok_elim hnew
    obtain ⟨i3, _, hnew⟩ := bind_eq_ok_elim hnew
    obtain ⟨i4, _, hnew⟩ := bind_eq_ok_elim hnew
    obtain ⟨i5, _, hnew⟩ := bind_eq_ok_elim hnew
    obtain ⟨i6, _, hnew⟩ := bind_eq_ok_elim hnew
    obtain ⟨i7, _, hnew⟩ := bind_eq_ok_elim hnew
    obtain ⟨i8, _, hnew⟩ := bind_eq_ok_elim hnew
    obtain ⟨i9, _, hnew⟩ := bind_eq_ok_elim hnew
    obtain ⟨i10, _, hnew⟩ := bind_eq_ok_elim hnew
    obtain ⟨i11, _, hnew⟩ := bind_eq_ok_elim hnew
    split at hnew
    · simp at hnew
    · obtain ⟨nd0, hnd, hnew⟩ := bind_eq_ok_elim hnew
      obtain ⟨⟨s_nb, back_nb⟩, hmut_nb, hnew⟩ := bind_eq_ok_elim hnew
      obtain ⟨s1_nb, hfill_nb, hnew⟩ := bind_eq_ok_elim hnew
      obtain ⟨⟨s_up, back_up⟩, hmut_up, hnew⟩ := bind_eq_ok_elim hnew
      obtain ⟨s1_up, hfill_up, hnew⟩ := bind_eq_ok_elim hnew
      simp only [Result.ok.injEq, Option.some.injEq] at hnew
      subst hnew
      have hmut_eq : (s_nb, back_nb) = (arenas.neighbours.to_slice, LinkLayerState.arrayMutBack arenas.neighbours) := by
        have hm := LinkLayerState.array_as_mut_eq arenas.neighbours
        change LinkMem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut arenas.neighbours = _ at hmut_nb
        rw [LinkLayerState.mem_nb_mut, hm, Result.ok.injEq] at hmut_nb
        exact hmut_nb.symm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmut_eq
      obtain ⟨nb_filled, hnb_ok, _, hnb_val⟩ := ok_of_spec
        (core.slice.Slice.fill.spec fictionet_layer_link.Neighbour.Insts.CoreCloneClone
          arenas.neighbours.to_slice fictionet_layer_link.NO_NEIGHBOUR
          (LinkLayerState.nb_clone_eq fictionet_layer_link.NO_NEIGHBOUR))
      rw [hnb_ok, Result.ok.injEq] at hfill_nb
      subst hfill_nb
      simp only [Slice.length, Std.Array.val_to_slice, arenas.neighbours.property] at hnb_val
      have hnb_rep : (LinkLayerState.arrayMutBack arenas.neighbours nb_filled).val =
          List.replicate 8 fictionet_layer_link.NO_NEIGHBOUR := by
        rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hnb_val]; simp)]
        simpa using hnb_val
      unfold fictionet_layer_link.nd.Nd.new at hnd
      obtain ⟨random0, _, hnd⟩ := bind_eq_ok_elim hnd
      obtain ⟨⟨rm, st'⟩, _, hnd⟩ := bind_eq_ok_elim hnd
      obtain ⟨_, _, hnd⟩ := bind_eq_ok_elim hnd
      obtain ⟨⟨s_own, back_own⟩, _, hnd⟩ := bind_eq_ok_elim hnd
      obtain ⟨s1_own, _, hnd⟩ := bind_eq_ok_elim hnd
      obtain ⟨⟨s_cache, back_cache⟩, _, hnd⟩ := bind_eq_ok_elim hnd
      obtain ⟨s1_cache, _, hnd⟩ := bind_eq_ok_elim hnd
      obtain ⟨⟨s_rt, back_rt⟩, hmut_rt, hnd⟩ := bind_eq_ok_elim hnd
      obtain ⟨s1_rt, hfill_rt, hnd⟩ := bind_eq_ok_elim hnd
      obtain ⟨⟨s_d, back_d⟩, _, hnd⟩ := bind_eq_ok_elim hnd
      obtain ⟨s1_d, _, hnd⟩ := bind_eq_ok_elim hnd
      simp only [Result.ok.injEq] at hnd
      subst hnd
      have hmut_rt_eq : (s_rt, back_rt) = (arenas.routers6.to_slice, LinkLayerState.arrayMutBack arenas.routers6) := by
        have hm := LinkLayerState.array_as_mut_eq arenas.routers6
        rw [LinkLayerState.mem_routers_mut, hm, Result.ok.injEq] at hmut_rt
        exact hmut_rt.symm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmut_rt_eq
      obtain ⟨rt_filled, hrt_ok, _, hrt_val⟩ := ok_of_spec
        (core.slice.Slice.fill.spec fictionet_layer_link.nd.Router6.Insts.CoreCloneClone
          arenas.routers6.to_slice fictionet_layer_link.nd.NO_ROUTER6
          (LinkLayerState.router6_clone_eq fictionet_layer_link.nd.NO_ROUTER6))
      rw [hrt_ok, Result.ok.injEq] at hfill_rt
      subst hfill_rt
      simp only [Slice.length, Std.Array.val_to_slice, arenas.routers6.property] at hrt_val
      have hrt_rep : (LinkLayerState.arrayMutBack arenas.routers6 rt_filled).val =
          List.replicate 2 fictionet_layer_link.nd.NO_ROUTER6 := by
        rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hrt_val]; simp)]
        simpa using hrt_val
      exact ⟨rfl, rfl, hnb_rep, rfl, rfl, hrt_rep, rfl, rfl, rfl⟩

private theorem set_ipv4_broadcasts_noop_on_fresh (link : ArrayLink)
    (hblen : link.broadcasts_len = 0#usize)
    (hnb : link.neighbours.val = List.replicate 8 fictionet_layer_link.NO_NEIGHBOUR)
    (hnbu : link.neighbours_used = 0#usize)
    (harp : link.arp_due = core.num.U64.MAX)
    (broadcasts : Slice U32) (hempty : broadcasts.val = []) :
    fictionet_layer_link.Link.set_ipv4_broadcasts LinkMem link broadcasts =
      ok link := by
  have hno_nb : fictionet_layer_link.NO_NEIGHBOUR.address = 0#u32 ∧
      fictionet_layer_link.NO_NEIGHBOUR.kept = .Empty ∧
      fictionet_layer_link.NO_NEIGHBOUR.want = .No := by
    unfold fictionet_layer_link.NO_NEIGHBOUR; exact ⟨rfl, rfl, rfl⟩
  have hlen_nb : ∀ (l : ArrayLink),
      fictionet_layer_link.Link.neighbours_len LinkMem l = ok 8#usize := by
    intro l
    unfold fictionet_layer_link.Link.neighbours_len
    change (do let s ← ok l.neighbours.to_slice; ok (Slice.len s)) = ok 8#usize
    simp only [Std.bind_ok, Result.ok.injEq]
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Std.Array.val_to_slice, l.neighbours.property]
  have hloop0 : fictionet_layer_link.Link.set_ipv4_broadcasts_loop0
      link.broadcasts_capacity broadcasts link.ipv4_broadcasts.to_slice 0#usize =
      ok (link.ipv4_broadcasts.to_slice, 0#usize) := by
    rw [fictionet_layer_link.Link.set_ipv4_broadcasts_loop0]
    have hlen0 : Slice.len broadcasts = 0#usize := by
      apply UScalar.eq_of_val_eq
      simp [Slice.len, hempty]
    rw [hlen0]
    simp
  have hback_id : LinkLayerState.arrayMutBack link.ipv4_broadcasts link.ipv4_broadcasts.to_slice =
      link.ipv4_broadcasts := by
    apply Std.Array.ext
    simp [Std.Array.val_to_slice, link.ipv4_broadcasts.property]
  have hloop1 : fictionet_layer_link.Link.set_ipv4_broadcasts_loop1 LinkMem
      link.medium link.receive_limit link.device_mtu link.address link.addresses link.addresses_len
      link.ipv4_broadcasts link.broadcasts_capacity 0#usize link.neighbours 0#usize
      link.neighbour_hint link.keep_ms link.unreachable_ms link.nd link.owed link.owed_start
      link.owed_len link.owed_up link.owed_up_start link.owed_up_len link.upward_notices
      link.now link.due link.arp_due link.deferred link.last_deferral link.prior_deferral 0#usize =
      ok (link.medium, link.receive_limit, link.device_mtu, link.address, link.addresses, link.addresses_len,
          link.ipv4_broadcasts, link.broadcasts_capacity, 0#usize, link.neighbours, 0#usize,
          link.neighbour_hint, link.keep_ms, link.unreachable_ms, link.nd, link.owed,
          link.owed_start, link.owed_len, link.owed_up, link.owed_up_start, link.owed_up_len,
          link.upward_notices, link.now, link.due, link.arp_due, link.deferred, link.last_deferral,
          link.prior_deferral) := by
    rw [fictionet_layer_link.Link.set_ipv4_broadcasts_loop1]
    simp
  have htrim : ∀ (l : ArrayLink), l.neighbours_used = 0#usize →
      fictionet_layer_link.Link.trim_neighbours LinkMem l = ok l := by
    intro l hu0
    unfold fictionet_layer_link.Link.trim_neighbours
    change (do let s ← ok l.neighbours.to_slice; let i ← fictionet_layer_link.Link.trim_neighbours_loop l.neighbours_used s; ok { l with neighbours_used := i }) = ok l
    simp only [Std.bind_ok, hu0]
    rw [fictionet_layer_link.Link.trim_neighbours_loop]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, Result.ok.injEq]
    cases l
    simp_all
  have hloop_arp : ∀ (rem : Nat) (idx : Usize), idx.val + rem = 8 →
      fictionet_layer_link.Link.next_arp_loop LinkMem
        link.medium link.receive_limit link.device_mtu link.address link.addresses link.addresses_len
        link.ipv4_broadcasts link.broadcasts_capacity 0#usize link.neighbours 0#usize
        link.neighbour_hint link.keep_ms link.unreachable_ms link.nd link.owed link.owed_start
        link.owed_len link.owed_up link.owed_up_start link.owed_up_len link.upward_notices
        link.now link.due link.arp_due link.deferred link.last_deferral link.prior_deferral 8#usize
        core.num.U64.MAX idx = ok core.num.U64.MAX := by
    intro rem
    induction rem with
    | zero =>
      intro idx hsum
      have hnot : ¬ (idx < 8#usize) := by intro hlt; have : idx.val < 8 := hlt; omega
      rw [fictionet_layer_link.Link.next_arp_loop]
      simp [hnot]
    | succ rem ih =>
      intro idx hsum
      have hlt8 : idx.val < 8 := by omega
      have hlt_u : idx < 8#usize := hlt8
      obtain ⟨n1, hn1, hn1v⟩ := ok_of_spec
        (Slice.index_usize_spec link.neighbours.to_slice idx
          (by simp [Slice.length, Std.Array.val_to_slice, link.neighbours.property]; exact hlt8))
      have hn1v' : n1 = link.neighbours.val[idx.val]'(by rw [link.neighbours.property]; exact hlt8) := by
        simpa [Std.Array.val_to_slice] using hn1v
      have hn1_eq : n1 = fictionet_layer_link.NO_NEIGHBOUR := by
        have hget : link.neighbours.val[idx.val]? = some n1 := by
          rw [List.getElem?_eq_getElem (by rw [link.neighbours.property]; exact hlt8), hn1v']
        rw [hnb, List.getElem?_replicate] at hget
        simp only [hlt8, ↓reduceIte, Option.some.injEq] at hget
        exact hget.symm
      obtain ⟨idx1, hidx1, hidx1v⟩ := ok_of_spec
        (Usize.add_spec (x := idx) (y := 1#usize) (by scalar_tac))
      have hidx1_eq : idx1.val = idx.val + 1 := by
        have h1 : (1#usize : Usize).val = 1 := rfl; omega
      have href_nb : Std.Array.Insts.CoreConvertAsRefSlice.as_ref link.neighbours =
          ok link.neighbours.to_slice := rfl
      rw [fictionet_layer_link.Link.next_arp_loop]
      simp only [hlt_u, ↓reduceIte]
      rw [href_nb, Std.bind_ok, hn1, Std.bind_ok, hn1_eq, hno_nb.2.1, hno_nb.2.2]
      simp only [Std.bind_ok, Bool.and_self, Bool.false_eq_true, ↓reduceIte, hidx1]
      exact ih idx1 (by omega)
  unfold fictionet_layer_link.Link.set_ipv4_broadcasts fictionet_layer_link.Link.next_arp
  have hmut : LinkMem.coreconvertAsMutSelf_AddressesSliceU32Inst.as_mut link.ipv4_broadcasts =
      ok (link.ipv4_broadcasts.to_slice, LinkLayerState.arrayMutBack link.ipv4_broadcasts) := rfl
  rw [hmut, Std.bind_ok]
  simp only [Std.uncurry_apply_pair]
  rw [hloop0, Std.bind_ok]
  simp only [Std.uncurry_apply_pair, hback_id, hnbu]
  rw [hloop1, Std.bind_ok]
  simp only [Std.uncurry_apply_pair]
  rw [htrim _ rfl, Std.bind_ok, hlen_nb, Std.bind_ok, hloop_arp 8 0#usize rfl]
  cases link
  simp_all

/-- With every router place empty, `default_router` answers none (0). -/
theorem default_router_zero_of_empty (nd_st : fictionet_layer_link.nd.Nd
    fictionet_layer_link.memory.Arrays
    (Std.Array U32 4#usize) (Std.Array fictionet_layer_link.Neighbour 8#usize)
    (Std.Array fictionet_layer_link.nd.Own 4#usize)
    (Std.Array fictionet_layer_link.nd.Neighbour6 8#usize)
    (Std.Array fictionet_layer_link.nd.Router6 2#usize) (Std.Array fictionet_layer_link.nd.Dest6 8#usize)
    (Std.Array fictionet_layer_link.Owed 8#usize)
    (Std.Array fictionet_layer_link.OwedUp 32#usize))
    (hrt : nd_st.routers.val = List.replicate 2 fictionet_layer_link.nd.NO_ROUTER6)
    {out : U128}
    (hok : fictionet_layer_link.nd.Nd.default_router LinkMem nd_st = ok out) :
    out = 0#u128 := by
  have hno_rt : fictionet_layer_link.nd.NO_ROUTER6.address = 0#u128 := by
    unfold fictionet_layer_link.nd.NO_ROUTER6; rfl
  have hlen_rt : fictionet_layer_link.nd.Nd.routers_len LinkMem nd_st = ok 2#usize := by
    unfold fictionet_layer_link.nd.Nd.routers_len
    change (do let s ← ok nd_st.routers.to_slice; ok (Slice.len s)) = ok 2#usize
    simp only [Std.bind_ok, Result.ok.injEq]
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Std.Array.val_to_slice, nd_st.routers.property]
  have hreach_zero : ∀ (rem : Nat) (idx : Usize) (res : U128), idx.val + rem = 2 →
      fictionet_layer_link.nd.Nd.reachable_router_loop LinkMem nd_st 2#usize idx = ok res →
      res = 0#u128 := by
    intro rem
    induction rem with
    | zero =>
      intro idx res hsum hcall
      have hnot : ¬ (idx < 2#usize) := by intro hlt; have : idx.val < 2 := hlt; omega
      rw [fictionet_layer_link.nd.Nd.reachable_router_loop] at hcall
      simp [hnot] at hcall
      exact hcall.symm
    | succ rem ih =>
      intro idx res hsum hcall
      have hlt2 : idx.val < 2 := by omega
      have hlt_u : idx < 2#usize := hlt2
      rw [fictionet_layer_link.nd.Nd.reachable_router_loop] at hcall
      simp only [hlt_u, ↓reduceIte] at hcall
      obtain ⟨s, hs, hcall⟩ := bind_eq_ok_elim hcall
      have hs_eq : s = nd_st.routers.to_slice := by
        change LinkMem.coreconvertAsRefSelf_Routers6SliceRouter6Inst.as_ref nd_st.routers = ok s at hs
        rw [LinkLayerState.mem_routers_ref, Result.ok.injEq] at hs
        exact hs.symm
      subst hs_eq
      obtain ⟨r, hr, hcall⟩ := bind_eq_ok_elim hcall
      obtain ⟨r', hr', hr'v⟩ := ok_of_spec
        (Slice.index_usize_spec nd_st.routers.to_slice idx
          (by simp [Slice.length, Std.Array.val_to_slice, nd_st.routers.property]; omega))
      rw [hr', Result.ok.injEq] at hr; subst hr
      have hr'v' : r' = nd_st.routers.val[idx.val]'(by rw [nd_st.routers.property]; exact hlt2) := by
        simpa [Std.Array.val_to_slice] using hr'v
      have hr_addr : r'.address = 0#u128 := by
        have hget : nd_st.routers.val[idx.val]? = some r' := by
          rw [List.getElem?_eq_getElem (by rw [nd_st.routers.property]; exact hlt2), hr'v']
        rw [hrt, List.getElem?_replicate] at hget
        simp only [hlt2, ↓reduceIte, Option.some.injEq] at hget
        rw [← hget]; exact hno_rt
      obtain ⟨o_res, _, hcall⟩ := bind_eq_ok_elim hcall
      simp only [hr_addr, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hcall
      obtain ⟨idx1, hidx1, hcall⟩ := bind_eq_ok_elim hcall
      obtain ⟨idx1', hidx1', hidx1'v⟩ := ok_of_spec
        (Usize.add_spec (x := idx) (y := 1#usize) (by scalar_tac))
      rw [hidx1', Result.ok.injEq] at hidx1; subst hidx1
      have h1 : (1#usize : Usize).val = 1 := rfl
      exact ih idx1' res (by omega) hcall
  have hany_zero : ∀ (rem : Nat) (idx : Usize) (res : U128), idx.val + rem = 2 →
      fictionet_layer_link.nd.Nd.any_router_loop nd_st.routers.to_slice idx = ok res →
      res = 0#u128 := by
    intro rem
    induction rem with
    | zero =>
      intro idx res hsum hcall
      have hlen_sl : Slice.len nd_st.routers.to_slice = 2#usize := by
        apply UScalar.eq_of_val_eq
        simp [Slice.len, Std.Array.val_to_slice, nd_st.routers.property]
      have hnot : ¬ (idx < 2#usize) := by intro hlt; have : idx.val < 2 := hlt; omega
      rw [fictionet_layer_link.nd.Nd.any_router_loop] at hcall
      simp [hlen_sl, hnot] at hcall
      exact hcall.symm
    | succ rem ih =>
      intro idx res hsum hcall
      have hlt2 : idx.val < 2 := by omega
      have hlt_u : idx < 2#usize := hlt2
      have hlen_sl : Slice.len nd_st.routers.to_slice = 2#usize := by
        apply UScalar.eq_of_val_eq
        simp [Slice.len, Std.Array.val_to_slice, nd_st.routers.property]
      rw [fictionet_layer_link.nd.Nd.any_router_loop] at hcall
      simp only [hlen_sl, hlt_u, ↓reduceIte] at hcall
      obtain ⟨r, hr, hcall⟩ := bind_eq_ok_elim hcall
      obtain ⟨r', hr', hr'v⟩ := ok_of_spec
        (Slice.index_usize_spec nd_st.routers.to_slice idx
          (by simp [Slice.length, Std.Array.val_to_slice, nd_st.routers.property]; omega))
      rw [hr', Result.ok.injEq] at hr; subst hr
      have hr'v' : r' = nd_st.routers.val[idx.val]'(by rw [nd_st.routers.property]; exact hlt2) := by
        simpa [Std.Array.val_to_slice] using hr'v
      have hr_addr : r'.address = 0#u128 := by
        have hget : nd_st.routers.val[idx.val]? = some r' := by
          rw [List.getElem?_eq_getElem (by rw [nd_st.routers.property]; exact hlt2), hr'v']
        rw [hrt, List.getElem?_replicate] at hget
        simp only [hlt2, ↓reduceIte, Option.some.injEq] at hget
        rw [← hget]; exact hno_rt
      simp only [hr_addr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hcall
      obtain ⟨idx1, hidx1, hcall⟩ := bind_eq_ok_elim hcall
      obtain ⟨idx1', hidx1', hidx1'v⟩ := ok_of_spec
        (Usize.add_spec (x := idx) (y := 1#usize) (by scalar_tac))
      rw [hidx1', Result.ok.injEq] at hidx1; subst hidx1
      have h1 : (1#usize : Usize).val = 1 := rfl
      exact ih idx1' res (by omega) hcall
  unfold fictionet_layer_link.nd.Nd.default_router
    fictionet_layer_link.nd.Nd.reachable_router at hok
  rw [hlen_rt, Std.bind_ok] at hok
  obtain ⟨reach, hreach, hok⟩ := bind_eq_ok_elim hok
  have hr0 := hreach_zero 2 0#usize reach rfl hreach
  subst hr0
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hok
  unfold fictionet_layer_link.nd.Nd.any_router at hok
  rw [LinkLayerState.mem_routers_ref, Std.bind_ok] at hok
  exact hany_zero 2 0#usize out rfl hok

theorem ip_new_initial_fields (mtu : Usize) (ip : ArrayIp)
    (hnew : fictionet_layer_ip.Ip.new IpMem (stackIpConfig mtu false) stackIpLimits stackIpArenas =
      ok (some ip)) :
    ip.host.v4_len = 0#usize ∧
    ip.host.v6_len = 0#usize ∧
    ip.host.config = stackIpConfig mtu false ∧
    ip.host.icmp.len = 0#usize ∧
    ip.host.routes4_len = 0#usize ∧ ip.host.routes6_len = 0#usize ∧
    ip.host.last4 = (0#u32, none) ∧ ip.host.last4_until = core.num.U64.MAX ∧
    ip.host.last6 = (0#u128, 0#u128, none) ∧ ip.host.last6_until = core.num.U64.MAX := by
  cases (IpEffect.ip_new_effect IpMem _ _ _ _).mp hnew with
  | created _ _ icmpNew hostNew _ hostEq _ =>
    obtain ⟨_, host⟩ := (IpEffect.host_new_effect IpMem _ _ _ _ _ _ _ _).mp hostNew
    obtain ⟨_, owed⟩ := (IpEffect.icmp_new_effect IpMem _ _ _ _).mp icmpNew
    rw [hostEq, host.outEq]
    simp [IpEffect.hostNewState, owed.lenEq]

private theorem ip_build_of_ip_new_and_configured (mtu : Usize) (loopback : Bool) (ip ip_cfg : ArrayIp)
    (hmtu_lo : FictionetSpec.Ip.ipv4MinReassembly ≤ mtu.val)
    (hmtu_hi : mtu.val ≤ fictionet_layer_ip.icmp.MESSAGE_MAX.val)
    (hnew : fictionet_layer_ip.Ip.new IpMem (stackIpConfig mtu loopback) stackIpLimits stackIpArenas =
      ok (some ip))
    (hcfg : fictionet_layer_ip.Ip.configured IpMem ip = ok ip_cfg) :
    fictionet_layer_ip.Ip.build IpMem (stackIpConfig mtu loopback) stackIpLimits stackIpArenas
      (emptySlice fictionet_layer_ip.Cidr4)
      (emptySlice fictionet_layer_ip.Cidr6)
      (emptySlice U32)
      (emptySlice U128) = ok (some ip_cfg) := by
  have hlo : 576 ≤ mtu.val := by
    unfold FictionetSpec.Ip.ipv4MinReassembly at hmtu_lo; exact hmtu_lo
  have hhi : mtu.val ≤ 1500 := by
    have hm : fictionet_layer_ip.icmp.MESSAGE_MAX.val = 1500 := by
      unfold fictionet_layer_ip.icmp.MESSAGE_MAX; rfl
    omega
  obtain ⟨half64, hhalf64, hhalf64v⟩ := ok_of_spec
    (U64.div_spec (x := core.num.U64.MAX) (y := 2#u64) (by decide +revert))
  obtain ⟨halfU, hhalfU, hhalfUv⟩ := ok_of_spec
    (Usize.div_spec (x := core.num.Usize.MAX) (y := 2#usize) (by decide +revert))
  have hmaxU : core.num.Usize.MAX.val = Usize.max := by
    unfold core.num.Usize.MAX; simp only [UScalar.ofNatCore_val_eq]
  have hhalfU2 : 2 ≤ halfU.val := by
    have := Usize.cMax_bound
    have h2v : (2#usize : Usize).val = 2 := rfl
    rw [hhalfUv, hmaxU, h2v]; scalar_tac
  have hlength : fictionet_layer_ip.LENGTH_MAX.val = 65535 := by
    rw [IpEffect.LENGTH_MAX_eq]; rfl
  obtain ⟨lay, hlay⟩ : ∃ lay, fictionet_layer_ip.memory.layout stackIpLimits = ok lay := by
    cases (IpEffect.ip_new_effect IpMem _ _ _ _).mp hnew with
    | created layoutCall _ _ _ _ _ _ => exact ⟨_, layoutCall⟩
  have hdm : lay.data_max.val = 8984 := by
    obtain ⟨_, run⟩ := (IpEffect.layout_effect _ _).mp hlay
    rw [run.data_max_val]
    have hcap : (IpEffect.cappedDataMax stackIpLimits).val = 8984 := by
      unfold IpEffect.cappedDataMax stackIpLimits
      rw [IpEffect.reasm_DATA_MAX_eq]
      simp only [show ¬ (8984#usize > 65472#usize) by decide +revert, ↓reduceIte]
      rfl
    rw [hcap]
  obtain ⟨sum_dm, hsum_dm, hsum_dmv⟩ := ok_of_spec
    (Usize.add_spec (x := lay.data_max) (y := 20#usize) (by scalar_tac))
  have hempty : ∀ α : Type, Slice.len (emptySlice α) = 0#usize := fun α =>
    UScalar.eq_of_val_eq (by simp [emptySlice, Slice.len])

  have hvalid : fictionet_layer_ip.Ip.addrs_valid IpMem
      (emptySlice fictionet_layer_ip.Cidr4) (emptySlice fictionet_layer_ip.Cidr6) = ok true := by
    unfold fictionet_layer_ip.Ip.addrs_valid
    have hl0 : fictionet_layer_ip.Ip.addrs_valid_loop0 (emptySlice fictionet_layer_ip.Cidr4) true 0#usize = ok true := by
      rw [fictionet_layer_ip.Ip.addrs_valid_loop0]
      simp [emptySlice, Slice.len]
    have hl1 : fictionet_layer_ip.Ip.addrs_valid_loop1 (emptySlice fictionet_layer_ip.Cidr6) true 0#usize = ok true := by
      rw [fictionet_layer_ip.Ip.addrs_valid_loop1]
      simp [emptySlice, Slice.len]
    rw [hl0, Std.bind_ok, hl1]
  have hchecks : IpEffect.BuildChecksOk (stackIpConfig mtu loopback) stackIpLimits
      (emptySlice fictionet_layer_ip.Cidr6) lay
      { halfU64 := half64, halfUsize := halfU, dataPlusHdr := sum_dm } :=
    { halfU64Call := hhalf64
      hopPos := by show (64#u8 : U8) ≠ 0#u8; decide
      timeoutPos := by show (60000#u64 : U64) ≠ 0#u64; decide
      timeoutBound := by
        show (60000#u64 : U64).val ≤ half64.val
        have hmax64 : core.num.U64.MAX.val = 18446744073709551615 := by decide +revert
        have h2_64 : (2#u64 : U64).val = 2 := rfl
        have h60 : (60000#u64 : U64).val = 60000 := rfl
        rw [hhalf64v, hmax64, h2_64, h60]
        omega
      expiry4Lo := by
        show fictionet_layer_ip.PATH_MTU_EXPIRY_MS.val ≤ fictionet_layer_ip.PATH_MTU_EXPIRY_MS.val
        exact Nat.le_refl _
      expiry6Lo := by
        show fictionet_layer_ip.PATH_MTU_EXPIRY_MIN6_MS.val ≤ fictionet_layer_ip.PATH_MTU_EXPIRY_MS.val
        unfold fictionet_layer_ip.PATH_MTU_EXPIRY_MIN6_MS fictionet_layer_ip.PATH_MTU_EXPIRY_MS
        decide
      mtuLo := by
        show (IpEffect.buildMinMtu (emptySlice fictionet_layer_ip.Cidr6)).val ≤ mtu.val
        rw [IpEffect.buildMinMtu_val]
        simp only [emptySlice, Slice.from]
        exact hlo
      mtuHi := by
        show mtu.val ≤ fictionet_layer_ip.LENGTH_MAX.val
        omega
      halfUsizeCall := hhalfU
      messagesPos := by show (2#usize : Usize) ≠ 0#usize; decide
      messagesBound := by
        show (2#usize : Usize).val ≤ halfU.val
        exact hhalfU2
      msgBytesLo := by
        show mtu.val ≤ (1500#usize : Usize).val
        exact hhi
      msgBytesHi := by
        show (1500#usize : Usize).val ≤ fictionet_layer_ip.LENGTH_MAX.val
        rw [hlength]; decide
      layoutCall := hlay
      dataPlusHdrCall := by rw [IpEffect.v4_HEADER_eq]; exact hsum_dm
      slotsPos := by show (4#usize : Usize) ≠ 0#usize; decide
      dataFits := by
        show (IpEffect.buildEmtuR mtu).val ≤ sum_dm.val
        rw [IpEffect.buildEmtuR_val, hsum_dmv, hdm]
        have h20 : (20#usize : Usize).val = 20 := rfl
        rw [h20]
        omega
      notAnyIp := rfl }
  exact IpEffect.ip_build_empty_of_new_and_configured IpMem _ _ _ _ _ _ _
    (hempty _) (hempty _) (hempty _) (hempty _) hchecks hvalid hnew hcfg

private abbrev ArrayIpHost :=
  fictionet_layer_ip.Host IpArena
    (Std.Array fictionet_layer_ip.Cidr4 4#usize)
    (Std.Array fictionet_layer_ip.Cidr6 4#usize)
    (Std.Array fictionet_layer_ip.routes.Route4 8#usize)
    (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
    (Std.Array fictionet_layer_ip.reasm.Slot 4#usize)
    (Std.Array U8 40940#usize)
    (Std.Array fictionet_layer_ip.icmp.Message 2#usize)
    (Std.Array U8 3000#usize) (Std.Array fictionet_layer_ip.PathMtu4 61#usize) (Std.Array fictionet_layer_ip.Pmtu6 61#usize)

private theorem config_gw6_zero_id (c : fictionet_layer_ip.Config) (h : c.gateway6 = 0#u128) :
    { c with gateway6 := 0#u128 } = c := by
  cases c; dsimp only at h; subst h; rfl

private theorem host_v4_zero_id (h : ArrayIpHost) (hv4 : h.v4_len = 0#usize) :
    { h with v4_len := 0#usize } = h := by
  cases h; dsimp only at hv4; subst hv4; rfl

private theorem host_v6_zero_id (h : ArrayIpHost) (hv6 : h.v6_len = 0#usize) :
    { h with v6_len := 0#usize } = h := by
  cases h; dsimp only at hv6; subst hv6; rfl

private theorem host_gw6_zero_id (h : ArrayIpHost)
    (hgw6 : h.config.gateway6 = 0#u128)
    (hl6 : h.last6 = (0#u128, 0#u128, none))
    (hl6u : h.last6_until = core.num.U64.MAX) :
    { h with
      config := { h.config with gateway6 := 0#u128 },
      last6 := (0#u128, 0#u128, none),
      last6_until := core.num.U64.MAX } = h := by
  cases h
  dsimp only at hgw6 hl6 hl6u ⊢
  rw [config_gw6_zero_id _ hgw6, hl6, hl6u]

private theorem stack_configure6_preserves (s : Stack)
    (hv6 : s.ip.host.v6_len = 0#usize)
    (hicmp : s.ip.host.icmp.len = 0#usize)
    (hcfg_gw6 : s.ip.host.config.gateway6 = 0#u128)
    (hl6 : s.ip.host.last6 = (0#u128, 0#u128, none))
    (hl6u : s.ip.host.last6_until = core.num.U64.MAX)
    (ha6_len : s.addrs6_len = 0#usize)
    (hgw6 : s.gateway6 = 0#u128)
    (hrt : s.link.nd.routers.val = List.replicate 2 fictionet_layer_link.nd.NO_ROUTER6)
    {self1 : Stack}
    (hc6 : Stack.configure6 s = ok self1) :
    self1.link = s.link ∧ self1.ip = s.ip ∧ self1.last_now = s.last_now := by
  rw [StackEffect.configure6_eq] at hc6
  obtain ⟨host_c6, hc6_loop_call, hc6⟩ := bind_eq_ok_elim hc6
  have hc6_loop : Stack.configure6_loop s.addrs6 0#usize s.link s.ip.host 0#usize = ok s.ip.host := by
    rw [StackEffect.configure6_loop_eq]; simp
  rw [ha6_len, host_v6_zero_id s.ip.host hv6, hc6_loop, Result.ok.injEq] at hc6_loop_call
  subst hc6_loop_call
  obtain ⟨⟨link_c6, gw_c6⟩, hpair_rt, hc6⟩ := bind_eq_ok_elim hc6
  simp only [hgw6, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hpair_rt
  obtain ⟨def_rt, hdef_rt, hpair_rt⟩ := bind_eq_ok_elim hpair_rt
  have hrt0 := default_router_zero_of_empty s.link.nd hrt hdef_rt
  subst hrt0
  have hpair_eq := TcpLayerArrive.ok_inj hpair_rt
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair_eq
  obtain ⟨host1, hhost1, hc6⟩ := bind_eq_ok_elim hc6
  simp only [hicmp, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hhost1
  rw [host_gw6_zero_id s.ip.host hcfg_gw6 hl6 hl6u] at hhost1
  subst hhost1
  obtain ⟨⟨v4_src, v6_src⟩, _, hc6⟩ := bind_eq_ok_elim hc6
  iterate 23 obtain ⟨_, _, hc6⟩ := bind_eq_ok_elim hc6
  have hself1_eq := TcpLayerArrive.ok_inj hc6
  rw [← hself1_eq]
  refine ⟨rfl, ?_, rfl⟩
  cases s.ip; rfl

/-- An accepted link provides the receive-MSS room for IPv4. IPv6 also
requires the enabled-family check before it can deliver a segment. -/
theorem tcp_receive_mss_room_of_link_new
    (config : fictionet_layer_link.memory.Config) (arenas : _)
    (medium : fictionet_layer_link.Medium) (address : Std.Array U8 6#usize)
    (sources : fictionet_layer_link.Sources) (mtu : U32) (link : ArrayLink)
    (network : fictionet_proto_tcp.segment.Network)
    (created : fictionet_layer_link.Link.new LinkMem config arenas medium address sources mtu =
      ok (some link))
    (familyEnabled : match network with
      | .V4 _ _ => True
      | .V6 _ _ => fictionet_layer_link.Link.ipv6_disabled LinkMem link = ok false) :
    12 < (TcpEffect.deviceMss network mtu).val := by
  apply TcpLayerDeviceMss.deviceMss_gt_12_of_net_mtu
  cases network with
  | V4 =>
    exact LinkEffect.link_new_device_mtu_min LinkMem config arenas medium address sources mtu link created
  | V6 =>
    have sameMtu := (LinkEffect.link_new_device_mtu LinkMem config arenas medium address sources mtu link
      created).1
    rw [LinkEffect.ipv6_disabled_eq, sameMtu] at familyEnabled
    have enough := of_decide_eq_false (Result.ok_injective familyEnabled)
    change ¬ mtu.val < fictionet_layer_link.nd.MIN_LINK_MTU.val at enough
    simpa [fictionet_layer_link.nd.MIN_LINK_MTU] using Nat.le_of_not_gt enough

/-- **`Stack.new` ↔ `Link.new` + `Ip.build` constructor decomposition**:
whenever `Stack.new medium address mtu sources 0#u64 = ok (some st)` and `mtu` lies
in `[ipv4MinReassembly, MESSAGE_MAX]`, `st.link` is built by `Link.new` on
`Config.DEFAULT` and `st.ip` is built by `Ip.build` on `stackIpConfig mtu false` with
empty initial CIDR/group slices. -/
theorem stack_new_parts
    (medium : fictionet_layer_link.Medium)
    (address : Std.Array U8 6#usize)
    (mtu : Usize)
    (sources : fictionet_layer_link.Sources)
    (st : Stack)
    (hmtu_lo : FictionetSpec.Ip.ipv4MinReassembly ≤ mtu.val)
    (hmtu_hi : mtu.val ≤ fictionet_layer_ip.icmp.MESSAGE_MAX.val)
    (start : Stack.new medium address mtu sources 0#u64 = ok (some st)) :
    (∃ larenas,
      fictionet_layer_link.memory.ArenasArraysArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32.arrays =
        ok larenas ∧
      fictionet_layer_link.Link.new LinkMem fictionet_layer_link.memory.Config.DEFAULT
        larenas medium address sources (UScalar.cast .U32 mtu) = ok (some st.link)) ∧
    fictionet_layer_ip.Ip.build IpMem (stackIpConfig mtu false) stackIpLimits stackIpArenas
      (emptySlice fictionet_layer_ip.Cidr4)
      (emptySlice fictionet_layer_ip.Cidr6)
      (emptySlice U32)
      (emptySlice U128) = ok (some st.ip) ∧
    st.last_now = 0#u64 ∧
    ∃ ip, fictionet_layer_ip.Ip.new IpMem (stackIpConfig mtu false) stackIpLimits stackIpArenas =
      ok (some ip) ∧ fictionet_layer_ip.Ip.configured IpMem ip = ok st.ip := by
  rw [StackEffect.new_eq] at start
  obtain ⟨maxMtu, _, start⟩ := bind_eq_ok_elim start
  obtain ⟨maxUsize, _, start⟩ := bind_eq_ok_elim start
  split at start
  · simp at start
  · obtain ⟨mtu32, hmtu32, start⟩ := bind_eq_ok_elim start
    simp only [lift, Result.ok.injEq] at hmtu32
    subst hmtu32
    obtain ⟨o_link, hll, start⟩ := bind_eq_ok_elim start
    cases o_link with
    | none => simp at start
    | some link =>
      simp only at start
      obtain ⟨o_ip, hipl, start⟩ := bind_eq_ok_elim start
      cases o_ip with
      | none => simp at start
      | some ip =>
        simp only at start
        unfold link_layer at hll
        obtain ⟨larenas, hlarenas, hlink_new⟩ := bind_eq_ok_elim hll
        obtain ⟨hl_alen, hl_bcast, hl_nb, hl_nbu, hl_own, hl_rt, hl_up, hl_now, hl_arp⟩ :=
          link_new_initial_fields larenas medium address sources (UScalar.cast .U32 mtu) link hlink_new
        unfold ip_layer at hipl
        have hlim_eq : fictionet_layer_ip.memory.Limits.new
            fictionet_layer_ip.icmp.MESSAGE_MAX 8984#usize = ok stackIpLimits := by
          unfold fictionet_layer_ip.memory.Limits.new fictionet_layer_ip.ADDRESSES
            fictionet_layer_ip.routes.ROUTES fictionet_layer_ip.reasm.SLOTS
            fictionet_layer_ip.icmp.QUEUE fictionet_layer_ip.icmp.MESSAGE_MAX
            stackIpLimits
          rfl
        have hcfg_eq : fictionet_layer_ip.Config.new mtu = ok (stackIpConfig mtu false) := rfl
        rw [StackDifftest.REASSEMBLY_DATA_eq, Std.bind_ok, hlim_eq, Std.bind_ok] at hipl
        obtain ⟨reassembles, _, hipl⟩ := bind_eq_ok_elim hipl
        rcases reassembles with _ | _
        · simp at hipl
        simp only [↓reduceIte] at hipl
        rw [hcfg_eq, Std.bind_ok] at hipl
        change fictionet_layer_ip.Ip.new IpMem (stackIpConfig mtu false) stackIpLimits stackIpArenas =
          ok (some ip) at hipl
        obtain ⟨hip_v4, hip_v6, hip_cfg, hip_icmp, hip_r4, hip_r6, hip_l4, hip_l4u, hip_l6, hip_l6u⟩ :=
          ip_new_initial_fields mtu ip hipl
        have hadv : fictionet_layer_link.Link.advance LinkMem link 0#u64 = ok link := by
          unfold fictionet_layer_link.Link.advance
          rw [Machines.call_time_eq, Machines.callNow_of_lt (by simp [U64.max_eq])]
          simp [hl_now]
        rw [hadv] at start
        simp only [Std.bind_ok] at start
        obtain ⟨⟨accepted, stack_out⟩, hconf, start⟩ := bind_eq_ok_elim start
        change ok (some stack_out) = ok (some st) at start
        simp only [Result.ok.injEq, Option.some.injEq] at start
        subst start
        rw [StackEffect.configure_eq] at hconf
        have himax_eq : IFACE_MAX_ADDR_COUNT = ok 8#usize := by
          unfold IFACE_MAX_ADDR_COUNT fictionet_layer_ip.ADDRESSES
          obtain ⟨v, hv, hvv⟩ := ok_of_spec
            (Usize.mul_spec (x := 2#usize) (y := 4#usize) (by scalar_tac))
          rw [hv, Result.ok.injEq]
          exact UScalar.eq_of_val_eq (by simpa using hvv)
        have hcount0 : address_count 0#usize = ok 0#usize := by
          unfold address_count
          rw [himax_eq, Std.bind_ok]
          have h8 : (0#usize < 8#usize) = true := by decide
          simp only [h8, ↓reduceIte]
        have hidx_empty : ∀ {α : Type} (a : Std.Array α 8#usize),
            core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeToUsizeSlice α)) a { «end» := 0#usize } =
              ok (emptySlice α) := by
          intro α a
          have hidx : core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeToUsizeSlice α)) a { «end» := 0#usize } =
              core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := 0#usize } a.to_slice := rfl
          obtain ⟨s0, hs0, hs0v⟩ := ok_of_spec
            (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := 0#usize }
              a.to_slice (by simp [Slice.length, Std.Array.val_to_slice]))
          rw [hidx, hs0]
          congr 1
          apply Aeneas.Std.Slice.ext
          rw [hs0v.1]
          simp [emptySlice, List.slice]
        have hvalid_empty : fictionet_layer_ip.Ip.addrs_valid IpMem
            (emptySlice fictionet_layer_ip.Cidr4) (emptySlice fictionet_layer_ip.Cidr6) = ok true := by
          unfold fictionet_layer_ip.Ip.addrs_valid
          have hl0 : fictionet_layer_ip.Ip.addrs_valid_loop0 (emptySlice fictionet_layer_ip.Cidr4) true
              0#usize = ok true := by
            rw [fictionet_layer_ip.Ip.addrs_valid_loop0]
            simp [emptySlice, Slice.len]
          have hl1 : fictionet_layer_ip.Ip.addrs_valid_loop1 (emptySlice fictionet_layer_ip.Cidr6) true
              0#usize = ok true := by
            rw [fictionet_layer_ip.Ip.addrs_valid_loop1]
            simp [emptySlice, Slice.len]
          rw [hl0, Std.bind_ok, hl1]
        rw [hcount0, Std.bind_ok, Std.bind_ok, hidx_empty, Std.bind_ok, hidx_empty, Std.bind_ok,
          hvalid_empty, Std.bind_ok] at hconf
        simp only [↓reduceIte] at hconf
        have hc0 : Stack.configure_loop0 link = ok
            (link.medium, link.receive_limit, link.device_mtu, link.address, link.addresses, link.addresses_len,
             link.ipv4_broadcasts, link.broadcasts_capacity, link.broadcasts_len,
             link.neighbours, link.neighbours_used, link.neighbour_hint, link.keep_ms, link.unreachable_ms, link.nd,
             link.owed, link.owed_start, link.owed_len, link.owed_up, link.owed_up_start,
             link.owed_up_len, link.upward_notices, link.now, link.due, link.arp_due, link.deferred,
             link.last_deferral, link.prior_deferral) := by
          rw [StackEffect.configure_loop0_eq]
          simp [hl_alen]
        obtain ⟨⟨m0, rlim0, dmtu0, a0, a1, i0, a2, ibc0, ibl0, a3, nbu0, nbh0, i1, i_unr, n0, a4, i2, i3, a5, i4, i5, unot0, i6, i7, i8, d0, d1, d2⟩, hc0_call, hconf⟩ :=
          bind_eq_ok_elim hconf
        have hc1 : Stack.configure_loop1
            (Std.Array.repeat 8#usize fictionet_layer_ip.NO_CIDR4) 0#usize
            ip.host link (Std.Array.repeat 4#usize 0#u32) 0#usize 0#usize =
            ok (ip.host, link, Std.Array.repeat 4#usize 0#u32, 0#usize) := by
          rw [StackEffect.configure_loop1_eq]
          simp
        obtain ⟨⟨host0, link0, bcast1, bcastCount⟩, hc1_call, hconf⟩ := bind_eq_ok_elim hconf
        rw [hc0, Result.ok.injEq] at hc0_call
        rcases hc0_call with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl⟩
        rw [host_v4_zero_id ip.host hip_v4, hc1, Result.ok.injEq] at hc1_call
        rcases hc1_call with ⟨rfl, rfl, rfl, rfl⟩
        obtain ⟨bcastSlice, hbcast_slice, hconf⟩ := bind_eq_ok_elim hconf
        have hbcast_empty : bcastSlice.val = [] := by
          have hidx : core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeToUsizeSlice U32)) (Std.Array.repeat 4#usize 0#u32)
              { «end» := 0#usize } =
              core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := 0#usize }
                (Std.Array.repeat 4#usize 0#u32).to_slice := rfl
          rw [hidx] at hbcast_slice
          obtain ⟨s0, hs0, hs0v⟩ := ok_of_spec
            (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := 0#usize }
              (Std.Array.repeat 4#usize 0#u32).to_slice
              (by simp [Slice.length, Std.Array.val_to_slice]))
          rw [hs0, Result.ok.injEq] at hbcast_slice
          rw [← hbcast_slice]
          simpa using hs0v.1
        obtain ⟨link1, hbcast_call, hconf⟩ := bind_eq_ok_elim hconf
        rw [set_ipv4_broadcasts_noop_on_fresh link hl_bcast hl_nb hl_nbu hl_arp bcastSlice hbcast_empty,
          Result.ok.injEq] at hbcast_call
        subst hbcast_call
        have hc2 : Stack.configure_loop2
            (Std.Array.repeat 8#usize fictionet_layer_ip.NO_CIDR6) 0#u64 0#usize link 0#usize =
            ok link := by
          rw [StackEffect.configure_loop2_eq]
          simp
        obtain ⟨link2, hc2_call, hconf⟩ := bind_eq_ok_elim hconf
        rw [hc2, Result.ok.injEq] at hc2_call
        subst hc2_call
        have hc3 : Stack.configure_loop3
            (Std.Array.repeat 8#usize fictionet_layer_ip.NO_CIDR6) 0#u64 0#usize link 0#usize = ok
            (link.medium, link.receive_limit, link.device_mtu, link.address, link.addresses, link.addresses_len,
             link.ipv4_broadcasts, link.broadcasts_capacity, link.broadcasts_len,
             link.neighbours, link.neighbours_used, link.neighbour_hint, link.keep_ms, link.unreachable_ms, link.nd.own,
             link.nd.own_len, link.nd.cache, link.nd.routers,
             link.nd.base_reachable_ms, link.nd.reachable_ms, link.nd.retrans_ms,
             link.nd.cur_hop_limit, link.nd.link_mtu, link.nd.dad_transmits,
             link.nd.solicitations, link.nd.solicit_at,
             link.nd.random, link.nd.nonces, link.nd.generation, link.nd.dests, link.nd.enabled,
             link.nd.enabled_at, link.nd.rs_delay, link.nd.last_rs, link.nd.ns_unheld,
             link.nd.dest_next, link.owed, link.owed_start, link.owed_len,
             link.owed_up, link.owed_up_start, link.owed_up_len, link.upward_notices, link.now, link.due,
             link.arp_due, link.deferred, link.last_deferral, link.prior_deferral) := by
          rw [StackEffect.configure_loop3_eq]
          simp [hl_own]
        obtain ⟨⟨m1, rlim1, dmtu1, a6, a7, i9, a8, ibc1, ibl1, a9, nbu1, nbh1, i10, i10_unr, a10, i11, a11, a12, i12, i13, i14, i15,
                 i16, i17, l, i18, i19, i20, i21, a13, e, i22, i23, w1, w2, i24, a14, i25,
                 i26, a15, i27, i28, unot1, i29, i30, i31, d3, d4, d5⟩, hc3_call, hconf⟩ :=
          bind_eq_ok_elim hconf
        have hip_gw4_id :
            ({ ip with host := { ip.host with config := { ip.host.config with gateway4 := 0#u32 } } } :
              ArrayIp) = ip := by
          cases ip with
          | mk hst rsm =>
            congr 1
            cases hst
            dsimp only at hip_cfg ⊢
            subst hip_cfg
            rfl
        have hhost_gw4_id :
            ({ ip.host with config := { ip.host.config with gateway4 := Routing.NONE.gateway4 } } :
              ArrayIpHost) = ip.host := by
          have none4 : Routing.NONE.gateway4 = 0#u32 := by unfold Routing.NONE; rfl
          rw [none4]
          exact congrArg (·.host) hip_gw4_id
        obtain ⟨host1, hinstall, hconf⟩ := bind_eq_ok_elim hconf
        rw [hhost_gw4_id, NetInstallRoutes.install_routes_none_id ip.host hip_r4 hip_r6 hip_l4 hip_l4u
          hip_l6 hip_l6u, Result.ok.injEq] at hinstall
        subst hinstall
        obtain ⟨ip_cfg, hip_configured, hconf⟩ := bind_eq_ok_elim hconf
        change fictionet_layer_ip.Ip.configured IpMem ip = ok ip_cfg at hip_configured
        rw [hc3, Result.ok.injEq] at hc3_call
        rcases hc3_call with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        have hip_cfg_props :
            ip_cfg.host.v6_len = 0#usize ∧
            ip_cfg.host.icmp.len = 0#usize ∧
            ip_cfg.host.config = stackIpConfig mtu false ∧
            ip_cfg.host.last6 = (0#u128, 0#u128, none) ∧
            ip_cfg.host.last6_until = core.num.U64.MAX := by
          obtain ⟨_, configured⟩ := IpEffect.configured_to_run _ _ _ hip_configured
          rw [configured.outEq]
          exact ⟨hip_v6, hip_icmp, hip_cfg, rfl, rfl⟩
        obtain ⟨hcfg_v6, hcfg_icmp, hcfg_c, hcfg_l6, hcfg_l6u⟩ := hip_cfg_props
        obtain ⟨self1, hc6, hconf⟩ := bind_eq_ok_elim hconf
        have hcfg_gw6 : ip_cfg.host.config.gateway6 = 0#u128 := by rw [hcfg_c]; rfl
        obtain ⟨hself1_link, hself1_ip, hself1_now⟩ :=
          stack_configure6_preserves _ hcfg_v6 hcfg_icmp hcfg_gw6 hcfg_l6 hcfg_l6u rfl (by unfold Routing.NONE; rfl) hl_rt hc6
        obtain ⟨self2, hself2, hconf⟩ := bind_eq_ok_elim hconf
        have hnot_up : ¬ (self1.link.owed_up_len > 0#usize) := by
          rw [hself1_link, hl_up]; decide +revert
        simp only [hnot_up, ↓reduceIte, Result.ok.injEq] at hself2
        subst hself2
        rw [StackEffect.sync_link_due_eq] at hconf
        have hst_fields : stack_out.link = self1.link ∧ stack_out.ip = self1.ip ∧ stack_out.last_now = self1.last_now := by
          by_cases hlt_due : self1.link.due < self1.link.arp_due
          · simp only [hlt_due, ↓reduceIte, Std.bind_ok, Result.ok.injEq, Prod.mk.injEq] at hconf
            rw [← hconf.2]; exact ⟨rfl, rfl, rfl⟩
          · simp only [hlt_due, ↓reduceIte, Std.bind_ok, Result.ok.injEq, Prod.mk.injEq] at hconf
            rw [← hconf.2]; exact ⟨rfl, rfl, rfl⟩
        rw [hst_fields.1, hself1_link, hst_fields.2.1, hself1_ip, hst_fields.2.2, hself1_now]
        exact ⟨⟨larenas, hlarenas, hlink_new⟩,
          ip_build_of_ip_new_and_configured mtu false ip ip_cfg hmtu_lo hmtu_hi hipl hip_configured,
          rfl, ip, hipl, hip_configured⟩

/-- The native initialization calls that supply the stack used by `Interface::new`. -/
def netStackNew (medium : fictionet_layer_link.Medium) (address : Std.Array U8 6#usize)
    (mtu : Usize) (loopback : Bool) (sources : fictionet_layer_link.Sources) :
    Result (Option Stack) := do
  let created ← Stack.new medium address mtu sources 0#u64
  match created with
  | none => ok none
  | some initialized =>
    let stack ← Stack.set_loopback initialized loopback
    ok (some stack)

private theorem net_stack_new_parts
    (medium : fictionet_layer_link.Medium) (address : Std.Array U8 6#usize) (mtu : Usize)
    (loopback : Bool) (sources : fictionet_layer_link.Sources) (stack : Stack)
    (mtuLo : FictionetSpec.Ip.ipv4MinReassembly ≤ mtu.val)
    (mtuHi : mtu.val ≤ fictionet_layer_ip.icmp.MESSAGE_MAX.val)
    (run : netStackNew medium address mtu loopback sources = ok (some stack)) :
    (∃ arenas,
      fictionet_layer_link.memory.ArenasArraysArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32.arrays =
        ok arenas ∧
      fictionet_layer_link.Link.new LinkMem fictionet_layer_link.memory.Config.DEFAULT
        arenas medium address sources (UScalar.cast .U32 mtu) = ok (some stack.link)) ∧
    fictionet_layer_ip.Ip.build IpMem (stackIpConfig mtu loopback) stackIpLimits stackIpArenas
      (emptySlice fictionet_layer_ip.Cidr4) (emptySlice fictionet_layer_ip.Cidr6)
      (emptySlice U32) (emptySlice U128) = ok (some stack.ip) := by
  unfold netStackNew at run
  obtain ⟨created, create, finish⟩ := bind_eq_ok_elim run
  cases created with
  | none => simp at finish
  | some before =>
    dsimp only at finish
    rw [StackEffect.set_loopback_eq, Std.bind_ok, Result.ok.injEq, Option.some.injEq] at finish
    subst stack
    obtain ⟨link, _, _, ip, formed, configured⟩ :=
      stack_new_parts medium address mtu sources before mtuLo mtuHi create
    have form := IpLayerBuild.ip_new_with_loopback IpMem (stackIpConfig mtu false)
      stackIpLimits stackIpArenas ip loopback formed
    have cfg : { stackIpConfig mtu false with loopback } = stackIpConfig mtu loopback := rfl
    rw [cfg] at form
    have finish := IpLayerBuild.ip_configured_with_loopback IpMem ip before.ip loopback configured
    exact ⟨link, ip_build_of_ip_new_and_configured mtu loopback
      (IpLayerBuild.withLoopback ip loopback) (IpLayerBuild.withLoopback before.ip loopback) mtuLo mtuHi form finish⟩

/-- Broadcast arena readback derived directly through a native `Stack`: connects
`s.link.ipv4_broadcasts` to `LinkStationSend.wrap_sends` using the live prefix
`s.link.ipv4_broadcasts.val.take s.link.broadcasts_len.val` and preserves
limited broadcast (`255.255.255.255`). -/
theorem stack_wrap_sends_broadcast_readback (s : Stack) (now : U64)
    (rq : fictionet_interface_packets.Frame Std.U32)
    (a : Std.Array U8 4#usize) (out : Slice U8)
    (st : Link.Arp.Station) (tbl : Link.Arp.Table)
    (hd : fictionet_core.layer.Header fictionet_interface_frames.Device)
    (eth : s.link.medium = .Ethernet) (hop : rq.next_hop = .V4 a)
    (answered : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
      LinkMem s.link rq = ok (.Now hd))
    (room : hd.len.val ≤ out.length) (fits : out.length ≤ 1514)
    (hrd : st.hrd = Link.Arp.hrdEthernet) (hw : st.hw = s.link.address.val.map Link.ofWire)
    (individual : (s.link.address.val.getD 0 0#u8).val % 2 = 0)
    (cache : ∀ n ∈ s.link.neighbours.to_slice.val, n.kept = .Resolved → s.link.now.val < n.until.val →
      ∀ b : Std.Array U8 4#usize, core.num.U32.from_be_bytes b = n.address →
        (⟨Link.Eth.etherTypeIPv4, b.val.map Link.ofWire, n.link.val.map Link.ofWire⟩ : Link.Arp.Entry) ∈ tbl)
    (hint_ok : s.link.neighbour_hint.until ≠ 0#u64 →
      ∃ n, s.link.neighbours.to_slice.val[s.link.neighbour_hint.at.val]? = some n ∧
        n.kept = .Resolved ∧ n.address = s.link.neighbour_hint.address ∧
        n.link = s.link.neighbour_hint.link ∧ n.until = s.link.neighbour_hint.until) :
    LinkMem.coreconvertAsRefSelf_AddressesSliceU32Inst.as_ref s.link.ipv4_broadcasts =
      ok s.link.ipv4_broadcasts.to_slice ∧
    fictionet_layer_link.Link.broadcast4 LinkMem s.link core.num.U32.MAX = ok true ∧
    ∃ s' out', fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
        LinkMem s.link now rq out = ok (s', out') ∧
      s' = { s.link with neighbour_hint := s'.neighbour_hint } ∧
      hd.len.val = 14 ∧ hd.least.val = 60 ∧ out'.length = out.length ∧
      out'.val.drop 14 = out.val.drop 14 ∧
      Link.Eth.SendsIpv4 st tbl ⟨a.val.map Link.ofWire, (out.val.drop 14).map Link.ofWire, rq.tos.val⟩
        (.frame (out'.val.map Link.ofWire ++ List.replicate (hd.least.val - out.length) 0))
        (fun p => p = [255, 255, 255, 255] ∨
          ∃ b : Std.Array U8 4#usize, p = b.val.map Link.ofWire ∧
            let address := core.num.U32.from_be_bytes b
            address = core.num.U32.MAX ∨
              (address &&& 3#u32) = 3#u32 ∧
                address ∈ s.link.ipv4_broadcasts.val.take s.link.broadcasts_len.val) := by
  have hbcast : LinkMem.coreconvertAsRefSelf_AddressesSliceU32Inst.as_ref s.link.ipv4_broadcasts =
      ok s.link.ipv4_broadcasts.to_slice := rfl
  have hmax : fictionet_layer_link.Link.broadcast4 LinkMem s.link core.num.U32.MAX = ok true := by
    unfold fictionet_layer_link.Link.broadcast4
    simp
  exact ⟨hbcast, hmax, by
    simpa only [Std.Array.val_to_slice] using
      LinkStationSend.wrap_sends LinkMem s.link s.link.neighbours.to_slice rfl
        s.link.ipv4_broadcasts.to_slice hbcast now rq a out st tbl hd eth hop answered
        room fits hrd hw individual cache hint_ok⟩

/-- Broadcast arena readback derived through `netStackNew`: a freshly initialized
net stack has `broadcasts_len = 0`, reads back its broadcast arena slice,
preserves limited broadcast `255.255.255.255`, and matches no other directed
broadcast until configured. -/
theorem net_stack_new_broadcast_readback
    (medium : fictionet_layer_link.Medium) (address : Std.Array U8 6#usize) (mtu : Usize)
    (loopback : Bool) (sources : fictionet_layer_link.Sources) (stack : Stack)
    (mtuLo : FictionetSpec.Ip.ipv4MinReassembly ≤ mtu.val)
    (mtuHi : mtu.val ≤ fictionet_layer_ip.icmp.MESSAGE_MAX.val)
    (run : netStackNew medium address mtu loopback sources = ok (some stack)) :
    stack.link.broadcasts_len = 0#usize ∧
    LinkMem.coreconvertAsRefSelf_AddressesSliceU32Inst.as_ref stack.link.ipv4_broadcasts =
      ok stack.link.ipv4_broadcasts.to_slice ∧
    fictionet_layer_link.Link.broadcast4 LinkMem stack.link core.num.U32.MAX = ok true ∧
    ∀ addr : U32, addr ≠ core.num.U32.MAX →
      fictionet_layer_link.Link.broadcast4 LinkMem stack.link addr = ok false := by
  obtain ⟨⟨arenas, _, hnew⟩, _⟩ := net_stack_new_parts medium address mtu loopback sources stack mtuLo mtuHi run
  obtain ⟨_, hblen, _, _, _, _, _, _, _⟩ :=
    link_new_initial_fields arenas medium address sources (UScalar.cast .U32 mtu) stack.link hnew
  refine ⟨hblen, rfl, ?_, ?_⟩
  · have h0 := LinkStationSend.broadcast4_zero_capacity LinkMem stack.link
      stack.link.ipv4_broadcasts.to_slice rfl (Or.inl (by rw [hblen]; rfl)) core.num.U32.MAX
    simpa using h0
  · intro addr hne
    have h0 := LinkStationSend.broadcast4_zero_capacity LinkMem stack.link
      stack.link.ipv4_broadcasts.to_slice rfl (Or.inl (by rw [hblen]; rfl)) addr
    simpa [hne] using h0

/-! ## 2. Seam compatibility & `sizedDown` upgrade lemmas -/

/-- `Routed.protocol` on `Up Datagram Errored` is total for every upward IP record. -/
theorem routed_up_total {D E : Type} (x : fictionet_interface_datagrams.Up D E) :
    ∃ n, (fictionet_interface_datagrams.Up.Insts.Fictionet_coreLayerRouted D E).protocol x = ok n := by
  rcases x with ⟨_ | _⟩ | ⟨_, _⟩ <;> exact ⟨_, rfl⟩

/-- IP's `ipBackUp` refusal relation equals `pairBack Udp.Host.udpBack`. -/
theorem ipBackUp_eq_pairBack :
    RfcFormIpReading.ipBackUp = Machines.Calls.pairBack Udp.Host.udpBack := by
  funext why x
  apply propext
  cases why with
  | Neither b' =>
    simp only [RfcFormIpReading.ipBackUp, Machines.Calls.pairBack,
      fictionet_core.layer.PairRefusal.Neither.injEq]
    constructor
    · rintro (h | ⟨_, _, _, hc⟩)
      · exact h
      · cases hc
    · intro h; exact Or.inl h
  | Refused pu =>
    rcases pu with ⟨dg⟩
    simp only [RfcFormIpReading.ipBackUp, Machines.Calls.pairBack, Udp.Host.udpBack,
      fictionet_core.layer.PairRefusal.Refused.injEq,
      fictionet_interface_datagrams.PortUnreachable.mk.injEq]
    constructor
    · rintro (hc | ⟨pr, d, hx, rfl⟩)
      · cases hc
      · exact ⟨pr, hx⟩
    · rintro ⟨pr, hx⟩
      exact Or.inr ⟨pr, dg, hx, rfl⟩

/-- `TcpProtoSpec.HostCalls.tcpBack` and `Udp.Host.udpBack` are definitionally equal. -/
theorem tcpBack_eq_udpBack :
    TcpProtoSpec.HostCalls.tcpBack = Udp.Host.udpBack := rfl

/-- `Machines.Storage.SliceLawful` implies `TcpLayerTop`'s `lawfulOwedN` notation. -/
theorem lawfulOwed_of_sliceLawful {M Bf Rn Rw Ow : Type}
    (mem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow)
    (hOwed : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst) :
    lawfulOwedN mem := by
  classical
  refine ⟨fun o => Classical.choose (hOwed o),
    fun o => (Classical.choose_spec (hOwed o)).choose_spec.1,
    fun o => ?_⟩
  let spec_o := (Classical.choose_spec (hOwed o)).choose_spec
  refine ⟨Classical.choose (Classical.choose_spec (hOwed o)), spec_o.2.1, ?_⟩
  intro x hx
  have hwb := spec_o.2.2 x hx
  have href_bx := (Classical.choose_spec (hOwed (Classical.choose (Classical.choose_spec (hOwed o)) x))).choose_spec.1
  exact TcpLayerArrive.ok_inj (href_bx.symm.trans hwb)

/-- Any `MeetsRfc` over a layer with `Rq = NoUnit` and `bound ≤ Usize.max`
upgrades from `sizedDown = True` to `szD` whenever `rd.down (.unit rq octets) o`
entails `szD rq octets.length`. -/
theorem meetsRfc_sizedDown_of_down
    {S E B U W D Bl Ab Rd Rf Ur Q A N K : Type}
    {m : fictionet_core.layer.Takes S Bl Ab Rf Ur fictionet_core.layer.NoUnit Rd N K}
    {api : Machines.Calls.Api S Q A}
    {r : Machines.Rfc E B U W D}
    {rd : Machines.Reading B U W D
      (Machines.Calls.Took Bl N)
      (Machines.Calls.Told Ab A N)
      (Machines.Calls.Asked fictionet_core.layer.NoUnit Ur Q)
      (Machines.Calls.Item Rd Rf)}
    {bound : Nat} {back : Rf → Bl → Prop} {backUp : Ur → Ab → Prop}
    {Rel : S → List E → List (Machines.Calls.Ev Bl Ab fictionet_core.layer.NoUnit Ur Rd Rf Q A N) → Prop}
    {szD : Rd → Nat → Prop}
    (hm : Machines.Calls.MeetsRfc m api r rd bound back backUp Rel)
    (hb : bound ≤ Usize.max)
    (hdown : ∀ rq octets o, rd.down (.unit rq octets) o → szD rq octets.length) :
    Machines.Calls.MeetsRfc m api r rd bound back backUp Rel (fun _ _ => True) szD where
  kept := hm.kept
  arrive := hm.arrive
  call := hm.call
  pull := hm.pull
  header := fun rq _ => nomatch rq
  want := fun _ rq _ => nomatch rq
  prepare := by
    intro s l h now hrel
    obtain ⟨o, s', es, hprep, hrel', hat, hsome, hnone⟩ := hm.prepare now hrel
    refine ⟨o, s', es, hprep, hrel', hat, fun hd ho => ?_, hnone⟩
    obtain ⟨hlen_b, _, hon, hemit, hunsent, hdef⟩ := hsome hd ho
    have hlen_max : hd.len.val ≤ Usize.max := Nat.le_trans hlen_b hb
    let z : Slice U8 :=
      Slice.from (List.replicate hd.len.val 0#u8)
        (by simp only [List.length_replicate]; exact hlen_max)
    have hz_len : z.length = hd.len.val := by simp [z, Slice.length]
    obtain ⟨s'', out', es', _, hout'_len, hrel'', _, _⟩ := hemit z hz_len
    have hkept_dn := (hm.kept hrel'').down
    have hdowns :
        Machines.Calls.downs (h ++ [.down (.unit hd.requested out'.val)]) =
          Machines.Calls.downs h ++ [.unit hd.requested out'.val] := by
      simp [Machines.Calls.downs, List.filterMap_append, Machines.Calls.Ev.asDown]
    rw [hdowns] at hkept_dn
    obtain ⟨o_dn, hrd_dn⟩ := forall2_snoc_left hkept_dn
    have hsz : szD hd.requested out'.val.length := hdown hd.requested out'.val o_dn hrd_dn
    have hval_len : out'.val.length = hd.len.val := by simpa [Slice.length] using hout'_len
    rw [hval_len] at hsz
    exact ⟨hlen_b, hsz, hon, hemit, hunsent, hdef⟩
  unblocked := hm.unblocked
  wake := hm.wake
  progress := hm.progress

theorem udpReading_unit_sized
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (octets : List U8)
    (o : Udp.Host.ToIp)
    (h : Udp.Host.udpReading.down (.unit rq octets) o) :
    octets.length = rq.payload.val := by
  cases o with
  | send s => exact h.2.2.2.2.2.2.2.2.2.2.2.symm
  | portUnreachable _ => cases h
  | advise _ _ _ _ => cases h

theorem tcpReading_unit_sized
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (octets : List U8)
    (o : TcpProtoSpec.HostForm.Down)
    (h : TcpProtoSpec.HostCalls.tcpReading.down (.unit rq octets) o) :
    octets.length = rq.payload.val := by
  cases o with
  | reply _ _ _ => exact h.2.2.2.1.symm
  | conn _ _ seg =>
    cases seg with
    | segment _ _ _ _ => exact h.2.2.2.2.2.2.2.1.symm
    | negativeAdvice => cases h

/-- Initial UDP `Recoverable [] 0` extracted directly from `MeetsRfc` + `Rel s₀ [] []`
(via `facts.Coherent` in `(Udp.Host.form Msg facts).Allowed []`). -/
theorem udp_recoverable_of_meetsRfc
    {S Bl Ab Rd Rf Ur Q A N K : Type}
    {m : fictionet_core.layer.Takes S Bl Ab Rf Ur fictionet_core.layer.NoUnit Rd N K}
    {api : Machines.Calls.Api S Q A}
    {facts : Udp.Host.Facts}
    {rd : Machines.Reading (Udp.Host.FromIp fictionet_interface_datagrams.IcmpMessage)
      (Udp.Host.Up fictionet_interface_datagrams.IcmpMessage)
      Udp.Host.Call Udp.Host.ToIp
      (Machines.Calls.Took Bl N) (Machines.Calls.Told Ab A N)
      (Machines.Calls.Asked fictionet_core.layer.NoUnit Ur Q)
      (Machines.Calls.Item Rd Rf)}
    {bound : Nat} {back : Rf → Bl → Prop} {backUp : Ur → Ab → Prop}
    {Rel : S → List (Udp.Host.Ev fictionet_interface_datagrams.IcmpMessage) →
      List (Machines.Calls.Ev Bl Ab fictionet_core.layer.NoUnit Ur Rd Rf Q A N) → Prop}
    {sz : fictionet_core.layer.NoUnit → Nat → Prop} {szD : Rd → Nat → Prop}
    {s₀ : S}
    (hm : Machines.Calls.MeetsRfc m api
      (Udp.Host.form fictionet_interface_datagrams.IcmpMessage facts)
      rd bound back backUp Rel sz szD)
    (hstart : Rel s₀ [] []) :
    (Udp.Host.form fictionet_interface_datagrams.IcmpMessage facts).Recoverable [] 0 := by
  obtain ⟨q, hruns⟩ := (hm.kept hstart).allowed
  have hinit : facts.Coherent ∧ q = { host := { ports := [] } } := by
    generalize hl : ([] : List (Udp.Host.Ev fictionet_interface_datagrams.IcmpMessage)) = l at hruns
    cases hruns with
    | nil h0 => exact h0
    | snoc _ _ => simp at hl
  exact Udp.Host.form_recoverable_empty hinit.1

/-! ## 3. Four-layer stack assembly and `StackOnTime` -/

/-- Assembles the right-associated four-layer `StackState`
(`Chain Link (Chain Ip (Pair Tcp Udp))`) from `st : Stack`, `tcp₀`, and `udp₀`. -/
def netStackOf {M Bf Rn Rw Ow UX UM UP UR UAD : Type}
    (st : Stack)
    (tcp₀ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow)
    (udp₀ : fictionet_layer_udp.Udp UX UM UP UR UAD) :
    Machines.Calls.StackState
      ArrayLink
      ArrayIp
      (fictionet_layer_tcp.Tcp M Bf Rn Rw Ow)
      (fictionet_layer_udp.Udp UX UM UP UR UAD)
      (fictionet_interface_frames.Wire (Slice U8))
      (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      (fictionet_interface_streams.Notice
        fictionet_interface_streams.tcp.TcpRowReport
        fictionet_interface_streams.tcp.TcpError)
      (fictionet_interface_datagrams_with_ports.FromUdp Usize (Slice U8)
        fictionet_interface_datagrams.IcmpMessage)
      fictionet_interface_frames.Device
      (fictionet_interface_datagrams.PortUnreachable
        (fictionet_interface_datagrams.Datagram (Slice U8)))
      fictionet_interface_packets.Taken
      fictionet_interface_streams.tcp.TcpError
      fictionet_interface_datagrams_with_ports.RecvError
      (fictionet_interface_packets.Frame U32)
      (fictionet_interface_datagrams.IpSend U32 Unit)
      fictionet_core.layer.NoUnit
      fictionet_core.layer.NoUnit
      fictionet_interface_frames.Device
      fictionet_interface_datagrams.SendRefusal
      Unit
      (Option fictionet_layer_ip.Refused)
      Unit
      Unit :=
  { lower := st.link
    upper :=
      { lower := st.ip
        upper :=
          { first := tcp₀
            first_number := fictionet_layer_tcp.PROTOCOL
            second := udp₀
            second_number := fictionet_layer_udp.PROTOCOL
            turn := .First
            holder := .First }
        pending := .Nothing }
    pending := .Nothing }

/-- **Stack driven-run timeliness & joined-log form (`StackOnTime`)**:
in state `s` reached at clock `T` by a `DrivenReach` run, there exist combined
four-part RFC log `g` and outer boundary trace `H` such that:
1. Link and IP logs are joined (`Joined`), and IP is joined to the `(TCP, UDP)`
   transport pair (`JoinedPair`);
2. Outer wire frames and transport calls/answers in `H` match the link wire
   side and transport user sides (`belows`, `came`, `downs`, `aboves`, `outs`);
3. None of the four RFC specs (Link, IP, TCP, UDP) missed any deadline up to
   time `T` (`OnTimeAt` holds on all four projected logs), the deadlines
   being the ones each spec sets, deferrals in its log included;
4. Every deferral recorded in `H` and in what crossed each part's sides is
   one the run made (`D`). -/
def StackOnTime
    {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ : Type}
    {L L₂ A₀ B₀ Bl Ab Ab' Ab₁ Ab₂ Rf Rf' Ur Ur₁ Ur₂ Rq Rq₀ Rq₁ Rq₂ Rd N KL KL₂ KA KB
      Q A Q₂ A₂ Q₃ X₃ Q₄ X₄ : Type}
    (num : fictionet_core.layer.Routed Ab')
    (r₁ : Machines.Rfc E₁ B₁ U₁ W₁ D₁)
    (rd₁ : Machines.Reading B₁ U₁ W₁ D₁
      (Machines.Calls.Took Bl N) (Machines.Calls.Told Ab A N)
      (Machines.Calls.Asked Rq Ur Q) (Machines.Calls.Item Rd Rf))
    (r₂ : Machines.Rfc E₂ B₂ U₂ W₂ D₂)
    (rd₂ : Machines.Reading B₂ U₂ W₂ D₂
      (Machines.Calls.Took Ab N) (Machines.Calls.Told Ab' A₂ N)
      (Machines.Calls.Asked Rq₀ (fictionet_core.layer.PairRefusal Ab' Rf') Q₂)
      (Machines.Calls.Item Rq Ur))
    (r₃ : Machines.Rfc E₃ B₃ U₃ W₃ D₃)
    (rd₃ : Machines.Reading B₃ U₃ W₃ D₃
      (Machines.Calls.Took Ab' N) (Machines.Calls.Told Ab₁ X₃ N)
      (Machines.Calls.Asked Rq₁ Ur₁ Q₃) (Machines.Calls.Item Rq₀ Rf'))
    (r₄ : Machines.Rfc E₄ B₄ U₄ W₄ D₄)
    (rd₄ : Machines.Reading B₄ U₄ W₄ D₄
      (Machines.Calls.Took Ab' N) (Machines.Calls.Told Ab₂ X₄ N)
      (Machines.Calls.Asked Rq₂ Ur₂ Q₄) (Machines.Calls.Item Rq₀ Rf'))
    (s : Machines.Calls.StackState L L₂ A₀ B₀ Bl Ab Ab' Ab₁ Ab₂ Rf Rf' Ur Ur₁ Ur₂
      Rq Rq₀ Rq₁ Rq₂ Rd N KL KL₂ KA KB)
    (T : Nat) (D : List Nat) : Prop :=
  ∃ (g : List (Machines.Calls.Part E₁ E₂ E₃ E₄))
    (H : List (Machines.Calls.StackEv Bl Ab₁ Ab₂ Rq₁ Rq₂ Ur₁ Ur₂ Rd Rf Q₃ X₃ Q₄ X₄ N))
    (h₁ : _) (h₂ : _) (h₃ : _) (h₄ : _)
    (hI : List (Machines.Calls.Ev Ab (fictionet_core.layer.Either Ab₁ Ab₂)
      (fictionet_core.layer.Either Rq₁ Rq₂) (fictionet_core.layer.Either Ur₁ Ur₂)
      Rq Ur (fictionet_core.layer.Either Q₃ Q₄) (fictionet_core.layer.Either X₃ X₄) N))
    (Hp : _),
    Machines.Calls.Joined r₁ rd₁ r₂ rd₂ (Machines.Calls.bottoms g) h₁ (Machines.Calls.middles g) h₂ ∧
    Machines.Calls.JoinedPair r₂ rd₂ r₃ rd₃ r₄ rd₄ num
      s.upper.upper.first_number s.upper.upper.second_number
      (Machines.Calls.middles g) h₂ (Machines.Calls.firsts g) h₃ (Machines.Calls.seconds g) h₄ Hp ∧
    Machines.Calls.belows H = Machines.Calls.belows h₁ ∧
    Machines.Calls.came H = Machines.Calls.came h₁ ∧
    Machines.Calls.downs H = Machines.Calls.downs h₁ ∧
    Machines.Calls.aboves H = Machines.Calls.aboves Hp ∧
    Machines.Calls.outs H = Machines.Calls.ups hI ∧
    Machines.Calls.outs hI = Machines.Calls.ups Hp ∧
    Machines.Calls.deferreds H ⊆ D ∧ Machines.Calls.deferreds h₁ ⊆ D ∧
    Machines.Calls.deferreds h₂ ⊆ D ∧ Machines.Calls.deferreds h₃ ⊆ D ∧
    Machines.Calls.deferreds h₄ ⊆ D ∧
    Machines.Calls.OnTimeAt r₁ (Machines.Calls.bottoms g) T ∧
    Machines.Calls.OnTimeAt r₂ (Machines.Calls.middles g) T ∧
    Machines.Calls.OnTimeAt r₃ (Machines.Calls.firsts g) T ∧
    Machines.Calls.OnTimeAt r₄ (Machines.Calls.seconds g) T

/-- `StackMeetsRfc` together with initial `Recoverable [] 0` on all four layers
implies `StackOnTime` on every `DrivenReach` run. -/
theorem stackOnTime_of_stackMeetsRfc
    {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ : Type}
    {L L₂ A₀ B₀ Bl Ab Ab' Ab₁ Ab₂ Rf Rf' Ur Ur₁ Ur₂ Rq Rq₀ Rq₁ Rq₂ Rd N KL KL₂ KA KB
      Q A Q₂ A₂ Q₃ X₃ Q₄ X₄ : Type}
    {num : fictionet_core.layer.Routed Ab'}
    {l₁ : fictionet_core.layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {l₂ : fictionet_core.layer.Takes L₂ Ab Ab' Ur (fictionet_core.layer.PairRefusal Ab' Rf') Rq₀ Rq N KL₂}
    {u₁ : fictionet_core.layer.Takes A₀ Ab' Ab₁ Rf' Ur₁ Rq₁ Rq₀ N KA}
    {u₂ : fictionet_core.layer.Takes B₀ Ab' Ab₂ Rf' Ur₂ Rq₂ Rq₀ N KB}
    {api₁ : Machines.Calls.Api L Q A} {api₂ : Machines.Calls.Api L₂ Q₂ A₂}
    {a₃ : Machines.Calls.Api A₀ Q₃ X₃} {a₄ : Machines.Calls.Api B₀ Q₄ X₄}
    {r₁ : Machines.Rfc E₁ B₁ U₁ W₁ D₁}
    {rd₁ : Machines.Reading B₁ U₁ W₁ D₁ (Machines.Calls.Took Bl N) (Machines.Calls.Told Ab A N)
      (Machines.Calls.Asked Rq Ur Q) (Machines.Calls.Item Rd Rf)}
    {r₂ : Machines.Rfc E₂ B₂ U₂ W₂ D₂}
    {rd₂ : Machines.Reading B₂ U₂ W₂ D₂ (Machines.Calls.Took Ab N) (Machines.Calls.Told Ab' A₂ N)
      (Machines.Calls.Asked Rq₀ (fictionet_core.layer.PairRefusal Ab' Rf') Q₂)
      (Machines.Calls.Item Rq Ur)}
    {r₃ : Machines.Rfc E₃ B₃ U₃ W₃ D₃}
    {rd₃ : Machines.Reading B₃ U₃ W₃ D₃ (Machines.Calls.Took Ab' N) (Machines.Calls.Told Ab₁ X₃ N)
      (Machines.Calls.Asked Rq₁ Ur₁ Q₃) (Machines.Calls.Item Rq₀ Rf')}
    {r₄ : Machines.Rfc E₄ B₄ U₄ W₄ D₄}
    {rd₄ : Machines.Reading B₄ U₄ W₄ D₄ (Machines.Calls.Took Ab' N) (Machines.Calls.Told Ab₂ X₄ N)
      (Machines.Calls.Asked Rq₂ Ur₂ Q₄) (Machines.Calls.Item Rq₀ Rf')}
    {b₁ b₂ b₃ b₄ : Nat} {back : Rf → Bl → Prop} {bk₁ : Ur → Ab → Prop} {bk₂ : Rf' → Ab' → Prop}
    {u₃ : Ur₁ → Ab₁ → Prop} {u₄ : Ur₂ → Ab₂ → Prop}
    {Rel : Machines.Calls.StackState L L₂ A₀ B₀ Bl Ab Ab' Ab₁ Ab₂ Rf Rf' Ur Ur₁ Ur₂
      Rq Rq₀ Rq₁ Rq₂ Rd N KL KL₂ KA KB →
      List (Machines.Calls.Part E₁ E₂ E₃ E₄) →
      List (Machines.Calls.StackEv Bl Ab₁ Ab₂ Rq₁ Rq₂ Ur₁ Ur₂ Rd Rf Q₃ X₃ Q₄ X₄ N) → Prop}
    {sz₀ : Rd → Nat → Prop} {sz₁ : Rq → Nat → Prop} {sz₂ : Rq₀ → Nat → Prop}
    {sz₃ : Rq₁ → Nat → Prop} {sz₄ : Rq₂ → Nat → Prop}
    {s₀ s : Machines.Calls.StackState L L₂ A₀ B₀ Bl Ab Ab' Ab₁ Ab₂ Rf Rf' Ur Ur₁ Ur₂
      Rq Rq₀ Rq₁ Rq₂ Rd N KL KL₂ KA KB}
    {T : Nat} {D : List Nat}
    (hm : Machines.Calls.StackMeetsRfc num l₁ l₂ u₁ u₂ api₁ api₂ a₃ a₄
      r₁ rd₁ r₂ rd₂ r₃ rd₃ r₄ rd₄ b₁ b₂ b₃ b₄ back bk₁ bk₂ u₃ u₄ Rel sz₀ sz₁ sz₂ sz₃ sz₄)
    (hstart : Rel s₀ [] [])
    (fin₁ : r₁.Recoverable [] 0) (fin₂ : r₂.Recoverable [] 0)
    (fin₃ : r₃.Recoverable [] 0) (fin₄ : r₄.Recoverable [] 0)
    (run : Machines.Calls.DrivenReach (Machines.Calls.stackT num l₁ l₂ u₁ u₂)
      (Machines.Calls.stackApi a₃ a₄) (Machines.Calls.pairBackUp u₃ u₄)
      (Machines.Calls.pairSized sz₃ sz₄) (Machines.Calls.stackInside num l₁ l₂ u₁ u₂) s₀ T s D) :
    StackOnTime num r₁ rd₁ r₂ rd₂ r₃ rd₃ r₄ rd₄ s T D := by
  obtain ⟨g, H, rel, dH, o₁, o₂, o₃, o₄⟩ := hm.on_time hstart fin₁ fin₂ fin₃ fin₄ run
  obtain ⟨h₁, h₂, h₃, h₄, hI, Hp, hj, hjp, eb, ec, ed, ea, eu1, eu2, -, -, d₁, d₂, d₃, d₄⟩ :=
    hm.joined rel
  exact ⟨g, H, h₁, h₂, h₃, h₄, hI, Hp, hj, hjp, eb, ec, ed, ea, eu1, eu2, dH, List.Subset.trans d₁ dH,
    List.Subset.trans d₂ dH, List.Subset.trans d₃ dH, List.Subset.trans d₄ dH, o₁, o₂, o₃, o₄⟩

/-! ## 4. Concrete layer instances & RFC specifications of the `net` stack -/

abbrev netRouted :=
  fictionet_interface_datagrams.Up.Insts.Fictionet_coreLayerRouted
    (fictionet_interface_datagrams.Datagram (Slice U8))
    (fictionet_interface_datagrams.Errored (Slice U8))

abbrev netLinkTakes :=
  fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple
    LinkMem

def netLinkApi :
    Machines.Calls.Api ArrayLink
      fictionet_interface_packets.LinkCall
      fictionet_interface_packets.LinkAnswer where
  call := fun s now q => fictionet_layer_link.Link.call LinkMem s now q
  admits := fun _ _ => True

def netLinkRfcOf (medium : fictionet_layer_link.Medium) (address : Std.Array U8 6#usize)
    (sources : fictionet_layer_link.Sources) (unreachableMs : U64) (upwardNotices : Usize)
    (routerPlaces : Nat) (deviceMtu : U32) :=
  _root_.Link.Calls.rfc
    (_root_.Link.Calls.linkLayerConfig address sources.nd
      (fictionet_layer_link.Medium.casesOn (motive := fun _ => Bool) medium false true)
      fictionet_layer_link.nd.sample_from
      fictionet_layer_link.KEEP_MS
      unreachableMs
      upwardNotices
      fictionet_layer_link.nd.REACHABLE_TIME_MS
      routerPlaces
      deviceMtu)

def netLinkRfc (medium : fictionet_layer_link.Medium) (address : Std.Array U8 6#usize)
    (sources : fictionet_layer_link.Sources) (mtu : Usize) :=
  netLinkRfcOf medium address sources fictionet_layer_link.memory.Config.DEFAULT.unreachable_ms
    fictionet_layer_link.memory.Config.DEFAULT.upward_notices fictionet_layer_link.nd.ROUTERS6.val
    (UScalar.cast .U32 mtu)

/-- Exact signature of `LinkLayerNdBridge.link_meets_rfc` (definitionally equal). -/
abbrev LinkMeetsRfcProducer : Prop :=
  ∀ (config : fictionet_layer_link.memory.Config)
    (arenas : ArrayLinkArenas)
    (medium : fictionet_layer_link.Medium)
    (address : Std.Array U8 6#usize)
    (sources : fictionet_layer_link.Sources)
    (deviceMtu : U32)
    (s₀ : ArrayLink),
    fictionet_layer_link.Link.new LinkMem config arenas medium address sources deviceMtu = ok (some s₀) →
    ∃ Rel,
      Rel s₀ [] [] ∧
      Machines.Calls.MeetsRfc netLinkTakes netLinkApi
        (netLinkRfcOf medium address sources config.unreachable_ms config.upward_notices
          (_root_.Link.Calls.linkRouterPlaces
            LinkMem.coreconvertAsRefSelf_Routers6SliceRouter6Inst arenas.routers6)
          deviceMtu)
        _root_.Link.Calls.linkReading
        (_root_.Link.Calls.linkMaxFrameFor deviceMtu)
        (fun _ _ => True) (fun _ _ => True) Rel
        _root_.Link.Calls.linkSized (_root_.Link.Calls.linkSizedDownFor deviceMtu)

abbrev netIpTakes :=
  fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused
    IpMem

/-- IP's own API in the net: `GET_MAXSIZES` (`Ip::max_sizes4`) and a transport's report of a path
it validated (`Ip::path_too_big`). -/
def netIpApi :
    Machines.Calls.Api ArrayIp RfcFormIpReading.IpCall RfcFormIpReading.IpAnswer where
  call := fun s now qy => match qy with
    | .maxSizes q => do
        let x ← fictionet_layer_ip.Ip.max_sizes4 IpMem s now q
        ok (.sizes x, s)
    | .pathTooBig t => do
        let s' ← fictionet_layer_ip.Ip.path_too_big IpMem s now t
        ok (.taken, s')
  admits := fun _ _ => True

def netIpRfc (mtu : Usize) (loopback : Bool) :=
  let c := stackIpConfig mtu loopback
  FictionetSpec.Ip.Host.Whole.whole
    (RfcFormIpReading.ipHostOf c.gateway4 c.gateway6 c.hop_limit c.mtu c.reassembly_timeout_ms c.loopback
      [] [] [] [])
    RfcFormIpReading.ipHostChoices

abbrev netTcpTakes {M Bf Rn Rw Ow : Type}
    (tmem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow) :=
  fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple
    tmem

def netTcpOpenApi {M Bf Rn Rw Ow : Type}
    (tmem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow) :
    Machines.Calls.Api (fictionet_layer_tcp.Tcp M Bf Rn Rw Ow)
      (fictionet_interface_streams.tcp.TcpHostCall × Slice U8)
      (fictionet_interface_streams.tcp.TcpHostAnswer × List U8) where
  call := fun s now q => TcpProtoSpec.HostCalls.inPlaceCall tmem s now q
  admits := fun _ _ => True

abbrev netUdpTakes {UX UM UP UR UAD : Type}
    (umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD) :=
  fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
    umem

def netUdpApi {UX UM UP UR UAD : Type}
    (umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD) :
    Machines.Calls.Api (fictionet_layer_udp.Udp UX UM UP UR UAD)
      (fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8) × Slice U8)
      (Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
        fictionet_interface_datagrams.IcmpMessage) × Slice U8) where
  call := fun s now qy => do
    let (x, s', out') ← fictionet_layer_udp.Udp.call umem s now qy.1 qy.2
    ok ((x, out'), s')
  admits := fun _ _ => True

noncomputable def netUdpRfc {UX UM UP UR UAD : Type}
    (umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD)
    (ucfg : fictionet_layer_udp.memory.Config)
    (uhost : fictionet_layer_udp.memory.HostConfig)
    (uarenas : fictionet_layer_udp.memory.Arenas UX UM UP UR UAD) :=
  let v4 := Udp.Host.readOr ((fun a => a.val) <$> umem.AddressListInst.ipv4 uarenas.addresses) []
  let v6 := Udp.Host.readOr ((fun a => a.val) <$> umem.AddressListInst.ipv6 uarenas.addresses) []
  let s4 := Udp.Host.readOr
    (fictionet_layer_udp.source4_of umem.AddressListInst uhost.source4 uarenas.addresses) uhost.source4
  Udp.Host.form fictionet_interface_datagrams.IcmpMessage
    (Udp.Host.udpLayerFacts s4 uhost.source6 v4 v6
      uhost.size4_max uhost.size6_max ucfg.payload_bytes uhost.ephemeral_key
      (Udp.Host.udpSlotCount umem.fictionet_corelayerRowsSelf_RowsSocketInst uarenas.rows)
      fictionet_layer_udp.ephemeral_draw)

theorem stack_bounds_fit (deviceMtu : U32) (hmtu : deviceMtu.val ≤ 65535) :
    _root_.Link.Calls.linkMaxFrameFor deviceMtu +
      (RfcFormIpReading.ipMaxPacketLen +
        max TcpProtoSpec.maxIpPayload Udp.maxLength) ≤ Usize.max := by
  have hmax := Usize.cMax_bound
  unfold _root_.Link.Calls.linkMaxFrameFor RfcFormIpReading.ipMaxPacketLen
    TcpProtoSpec.maxIpPayload Udp.maxLength
  scalar_tac

theorem max_payload_le_usize_max_tcp : TcpProtoSpec.maxIpPayload ≤ Usize.max := by
  have hmax := Usize.cMax_bound
  unfold TcpProtoSpec.maxIpPayload
  scalar_tac

theorem max_payload_le_usize_max_udp : Udp.maxLength ≤ Usize.max := by
  have hmax := Usize.cMax_bound
  unfold Udp.maxLength
  scalar_tac

/-! ## 5. Initialization bundles & parameterized stack theorems -/

/-- Unconditional initialization hypotheses:
`netStackNew` constructs `st` and applies the device capability. `Udp.new` constructs `udp₀` over
lawful storage, and `tcp₀` is a clean closed-row TCP table over lawful storage
(matching `TcpLayerTop.tcp_meets_rfc`). Zero fixed MTU or buffer literals. -/
structure NetStackInit {M Bf Rn Rw Ow UX UM UP UR UAD : Type}
    (medium : fictionet_layer_link.Medium)
    (address : Std.Array U8 6#usize)
    (mtu : Usize)
    (loopback : Bool)
    (sources : fictionet_layer_link.Sources)
    (st : Stack)
    (tmem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow)
    (tcp₀ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow)
    (tn : Usize)
    (umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD)
    (ucfg : fictionet_layer_udp.memory.Config)
    (uhost : fictionet_layer_udp.memory.HostConfig)
    (uarenas : fictionet_layer_udp.memory.Arenas UX UM UP UR UAD)
    (udp₀ : fictionet_layer_udp.Udp UX UM UP UR UAD) : Prop where
  stack_new : netStackNew medium address mtu loopback sources = ok (some st)
  mtu_lo : FictionetSpec.Ip.ipv4MinReassembly ≤ mtu.val
  mtu_hi : mtu.val ≤ fictionet_layer_ip.icmp.MESSAGE_MAX.val
  tcp_owed_lawful : Machines.Storage.SliceLawful
    tmem.coreconvertAsRefSelf_OwedSliceOwedInst
    tmem.coreconvertAsMutSelf_OwedSliceOwedInst
  tcp_rows_lawful : Machines.Storage.RowsLawful
    tmem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
  tcp_owed_empty : tcp₀.owed_len = 0#usize
  tcp_owed_cap : ∀ places,
    tmem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref tcp₀.owed = ok places →
    tcp₀.owed_start.val < places.length ∧ places.length + places.length ≤ Usize.max
  tcp_reports_false : tcp₀.reports_owed = false
  tcp_deferred_zero : tcp₀.deferred_mask = 0#u8
  tcp_count : tmem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count tcp₀.rows = ok tn
  tcp_closed : ∀ i row, i.val < tn.val →
    tmem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row tcp₀.rows i = ok (some row) →
    row.state = .Closed ∧ row.owes = false ∧ row.timers.wake = fictionet_layer_tcp.seq.FAR
  udp_meta_lawful : Machines.Storage.SliceLawful
    umem.coreconvertAsRefSelf_MetaSliceMetaInst
    umem.coreconvertAsMutSelf_MetaSliceMetaInst
  udp_payload_lawful : Machines.Storage.SliceLawful
    umem.coreconvertAsRefSelf_PayloadSliceU8Inst
    umem.coreconvertAsMutSelf_PayloadSliceU8Inst
  udp_rows_lawful : Machines.Storage.RowsLawful
    umem.fictionet_corelayerRowsSelf_RowsSocketInst
  udp_new : fictionet_layer_udp.Udp.new umem ucfg uhost uarenas = ok (some udp₀)

/-- Parameterized whole-stack safety theorem (`net_meets_rfc_of_link`). -/
theorem net_meets_rfc_of_link {M Bf Rn Rw Ow Secret UX UM UP UR UAD : Type}
    (hlink : LinkMeetsRfcProducer)
    {medium : fictionet_layer_link.Medium} {address : Std.Array U8 6#usize} {mtu : Usize} {loopback : Bool} {sources : fictionet_layer_link.Sources} {st : Stack}
    {tmem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow} (cfgOf : Secret → TcpProtoSpec.LocalConfig)
    (secret : Secret) (tolPpm : Nat) (tcfg : TcpProtoSpec.EndpointConfig)
    {tcp₀ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow} {tn : Usize}
    {umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD} {ucfg : fictionet_layer_udp.memory.Config}
    {uhost : fictionet_layer_udp.memory.HostConfig} {uarenas : fictionet_layer_udp.memory.Arenas UX UM UP UR UAD}
    {udp₀ : fictionet_layer_udp.Udp UX UM UP UR UAD}
    (hinit : NetStackInit medium address mtu loopback sources st tmem tcp₀ tn umem ucfg uhost uarenas udp₀) :
    ∃ Rel, Rel (netStackOf st tcp₀ udp₀) [] [] ∧ Machines.Calls.StackMeetsRfc netRouted netLinkTakes netIpTakes
        (netTcpTakes tmem) (netUdpTakes umem)
        netLinkApi netIpApi (Machines.Calls.Api.none _) (netUdpApi umem)
        (netLinkRfc medium address sources mtu) _root_.Link.Calls.linkReading
        (netIpRfc mtu loopback) RfcFormIpReading.ipReading
        (TcpProtoSpec.HostCalls.form fictionet_interface_datagrams.IcmpMessage cfgOf secret tolPpm tcfg)
        tcpReadingN
        (netUdpRfc umem ucfg uhost uarenas) Udp.Host.udpReading
        (_root_.Link.Calls.linkMaxFrameFor (UScalar.cast .U32 mtu)) RfcFormIpReading.ipMaxPacketLen
        TcpProtoSpec.maxIpPayload Udp.maxLength
        (fun _ _ => True) (fun _ _ => True) Udp.Host.udpBack
        (fun _ _ => False) (fun _ _ => True) Rel
        (_root_.Link.Calls.linkSizedDownFor (UScalar.cast .U32 mtu)) _root_.Link.Calls.linkSized
        (fun rq n => n = rq.payload.val) (fun _ _ => True) (fun _ _ => True) := by
  obtain ⟨⟨larenas, _, hlink_new⟩, hip_build⟩ :=
    net_stack_new_parts medium address mtu loopback sources st hinit.mtu_lo hinit.mtu_hi hinit.stack_new
  obtain ⟨Rel₁, start₁, m₁⟩ :=
    hlink fictionet_layer_link.memory.Config.DEFAULT larenas medium address sources
      (UScalar.cast .U32 mtu) st.link hlink_new
  have hrouters : _root_.Link.Calls.linkRouterPlaces
      LinkMem.coreconvertAsRefSelf_Routers6SliceRouter6Inst larenas.routers6 =
      fictionet_layer_link.nd.ROUTERS6.val := by
    change max 2 larenas.routers6.to_slice.val.length = fictionet_layer_link.nd.ROUTERS6.val
    simp [Std.Array.val_to_slice, larenas.routers6.property, fictionet_layer_link.nd.ROUTERS6]
  rw [hrouters] at m₁
  obtain ⟨Rel₂, start₂, m₂⟩ :=
    IpLayerTop.ip_meets_rfc IpMem
      (Machines.Storage.sliceLawful_array _ _) (Machines.Storage.sliceLawful_array _ _)
      (Machines.Storage.sliceLawful_array _ _) (Machines.Storage.sliceLawful_array _ _)
      (Machines.Storage.sliceLawful_array _ _) (Machines.Storage.sliceLawful_array _ _)
      (Machines.Storage.sliceLawful_array _ _) (Machines.Storage.sliceLawful_array _ _)
      (Machines.Storage.sliceLawful_array _ _) (Machines.Storage.sliceLawful_array _ _)
      (stackIpConfig mtu loopback) stackIpLimits stackIpArenas
      (emptySlice _) (emptySlice _) (emptySlice _) (emptySlice _)
      st.ip hip_build
  have m₂' : Machines.Calls.MeetsRfc netIpTakes netIpApi
      (netIpRfc mtu loopback) RfcFormIpReading.ipReading RfcFormIpReading.ipMaxPacketLen
      (fun _ _ => True) (Machines.Calls.pairBack Udp.Host.udpBack) Rel₂
      (fun rq n => n = rq.payload.val) _root_.Link.Calls.linkSized := by
    rw [← ipBackUp_eq_pairBack]
    exact m₂
  obtain ⟨Rel₃, start₃, m₃_raw⟩ :=
    TcpLayerTop.tcp_meets_rfc tmem cfgOf secret tolPpm tcfg tcp₀ tn
      (lawfulOwed_of_sliceLawful tmem hinit.tcp_owed_lawful)
      hinit.tcp_rows_lawful
      hinit.tcp_owed_empty hinit.tcp_owed_cap hinit.tcp_reports_false
      hinit.tcp_deferred_zero hinit.tcp_count hinit.tcp_closed
  have m₃ := meetsRfc_sizedDown_of_down (szD := fun rq n => n = rq.payload.val)
    m₃_raw max_payload_le_usize_max_tcp
    (fun rq octets o h => by
      cases o with
      | reply _ _ _ => exact h.2.2.2.1.symm
      | conn _ _ _ => cases h)
  obtain ⟨Rel₄, start₄, m₄_raw⟩ :=
    UdpLayerTop.udp_meets_rfc umem
      hinit.udp_meta_lawful hinit.udp_payload_lawful hinit.udp_rows_lawful
      ucfg uhost uarenas udp₀ hinit.udp_new
  have m₄ := meetsRfc_sizedDown_of_down (szD := fun rq n => n = rq.payload.val)
    m₄_raw max_payload_le_usize_max_udp udpReading_unit_sized
  exact Machines.Calls.stack_meets_rfc
    m₁ m₂' m₃ m₄
    (fun s rq hd _ heq => IpLayerPads.pads_nothing IpMem s rq hd trivial heq)
    (fun s rq hd _ heq => TcpLayerTop.pads_nothing tmem s rq hd trivial heq)
    (fun _ rq _ _ _ => nomatch rq)
    routed_up_total
    (stack_bounds_fit (UScalar.cast .U32 mtu)
      (LinkEffect.link_new_device_mtu LinkMem fictionet_layer_link.memory.Config.DEFAULT
        larenas medium address sources (UScalar.cast .U32 mtu) st.link hlink_new).2)
    start₁ start₂ start₃ start₄

/-- Parameterized driven-run timeliness theorem (`net_on_time_of_link`). -/
theorem net_on_time_of_link {M Bf Rn Rw Ow Secret UX UM UP UR UAD : Type}
    (hlink : LinkMeetsRfcProducer)
    {medium : fictionet_layer_link.Medium} {address : Std.Array U8 6#usize} {mtu : Usize} {loopback : Bool} {sources : fictionet_layer_link.Sources} {st : Stack}
    {tmem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow} (cfgOf : Secret → TcpProtoSpec.LocalConfig)
    (secret : Secret) (tolPpm : Nat) (tcfg : TcpProtoSpec.EndpointConfig)
    {tcp₀ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow} {tn : Usize}
    {umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD} {ucfg : fictionet_layer_udp.memory.Config}
    {uhost : fictionet_layer_udp.memory.HostConfig} {uarenas : fictionet_layer_udp.memory.Arenas UX UM UP UR UAD}
    {udp₀ : fictionet_layer_udp.Udp UX UM UP UR UAD}
    (hinit : NetStackInit medium address mtu loopback sources st tmem tcp₀ tn umem ucfg uhost uarenas udp₀)
    {T : Nat} {s} {D : List Nat}
    (run : Machines.Calls.DrivenReach
      (Machines.Calls.stackT netRouted netLinkTakes netIpTakes (netTcpTakes tmem) (netUdpTakes umem))
      (Machines.Calls.stackApi (Machines.Calls.Api.none _) (netUdpApi umem))
      (Machines.Calls.pairBackUp (fun _ _ => False) (fun _ _ => True))
      (Machines.Calls.pairSized (fun _ _ => True) (fun _ _ => True))
      (Machines.Calls.stackInside netRouted netLinkTakes netIpTakes (netTcpTakes tmem) (netUdpTakes umem))
      (netStackOf st tcp₀ udp₀) T s D) :
    StackOnTime netRouted
      (netLinkRfc medium address sources mtu) _root_.Link.Calls.linkReading
      (netIpRfc mtu loopback) RfcFormIpReading.ipReading
      (TcpProtoSpec.HostCalls.form fictionet_interface_datagrams.IcmpMessage cfgOf secret tolPpm tcfg)
      tcpReadingN
      (netUdpRfc umem ucfg uhost uarenas) Udp.Host.udpReading
      s T D := by
  obtain ⟨Rel, hstart, hm⟩ :=
    net_meets_rfc_of_link hlink cfgOf secret tolPpm tcfg hinit
  obtain ⟨Rel₄, start₄, m₄⟩ :=
    UdpLayerTop.udp_meets_rfc umem
      hinit.udp_meta_lawful hinit.udp_payload_lawful hinit.udp_rows_lawful
      ucfg uhost uarenas udp₀ hinit.udp_new
  exact stackOnTime_of_stackMeetsRfc hm hstart
    (_root_.Link.Calls.rfc_recoverable_empty _)
    (IpLayerTop.ip_recoverable_empty _ _)
    TcpProtoSpec.HostCalls.tcp_recoverable_empty
    (udp_recoverable_of_meetsRfc m₄ start₄)
    run

/-! ## 6. Open-API initialization bundle & parameterized theorems -/

/-- Open-API initialization bundle connecting `netStackNew`, `Tcp.new` on the
TCP key `key` followed by the cookie key's installation when there is one
(`TcpLayerTopStart.InstallsCookieKey`; with the inputs of
`TcpLayerTopAssemblyDischarges.tcp_meets_rfc_discharged`), and `Udp.new`. -/
structure NetOpenStackInit {M Bf Rn Rw Ow UX UM UP UR UAD : Type}
    (medium : fictionet_layer_link.Medium)
    (address : Std.Array U8 6#usize)
    (mtu : Usize)
    (loopback : Bool)
    (sources : fictionet_layer_link.Sources)
    (st : Stack)
    (key : Std.Array U8 32#usize)
    (cookieKey : Option TcpCookieKey)
    (tmem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow)
    (tBuf : Machines.Storage.SliceLawful
      tmem.coreconvertAsRefSelf_BufferSliceU8Inst
      tmem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (tRuns : Machines.Storage.SliceLawful
      tmem.coreconvertAsRefSelf_RunsSliceRunInst
      tmem.coreconvertAsMutSelf_RunsSliceRunInst)
    (tRows : Machines.Storage.RowsLawful
      tmem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (tOwed : Machines.Storage.SliceLawful
      tmem.coreconvertAsRefSelf_OwedSliceOwedInst
      tmem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (tcfg : fictionet_layer_tcp.memory.Config)
    (tarenas : fictionet_layer_tcp.memory.Arenas M Bf Rn Rw Ow)
    (tcp₀ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow)
    (umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD)
    (ucfg : fictionet_layer_udp.memory.Config)
    (uhost : fictionet_layer_udp.memory.HostConfig)
    (uarenas : fictionet_layer_udp.memory.Arenas UX UM UP UR UAD)
    (udp₀ : fictionet_layer_udp.Udp UX UM UP UR UAD) : Prop where
  stack_new : netStackNew medium address mtu loopback sources = ok (some st)
  mtu_lo : FictionetSpec.Ip.ipv4MinReassembly ≤ mtu.val
  mtu_hi : mtu.val ≤ fictionet_layer_ip.icmp.MESSAGE_MAX.val
  tcp_new : ∃ fresh, fictionet_layer_tcp.Tcp.new tmem tcfg tarenas key = ok (some fresh) ∧
    TcpLayerTopStart.InstallsCookieKey tmem fresh tcp₀ cookieKey
  udp_meta_lawful : Machines.Storage.SliceLawful
    umem.coreconvertAsRefSelf_MetaSliceMetaInst
    umem.coreconvertAsMutSelf_MetaSliceMetaInst
  udp_payload_lawful : Machines.Storage.SliceLawful
    umem.coreconvertAsRefSelf_PayloadSliceU8Inst
    umem.coreconvertAsMutSelf_PayloadSliceU8Inst
  udp_rows_lawful : Machines.Storage.RowsLawful
    umem.fictionet_corelayerRowsSelf_RowsSocketInst
  udp_new : fictionet_layer_udp.Udp.new umem ucfg uhost uarenas = ok (some udp₀)

/-- Parameterized open-API whole-stack safety theorem (`net_meets_rfc_open_of_link`). -/
theorem net_meets_rfc_open_of_link {M Bf Rn Rw Ow UX UM UP UR UAD : Type}
    (hlink : LinkMeetsRfcProducer)
    (medium : fictionet_layer_link.Medium) (address : Std.Array U8 6#usize) (mtu : Usize) (loopback : Bool) (sources : fictionet_layer_link.Sources) (st : Stack)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey)
    (tmem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow)
    (tBuf : Machines.Storage.SliceLawful tmem.coreconvertAsRefSelf_BufferSliceU8Inst tmem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (tRuns : Machines.Storage.SliceLawful tmem.coreconvertAsRefSelf_RunsSliceRunInst tmem.coreconvertAsMutSelf_RunsSliceRunInst)
    (tRows : Machines.Storage.RowsLawful tmem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (tOwed : Machines.Storage.SliceLawful tmem.coreconvertAsRefSelf_OwedSliceOwedInst tmem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (tcfg : fictionet_layer_tcp.memory.Config) (tarenas : fictionet_layer_tcp.memory.Arenas M Bf Rn Rw Ow)
    (tcp₀ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow)
    (umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD) (ucfg : fictionet_layer_udp.memory.Config)
    (uhost : fictionet_layer_udp.memory.HostConfig) (uarenas : fictionet_layer_udp.memory.Arenas UX UM UP UR UAD)
    (udp₀ : fictionet_layer_udp.Udp UX UM UP UR UAD)
    (hinit : NetOpenStackInit medium address mtu loopback sources st key cookieKey tmem tBuf tRuns tRows tOwed tcfg tarenas tcp₀ umem ucfg uhost uarenas udp₀) :
    ∃ Rel, Rel (netStackOf st tcp₀ udp₀) [] [] ∧
      Machines.Calls.StackMeetsRfc netRouted netLinkTakes netIpTakes
        (netTcpTakes tmem) (netUdpTakes umem)
        netLinkApi netIpApi (netTcpOpenApi tmem) (netUdpApi umem)
        (netLinkRfc medium address sources mtu) _root_.Link.Calls.linkReading
        (netIpRfc mtu loopback) RfcFormIpReading.ipReading
        (TcpProtoSpec.HostCalls.tcpHostForm tcfg.receive_bytes key (tcpCookieTags cookieKey))
        TcpProtoSpec.HostCalls.tcpReading
        (netUdpRfc umem ucfg uhost uarenas) Udp.Host.udpReading
        (_root_.Link.Calls.linkMaxFrameFor (UScalar.cast .U32 mtu)) RfcFormIpReading.ipMaxPacketLen
        TcpProtoSpec.maxIpPayload Udp.maxLength
        (fun _ _ => True) (fun _ _ => True) Udp.Host.udpBack
        (fun _ _ => True) (fun _ _ => True) Rel
        (_root_.Link.Calls.linkSizedDownFor (UScalar.cast .U32 mtu)) _root_.Link.Calls.linkSized
        (fun rq n => n = rq.payload.val) (fun _ _ => True) (fun _ _ => True) := by
  obtain ⟨⟨larenas, _, hlink_new⟩, hip_build⟩ :=
    net_stack_new_parts medium address mtu loopback sources st hinit.mtu_lo hinit.mtu_hi hinit.stack_new
  obtain ⟨Rel₁, start₁, m₁⟩ :=
    hlink fictionet_layer_link.memory.Config.DEFAULT larenas medium address sources
      (UScalar.cast .U32 mtu) st.link hlink_new
  have hrouters : _root_.Link.Calls.linkRouterPlaces
      LinkMem.coreconvertAsRefSelf_Routers6SliceRouter6Inst larenas.routers6 =
      fictionet_layer_link.nd.ROUTERS6.val := by
    change max 2 larenas.routers6.to_slice.val.length = fictionet_layer_link.nd.ROUTERS6.val
    simp [Std.Array.val_to_slice, larenas.routers6.property, fictionet_layer_link.nd.ROUTERS6]
  rw [hrouters] at m₁
  obtain ⟨Rel₂, start₂, m₂⟩ :=
    IpLayerTop.ip_meets_rfc IpMem
      (Machines.Storage.sliceLawful_array _ _) (Machines.Storage.sliceLawful_array _ _)
      (Machines.Storage.sliceLawful_array _ _) (Machines.Storage.sliceLawful_array _ _)
      (Machines.Storage.sliceLawful_array _ _) (Machines.Storage.sliceLawful_array _ _)
      (Machines.Storage.sliceLawful_array _ _) (Machines.Storage.sliceLawful_array _ _)
      (Machines.Storage.sliceLawful_array _ _) (Machines.Storage.sliceLawful_array _ _)
      (stackIpConfig mtu loopback) stackIpLimits stackIpArenas
      (emptySlice _) (emptySlice _) (emptySlice _) (emptySlice _)
      st.ip hip_build
  have m₂' : Machines.Calls.MeetsRfc netIpTakes netIpApi
      (netIpRfc mtu loopback) RfcFormIpReading.ipReading RfcFormIpReading.ipMaxPacketLen
      (fun _ _ => True) (Machines.Calls.pairBack Udp.Host.udpBack) Rel₂
      (fun rq n => n = rq.payload.val) _root_.Link.Calls.linkSized := by
    rw [← ipBackUp_eq_pairBack]
    exact m₂
  obtain ⟨fresh, tcpNew, installed⟩ := hinit.tcp_new
  obtain ⟨Rel₃, start₃, m₃_raw, -⟩ :=
    TcpLayerTopAssemblyDischarges.tcp_meets_rfc_discharged (cookieKey := cookieKey)
      tmem tBuf tRuns tRows tOwed tcfg tarenas key fresh tcpNew tcp₀ installed
  have m₃ := meetsRfc_sizedDown_of_down (szD := fun rq n => n = rq.payload.val)
    m₃_raw max_payload_le_usize_max_tcp tcpReading_unit_sized
  obtain ⟨Rel₄, start₄, m₄_raw⟩ :=
    UdpLayerTop.udp_meets_rfc umem
      hinit.udp_meta_lawful hinit.udp_payload_lawful hinit.udp_rows_lawful
      ucfg uhost uarenas udp₀ hinit.udp_new
  have m₄ := meetsRfc_sizedDown_of_down (szD := fun rq n => n = rq.payload.val)
    m₄_raw max_payload_le_usize_max_udp udpReading_unit_sized
  exact Machines.Calls.stack_meets_rfc
    m₁ m₂' m₃ m₄
    (fun s rq hd _ heq => IpLayerPads.pads_nothing IpMem s rq hd trivial heq)
    (fun s rq hd _ heq => TcpLayerTop.pads_nothing tmem s rq hd trivial heq)
    (fun _ rq _ _ _ => nomatch rq)
    routed_up_total
    (stack_bounds_fit (UScalar.cast .U32 mtu)
      (LinkEffect.link_new_device_mtu LinkMem fictionet_layer_link.memory.Config.DEFAULT
        larenas medium address sources (UScalar.cast .U32 mtu) st.link hlink_new).2)
    start₁ start₂ start₃ start₄

/-- Parameterized open-API driven-run timeliness theorem (`net_on_time_open_of_link`). -/
theorem net_on_time_open_of_link {M Bf Rn Rw Ow UX UM UP UR UAD : Type}
    (hlink : LinkMeetsRfcProducer)
    (medium : fictionet_layer_link.Medium) (address : Std.Array U8 6#usize) (mtu : Usize) (loopback : Bool) (sources : fictionet_layer_link.Sources) (st : Stack)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey)
    (tmem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow)
    (tBuf : Machines.Storage.SliceLawful tmem.coreconvertAsRefSelf_BufferSliceU8Inst tmem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (tRuns : Machines.Storage.SliceLawful tmem.coreconvertAsRefSelf_RunsSliceRunInst tmem.coreconvertAsMutSelf_RunsSliceRunInst)
    (tRows : Machines.Storage.RowsLawful tmem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (tOwed : Machines.Storage.SliceLawful tmem.coreconvertAsRefSelf_OwedSliceOwedInst tmem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (tcfg : fictionet_layer_tcp.memory.Config) (tarenas : fictionet_layer_tcp.memory.Arenas M Bf Rn Rw Ow)
    (tcp₀ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow)
    (umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD) (ucfg : fictionet_layer_udp.memory.Config)
    (uhost : fictionet_layer_udp.memory.HostConfig) (uarenas : fictionet_layer_udp.memory.Arenas UX UM UP UR UAD)
    (udp₀ : fictionet_layer_udp.Udp UX UM UP UR UAD)
    (hinit : NetOpenStackInit medium address mtu loopback sources st key cookieKey tmem tBuf tRuns tRows tOwed tcfg tarenas tcp₀ umem ucfg uhost uarenas udp₀)
    {T : Nat} {s} {D : List Nat}
    (run : Machines.Calls.DrivenReach
      (Machines.Calls.stackT netRouted netLinkTakes netIpTakes (netTcpTakes tmem) (netUdpTakes umem))
      (Machines.Calls.stackApi (netTcpOpenApi tmem) (netUdpApi umem))
      (Machines.Calls.pairBackUp (fun _ _ => True) (fun _ _ => True))
      (Machines.Calls.pairSized (fun _ _ => True) (fun _ _ => True))
      (Machines.Calls.stackInside netRouted netLinkTakes netIpTakes (netTcpTakes tmem) (netUdpTakes umem))
      (netStackOf st tcp₀ udp₀) T s D) :
    StackOnTime netRouted
      (netLinkRfc medium address sources mtu) _root_.Link.Calls.linkReading
      (netIpRfc mtu loopback) RfcFormIpReading.ipReading
      (TcpProtoSpec.HostCalls.tcpHostForm tcfg.receive_bytes key (tcpCookieTags cookieKey))
      TcpProtoSpec.HostCalls.tcpReading
      (netUdpRfc umem ucfg uhost uarenas) Udp.Host.udpReading
      s T D := by
  obtain ⟨Rel, hstart, hm⟩ :=
    net_meets_rfc_open_of_link hlink medium address mtu loopback sources st key cookieKey tmem tBuf tRuns tRows tOwed
      tcfg tarenas tcp₀ umem ucfg uhost uarenas udp₀ hinit
  obtain ⟨Rel₄, start₄, m₄⟩ :=
    UdpLayerTop.udp_meets_rfc umem
      hinit.udp_meta_lawful hinit.udp_payload_lawful hinit.udp_rows_lawful
      ucfg uhost uarenas udp₀ hinit.udp_new
  exact stackOnTime_of_stackMeetsRfc hm hstart
    (_root_.Link.Calls.rfc_recoverable_empty _)
    (IpLayerTop.ip_recoverable_empty _ _)
    TcpProtoSpec.HostCalls.tcp_recoverable_empty
    (udp_recoverable_of_meetsRfc m₄ start₄)
    run

end NetTopCore
