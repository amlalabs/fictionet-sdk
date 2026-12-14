import IpLayer.Step.Build
import IpLayer.Effect.HostNew
import IpLayer.Effect.New
import IpLayer.Effect.ArenasFit
import IpLayer.Effect.MemoryLayout
import IpLayer.Lemmas.Reassembles

/-! # Shared host fixture for IP layer acceptance

Concrete dual-stack slice-backed `Ip.build` witness (`mtu = 1280`,
`hop_limit = 64`, `192.0.2.1/24`, `2001:db8::1/64`, 2-slot x 1280-byte ICMP
queue, 0 reassembly slots, empty static routing tables, `any_ip = false`)
shared by `LayerIpAcceptance`, `LayerIpAcceptanceRoutes`, and
`LayerIpAcceptanceReassembly`. -/

open Aeneas Aeneas.Std Result fictionet_layer_ip

namespace IpLayerAcceptance

def slOf {α : Type} (l : List α) (h : l.length ≤ 4294967295 := by decide) : Slice α :=
  Slice.from l (by have := h; scalar_tac)

def idAsRef (α : Type) : core.convert.AsRef (Slice α) (Slice α) :=
  { as_ref := fun s => ok s }

def idAsMut (α : Type) : core.convert.AsMut (Slice α) (Slice α) :=
  { as_mut := fun s => ok (s, fun s' => s') }

def testMem :
    memory.Memory Unit (Slice Cidr4) (Slice Cidr6) (Slice routes.Route4) (Slice routes.Route6)
      (Slice reasm.Slot) (Slice U8) (Slice icmp.Message) (Slice U8) (Slice PathMtu4) (Slice Pmtu6) :=
  { coreconvertAsRefSelf_Addresses4SliceCidr4Inst := idAsRef _
    coreconvertAsMutSelf_Addresses4SliceCidr4Inst := idAsMut _
    coreconvertAsRefSelf_Addresses6SliceCidr6Inst := idAsRef _
    coreconvertAsMutSelf_Addresses6SliceCidr6Inst := idAsMut _
    coreconvertAsRefSelf_Routes4SliceRoute4Inst := idAsRef _
    coreconvertAsMutSelf_Routes4SliceRoute4Inst := idAsMut _
    coreconvertAsRefSelf_Routes6SliceRoute6Inst := idAsRef _
    coreconvertAsMutSelf_Routes6SliceRoute6Inst := idAsMut _
    coreconvertAsRefSelf_SlotsSliceSlotInst := idAsRef _
    coreconvertAsMutSelf_SlotsSliceSlotInst := idAsMut _
    coreconvertAsRefSelf_ReassemblySliceU8Inst := idAsRef _
    coreconvertAsMutSelf_ReassemblySliceU8Inst := idAsMut _
    coreconvertAsRefSelf_MessagesSliceMessageInst := idAsRef _
    coreconvertAsMutSelf_MessagesSliceMessageInst := idAsMut _
    coreconvertAsRefSelf_MessageBytesSliceU8Inst := idAsRef _
    coreconvertAsMutSelf_MessageBytesSliceU8Inst := idAsMut _
    coreconvertAsRefSelf_PathMtu4SlicePathMtu4Inst := idAsRef _
    coreconvertAsMutSelf_PathMtu4SlicePathMtu4Inst := idAsMut _
    coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst := idAsRef _
    coreconvertAsMutSelf_PathMtu6SlicePmtu6Inst := idAsMut _ }

theorem testMem_slice_lawful {α : Type} :
    Machines.Storage.SliceLawful (idAsRef α) (idAsMut α) :=
  fun x => ⟨x, fun s' => s', rfl, rfl, fun _ _ => rfl⟩

/-- Host configuration: MTU 1280, default hop limit 64, 60 s reassembly timeout. -/
def hostCfg : Config :=
  { gateway4 := 0#u32
    gateway6 := 0#u128
    hop_limit := 64#u8
    mtu := 1280#usize
    path_mtu_expiry_ms := (PATH_MTU_EXPIRY_MS, PATH_MTU_EXPIRY_MS)
    reassembly_timeout_ms := 60000#u64
    any_ip := false, loopback := false }

/-- `192.0.2.1/24` (RFC 5737 TEST-NET-1). -/
def hostV4 : Cidr4 := { address := 3221225985#u32, «prefix» := 24#u8 }

/-- `2001:db8::1/64` (RFC 3849 documentation prefix). -/
def hostV6 : Cidr6 := { address := 42540766411282592856903984951653826561#u128, «prefix» := 64#u8 }

def hostLimits : memory.Limits :=
  { addresses4 := 4#usize
    addresses6 := 4#usize
    routes4 := 4#usize
    routes6 := 4#usize
    slots := 1#usize
    data_max := 1264#usize
    messages := 2#usize
    message_bytes := 1280#usize
    path_mtu_entries := (61#usize, 61#usize) }

def hostArenas :
    memory.Arenas Unit (Slice Cidr4) (Slice Cidr6) (Slice routes.Route4) (Slice routes.Route6)
      (Slice reasm.Slot) (Slice U8) (Slice icmp.Message) (Slice U8) (Slice PathMtu4) (Slice Pmtu6) :=
  { addresses4 := slOf (List.replicate 4 NO_CIDR4) (by simp)
    addresses6 := slOf (List.replicate 4 NO_CIDR6) (by simp)
    routes4 := slOf (List.replicate 4 routes.NO_ROUTE4) (by simp)
    routes6 := slOf (List.replicate 4 routes.NO_ROUTE6) (by simp)
    slots := slOf [reasm.FREE] (by simp)
    reassembly := slOf (List.replicate 1550 0#u8) (by simp only [List.length_replicate]; decide)
    messages := slOf (List.replicate 2 icmp.NO_MESSAGE) (by simp)
    message_bytes := slOf (List.replicate 2560 0#u8) (by simp only [List.length_replicate]; decide)
    path_mtu4 := slOf (List.replicate 61 NO_PMTU4) (by simp)
    path_mtu6 := slOf (List.replicate 61 NO_PMTU6) (by simp) }

def hostAddrs4 : Slice Cidr4 := slOf [hostV4] (by simp)
def hostAddrs6 : Slice Cidr6 := slOf [hostV6] (by simp)
def emptyG4 : Slice U32 := slOf [] (by simp)
def emptyG6 : Slice U128 := slOf [] (by simp)

theorem fill_exists {T : Type} (cl : core.clone.Clone T) (s : Slice T) (v : T)
    (hcl : ∀ x, cl.clone x = ok x) :
    ∃ s', core.slice.Slice.fill cl s v = ok s' ∧ s'.length = s.length := by
  obtain ⟨s', hs', hl, _⟩ := IpLayerWire.ok_of_spec
    (core.slice.Slice.fill.spec cl s v (by rw [hcl v, WP.spec_ok]))
  exact ⟨s', hs', hl⟩

theorem host_addrs_valid_loops : Ip.addrs_valid_loop0 hostAddrs4 true 0#usize = ok true ∧
    Ip.addrs_valid_loop1 hostAddrs6 true 0#usize = ok true := by
  have hlen4 : Slice.len hostAddrs4 = 1#usize := UScalar.eq_of_val_eq (by simp [hostAddrs4, slOf, Slice.from_val])
  have hlen6 : Slice.len hostAddrs6 = 1#usize := UScalar.eq_of_val_eq (by simp [hostAddrs6, slOf, Slice.from_val])
  have hidx4 : Slice.index_usize hostAddrs4 0#usize = ok hostV4 := by
    obtain ⟨x, hx, hxv⟩ := IpLayerWire.ok_of_spec
      (Slice.index_usize_spec hostAddrs4 0#usize (by simp [hostAddrs4, slOf, Slice.length, Slice.from_val]))
    rw [hx, hxv]; simp [hostAddrs4, slOf, Slice.from_val]
  have hidx6 : Slice.index_usize hostAddrs6 0#usize = ok hostV6 := by
    obtain ⟨x, hx, hxv⟩ := IpLayerWire.ok_of_spec
      (Slice.index_usize_spec hostAddrs6 0#usize (by simp [hostAddrs6, slOf, Slice.length, Slice.from_val]))
    rw [hx, hxv]; simp [hostAddrs6, slOf, Slice.from_val]
  have hs4_24 : (hostV4.address >>> 24#i32) = ok 192#u32 := by
    obtain ⟨x, hx, hxv, _⟩ := IpLayerWire.ok_of_spec
      (U32.ShiftRight_IScalar_spec (x := hostV4.address) (y := 24#i32) (by decide) (by decide))
    rw [hx]; congr 1; exact UScalar.eq_of_val_eq (by rw [hxv, Nat.shiftRight_eq_div_pow]; decide)
  have hm4 : mask4 24#u8 = ok 4294967040#u32 := by
    obtain ⟨m, hm, hmv⟩ := IpLayerWire.ok_of_spec (IpLayerHost.mask4_spec 24#u8)
    rw [hm]; congr 1; apply UScalar.eq_of_val_eq
    have hbv := congrArg BitVec.toNat hmv
    simp only [UScalar.bv_toNat] at hbv
    rw [hbv]; decide
  have hadd01 : (0#usize : Usize) + 1#usize = ok 1#usize := by
    obtain ⟨x, hx, hxv⟩ := IpLayerWire.ok_of_spec (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
    have hx1 : x = 1#usize := UScalar.eq_of_val_eq (by rw [hxv]; rfl)
    rw [hx, hx1]
  have hloop00 : Ip.addrs_valid_loop0_loop0 hostAddrs4 true hostV4.address 0#usize = ok true := by
    rw [Ip.addrs_valid_loop0_loop0]
    simp only [hlen4, show (0#usize < 1#usize) = true by decide, Bool.and_true, ↓reduceIte,
      hidx4, bind_ok, hostV4, show (24#u8 < 31#u8) = true by decide, hm4, lift]
    have hne : (3221225985#u32 = ((3221225985#u32 &&& 4294967040#u32) ||| ~~~4294967040#u32)) = false := by decide
    simp only [hne, Bool.false_eq_true, ↓reduceIte, hadd01, bind_ok]
    rw [Ip.addrs_valid_loop0_loop0]
    simp [hlen4]
  have hloop0 : Ip.addrs_valid_loop0 hostAddrs4 true 0#usize = ok true := by
    have hspec : Ip.addrs_valid_loop0 hostAddrs4 true 0#usize ⦃ b => b = true ⦄ := by
      rw [Ip.addrs_valid_loop0]
      have hlt01 : ((0#usize < 1#usize) && true) = true := by decide
      simp only [hlen4, hlt01, ↓reduceIte]
      have h1 : Slice.index_usize hostAddrs4 0#usize ⦃ e => e = hostV4 ⦄ := by rw [hidx4]; simp
      have h2 : (hostV4.address >>> 24#i32) ⦃ x => x = 192#u32 ⦄ := by rw [hs4_24]; simp
      have h3 : mask4 24#u8 ⦃ m => m = 4294967040#u32 ⦄ := by rw [hm4]; simp
      have h4 : Ip.addrs_valid_loop0_loop0 hostAddrs4 true hostV4.address 0#usize ⦃ b => b = true ⦄ := by
        rw [hloop00]; simp
      have h5 : (0#usize : Usize) + 1#usize ⦃ x => x = 1#usize ⦄ := by rw [hadd01]; simp
      step with h1 as ⟨_, e1⟩; subst e1
      step with h2 as ⟨_, e2⟩; subst e2
      have hok2 : (decide (hostV4.«prefix» > 32#u8) || decide (192#u32 = 0#u32) ||
          decide (192#u32 = 127#u32) || decide (192#u32 >= 224#u32)) = false := by decide
      simp only [hok2, Bool.false_eq_true, ↓reduceIte, bind_ok]
      have hp24 : hostV4.«prefix» = 24#u8 := rfl
      have hlt31 : (24#u8 : U8) < 31#u8 := by decide
      simp only [hp24, hlt31, ↓reduceIte]
      step with h3 as ⟨_, e3⟩; subst e3
      simp only [lift, bind_ok]
      have hbcast_ne : ((hostV4.address &&& 4294967040#u32) ||| ~~~4294967040#u32) ≠ core.num.U32.MAX := by
        unfold core.num.U32.MAX hostV4; decide
      simp only [hbcast_ne, ↓reduceIte, bind_ok]
      step with h4 as ⟨_, e4⟩; subst e4
      step with h5 as ⟨_, e5⟩; subst e5
      rw [Ip.addrs_valid_loop0]
      simp [hlen4]
    obtain ⟨b, hb, rfl⟩ := IpLayerWire.ok_of_spec hspec; exact hb
  have hs6_120 : (hostV6.address >>> 120#i32) = ok 32#u128 := by
    obtain ⟨x, hx, hxv, _⟩ := IpLayerWire.ok_of_spec
      (U128.ShiftRight_IScalar_spec (x := hostV6.address) (y := 120#i32) (by decide) (by decide))
    rw [hx]; congr 1; exact UScalar.eq_of_val_eq (by rw [hxv, Nat.shiftRight_eq_div_pow]; decide)
  have hloop1 : Ip.addrs_valid_loop1 hostAddrs6 true 0#usize = ok true := by
    rw [Ip.addrs_valid_loop1]
    have hlt01 : ((0#usize < 1#usize) && true) = true := by decide
    simp only [hlen6, hlt01, ↓reduceIte]
    rw [hidx6, bind_ok, hs6_120, bind_ok]
    have hok2 : ((((hostV6.«prefix» > 128#u8) || (32#u128 = 255#u128)) || (hostV6.address = 0#u128)) ||
        (hostV6.address = 1#u128)) = false := by decide
    simp only [hok2, Bool.false_eq_true, ↓reduceIte, bind_ok]
    rw [hadd01, bind_ok]
    rw [Ip.addrs_valid_loop1]
    simp [hlen6]
  exact ⟨hloop0, hloop1⟩

theorem host_addrs_valid : Ip.addrs_valid testMem hostAddrs4 hostAddrs6 = ok true := by
  unfold Ip.addrs_valid
  rw [host_addrs_valid_loops.1, bind_ok, host_addrs_valid_loops.2]

theorem empty_to_slice (α : Type) : (Std.Array.empty α).to_slice = slOf ([] : List α) (by simp) := by
  apply Aeneas.Std.Slice.ext
  simp [Std.Array.val_to_slice, Std.Array.empty, slOf, Slice.from_val]

/-- `Host.add4`'s check of the host's one IPv4 address, with no IPv6 address. -/
theorem host_v4_valid :
    Ip.addrs_valid testMem hostAddrs4 (Std.Array.empty Cidr6).to_slice = ok true := by
  unfold Ip.addrs_valid
  rw [host_addrs_valid_loops.1, bind_ok, empty_to_slice, Ip.addrs_valid_loop1]
  simp [slOf, Slice.len]

/-- `Host.add6`'s check of the host's one IPv6 address. -/
theorem host_v6_valid :
    Ip.addrs_valid testMem (Std.Array.empty Cidr4).to_slice (Array.make 1#usize [hostV6]).to_slice =
      ok true := by
  have h6 : (Array.make 1#usize [hostV6]).to_slice = hostAddrs6 := by
    apply Aeneas.Std.Slice.ext
    simp [Std.Array.val_to_slice, Array.make, hostAddrs6, slOf, Slice.from_val]
  unfold Ip.addrs_valid
  rw [empty_to_slice, h6]
  have hl0 : Ip.addrs_valid_loop0 (slOf ([] : List Cidr4) (by simp)) true 0#usize = ok true := by
    rw [Ip.addrs_valid_loop0]
    simp [slOf, Slice.len]
  rw [hl0, bind_ok, host_addrs_valid_loops.2]

theorem hostCfg_payload_limits : ∃ pm, payload_limits hostCfg.mtu = ok pm := by
  obtain ⟨pm, hpm, _⟩ := IpLayerWire.ok_of_spec
    (IpLayerHost.payload_limits_spec hostCfg.mtu (by decide) (by decide))
  exact ⟨pm, hpm⟩

theorem testMem_laws : IpLayerWire.MemLaws testMem :=
  ⟨testMem_slice_lawful, testMem_slice_lawful, testMem_slice_lawful, testMem_slice_lawful,
   testMem_slice_lawful, testMem_slice_lawful, testMem_slice_lawful, testMem_slice_lawful,
   testMem_slice_lawful, testMem_slice_lawful⟩

/-- Check B2 witness: `Ip.build` accepts our closed dual-stack configuration
(`192.0.2.1/24`, `2001:db8::1/64`, MTU 1280, hop limit 64, 60 s reassembly
timeout, 2 × 1280 B ICMP queue). Proved strictly on the foundations. -/
theorem ip_starts_net_default :
    ∃ s₀, Ip.build testMem hostCfg hostLimits hostArenas hostAddrs4 hostAddrs6 emptyG4 emptyG6 =
      ok (some s₀) := by
  unfold Ip.build
  obtain ⟨half64, hhalf64, hhalf64v⟩ := IpLayerWire.ok_of_spec
    (U64.div_spec (x := core.num.U64.MAX) (y := 2#u64) (by decide))
  have hmax64 : core.num.U64.MAX.val = U64.max := by simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
  have h1f : (((((hostCfg.hop_limit = 0#u8) || (hostCfg.reassembly_timeout_ms = 0#u64)) ||
      (hostCfg.reassembly_timeout_ms > half64)) ||
      (hostCfg.path_mtu_expiry_ms.1 < PATH_MTU_EXPIRY_MS)) ||
      (hostCfg.path_mtu_expiry_ms.2 < PATH_MTU_EXPIRY_MIN6_MS)) = false := by
    have h60 : 60000 ≤ U64.max / 2 := by simp [U64.max, U64.numBits]
    have h2v : (2#u64).val = 2 := rfl
    have hle60 : 60000 ≤ half64.val := by rw [hhalf64v, hmax64, h2v]; exact h60
    have h60v : hostCfg.reassembly_timeout_ms.val = 60000 := rfl
    have hgt : ¬ (hostCfg.reassembly_timeout_ms > half64) := by
      intro h; have : half64.val < hostCfg.reassembly_timeout_ms.val := h; omega
    have he4 : ¬ (hostCfg.path_mtu_expiry_ms.1 < PATH_MTU_EXPIRY_MS) := by
      unfold hostCfg PATH_MTU_EXPIRY_MS; decide
    have he6 : ¬ (hostCfg.path_mtu_expiry_ms.2 < PATH_MTU_EXPIRY_MIN6_MS) := by
      unfold hostCfg PATH_MTU_EXPIRY_MS PATH_MTU_EXPIRY_MIN6_MS; decide
    simp only [hgt, he4, he6, decide_false, Bool.or_false]; unfold hostCfg; decide
  have hexp : hostCfg.path_mtu_expiry_ms = (hostCfg.path_mtu_expiry_ms.1, hostCfg.path_mtu_expiry_ms.2) := rfl
  rw [hhalf64, bind_ok, hexp]; simp only [Std.uncurry_apply_pair, h1f, Bool.false_eq_true, ↓reduceIte]
  have hemp6 : core.slice.Slice.is_empty hostAddrs6 = ok false := by
    unfold core.slice.Slice.is_empty
    simp [hostAddrs6, slOf, Slice.from_val]
  rw [hemp6, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
  have hmtu_ok : ((hostCfg.mtu < v6.MTU_MIN) || (hostCfg.mtu > LENGTH_MAX)) = false := by
    unfold hostCfg v6.MTU_MIN LENGTH_MAX; decide
  simp only [hmtu_ok, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨halfSz, hhalfSz, hhalfSzv⟩ := IpLayerWire.ok_of_spec
    (Usize.div_spec (x := core.num.Usize.MAX) (y := 2#usize) (by decide))
  have hmaxSz : core.num.Usize.MAX.val = Usize.max := by
    unfold core.num.Usize.MAX; simp only [UScalar.ofNatCore_val_eq]
  have hmsgLe : hostLimits.messages ≤ halfSz := by
    have h4g : 4294967295 ≤ Usize.max := by scalar_tac
    have h2v : (2#usize).val = 2 := rfl
    have hle2 : 2 ≤ halfSz.val := by rw [hhalfSzv, hmaxSz, h2v]; omega
    have hm2v : hostLimits.messages.val = 2 := rfl
    show hostLimits.messages.val ≤ halfSz.val
    omega
  have hany_f : hostCfg.any_ip = false := rfl
  let need : memory.Layout :=
    { addresses4 := 4#usize, addresses6 := 4#usize, routes4 := 4#usize, routes6 := 4#usize,
      slots := 1#usize, data_max := 1264#usize, reassembly_bytes := 1550#usize,
      messages := 2#usize, message_bytes := 1280#usize, messages_bytes := 2560#usize,
      path_mtu_entries := (61#usize, 61#usize) }
  have hlay : memory.layout hostLimits = ok need := by
    have hcap : ¬ (1264#usize > reasm.DATA_MAX) := by rw [IpEffect.reasm_DATA_MAX_eq]; decide
    have hdiv8 : (1264#usize : Usize) / 8#usize = ok 158#usize := by
      obtain ⟨x, hx, hxv⟩ := IpLayerWire.ok_of_spec (Usize.div_spec (x := 1264#usize) (y := 8#usize) (by decide))
      rw [hx]; congr 1; exact UScalar.eq_of_val_eq (by rw [hxv]; rfl)
    have hmul8 : (158#usize : Usize) * 8#usize = ok 1264#usize := by
      obtain ⟨x, hx, hxv⟩ := IpLayerWire.ok_of_spec (Usize.mul_spec (x := 158#usize) (y := 8#usize) (by scalar_tac))
      rw [hx]; congr 1; exact UScalar.eq_of_val_eq (by rw [hxv]; rfl)
    obtain ⟨sb, hsb, hsbv⟩ := IpLayerReassemble.slot_bytes_spec 1264#usize (by decide)
    have hsb1550 : sb = 1550#usize := UScalar.eq_of_val_eq (by
      rw [hsbv]; simp [IpLayerReassemble.slotBytesNat, IpLayerReassemble.ceilDiv8])
    have hmul0 : (1#usize : Usize) * 1550#usize = ok 1550#usize := by
      obtain ⟨x, hx, hxv⟩ := IpLayerWire.ok_of_spec (Usize.mul_spec (x := 1#usize) (y := 1550#usize) (by scalar_tac))
      rw [hx]; congr 1; exact UScalar.eq_of_val_eq (by rw [hxv]; rfl)
    have hmulm : (2#usize : Usize) * 1280#usize = ok 2560#usize := by
      obtain ⟨x, hx, hxv⟩ := IpLayerWire.ok_of_spec (Usize.mul_spec (x := 2#usize) (y := 1280#usize) (by scalar_tac))
      rw [hx]; congr 1; exact UScalar.eq_of_val_eq (by rw [hxv]; rfl)
    have hcapped : IpEffect.cappedDataMax hostLimits = 1264#usize := by
      unfold IpEffect.cappedDataMax
      dsimp only [hostLimits]
      simp only [hcap, ↓reduceIte]
    rw [IpEffect.layout_effect]
    exact ⟨{ eighths := 158#usize, slotBytes := 1550#usize },
      { eighthsCall := by rw [hcapped]; exact hdiv8
        dataMaxCall := hmul8
        slotBytesCall := by
          show reasm.slot_bytes 1264#usize = ok 1550#usize
          rw [hsb, hsb1550]
        reassemblyBytesCall := hmul0
        messagesBytesCall := hmulm
        addresses4Eq := rfl
        addresses6Eq := rfl
        routes4Eq := rfl
        routes6Eq := rfl
        slotsEq := rfl
        messagesEq := rfl
        messageBytesEq := rfl
        pathMtuEntriesEq := rfl }⟩
  have hhdr20 : v4.HEADER = 20#usize := by unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
  have hadd1284 : (1264#usize : Usize) + 20#usize = ok 1284#usize := by
    obtain ⟨x, hx, hxv⟩ := IpLayerWire.ok_of_spec (Usize.add_spec (x := 1264#usize) (y := 20#usize) (by scalar_tac))
    rw [hx]; congr 1; exact UScalar.eq_of_val_eq (by rw [hxv]; rfl)
  have hadd1284' : need.data_max + 20#usize = ok 1284#usize := hadd1284
  have hlv : memory.limits_valid hostLimits hostCfg.mtu = ok true := by
    have hmtuV : hostCfg.mtu.val = 1280 := by unfold hostCfg; rfl
    have hfits : (IpEffect.buildEmtuR hostCfg.mtu).val ≤ (1284#usize : Usize).val := by
      rw [IpEffect.buildEmtuR_val, hmtuV]; decide
    exact IpEffect.limits_valid_of_fields (by unfold hostCfg LENGTH_MAX; decide) hhalfSz
      (by unfold hostLimits; decide) hmsgLe (by unfold hostLimits hostCfg; decide)
      (by unfold hostLimits LENGTH_MAX; decide) hlay (by rw [hhdr20]; exact hadd1284') (by unfold hostLimits; decide)
      hfits
  rw [hlv, bind_ok]
  simp only [↓reduceIte, hany_f, Bool.false_eq_true, host_addrs_valid, bind_ok]
  have hfew6 : ¬ (Slice.len hostAddrs6 > 8#usize) := by
    have h1 : Slice.len hostAddrs6 = 1#usize :=
      UScalar.eq_of_val_eq (by simp [hostAddrs6, slOf, Slice.from_val])
    rw [h1]; decide
  simp only [IpLayerSix.configured6_eq, bind_ok, hfew6, ↓reduceIte]
  -- Evaluate `Ip.new`
  have hnew : ∃ ip0, Ip.new testMem hostCfg hostLimits hostArenas = ok (some ip0) ∧
      ip0.host.config = hostCfg ∧
      (ip0.host.v4.length = 4 ∧ ip0.host.v4_len = 0#usize) ∧
      (ip0.host.v6.length = 4 ∧ ip0.host.v6_len = 0#usize) ∧
      ip0.host.link_mtu6 = 0#u32 ∧ ip0.host.address_limits = (4#usize, 4#usize) := by
    have hfit : memory.Arenas.fit testMem hostArenas need = ok true := by
      rw [IpEffect.arenas_fit_effect]
      refine .fits (s4 := hostArenas.addresses4) (s6 := hostArenas.addresses6)
        (r4 := hostArenas.routes4) (r6 := hostArenas.routes6) (sl := hostArenas.slots)
        (re := hostArenas.reassembly) (ms := hostArenas.messages) (mb := hostArenas.message_bytes)
        (p4 := hostArenas.path_mtu4) (p6 := hostArenas.path_mtu6)
        rfl ?_ rfl ?_ rfl ?_ rfl ?_ rfl ?_ rfl ?_ rfl ?_ rfl ?_ rfl ?_ rfl ?_
      all_goals (simp only [hostArenas, need, slOf, Slice.len, Slice.from_val,
        List.length_replicate]; decide)
    have hicmp : ∃ owed, icmp.Icmp.new testMem hostArenas.messages hostArenas.message_bytes need = ok owed := by
      obtain ⟨q1, hq1, _⟩ := fill_exists icmp.Message.Insts.CoreCloneClone hostArenas.messages icmp.NO_MESSAGE (fun _ => rfl)
      have hspec : icmp.Icmp.new testMem hostArenas.messages hostArenas.message_bytes need ⦃ _ => True ⦄ := by
        unfold icmp.Icmp.new
        have hm : testMem.coreconvertAsMutSelf_MessagesSliceMessageInst.as_mut hostArenas.messages
            ⦃ p => p = (hostArenas.messages, fun s' => s') ⦄ := by simp [testMem, idAsMut]
        have hf : core.slice.Slice.fill icmp.Message.Insts.CoreCloneClone hostArenas.messages icmp.NO_MESSAGE
            ⦃ s => s = q1 ⦄ := by rw [hq1]; simp
        step with hm as ⟨_, _, e1, e2⟩; subst e1; subst e2
        step with hf as ⟨_, _⟩
      obtain ⟨owed, howed, _⟩ := IpLayerWire.ok_of_spec hspec
      exact ⟨owed, howed⟩
    obtain ⟨owed, howed⟩ := hicmp
    have hhost : ∃ h0, Host.new testMem hostCfg hostArenas.addresses4 hostArenas.addresses6
        hostArenas.routes4 hostArenas.routes6 owed (hostArenas.path_mtu4, hostArenas.path_mtu6) = ok h0 ∧
        h0.config = hostCfg ∧ h0.v4.length = 4 ∧ h0.v4_len = 0#usize ∧
        h0.v6.length = 4 ∧ h0.v6_len = 0#usize ∧ h0.link_mtu6 = 0#u32 := by
      obtain ⟨s1, hs1, hs1l⟩ := fill_exists Cidr4.Insts.CoreCloneClone hostArenas.addresses4 NO_CIDR4 (fun _ => rfl)
      obtain ⟨s3, hs3, hs3l⟩ := fill_exists Cidr6.Insts.CoreCloneClone hostArenas.addresses6 NO_CIDR6 (fun _ => rfl)
      obtain ⟨s5, hs5, _⟩ := fill_exists routes.Route4.Insts.CoreCloneClone hostArenas.routes4 routes.NO_ROUTE4 (fun _ => rfl)
      obtain ⟨s7, hs7, _⟩ := fill_exists routes.Route6.Insts.CoreCloneClone hostArenas.routes6 routes.NO_ROUTE6 (fun _ => rfl)
      obtain ⟨pm, hpm⟩ := hostCfg_payload_limits
      have hspec : Host.new testMem hostCfg hostArenas.addresses4 hostArenas.addresses6
          hostArenas.routes4 hostArenas.routes6 owed (hostArenas.path_mtu4, hostArenas.path_mtu6)
          ⦃ h0 => h0.config = hostCfg ∧ h0.v4 = s1 ∧ h0.v4_len = 0#usize ∧ h0.v6 = s3 ∧ h0.v6_len = 0#usize ∧ h0.link_mtu6 = 0#u32 ⦄ := by
        rw [IpEffect.host_new_eq]
        have hl : icmp.Limit.new = ok { tokens := icmp.BURST, last := 0#u64 } := rfl
        obtain ⟨p4, hp4, _⟩ := fill_exists PathMtu4.Insts.CoreCloneClone hostArenas.path_mtu4 NO_PMTU4 (fun _ => rfl)
        obtain ⟨p6, hp6, _⟩ := fill_exists Pmtu6.Insts.CoreCloneClone hostArenas.path_mtu6 NO_PMTU6 (fun _ => rfl)
        simp [testMem, idAsRef, idAsMut, hl, hpm, hs1, hs3, hs5, hs7, hp4, hp6, IpEffect.hostNewState]
      obtain ⟨h0, hh0, hcfg, hv4, hv4len, hv6, hv6len, hlink⟩ := IpLayerWire.ok_of_spec hspec
      refine ⟨h0, hh0, hcfg, ?_, hv4len, ?_, hv6len, hlink⟩
      · rw [hv4, hs1l]; simp only [hostArenas, slOf, Slice.length, Slice.from_val, List.length_replicate]
      · rw [hv6, hs3l]; simp only [hostArenas, slOf, Slice.length, Slice.from_val, List.length_replicate]
    obtain ⟨h0, hh0, hcfg0, hv4l0, hv4len0, hv6l0, hv6len0, hlink0⟩ := hhost
    have hreasm : ∃ r0, reasm.Reassembly.new testMem hostArenas.reassembly hostArenas.slots need = ok r0 := by
      obtain ⟨r0, hr0, _⟩ := IpLayerReassemble.reasm_new_spec testMem ⟨testMem_laws.lawSl, testMem_laws.lawRe⟩
        hostArenas.reassembly hostArenas.slots need (by decide) (by decide)
        ⟨hostArenas.slots, by simp [testMem, idAsRef], by
          simp only [need, hostArenas, slOf, Slice.length, Slice.from_val]; decide⟩
        ⟨hostArenas.reassembly, by simp [testMem, idAsRef], by
          simp only [need, hostArenas, slOf, Slice.length, Slice.from_val, List.length_replicate]
          simp [IpLayerReassemble.slotBytesNat, IpLayerReassemble.ceilDiv8]⟩ (IpLayerHost.hostOf hostCfg [hostV4] [] [] [])
      exact ⟨r0, hr0⟩
    obtain ⟨r0, hr0⟩ := hreasm
    rw [IpEffect.ip_new_eq]
    rw [hlv, bind_ok]
    simp only [↓reduceIte]
    rw [hlay, bind_ok, hfit, bind_ok]
    simp only [↓reduceIte]
    rw [howed, bind_ok, hh0, bind_ok, hr0, bind_ok]
    exact ⟨_, rfl, hcfg0, ⟨hv4l0, hv4len0⟩, ⟨hv6l0, hv6len0⟩, hlink0, rfl⟩
  obtain ⟨ip0, hip0, hcfg0, ⟨hv4l0, hv4len0⟩, ⟨hv6l0, hv6len0⟩, hlink0, addressLimits0⟩ := hnew
  rw [hip0, bind_ok]
  -- Loop 0: add `hostV4`
  have hlen4 : Slice.len hostAddrs4 = 1#usize := UScalar.eq_of_val_eq (by simp [hostAddrs4, slOf, Slice.from_val])
  have hlen6 : Slice.len hostAddrs6 = 1#usize := UScalar.eq_of_val_eq (by simp [hostAddrs6, slOf, Slice.from_val])
  have hidx4 : Slice.index_usize hostAddrs4 0#usize = ok hostV4 := by
    obtain ⟨x, hx, hxv⟩ := IpLayerWire.ok_of_spec
      (Slice.index_usize_spec hostAddrs4 0#usize (by simp [hostAddrs4, slOf, Slice.length, Slice.from_val]))
    rw [hx, hxv]; simp [hostAddrs4, slOf, Slice.from_val]
  have hidx6 : Slice.index_usize hostAddrs6 0#usize = ok hostV6 := by
    obtain ⟨x, hx, hxv⟩ := IpLayerWire.ok_of_spec
      (Slice.index_usize_spec hostAddrs6 0#usize (by simp [hostAddrs6, slOf, Slice.length, Slice.from_val]))
    rw [hx, hxv]; simp [hostAddrs6, slOf, Slice.from_val]
  have hadd01 : (0#usize : Usize) + 1#usize = ok 1#usize := by
    obtain ⟨x, hx, hxv⟩ := IpLayerWire.ok_of_spec (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
    have hx1 : x = 1#usize := UScalar.eq_of_val_eq (by rw [hxv]; rfl)
    rw [hx, hx1]
  have hloop0 : ∃ ip1, Ip.build_loop0 testMem hostAddrs4 ip0 true 0#usize = ok (ip1, true) ∧
      ip1.host.config = hostCfg ∧ (ip1.host.v6.length = 4 ∧ ip1.host.v6_len = 0#usize) ∧
      ip1.host.link_mtu6 = 0#u32 ∧ ip1.host.address_limits = (4#usize, 4#usize) := by
    have hadd4 : ∃ h1, Host.add4 testMem ip0.host hostV4 = ok (true, h1) ∧
        h1.config = hostCfg ∧ (h1.v6.length = 4 ∧ h1.v6_len = 0#usize) ∧
        h1.link_mtu6 = 0#u32 ∧ h1.address_limits = (4#usize, 4#usize) := by
      have hnge : ¬ (ip0.host.v4_len >= Slice.len ip0.host.v4) := by
        intro h; have h1 : (Slice.len ip0.host.v4).val ≤ ip0.host.v4_len.val := h
        rw [hv4len0] at h1
        have h2 : (Slice.len ip0.host.v4).val = 4 := hv4l0
        have h3 : (0#usize).val = 0 := rfl; omega
      have withinLimit : ¬ (ip0.host.v4_len >= ip0.host.address_limits.fst) := by
        rw [hv4len0, addressLimits0]; decide
      have notFull : (decide (ip0.host.v4_len >= Slice.len ip0.host.v4) ||
          decide (ip0.host.v4_len >= ip0.host.address_limits.fst)) = false := by
        simp [hnge, withinLimit]
      have hlt04 : ip0.host.v4_len.val < ip0.host.v4.length := by rw [hv4len0, hv4l0]; decide
      obtain ⟨kept, hkept, _⟩ := IpLayerWire.ok_of_spec (Slice.index_usize_spec ip0.host.v4 ip0.host.v4_len hlt04)
      obtain ⟨p1, hp1, hp1v⟩ := IpLayerWire.ok_of_spec (Slice.update_spec ip0.host.v4 ip0.host.v4_len hostV4 hlt04)
      have hheld : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Cidr4) p1
          { «end» := 1#usize } = ok hostAddrs4 := by
        have hne : ip0.host.v4.val ≠ [] := by
          intro hnil; have h4 := hv4l0; simp [Slice.length, hnil] at h4
        obtain ⟨a, rest, hcons⟩ := List.exists_cons_of_ne_nil hne
        have hp1val : p1.val = hostV4 :: rest := by
          rw [hp1v, hv4len0]; simp [Slice.set, Slice.setAtNat, Slice.from_val, hcons]
        obtain ⟨held, hh, hhv, _⟩ := IpLayerWire.ok_of_spec
          (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := 1#usize } p1
            (by show (1#usize : Usize).val ≤ p1.val.length; rw [hp1val]; simp))
        have hsame : held = hostAddrs4 := by
          apply Aeneas.Std.Slice.ext
          rw [hhv, hp1val]; simp [List.slice, hostAddrs4, slOf, Slice.from_val]
        rw [← hsame]; exact hh
      refine ⟨{ ip0.host with v4 := p1, v4_len := 1#usize }, ?_, hcfg0, ⟨hv6l0, hv6len0⟩, hlink0, addressLimits0⟩
      have arena : testMem.coreconvertAsMutSelf_Addresses4SliceCidr4Inst.as_mut ip0.host.v4 =
          ok (ip0.host.v4, fun slice => slice) := by simp [testMem, idAsMut]
      rw [IpEffect.add4_eq, arena, bind_ok]
      change (if (decide (ip0.host.v4_len >= Slice.len ip0.host.v4) ||
          decide (ip0.host.v4_len >= ip0.host.address_limits.fst)) = true then _ else _) = _
      simp only [notFull, Bool.false_eq_true, ↓reduceIte, hkept, hp1, bind_ok]
      rw [hv4len0, hadd01, bind_ok, hheld, bind_ok, host_v4_valid, bind_ok]
      all_goals simp only [↓reduceIte]
    obtain ⟨h1, hh1, hcfg1, fields⟩ := hadd4
    have hspec : Ip.build_loop0 testMem hostAddrs4 ip0 true 0#usize ⦃ p => p = ({ ip0 with host := h1 }, true) ⦄ := by
      rw [Ip.build_loop0]
      have hlt01 : ((0#usize < 1#usize) && true) = true := by decide
      simp only [hlen4, hlt01, ↓reduceIte]
      have hi : Slice.index_usize hostAddrs4 0#usize ⦃ c => c = hostV4 ⦄ := by rw [hidx4]; simp
      have ha : Host.add4 testMem ip0.host hostV4 ⦃ p => p = (true, h1) ⦄ := by rw [hh1]; simp
      have hp : (0#usize : Usize) + 1#usize ⦃ x => x = 1#usize ⦄ := by rw [hadd01]; simp
      step with hi as ⟨_, e⟩; subst e
      step with ha as ⟨_, _, e1, e2⟩; subst e1; subst e2
      simp only [↓reduceIte, bind_ok]
      step with hp as ⟨_, e⟩; subst e
      rw [Ip.build_loop0]
      simp [hlen4]
    obtain ⟨p, hp, rfl⟩ := IpLayerWire.ok_of_spec hspec
    exact ⟨_, hp, hcfg1, fields⟩
  obtain ⟨ip1, hip1, hcfg1, fields⟩ := hloop0
  obtain ⟨⟨hv6l1, hv6len1⟩, hlink1, addressLimits1⟩ := fields
  have hloop1 : ∃ ip2, Ip.build_loop1 testMem hostAddrs6 ip1 true 0#usize = ok (ip2, true) ∧
      ip2.host.config = hostCfg ∧ ip2.host.link_mtu6 = 0#u32 := by
    have hadd6 : ∃ h2, Host.add6 testMem ip1.host hostV6 = ok (true, h2) ∧ h2.config = hostCfg ∧ h2.link_mtu6 = 0#u32 := by
      have hnge : ¬ (ip1.host.v6_len >= Slice.len ip1.host.v6) := by
        intro h; have h1 : (Slice.len ip1.host.v6).val ≤ ip1.host.v6_len.val := h
        rw [hv6len1] at h1
        have h2 : (Slice.len ip1.host.v6).val = 4 := hv6l1
        have h3 : (0#usize).val = 0 := rfl; omega
      have withinLimit : ¬ (ip1.host.v6_len >= ip1.host.address_limits.snd) := by
        rw [hv6len1, addressLimits1]; decide
      have notFull : (decide (ip1.host.v6_len >= Slice.len ip1.host.v6) ||
          decide (ip1.host.v6_len >= ip1.host.address_limits.snd)) = false := by
        simp [hnge, withinLimit]
      have hlt04 : ip1.host.v6_len.val < ip1.host.v6.length := by rw [hv6len1, hv6l1]; decide
      obtain ⟨p1, hp1, _⟩ := IpLayerWire.ok_of_spec (Slice.update_spec ip1.host.v6 ip1.host.v6_len hostV6 hlt04)
      refine ⟨{ ip1.host with v6 := p1, v6_len := 1#usize }, ?_, hcfg1, hlink1⟩
      have arena : testMem.coreconvertAsMutSelf_Addresses6SliceCidr6Inst.as_mut ip1.host.v6 =
          ok (ip1.host.v6, fun slice => slice) := by simp [testMem, idAsMut]
      rw [IpEffect.add6_eq, host_v6_valid, bind_ok]
      simp only [↓reduceIte]
      rw [arena, bind_ok]
      change (if (decide (ip1.host.v6_len >= Slice.len ip1.host.v6) ||
          decide (ip1.host.v6_len >= ip1.host.address_limits.snd)) = true then _ else _) = _
      simp only [notFull, Bool.false_eq_true, ↓reduceIte, hp1, bind_ok]
      rw [hv6len1, hadd01, bind_ok]
    obtain ⟨h2, hh2, hcfg2, hlink2⟩ := hadd6
    have hspec : Ip.build_loop1 testMem hostAddrs6 ip1 true 0#usize ⦃ p => p = ({ ip1 with host := h2 }, true) ⦄ := by
      rw [Ip.build_loop1]
      have hlt01 : ((0#usize < 1#usize) && true) = true := by decide
      simp only [hlen6, hlt01, ↓reduceIte]
      have hi : Slice.index_usize hostAddrs6 0#usize ⦃ c => c = hostV6 ⦄ := by rw [hidx6]; simp
      have ha : Host.add6 testMem ip1.host hostV6 ⦃ p => p = (true, h2) ⦄ := by rw [hh2]; simp
      have hp : (0#usize : Usize) + 1#usize ⦃ x => x = 1#usize ⦄ := by rw [hadd01]; simp
      step with hi as ⟨_, e⟩; subst e
      step with ha as ⟨_, _, e1, e2⟩; subst e1; subst e2
      simp only [↓reduceIte, bind_ok]
      step with hp as ⟨_, e⟩; subst e
      rw [Ip.build_loop1]
      simp [hlen6]
    obtain ⟨p, hp, rfl⟩ := IpLayerWire.ok_of_spec hspec
    exact ⟨_, hp, hcfg2, hlink2⟩
  obtain ⟨ip2, hip2, hcfg2, hlink2⟩ := hloop1
  have hloop2 : Ip.build_loop2 testMem emptyG4 ip2 true 0#usize = ok (ip2, true) := by
    rw [Ip.build_loop2]
    have h0 : Slice.len emptyG4 = 0#usize := UScalar.eq_of_val_eq (by simp [emptyG4, slOf, Slice.from_val])
    simp [h0]
  have hloop3 : Ip.build_loop3 testMem emptyG6 ip2 true 0#usize = ok (ip2, true) := by
    rw [Ip.build_loop3]
    have h0 : Slice.len emptyG6 = 0#usize := UScalar.eq_of_val_eq (by simp [emptyG6, slOf, Slice.from_val])
    simp [h0]
  obtain ⟨pm, hpm⟩ := hostCfg_payload_limits
  have hheld : ∃ c, held6 hostAddrs6 ip2.host.config.gateway6 = ok c := by
    obtain ⟨n8, h8, h8v⟩ := Library.ok_of_spec (UScalar.mul_spec (x := 2#usize) (y := 4#usize) (by scalar_tac))
    have hc : CONFIGURED6 = ok n8 := by unfold CONFIGURED6 ADDRESSES; exact h8
    have hn : n8.val = 8 := by rw [h8v]; rfl
    have hlen : (Slice.len hostAddrs6).val = 1 := by rw [hlen6]; rfl
    unfold held6
    rw [held6_loop]
    simp only [hc, bind_ok]
    have l1 : (0#usize : Usize) < Slice.len hostAddrs6 := by scalar_tac
    have l2 : (0#usize : Usize) < n8 := by scalar_tac
    simp only [l1, l2, decide_true, Bool.and_self, ↓reduceIte]
    rw [hidx6, bind_ok]
    obtain ⟨a, ha, -⟩ := Library.ok_of_spec
      (Array.update_spec NO_CONFIGURED6.addresses 0#usize hostV6 (by simp [NO_CONFIGURED6]))
    rw [ha, bind_ok]
    obtain ⟨b, hb, -⟩ := Library.ok_of_spec
      (Array.update_spec NO_CONFIGURED6.assigned 0#usize true (by simp [NO_CONFIGURED6]))
    rw [hb, bind_ok, hadd01, bind_ok]
    rw [held6_loop]
    have m1 : ¬ ((1#usize : Usize) < Slice.len hostAddrs6) := by scalar_tac
    simp [hc, m1]
  obtain ⟨c6, hc6⟩ := hheld
  have hconf : ∃ ip5, Ip.configured testMem { ip2 with host := { ip2.host with six := c6 } } = ok ip5 := by
    unfold Ip.configured
    obtain ⟨cache, fill, _⟩ := fill_exists PathMtu4.Insts.CoreCloneClone ip2.host.pmtu4 NO_PMTU4 (fun _ => rfl)
    simp only [testMem, idAsMut, bind_ok, uncurry_apply_pair, fill]
    rw [hcfg2, hpm, bind_ok]
    unfold Host.mtu6
    rcases pm with ⟨p4, p6⟩
    simp only [hlink2, ↓reduceIte, bind_ok, hpm]
    exact ⟨_, rfl⟩
  obtain ⟨ip5, hip5⟩ := hconf
  have hrest : (do
      let (ip1', ok1) ← Ip.build_loop0 testMem hostAddrs4 ip0 true 0#usize
      let (ip2', ok2) ← Ip.build_loop1 testMem hostAddrs6 ip1' ok1 0#usize
      let (ip3', ok3) ← Ip.build_loop2 testMem emptyG4 ip2' ok2 0#usize
      let (ip4', ok4) ← Ip.build_loop3 testMem emptyG6 ip3' ok3 0#usize
      if ok4 then do
        let c ← held6 hostAddrs6 ip4'.host.config.gateway6
        let ip5' ← Ip.configured testMem { ip4' with host := { ip4'.host with six := c } }
        ok (some ip5')
      else ok none) = ok (some ip5) := by
    have hs : (do
        let (ip1', ok1) ← Ip.build_loop0 testMem hostAddrs4 ip0 true 0#usize
        let (ip2', ok2) ← Ip.build_loop1 testMem hostAddrs6 ip1' ok1 0#usize
        let (ip3', ok3) ← Ip.build_loop2 testMem emptyG4 ip2' ok2 0#usize
        let (ip4', ok4) ← Ip.build_loop3 testMem emptyG6 ip3' ok3 0#usize
        if ok4 then do
          let c ← held6 hostAddrs6 ip4'.host.config.gateway6
          let ip5' ← Ip.configured testMem { ip4' with host := { ip4'.host with six := c } }
          ok (some ip5')
        else ok none)
        ⦃ r => r = some ip5 ⦄ := by
      have h0 : Ip.build_loop0 testMem hostAddrs4 ip0 true 0#usize ⦃ p => p = (ip1, true) ⦄ := by rw [hip1]; simp
      have h1 : Ip.build_loop1 testMem hostAddrs6 ip1 true 0#usize ⦃ p => p = (ip2, true) ⦄ := by rw [hip2]; simp
      have h2 : Ip.build_loop2 testMem emptyG4 ip2 true 0#usize ⦃ p => p = (ip2, true) ⦄ := by rw [hloop2]; simp
      have h3 : Ip.build_loop3 testMem emptyG6 ip2 true 0#usize ⦃ p => p = (ip2, true) ⦄ := by rw [hloop3]; simp
      have h5 : held6 hostAddrs6 ip2.host.config.gateway6 ⦃ x => x = c6 ⦄ := by rw [hc6]; simp
      have h4 : Ip.configured testMem { ip2 with host := { ip2.host with six := c6 } } ⦃ x => x = ip5 ⦄ := by
        rw [hip5]; simp
      step with h0 as ⟨_, _, e1, e2⟩; subst e1; subst e2
      step with h1 as ⟨_, _, e1, e2⟩; subst e1; subst e2
      step with h2 as ⟨_, _, e1, e2⟩; subst e1; subst e2
      step with h3 as ⟨_, _, e1, e2⟩; subst e1; subst e2
      simp only [↓reduceIte]
      step with h5 as ⟨_, e1⟩; subst e1
      step with h4 as ⟨_, e1⟩; subst e1; simp
    obtain ⟨r, hr, rfl⟩ := IpLayerWire.ok_of_spec hs; exact hr
  exact ⟨ip5, hrest⟩

end IpLayerAcceptance
