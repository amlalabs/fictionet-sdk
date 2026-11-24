import RfcAcceptance
import IpLayerReassemble
import IpLayerRoutes
import IpLayerTxFrag
import IpLayerTop

/-! # RFC acceptance: the IP layer

The top theorems of `layers/ip`, each checked against the IP spec (`rfc/ip`,
`IpProtoSpec`, `IpHostRules`, `IpHostPaths`, and `IpRoutingSpec`). See
`core/verification/README.md`, "The RFC acceptance test". -/

open Aeneas Aeneas.Std Result fictionet_layer_ip

namespace IpLayerAcceptance

-- RFC 3168 section 5.3. The witness: one fragment, Not-ECT. The mutant
-- keeps the offset-zero fragment's codepoint even when another fragment
-- carried CE; the claim refutes it on ECT(0) and CE, where RFC 3168
-- requires CE.
#rfc_acceptance IpLayerReassemble.ecn_rfc
  (witness := ⟨[0], 1#u8, 0#u8, by decide, by decide, by decide, trivial⟩)
  (mutant reasm.ecn_of := fun _ first => ok (first &&& 3#u8))
  (refutes := fun claim => by
    obtain ⟨r, hr, _, ce, _⟩ := claim [2, 3] 12#u8 2#u8 (by decide) (by decide) (by decide)
    have h := (ce (by decide)).2
    rw [Result.ok.injEq] at hr
    subst hr
    revert h
    decide)
  (pin := 9800907475279527712)

/-! ## Whole-host IP layer acceptance (`IpLayerTop.ip_meets_rfc`)

Concrete slice-backed memory witness (`mtu = 1280`, `hop_limit = 64`,
`192.0.2.1/24`, `2001:db8::1/64`, 2-slot × 1280-byte ICMP queue, 0 reassembly
slots, empty static routing tables, `any_ip = false`, built by `Ip.build`).
The mutant makes `Ip.wrap` return the caller's buffer untouched; the claim
refutes it on a concrete IPv4 UDP send (`192.0.2.1 -> 192.0.2.2`, 8-byte
payload) where an all-zero 28-byte buffer violates `Ipv4Encodes` / `ipv4Meaning`
(`v4Ihl = 0 < 5`). -/

private def slOf {α : Type} (l : List α) (h : l.length ≤ 4294967295 := by decide) : Slice α :=
  Slice.from l (by have := h; scalar_tac)

private def idAsRef (α : Type) : core.convert.AsRef (Slice α) (Slice α) :=
  { as_ref := fun s => ok s }

private def idAsMut (α : Type) : core.convert.AsMut (Slice α) (Slice α) :=
  { as_mut := fun s => ok (s, fun s' => s') }

private def testMem :
    memory.Memory Unit (Slice Cidr4) (Slice Cidr6) (Slice routes.Route4) (Slice routes.Route6)
      (Slice reasm.Slot) (Slice U8) (Slice icmp.Message) (Slice U8) :=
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
    coreconvertAsMutSelf_MessageBytesSliceU8Inst := idAsMut _ }

private theorem testMem_slice_lawful {α : Type} :
    Machines.Storage.SliceLawful (idAsRef α) (idAsMut α) :=
  fun x => ⟨x, fun s' => s', rfl, rfl, fun _ _ => rfl⟩

/-- Host configuration: MTU 1280, default hop limit 64, 60 s reassembly timeout. -/
def hostCfg : Config :=
  { gateway4 := 0#u32
    gateway6 := 0#u128
    hop_limit := 64#u8
    mtu := 1280#usize
    reassembly_timeout_ms := 60000#u64
    any_ip := false }

/-- `192.0.2.1/24` (RFC 5737 TEST-NET-1). -/
def hostV4 : Cidr4 := { address := 3221225985#u32, «prefix» := 24#u8 }

/-- `2001:db8::1/64` (RFC 3849 documentation prefix). -/
def hostV6 : Cidr6 := { address := 42540766411282592856903984951653826561#u128, «prefix» := 64#u8 }

def hostLimits : memory.Limits :=
  { addresses4 := 4#usize
    addresses6 := 4#usize
    routes4 := 4#usize
    routes6 := 4#usize
    slots := 0#usize
    data_max := 0#usize
    messages := 2#usize
    message_bytes := 1280#usize }

def hostArenas :
    memory.Arenas Unit (Slice Cidr4) (Slice Cidr6) (Slice routes.Route4) (Slice routes.Route6)
      (Slice reasm.Slot) (Slice U8) (Slice icmp.Message) (Slice U8) :=
  { addresses4 := slOf (List.replicate 4 NO_CIDR4) (by simp)
    addresses6 := slOf (List.replicate 4 NO_CIDR6) (by simp)
    routes4 := slOf (List.replicate 4 routes.NO_ROUTE4) (by simp)
    routes6 := slOf (List.replicate 4 routes.NO_ROUTE6) (by simp)
    slots := slOf [] (by simp)
    reassembly := slOf [] (by simp)
    messages := slOf (List.replicate 2 icmp.NO_MESSAGE) (by simp)
    message_bytes := slOf (List.replicate 2560 0#u8) (by simp only [List.length_replicate]; decide) }

def hostAddrs4 : Slice Cidr4 := slOf [hostV4] (by simp)
def hostAddrs6 : Slice Cidr6 := slOf [hostV6] (by simp)
def emptyG4 : Slice U32 := slOf [] (by simp)
def emptyG6 : Slice U128 := slOf [] (by simp)

private theorem fill_exists {T : Type} (cl : core.clone.Clone T) (s : Slice T) (v : T)
    (hcl : ∀ x, cl.clone x = ok x) :
    ∃ s', core.slice.Slice.fill cl s v = ok s' ∧ s'.length = s.length := by
  obtain ⟨s', hs', hl, _⟩ := IpLayerWire.ok_of_spec
    (core.slice.Slice.fill.spec cl s v (by rw [hcl v, WP.spec_ok]))
  exact ⟨s', hs', hl⟩

private theorem host_addrs_valid : Ip.addrs_valid testMem hostAddrs4 hostAddrs6 = ok true := by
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
    rw [hx]; congr 1; exact UScalar.eq_of_val_eq (by rw [hxv]; rfl)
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
  unfold Ip.addrs_valid
  rw [hloop0, bind_ok, hloop1]

private theorem hostCfg_payload_limits : ∃ pm, payload_limits hostCfg.mtu = ok pm := by
  obtain ⟨pm, hpm, _⟩ := IpLayerWire.ok_of_spec
    (IpLayerHost.payload_limits_spec hostCfg.mtu (by decide) (by decide))
  exact ⟨pm, hpm⟩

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
  have h1f : (((hostCfg.hop_limit = 0#u8) || (hostCfg.reassembly_timeout_ms = 0#u64)) ||
      (hostCfg.reassembly_timeout_ms > half64)) = false := by
    have h60 : 60000 ≤ U64.max / 2 := by simp [U64.max, U64.numBits]
    have h2v : (2#u64).val = 2 := rfl
    have hle60 : 60000 ≤ half64.val := by rw [hhalf64v, hmax64, h2v]; exact h60
    have h60v : hostCfg.reassembly_timeout_ms.val = 60000 := rfl
    have hgt : ¬ (hostCfg.reassembly_timeout_ms > half64) := by
      intro h; have : half64.val < hostCfg.reassembly_timeout_ms.val := h; omega
    simp only [hgt, decide_false, Bool.or_false]; unfold hostCfg; decide
  rw [hhalf64, bind_ok]; simp only [h1f, Bool.false_eq_true, ↓reduceIte]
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
  have hmsg_ok : ((hostLimits.messages = 0#usize) || (hostLimits.messages > halfSz)) = false := by
    have h4g : 4294967295 ≤ Usize.max := by scalar_tac
    have h2v : (2#usize).val = 2 := rfl
    have hle2 : 2 ≤ halfSz.val := by rw [hhalfSzv, hmaxSz, h2v]; omega
    have hm2v : hostLimits.messages.val = 2 := rfl
    have hgt : ¬ (hostLimits.messages > halfSz) := by
      intro h; have : halfSz.val < hostLimits.messages.val := h; omega
    simp only [hgt, decide_false, Bool.or_false]; unfold hostLimits; decide
  rw [hhalfSz, bind_ok]; simp only [hmsg_ok, Bool.false_eq_true, ↓reduceIte]
  have hmb_ok : ((hostLimits.message_bytes < hostCfg.mtu) || (hostLimits.message_bytes > LENGTH_MAX)) = false := by
    unfold hostLimits hostCfg LENGTH_MAX; decide
  have hany_f : hostCfg.any_ip = false := rfl
  simp only [hmb_ok, hany_f, Bool.false_eq_true, ↓reduceIte, host_addrs_valid, bind_ok]
  -- Evaluate `Ip.new`
  have hnew : ∃ ip0, Ip.new testMem hostCfg hostLimits hostArenas = ok (some ip0) ∧
      ip0.host.config = hostCfg ∧ ip0.host.v4.length = 4 ∧ ip0.host.v4_len = 0#usize ∧
      ip0.host.v6.length = 4 ∧ ip0.host.v6_len = 0#usize := by
    let need : memory.Layout :=
      { addresses4 := 4#usize, addresses6 := 4#usize, routes4 := 4#usize, routes6 := 4#usize,
        slots := 0#usize, data_max := 0#usize, reassembly_bytes := 0#usize,
        messages := 2#usize, message_bytes := 1280#usize, messages_bytes := 2560#usize }
    have hlay : memory.layout hostLimits = ok need := by
      unfold memory.layout
      have hcap : ¬ (0#usize > reasm.DATA_MAX) := by unfold reasm.DATA_MAX; decide
      have hdiv8 : (0#usize : Usize) / 8#usize = ok 0#usize := by
        obtain ⟨x, hx, hxv⟩ := IpLayerWire.ok_of_spec (Usize.div_spec (x := 0#usize) (y := 8#usize) (by decide))
        rw [hx]; congr 1; exact UScalar.eq_of_val_eq (by rw [hxv]; rfl)
      have hmul8 : (0#usize : Usize) * 8#usize = ok 0#usize := by
        obtain ⟨x, hx, hxv⟩ := IpLayerWire.ok_of_spec (Usize.mul_spec (x := 0#usize) (y := 8#usize) (by scalar_tac))
        rw [hx]; congr 1; exact UScalar.eq_of_val_eq (by rw [hxv]; rfl)
      obtain ⟨sb, hsb, _⟩ := IpLayerReassemble.slot_bytes_spec 0#usize (by decide)
      have hmul0 : (0#usize : Usize) * sb = ok 0#usize := by
        obtain ⟨x, hx, hxv⟩ := IpLayerWire.ok_of_spec (Usize.mul_spec (x := 0#usize) (y := sb) (by scalar_tac))
        rw [hx]; congr 1; exact UScalar.eq_of_val_eq (by rw [hxv]; simp)
      have hmulm : (2#usize : Usize) * 1280#usize = ok 2560#usize := by
        obtain ⟨x, hx, hxv⟩ := IpLayerWire.ok_of_spec (Usize.mul_spec (x := 2#usize) (y := 1280#usize) (by scalar_tac))
        rw [hx]; congr 1; exact UScalar.eq_of_val_eq (by rw [hxv]; rfl)
      dsimp only [hostLimits]
      simp only [hcap, ↓reduceIte, bind_ok, hdiv8, hmul8, hsb, hmul0, hmulm, need]
    have hfit : memory.Arenas.fit testMem hostArenas need = ok true := by
      unfold memory.Arenas.fit
      simp only [testMem, idAsRef, bind_ok, hostArenas, need, slOf, Slice.len, Slice.from_val,
        List.length_replicate, List.length_nil]
      rfl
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
        hostArenas.routes4 hostArenas.routes6 owed = ok h0 ∧
        h0.config = hostCfg ∧ h0.v4.length = 4 ∧ h0.v4_len = 0#usize ∧
        h0.v6.length = 4 ∧ h0.v6_len = 0#usize := by
      obtain ⟨s1, hs1, hs1l⟩ := fill_exists Cidr4.Insts.CoreCloneClone hostArenas.addresses4 NO_CIDR4 (fun _ => rfl)
      obtain ⟨s3, hs3, hs3l⟩ := fill_exists Cidr6.Insts.CoreCloneClone hostArenas.addresses6 NO_CIDR6 (fun _ => rfl)
      obtain ⟨s5, hs5, _⟩ := fill_exists routes.Route4.Insts.CoreCloneClone hostArenas.routes4 routes.NO_ROUTE4 (fun _ => rfl)
      obtain ⟨s7, hs7, _⟩ := fill_exists routes.Route6.Insts.CoreCloneClone hostArenas.routes6 routes.NO_ROUTE6 (fun _ => rfl)
      obtain ⟨pm, hpm⟩ := hostCfg_payload_limits
      have hspec : Host.new testMem hostCfg hostArenas.addresses4 hostArenas.addresses6
          hostArenas.routes4 hostArenas.routes6 owed
          ⦃ h0 => h0.config = hostCfg ∧ h0.v4 = s1 ∧ h0.v4_len = 0#usize ∧ h0.v6 = s3 ∧ h0.v6_len = 0#usize ⦄ := by
        unfold Host.new
        have hl : icmp.Limit.new ⦃ l => l = { tokens := icmp.BURST, last := 0#u64 } ⦄ := by
          unfold icmp.Limit.new; simp
        have hpm' : payload_limits hostCfg.mtu ⦃ p => p = pm ⦄ := by rw [hpm]; simp
        have hm1 : testMem.coreconvertAsMutSelf_Addresses4SliceCidr4Inst.as_mut hostArenas.addresses4
            ⦃ p => p = (hostArenas.addresses4, fun s' => s') ⦄ := by simp [testMem, idAsMut]
        have hf1 : core.slice.Slice.fill Cidr4.Insts.CoreCloneClone hostArenas.addresses4 NO_CIDR4
            ⦃ s => s = s1 ⦄ := by rw [hs1]; simp
        have hm3 : testMem.coreconvertAsMutSelf_Addresses6SliceCidr6Inst.as_mut hostArenas.addresses6
            ⦃ p => p = (hostArenas.addresses6, fun s' => s') ⦄ := by simp [testMem, idAsMut]
        have hf3 : core.slice.Slice.fill Cidr6.Insts.CoreCloneClone hostArenas.addresses6 NO_CIDR6
            ⦃ s => s = s3 ⦄ := by rw [hs3]; simp
        have hm5 : testMem.coreconvertAsMutSelf_Routes4SliceRoute4Inst.as_mut hostArenas.routes4
            ⦃ p => p = (hostArenas.routes4, fun s' => s') ⦄ := by simp [testMem, idAsMut]
        have hf5 : core.slice.Slice.fill routes.Route4.Insts.CoreCloneClone hostArenas.routes4 routes.NO_ROUTE4
            ⦃ s => s = s5 ⦄ := by rw [hs5]; simp
        have hm7 : testMem.coreconvertAsMutSelf_Routes6SliceRoute6Inst.as_mut hostArenas.routes6
            ⦃ p => p = (hostArenas.routes6, fun s' => s') ⦄ := by simp [testMem, idAsMut]
        have hf7 : core.slice.Slice.fill routes.Route6.Insts.CoreCloneClone hostArenas.routes6 routes.NO_ROUTE6
            ⦃ s => s = s7 ⦄ := by rw [hs7]; simp
        step with hl as ⟨_, e⟩; subst e
        step with hpm' as ⟨_, e⟩; subst e
        step with hm1 as ⟨_, _, e1, e2⟩; subst e1; subst e2
        step with hf1 as ⟨_, e⟩; subst e
        step with hm3 as ⟨_, _, e1, e2⟩; subst e1; subst e2
        step with hf3 as ⟨_, e⟩; subst e
        step with hm5 as ⟨_, _, e1, e2⟩; subst e1; subst e2
        step with hf5 as ⟨_, e⟩; subst e
        step with hm7 as ⟨_, _, e1, e2⟩; subst e1; subst e2
        step with hf7 as ⟨_, _⟩
      obtain ⟨h0, hh0, hcfg, hv4, hv4len, hv6, hv6len⟩ := IpLayerWire.ok_of_spec hspec
      refine ⟨h0, hh0, hcfg, ?_, hv4len, ?_, hv6len⟩
      · rw [hv4, hs1l]; simp only [hostArenas, slOf, Slice.length, Slice.from_val, List.length_replicate]
      · rw [hv6, hs3l]; simp only [hostArenas, slOf, Slice.length, Slice.from_val, List.length_replicate]
    obtain ⟨h0, hh0, hcfg0, hv4l0, hv4len0, hv6l0, hv6len0⟩ := hhost
    have hreasm : ∃ r0, reasm.Reassembly.new testMem hostArenas.reassembly hostArenas.slots need = ok r0 := by
      obtain ⟨s1, hs1, _⟩ := fill_exists reasm.Slot.Insts.CoreCloneClone hostArenas.slots reasm.FREE (fun _ => rfl)
      have hnl : reasm.Reassembly.new_loop testMem need.slots need.data_max hostArenas.reassembly 0#usize =
          ok hostArenas.reassembly := by
        rw [reasm.Reassembly.new_loop]; simp [need]
      have hspec : reasm.Reassembly.new testMem hostArenas.reassembly hostArenas.slots need ⦃ _ => True ⦄ := by
        unfold reasm.Reassembly.new
        have hm : testMem.coreconvertAsMutSelf_SlotsSliceSlotInst.as_mut hostArenas.slots
            ⦃ p => p = (hostArenas.slots, fun s' => s') ⦄ := by simp [testMem, idAsMut]
        have hf : core.slice.Slice.fill reasm.Slot.Insts.CoreCloneClone hostArenas.slots reasm.FREE
            ⦃ s => s = s1 ⦄ := by rw [hs1]; simp
        have hnl' : reasm.Reassembly.new_loop testMem need.slots need.data_max hostArenas.reassembly 0#usize
            ⦃ t => t = hostArenas.reassembly ⦄ := by rw [hnl]; simp
        step with hm as ⟨_, _, e1, e2⟩; subst e1; subst e2
        step with hf as ⟨_, e⟩; subst e
        step with hnl' as ⟨_, _⟩
      obtain ⟨r0, hr0, _⟩ := IpLayerWire.ok_of_spec hspec
      exact ⟨r0, hr0⟩
    obtain ⟨r0, hr0⟩ := hreasm
    unfold Ip.new
    rw [hlay, bind_ok, hfit, bind_ok]
    simp only [↓reduceIte]
    rw [howed, bind_ok, hh0, bind_ok, hr0, bind_ok]
    exact ⟨{ host := h0, reasm := r0 }, rfl, hcfg0, hv4l0, hv4len0, hv6l0, hv6len0⟩
  obtain ⟨ip0, hip0, hcfg0, hv4l0, hv4len0, hv6l0, hv6len0⟩ := hnew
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
    rw [hx]; congr 1; exact UScalar.eq_of_val_eq (by rw [hxv]; rfl)
  have hloop0 : ∃ ip1, Ip.build_loop0 testMem hostAddrs4 ip0 true 0#usize = ok (ip1, true) ∧
      ip1.host.config = hostCfg ∧ ip1.host.v6.length = 4 ∧ ip1.host.v6_len = 0#usize := by
    have hadd4 : ∃ h1, Host.add4 testMem ip0.host hostV4 = ok (true, h1) ∧
        h1.config = hostCfg ∧ h1.v6.length = 4 ∧ h1.v6_len = 0#usize := by
      have hnge : ¬ (ip0.host.v4_len >= Slice.len ip0.host.v4) := by
        intro h; have h1 : (Slice.len ip0.host.v4).val ≤ ip0.host.v4_len.val := h
        rw [hv4len0] at h1
        have h2 : (Slice.len ip0.host.v4).val = 4 := hv4l0
        have h3 : (0#usize).val = 0 := rfl; omega
      have hlt04 : ip0.host.v4_len.val < ip0.host.v4.length := by rw [hv4len0, hv4l0]; decide
      obtain ⟨p1, hp1, _⟩ := IpLayerWire.ok_of_spec (Slice.update_spec ip0.host.v4 ip0.host.v4_len hostV4 hlt04)
      have hspec : Host.add4 testMem ip0.host hostV4
          ⦃ p => p.1 = true ∧ p.2.config = hostCfg ∧ p.2.v6.length = 4 ∧ p.2.v6_len = 0#usize ⦄ := by
        unfold Host.add4
        have hm : testMem.coreconvertAsMutSelf_Addresses4SliceCidr4Inst.as_mut ip0.host.v4
            ⦃ p => p = (ip0.host.v4, fun s' => s') ⦄ := by simp [testMem, idAsMut]
        have hu : Slice.update ip0.host.v4 ip0.host.v4_len hostV4 ⦃ s => s = p1 ⦄ := by rw [hp1]; simp
        have ha : ip0.host.v4_len + 1#usize ⦃ x => x = 1#usize ⦄ := by rw [hv4len0, hadd01]; simp
        step with hm as ⟨_, _, e1, e2⟩; subst e1; subst e2
        simp only [hnge, ↓reduceIte]
        step with hu as ⟨_, e⟩; subst e
        step with ha as ⟨_, e⟩
        exact ⟨hcfg0, hv6l0, hv6len0⟩
      obtain ⟨⟨b, h1⟩, hh1, rfl, h1cfg, h1v6l, h1v6len⟩ := IpLayerWire.ok_of_spec hspec
      exact ⟨h1, hh1, h1cfg, h1v6l, h1v6len⟩
    obtain ⟨h1, hh1, hcfg1, hv6l1, hv6len1⟩ := hadd4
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
    exact ⟨_, hp, hcfg1, hv6l1, hv6len1⟩
  obtain ⟨ip1, hip1, hcfg1, hv6l1, hv6len1⟩ := hloop0
  have hloop1 : ∃ ip2, Ip.build_loop1 testMem hostAddrs6 ip1 true 0#usize = ok (ip2, true) ∧
      ip2.host.config = hostCfg := by
    have hadd6 : ∃ h2, Host.add6 testMem ip1.host hostV6 = ok (true, h2) ∧ h2.config = hostCfg := by
      have hnge : ¬ (ip1.host.v6_len >= Slice.len ip1.host.v6) := by
        intro h; have h1 : (Slice.len ip1.host.v6).val ≤ ip1.host.v6_len.val := h
        rw [hv6len1] at h1
        have h2 : (Slice.len ip1.host.v6).val = 4 := hv6l1
        have h3 : (0#usize).val = 0 := rfl; omega
      have hlt04 : ip1.host.v6_len.val < ip1.host.v6.length := by rw [hv6len1, hv6l1]; decide
      obtain ⟨p1, hp1, _⟩ := IpLayerWire.ok_of_spec (Slice.update_spec ip1.host.v6 ip1.host.v6_len hostV6 hlt04)
      have hspec : Host.add6 testMem ip1.host hostV6
          ⦃ p => p.1 = true ∧ p.2.config = hostCfg ⦄ := by
        unfold Host.add6
        have hm : testMem.coreconvertAsMutSelf_Addresses6SliceCidr6Inst.as_mut ip1.host.v6
            ⦃ p => p = (ip1.host.v6, fun s' => s') ⦄ := by simp [testMem, idAsMut]
        have hu : Slice.update ip1.host.v6 ip1.host.v6_len hostV6 ⦃ s => s = p1 ⦄ := by rw [hp1]; simp
        have ha : ip1.host.v6_len + 1#usize ⦃ x => x = 1#usize ⦄ := by rw [hv6len1, hadd01]; simp
        step with hm as ⟨_, _, e1, e2⟩; subst e1; subst e2
        simp only [hnge, ↓reduceIte]
        step with hu as ⟨_, e⟩; subst e
        step with ha as ⟨_, e⟩
        exact hcfg1
      obtain ⟨⟨b, h2⟩, hh2, rfl, h2cfg⟩ := IpLayerWire.ok_of_spec hspec
      exact ⟨h2, hh2, h2cfg⟩
    obtain ⟨h2, hh2, hcfg2⟩ := hadd6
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
    exact ⟨_, hp, hcfg2⟩
  obtain ⟨ip2, hip2, hcfg2⟩ := hloop1
  have hloop2 : Ip.build_loop2 testMem emptyG4 ip2 true 0#usize = ok (ip2, true) := by
    rw [Ip.build_loop2]
    have h0 : Slice.len emptyG4 = 0#usize := UScalar.eq_of_val_eq (by simp [emptyG4, slOf, Slice.from_val])
    simp [h0]
  have hloop3 : Ip.build_loop3 testMem emptyG6 ip2 true 0#usize = ok (ip2, true) := by
    rw [Ip.build_loop3]
    have h0 : Slice.len emptyG6 = 0#usize := UScalar.eq_of_val_eq (by simp [emptyG6, slOf, Slice.from_val])
    simp [h0]
  obtain ⟨pm, hpm⟩ := hostCfg_payload_limits
  have hconf : ∃ ip5, Ip.configured testMem ip2 = ok ip5 := by
    unfold Ip.configured; rw [hcfg2, hpm, bind_ok]; exact ⟨_, rfl⟩
  obtain ⟨ip5, hip5⟩ := hconf
  have hrest : (do
      let (ip1', ok1) ← Ip.build_loop0 testMem hostAddrs4 ip0 true 0#usize
      let (ip2', ok2) ← Ip.build_loop1 testMem hostAddrs6 ip1' ok1 0#usize
      let (ip3', ok3) ← Ip.build_loop2 testMem emptyG4 ip2' ok2 0#usize
      let (ip4', ok4) ← Ip.build_loop3 testMem emptyG6 ip3' ok3 0#usize
      if ok4 then do let ip5' ← Ip.configured testMem ip4'; ok (some ip5') else ok none) = ok (some ip5) := by
    have hs : (do
        let (ip1', ok1) ← Ip.build_loop0 testMem hostAddrs4 ip0 true 0#usize
        let (ip2', ok2) ← Ip.build_loop1 testMem hostAddrs6 ip1' ok1 0#usize
        let (ip3', ok3) ← Ip.build_loop2 testMem emptyG4 ip2' ok2 0#usize
        let (ip4', ok4) ← Ip.build_loop3 testMem emptyG6 ip3' ok3 0#usize
        if ok4 then do let ip5' ← Ip.configured testMem ip4'; ok (some ip5') else ok none)
        ⦃ r => r = some ip5 ⦄ := by
      have h0 : Ip.build_loop0 testMem hostAddrs4 ip0 true 0#usize ⦃ p => p = (ip1, true) ⦄ := by rw [hip1]; simp
      have h1 : Ip.build_loop1 testMem hostAddrs6 ip1 true 0#usize ⦃ p => p = (ip2, true) ⦄ := by rw [hip2]; simp
      have h2 : Ip.build_loop2 testMem emptyG4 ip2 true 0#usize ⦃ p => p = (ip2, true) ⦄ := by rw [hloop2]; simp
      have h3 : Ip.build_loop3 testMem emptyG6 ip2 true 0#usize ⦃ p => p = (ip2, true) ⦄ := by rw [hloop3]; simp
      have h4 : Ip.configured testMem ip2 ⦃ x => x = ip5 ⦄ := by rw [hip5]; simp
      step with h0 as ⟨_, _, e1, e2⟩; subst e1; subst e2
      step with h1 as ⟨_, _, e1, e2⟩; subst e1; subst e2
      step with h2 as ⟨_, _, e1, e2⟩; subst e1; subst e2
      step with h3 as ⟨_, _, e1, e2⟩; subst e1; subst e2
      simp only [↓reduceIte]
      step with h4 as ⟨_, e1⟩; subst e1; simp
    obtain ⟨r, hr, rfl⟩ := IpLayerWire.ok_of_spec hs; exact hr
  exact ⟨ip5, hrest⟩

/-- Concrete IPv4 UDP send request: `192.0.2.1 -> 192.0.2.2`, 8-byte payload. -/
private def testRq : fictionet_interface_datagrams.IpSend U32 Unit :=
  { source := .V4 (Std.Array.make 4#usize [192#u8, 0#u8, 2#u8, 1#u8])
    destination := .V4 (Std.Array.make 4#usize [192#u8, 0#u8, 2#u8, 2#u8])
    protocol := 17#u8
    tos := 0#u8
    hop_limit := none
    dont_fragment := false
    options := ()
    payload := 8#u32
    receiver_limit := none
    initializing := false }

/-- Concrete 28-byte all-zero output buffer (`20 + 8`). -/
private def zeroBuf : Slice U8 :=
  Slice.from (List.replicate 28 0#u8) (by simp only [List.length_replicate]; scalar_tac)

private theorem testRq_header
    (s₀ : Ip Unit (Slice Cidr4) (Slice Cidr6) (Slice routes.Route4) (Slice routes.Route6)
      (Slice reasm.Slot) (Slice U8) (Slice icmp.Message) (Slice U8))
    (start : Ip.build testMem hostCfg hostLimits hostArenas hostAddrs4 hostAddrs6 emptyG4 emptyG6 =
      ok (some s₀)) :
    Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header testMem s₀ testRq =
      ok (.Now ⟨20#usize,
        { next_hop := .V4 (core.num.U32.to_be_bytes 3221225986#u32)
          bytes := 28#u32
          tos := 0#u8 }, 0#usize⟩) := by
  have hlaws : IpLayerWire.MemLaws testMem :=
    ⟨testMem_slice_lawful, testMem_slice_lawful, testMem_slice_lawful, testMem_slice_lawful,
     testMem_slice_lawful, testMem_slice_lawful, testMem_slice_lawful, testMem_slice_lawful⟩
  obtain ⟨g4', g6', _, hinv0, _, _, _, _, _, _⟩ :=
    IpLayerBuild.ip_build_spec testMem hlaws hostCfg hostLimits hostArenas hostAddrs4 hostAddrs6 emptyG4 emptyG6 s₀ start
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv0.addr4
  have hs4_eq : s4 = s₀.host.v4 := by simpa [testMem, idAsRef] using hs4.symm
  subst hs4_eq
  have htake4 : s₀.host.v4.val.take s₀.host.v4_len.val = [hostV4] := by
    simpa [hostAddrs4, slOf, Slice.from_val] using hs4eq
  have hsrc : core.num.U32.from_be_bytes (Std.Array.make 4#usize [192#u8, 0#u8, 2#u8, 1#u8]) = 3221225985#u32 := by
    apply UScalar.eq_of_val_eq
    rw [IpLayerWire.u32_from_be_bytes_val]; decide
  have hdst : core.num.U32.from_be_bytes (Std.Array.make 4#usize [192#u8, 0#u8, 2#u8, 2#u8]) = 3221225986#u32 := by
    apply UScalar.eq_of_val_eq
    rw [IpLayerWire.u32_from_be_bytes_val]; decide
  have hholds : Host.holds4 testMem s₀.host 3221225985#u32 = ok true := by
    have h := IpLayerHost.holds4_spec testMem s₀.host s₀.host.v4 rfl hs4le 3221225985#u32
    obtain ⟨b, hb, hbv⟩ := IpLayerWire.ok_of_spec h
    rw [hb, hbv, htake4]; congr 1
  have hdir4 : FictionetSpec.Ip.Host.direct4 (IpLayerHost.hostOf hostCfg [hostV4] [] [] [])
      (FictionetSpec.Ip.natBytes 4 (3221225985#u32).val)
      (FictionetSpec.Ip.natBytes 4 (3221225986#u32).val) = true := by decide
  have hnhop : Host.next_hop4_for testMem s₀.host 3221225985#u32 3221225986#u32 0#u8 =
      ok (some (.V4 (core.num.U32.to_be_bytes 3221225986#u32))) := by
    have h := IpLayerHost.next_hop4_for_spec testMem s₀.host s₀.host.v4 rfl hs4le hinv0.defaults.2.1
      3221225985#u32 3221225986#u32 0#u8
    obtain ⟨r, hr, hrv⟩ := IpLayerWire.ok_of_spec h
    rw [hr, hrv, hinv0.cfgEq, htake4]
    have hhop : IpLayerHost.hop4For hostCfg [hostV4] (IpLayerHost.redirOf s₀.host) 3221225985#u32 3221225986#u32 0#u8 =
        some 3221225986#u32 := by
      unfold IpLayerHost.hop4For; rw [hdir4]; rfl
    rw [hhop]; rfl
  have hlen : fictionet_interface_datagrams.length v4.HEADER = ok 20#u32 := by
    have hv : v4.HEADER = 20#usize := by unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
    have hok := IpLayerQueue.length_u32_ok 20#usize (by scalar_tac)
    have hcast : UScalar.cast UScalarTy.U32 20#usize = 20#u32 :=
      UScalar.eq_of_val_eq (by rw [hok.2]; rfl)
    rw [hv, ← hcast]; exact hok.1
  have hadd : (20#u32 : U32) + 8#u32 = ok 28#u32 := by
    have h : (20#u32 : U32) + 8#u32 ⦃ x => x = 28#u32 ⦄ := by
      step as ⟨x, hx⟩; exact UScalar.eq_of_val_eq (by rw [hx]; rfl)
    obtain ⟨x, hx, rfl⟩ := IpLayerWire.ok_of_spec h; exact hx
  have hs24 : (3221225985#u32 : U32) >>> 24#i32 = ok 192#u32 := by
    have h : (3221225985#u32 : U32) >>> 24#i32 ⦃ x => x = 192#u32 ⦄ := by
      step as ⟨x, hx, _⟩; exact UScalar.eq_of_val_eq (by rw [hx, Nat.shiftRight_eq_div_pow]; rfl)
    obtain ⟨x, hx, rfl⟩ := IpLayerWire.ok_of_spec h; exact hx
  have hd24 : (3221225986#u32 : U32) >>> 24#i32 = ok 192#u32 := by
    have h : (3221225986#u32 : U32) >>> 24#i32 ⦃ x => x = 192#u32 ⦄ := by
      step as ⟨x, hx, _⟩; exact UScalar.eq_of_val_eq (by rw [hx, Nat.shiftRight_eq_div_pow]; rfl)
    obtain ⟨x, hx, rfl⟩ := IpLayerWire.ok_of_spec h; exact hx
  have hv4h : v4.HEADER = 20#usize := by unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
  have hpay_ok : ¬ (8#u32 > s₀.host.payload_max.1) := by
    have hp1 := hinv0.pmax.1
    unfold hostCfg at hp1; scalar_tac
  have hlast4_nh : ∀ nh, s₀.host.last4 = (3221225986#u32, some nh) → nh = 3221225986#u32 := by
    intro nh hlast
    have hinv_l4 := (hinv0.last4 3221225986#u32 nh hlast).2 3221225985#u32 0#u8 (by decide)
      (by simp [hostAddrs4, slOf, Slice.from_val, hostV4])
    have hhop0 : IpLayerHost.hop4For hostCfg hostAddrs4.val none 3221225985#u32 3221225986#u32 0#u8 =
        some 3221225986#u32 := by
      unfold IpLayerHost.hop4For
      have : hostAddrs4.val = [hostV4] := by simp [hostAddrs4, slOf, Slice.from_val]
      rw [this, hdir4]; rfl
    rw [hhop0, Option.some.injEq] at hinv_l4
    exact hinv_l4.symm
  cases hl4 : s₀.host.last4 with
  | mk ldst lopt =>
  have hstep_hop :
      (match lopt with
       | none => Host.next_hop4_for testMem s₀.host 3221225985#u32 3221225986#u32 0#u8
       | some nh =>
         if ldst = 3221225986#u32 then do
           let a ← fictionet_core.addresses.Address.v4 nh
           ok (some a)
         else Host.next_hop4_for testMem s₀.host 3221225985#u32 3221225986#u32 0#u8) =
        ok (some (.V4 (core.num.U32.to_be_bytes 3221225986#u32))) := by
    cases lopt with
    | none => exact hnhop
    | some nh =>
      by_cases hdeq : ldst = 3221225986#u32
      · subst hdeq
        have hnh_eq := hlast4_nh nh hl4
        subst hnh_eq
        simp only [↓reduceIte, fictionet_core.addresses.Address.v4, lift, bind_ok]
      · simp only [hdeq, ↓reduceIte, hnhop]
  have houter :
      Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header testMem s₀ testRq =
        ((if (64#u8 : U8) = 0#u8 then
          ok (.Never .Arguments)
        else do
          let i ← (3221225985#u32 : U32) >>> 24#i32
          if i = 0#u32 then
            if false = true then do
              let i1 ← (3221225986#u32 : U32) >>> 24#i32
              if (decide (i1 = 0#u32) || decide (i1 = 127#u32)) = true then
                ok (.Never .Arguments)
              else do
                let (self2, hop) ←
                  if i = 0#u32 then do
                    let hop1 ← Host.next_hop4_for testMem s₀.host 3221225985#u32 3221225986#u32 0#u8
                    ok (s₀.host, hop1)
                  else
                    let (i2, o) := s₀.host.last4
                    do
                    let o1 ←
                      match o with
                      | none => Host.next_hop4_for testMem s₀.host 3221225985#u32 3221225986#u32 0#u8
                      | some nh =>
                        if i2 = 3221225986#u32 then do
                          let a ← fictionet_core.addresses.Address.v4 nh
                          ok (some a)
                        else Host.next_hop4_for testMem s₀.host 3221225985#u32 3221225986#u32 0#u8
                    ok (s₀.host, o1)
                let (most, _) := self2.payload_max
                match hop with
                | none => ok (.Never .NoRoute)
                | some next_hop =>
                  if 8#u32 > most then
                    ok (.Never .TooLarge)
                  else do
                    let i2 ← fictionet_interface_datagrams.length v4.HEADER
                    let i3 ← i2 + 8#u32
                    ok (.Now ⟨v4.HEADER, ⟨next_hop, i3, 0#u8⟩, 0#usize⟩)
            else ok (.Never .Arguments)
          else do
            let b ← Host.holds4 testMem s₀.host 3221225985#u32
            if b = true then do
              let i1 ← (3221225986#u32 : U32) >>> 24#i32
              if (decide (i1 = 0#u32) || decide (i1 = 127#u32)) = true then
                ok (.Never .Arguments)
              else do
                let (self2, hop) ←
                  if i = 0#u32 then do
                    let hop1 ← Host.next_hop4_for testMem s₀.host 3221225985#u32 3221225986#u32 0#u8
                    ok (s₀.host, hop1)
                  else
                    let (i2, o) := s₀.host.last4
                    do
                    let o1 ←
                      match o with
                      | none => Host.next_hop4_for testMem s₀.host 3221225985#u32 3221225986#u32 0#u8
                      | some nh =>
                        if i2 = 3221225986#u32 then do
                          let a ← fictionet_core.addresses.Address.v4 nh
                          ok (some a)
                        else Host.next_hop4_for testMem s₀.host 3221225985#u32 3221225986#u32 0#u8
                    ok (s₀.host, o1)
                let (most, _) := self2.payload_max
                match hop with
                | none => ok (.Never .NoRoute)
                | some next_hop =>
                  if 8#u32 > most then
                    ok (.Never .TooLarge)
                  else do
                    let i2 ← fictionet_interface_datagrams.length v4.HEADER
                    let i3 ← i2 + 8#u32
                    ok (.Now ⟨v4.HEADER, ⟨next_hop, i3, 0#u8⟩, 0#usize⟩)
            else ok (.Never .Arguments)) :
          Result (fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32)
            fictionet_interface_datagrams.SendRefusal)) := by
    unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header Host.header_for
    dsimp only [testRq]
    rw [hinv0.cfgEq, hsrc, hdst]
    simp only [bind_ok, lift]
    rfl
  have h64 : (64#u8 : U8) ≠ 0#u8 := by decide
  have h192 : (192#u32 : U32) ≠ 0#u32 := by decide
  have h192_127 : (192#u32 : U32) ≠ 127#u32 := by decide
  rw [houter]
  simp only [h64, ↓reduceIte, hs24, bind_ok, h192, hholds, hd24, h192_127,
    decide_false, Bool.false_or, Bool.false_eq_true, hl4]
  change ((do
    let (self2, hop) ←
      (do
        let o1 ←
          match lopt with
          | none => Host.next_hop4_for testMem s₀.host 3221225985#u32 3221225986#u32 0#u8
          | some nh =>
            if ldst = 3221225986#u32 then do
              let a ← fictionet_core.addresses.Address.v4 nh
              ok (some a)
            else Host.next_hop4_for testMem s₀.host 3221225985#u32 3221225986#u32 0#u8
        ok (s₀.host, o1))
    let (most, _) := self2.payload_max
    match hop with
    | none => ok (.Never .NoRoute)
    | some next_hop =>
      if 8#u32 > most then
        ok (.Never .TooLarge)
      else do
        let i2 ← fictionet_interface_datagrams.length v4.HEADER
        let i3 ← i2 + 8#u32
        ok (.Now ⟨v4.HEADER, ⟨next_hop, i3, 0#u8⟩, 0#usize⟩)) :
      Result (fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32)
        fictionet_interface_datagrams.SendRefusal)) = _
  rw [hstep_hop, bind_ok, bind_ok]
  change ((let (most, _) := s₀.host.payload_max
    if 8#u32 > most then ok (.Never .TooLarge)
    else do
      let i2 ← fictionet_interface_datagrams.length v4.HEADER
      let i3 ← i2 + 8#u32
      ok (.Now ⟨v4.HEADER, ⟨.V4 (core.num.U32.to_be_bytes 3221225986#u32), i3, 0#u8⟩, 0#usize⟩)) :
    Result (fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32)
      fictionet_interface_datagrams.SendRefusal)) = _
  cases hpm_eq : s₀.host.payload_max with
  | mk pmax4 pmax6 =>
    rw [hpm_eq] at hpay_ok
    have htail :
        ((let (most, _) := (pmax4, pmax6)
          if 8#u32 > most then
            ok (.Never .TooLarge)
          else do
            let i2 ← fictionet_interface_datagrams.length v4.HEADER
            let i3 ← i2 + 8#u32
            ok (.Now ⟨v4.HEADER, ⟨.V4 (core.num.U32.to_be_bytes 3221225986#u32), i3, 0#u8⟩, 0#usize⟩)) :
          Result (fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32)
            fictionet_interface_datagrams.SendRefusal)) =
          ok (.Now ⟨20#usize,
            { next_hop := .V4 (core.num.U32.to_be_bytes 3221225986#u32)
              bytes := 28#u32
              tos := 0#u8 }, 0#usize⟩) := by
      change (if 8#u32 > pmax4 then _ else _) = _
      simp only [hpay_ok, ↓reduceIte]
      rw [hlen, bind_ok, hadd, bind_ok, hv4h]
    exact htail

private theorem runs_step_of_mem {Q E : Type} {init : Q → Prop} {step : Q → E → Q → Prop}
    {es : List E} {q : Q} (hrun : Machines.Rfc.Runs init step es q) :
    ∀ e ∈ es, ∃ q1 q2, step q1 e q2 := by
  induction hrun with
  | nil _ => intro _ hm; cases hm
  | snoc _ hstep ih =>
    intro e hm
    simp only [List.mem_append, List.mem_singleton] at hm
    rcases hm with h1 | rfl
    · exact ih e h1
    · exact ⟨_, _, hstep⟩

#rfc_acceptance IpLayerTop.ip_meets_rfc
  (witness :=
    let s₀ := Classical.choose ip_starts_net_default
    let hs₀ := Classical.choose_spec ip_starts_net_default
    ⟨Unit, Slice Cidr4, Slice Cidr6, Slice routes.Route4, Slice routes.Route6,
     Slice reasm.Slot, Slice U8, Slice icmp.Message, Slice U8,
     testMem, testMem_slice_lawful, testMem_slice_lawful, testMem_slice_lawful,
     testMem_slice_lawful, testMem_slice_lawful, testMem_slice_lawful,
     testMem_slice_lawful, testMem_slice_lawful,
     hostCfg, hostLimits, hostArenas, hostAddrs4, hostAddrs6, emptyG4, emptyG6,
     s₀, hs₀, trivial⟩)
  (mutant Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused :=
    fun {M A4 A6 R4 R6 Sl Re Ms Mb} mem =>
      { Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem with
        LayerInst :=
          { Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal mem with
            wrap := fun s _ _ out => ok (s, out) } })
  (refutes := fun claim => by
    obtain ⟨s₀, hs₀⟩ := ip_starts_net_default
    obtain ⟨Rel, hrel0, hmeets⟩ :=
      claim testMem testMem_slice_lawful testMem_slice_lawful testMem_slice_lawful
        testMem_slice_lawful testMem_slice_lawful testMem_slice_lawful
        testMem_slice_lawful testMem_slice_lawful
        hostCfg hostLimits hostArenas hostAddrs4 hostAddrs6 emptyG4 emptyG6 s₀ hs₀
    obtain ⟨o, ho, hnow, _, _⟩ := hmeets.header testRq hrel0
    dsimp only at ho
    rw [testRq_header s₀ hs₀, ok.injEq] at ho
    subst ho
    obtain ⟨_, _, hwrap, _⟩ := hnow _ rfl
    obtain ⟨s', out', es, hweq, _, _, _, hrel', _, _⟩ :=
      hwrap 0#u64 zeroBuf (by simp [zeroBuf, Slice.length]) (by simp [zeroBuf, Slice.length, testRq])
    simp only [ok.injEq, Prod.mk.injEq] at hweq
    obtain ⟨_, rfl⟩ := hweq
    have hk := hmeets.kept hrel'
    obtain ⟨q', hrun⟩ := hk.allowed
    have hdwn := hk.down
    simp only [List.nil_append, Machines.Calls.downs, List.filterMap_cons, List.filterMap_nil,
      Machines.Calls.Ev.asDown, Machines.Calls.pad_of_le (show (0#usize).val ≤ zeroBuf.val.length from Nat.zero_le _),
      Machines.Rfc.madeDown] at hdwn
    rw [List.forall₂_cons_left_iff] at hdwn
    obtain ⟨d0, ds, hf, _, hflat_eq⟩ := hdwn
    -- `d0` is `.frame f` with `f.bytes = ipWire zeroBuf.val` (28 zero bytes)
    have hmem_d : d0 ∈ es.flatMap (FictionetSpec.Ip.Host.Whole.whole
        (RfcFormIpReading.ipHostOf hostCfg.gateway4 hostCfg.gateway6 hostCfg.hop_limit hostCfg.mtu
          hostCfg.reassembly_timeout_ms
          (hostAddrs4.val.map fun e => (e.address, e.«prefix»))
          (hostAddrs6.val.map fun e => (e.address, e.«prefix»))
          emptyG4.val emptyG6.val)
        RfcFormIpReading.ipHostChoices).down :=
      hflat_eq.symm ▸ List.mem_cons_self
    rw [List.mem_flatMap] at hmem_d
    obtain ⟨e, he_in, hd0_in⟩ := hmem_d
    obtain ⟨q1, q2, hstep⟩ := runs_step_of_mem hrun e he_in
    cases d0 with
    | request _ _ _ => exact hf.elim
    | frame f =>
      have hf_bytes : f.bytes = List.replicate 28 (0 : UInt8) := by
        rw [congrArg StackBoundary.Frame.bytes hf]; simp [zeroBuf, RfcFormIpReading.ipWire]
      cases e with
      | send4 _ _ _ res frames _ =>
        simp only [FictionetSpec.Ip.Host.Whole.whole, Machines.Rfc.ofSteps, List.mem_map] at hd0_in
        obtain ⟨f', hf'_in, hfeq⟩ := hd0_in
        injection hfeq with hfeq; subst hfeq
        obtain ⟨_, _, _, hhands, _⟩ := hstep
        cases res with
        | refused | localError => rw [hhands] at hf'_in; cases hf'_in
        | sent _ dgs =>
          obtain ⟨hlen_zip, hzip⟩ := hhands
          obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hf'_in
          have hi_d : i < dgs.length := by omega
          have hmem_z : (dgs[i], frames[i]) ∈ dgs.zip frames := by
            rw [List.mem_iff_getElem]
            exact ⟨i, by rw [List.length_zip, hlen_zip, Nat.min_self]; exact hi_d, by simp⟩
          have henc := (hzip _ hmem_z).2.1
          rw [hget] at henc
          have htot := henc.2.1
          rw [hf_bytes] at htot
          revert htot; decide
      | send6 _ req _ _ =>
        have habv := hk.above
        rw [List.nil_append] at habv
        have hmem_a : FictionetSpec.Ip.Host.Whole.FromTransport.send req ∈
            Machines.Calls.tookAbove RfcFormIpReading.ipReading []
              ([] ++ [.above (.unit testRq (zeroBuf.val.drop (20#usize).val)),
                .down (.unit
                  { next_hop := .V4 (core.num.U32.to_be_bytes 3221225986#u32), bytes := 28#u32, tos := 0#u8 }
                  (Machines.Calls.pad (0#usize).val zeroBuf.val))]) :=
          habv ▸ List.mem_flatMap.mpr ⟨_, he_in, by simp [FictionetSpec.Ip.Host.Whole.whole, Machines.Rfc.ofSteps]⟩
        simp [Machines.Calls.tookAbove, RfcFormIpReading.ipReading] at hmem_a
        have hv6_t : req.ipv6 = true := hstep.1
        rw [hmem_a] at hv6_t
        simp [RfcFormIpReading.ipSendOf, testRq] at hv6_t
      | out _ f' =>
        simp only [FictionetSpec.Ip.Host.Whole.whole, Machines.Rfc.ofSteps, List.mem_singleton,
          FictionetSpec.Ip.Host.Whole.Down.frame.injEq] at hd0_in
        subst hd0_in
        obtain ⟨_, _, _, _, _, _, _, hbr⟩ := hstep
        rw [hf_bytes] at hbr
        have hnot6 : decide ((List.replicate 28 (0 : UInt8)).length ≥ 40 ∧
            FictionetSpec.Ip.byteAt (List.replicate 28 (0 : UInt8)) 0 / 16 = 6) = false := by decide
        rw [hnot6] at hbr
        simp only [Bool.false_eq_true, ↓reduceIte] at hbr
        obtain ⟨d, hd_mean, _⟩ := hbr
        have hnone : ∀ b, FictionetSpec.Ip.ipv4Meaning (List.replicate 28 (0 : UInt8)) false b = none := by decide
        rw [hnone] at hd_mean; cases hd_mean
      | ipsecOut _ _ _ sa _ f' =>
        simp only [FictionetSpec.Ip.Host.Whole.whole, Machines.Rfc.ofSteps, List.mem_singleton,
          FictionetSpec.Ip.Host.Whole.Down.frame.injEq] at hd0_in
        subst hd0_in
        obtain ⟨_, _, _, outerHeader, sealed, _, hsend, hfb, _⟩ := hstep
        have hspi_ge : 256 ≤ sa.spi := hsend.1.2.1
        have hspi_eq : FictionetSpec.Ip.be32 sealed (if sa.protocol = 51 then 4 else 0) = sa.spi :=
          hsend.2.2.2.2.1
        have hzero : ∀ b ∈ sealed, b = (0 : UInt8) := by
          intro b hb
          have hm : b ∈ f.bytes := by rw [hfb]; exact List.mem_append_right _ hb
          rw [hf_bytes, List.mem_replicate] at hm
          exact hm.2
        have hbyte0 : ∀ i, FictionetSpec.Ip.byteAt sealed i = 0 := by
          intro i
          unfold FictionetSpec.Ip.byteAt
          cases hgi : sealed[i]? with
          | none => rfl
          | some x =>
            have hx := hzero x (List.mem_of_getElem? hgi)
            subst hx; rfl
        have hbe0 : ∀ off, FictionetSpec.Ip.be32 sealed off = 0 := by
          intro off
          unfold FictionetSpec.Ip.be32 FictionetSpec.Ip.beNat
          rw [show List.range 4 = [0, 1, 2, 3] from rfl]
          simp only [List.foldl_cons, List.foldl_nil, hbyte0]
        rw [hbe0] at hspi_eq
        omega
      | _ =>
        simp only [FictionetSpec.Ip.Host.Whole.whole, Machines.Rfc.ofSteps, List.mem_singleton,
          List.not_mem_nil, reduceCtorEq] at hd0_in)
  (pin := 4178106916723560156)

/-! ## Static CIDR routing, `any_ip`, RFC 6724 IPv6 source selection, and IPv4 source selection

Each `#rfc_acceptance` below uses a behavioral mutant implementing a realistic
bug class (first-match instead of LPM, ignoring route expiry, ignoring `any_ip`,
skipping own-address check on gateway, skipping RFC 6724 Rule 2 scope matching,
and skipping IPv4 connected-prefix matching). -/

private def r4Ex : Slice routes.Route4 :=
  slOf [
    { «prefix» := 167772160#u32, prefix_len := 8#u8, gateway := 167772161#u32, expires_at := 100#u64 },
    { «prefix» := 167838208#u32, prefix_len := 24#u8, gateway := 167838209#u32, expires_at := 100#u64 }
  ]

private def r6Ex : Slice routes.Route6 :=
  slOf [{ «prefix» := 42540766411282592856903984951653826560#u128, prefix_len := 32#u8,
          gateway := 42540766411282592856903984951653826561#u128, expires_at := 50#u64 }]

private def r6ForeignEx : Slice routes.Route6 :=
  slOf [{ «prefix» := 42540766411282592856903984951653826560#u128, prefix_len := 32#u8,
          gateway := 42540766411282592856903984951653826713#u128, expires_at := 100#u64 }]

private def c4Ex : Slice Cidr4 :=
  slOf [
    { address := 167772161#u32, «prefix» := 24#u8 },
    { address := 3221225985#u32, «prefix» := 24#u8 }
  ]

private def c6Ex : Slice Cidr6 :=
  slOf [
    { address := 338288524927261089654018896841347694593#u128, «prefix» := 64#u8 }, -- fe80::1/64
    { address := 42540766411282592856903984951653826561#u128, «prefix» := 64#u8 }   -- 2001:db8::1/64
  ]

private def mkTestHost (anyIp : Bool) (r6 : Slice routes.Route6) :
    Host Unit (Slice Cidr4) (Slice Cidr6) (Slice routes.Route4) (Slice routes.Route6)
      (Slice reasm.Slot) (Slice U8) (Slice icmp.Message) (Slice U8) :=
  { config := { gateway4 := 0#u32, gateway6 := 0#u128, hop_limit := 64#u8, mtu := 1280#usize,
                reassembly_timeout_ms := 60000#u64, any_ip := anyIp }
    v4 := c4Ex, v4_len := 2#usize
    v6 := c6Ex, v6_len := 2#usize
    routes4 := r4Ex, routes4_len := 2#usize
    routes6 := r6, routes6_len := 1#usize
    now := 0#u64
    last4 := (0#u32, none), last4_until := 0#u64
    last6 := (0#u128, 0#u128, none), last6_until := 0#u64
    identification := 0#u16
    limit := { tokens := 0#u64, last := 0#u64 }
    limit4 := { tokens := 0#u64, last := 0#u64 }
    icmp := { queue := slOf [], bytes := slOf [], count := 0#usize, size := 0#usize, start := 0#usize, len := 0#usize }
    payload_max := (1260#u32, 1240#u32)
    want_wake := core.num.U64.MAX
    redirect4_src := 0#u32, redirect4_dst := 0#u32, redirect4_tos := 0#u8
    redirect4_set := false, redirect4_gw := 0#u32
    groups4_len := 0#usize, groups6_len := 0#usize
    groups4 := Std.Array.repeat 8#usize 0#u32
    groups6 := Std.Array.repeat 8#usize 0#u128 }

-- Behavioral mutant 1: returns the FIRST active matching IPv4 route instead of
-- the longest-prefix match.
private def firstMatch4List (dst : U32) (now : U64) : List routes.Route4 → Option U32
  | [] => none
  | r :: rs =>
    if r.expires_at.val > now.val ∧ r.prefix_len.val ≤ 32 ∧ r.gateway ≠ 0#u32 ∧
       (r.«prefix».bv &&& FictionetSpec.Ip.cidrMask4 r.prefix_len.val) =
         (dst.bv &&& FictionetSpec.Ip.cidrMask4 r.prefix_len.val)
    then some r.gateway
    else firstMatch4List dst now rs

-- RFC 4632 §5.1 / RFC 1812 §5.2.4.3: IPv4 longest-prefix match with expiry.
-- Refutes first-match mutant on `[10.0.0.0/8 -> 10.0.0.1, 10.1.2.0/24 -> 10.1.2.1]`
-- for `dst = 10.1.2.5`, where LPM requires prefix length 24 (`10.1.2.1`), not 8.
#rfc_acceptance IpLayerRoutes.lookup4_rfc
  (witness := ⟨r4Ex, 2#usize, 167838213#u32, 0#u64, trivial⟩)
  (mutant routes.lookup4 := fun s len dst now =>
    ok (firstMatch4List dst now (s.val.take len.val)))
  (refutes := fun claim => by
    obtain ⟨res, hr, hlpm⟩ := claim r4Ex 2#usize 167838213#u32 0#u64
    dsimp only at hr
    have hval : firstMatch4List 167838213#u32 0#u64 (r4Ex.val.take (2#usize).val) = some 167772161#u32 := by
      decide
    rw [hval, Result.ok.injEq] at hr; subst hr
    obtain ⟨r, hr_mem, _, hgw, hmax⟩ := hlpm
    simp [r4Ex, slOf, Slice.from_val] at hr_mem
    rcases hr_mem with rfl | rfl
    · have h24 := hmax ⟨(167838208#u32).bv, 24, (167838209#u32).bv, 100⟩
        (by simp [r4Ex, slOf, Slice.from_val])
        ⟨by decide, by decide, by decide, by decide⟩
      revert h24; decide
    · revert hgw; decide)
  (pin := 12824168643639065348)

-- Behavioral mutant 2: performs full LPM on IPv6 routes but ignores `expires_at`.
private def lpmIgnoreExpiry6List (dst : U128) : List routes.Route6 → Option (Nat × U128)
  | [] => none
  | r :: rs =>
    let tail := lpmIgnoreExpiry6List dst rs
    if r.prefix_len.val ≤ 128 ∧ r.gateway ≠ 0#u128 ∧
       (r.«prefix».bv &&& FictionetSpec.Ip.cidrMask6 r.prefix_len.val) =
         (dst.bv &&& FictionetSpec.Ip.cidrMask6 r.prefix_len.val) then
      match tail with
      | none => some (r.prefix_len.val, r.gateway)
      | some (bl, bg) => if r.prefix_len.val ≥ bl then some (r.prefix_len.val, r.gateway) else some (bl, bg)
    else tail

-- RFC 4632 §5.1: IPv6 longest-prefix match with expiry.
-- Refutes ignore-expiry LPM mutant on an expired matching route (`expires_at = 50`,
-- `now = 100`) where `LongestPrefixRoute6` requires `none`.
#rfc_acceptance IpLayerRoutes.lookup6_rfc
  (witness := ⟨r6Ex, 1#usize, 42540766411282592856903984951653826562#u128, 0#u64, trivial⟩)
  (mutant routes.lookup6 := fun s len dst _ =>
    ok ((lpmIgnoreExpiry6List dst (s.val.take len.val)).map Prod.snd))
  (refutes := fun claim => by
    obtain ⟨res, hr, hlpm⟩ := claim r6Ex 1#usize 42540766411282592856903984951653826562#u128 100#u64
    dsimp only at hr
    have hval : (lpmIgnoreExpiry6List 42540766411282592856903984951653826562#u128
        (r6Ex.val.take (1#usize).val)).map Prod.snd = some 42540766411282592856903984951653826561#u128 := by
      decide
    rw [hval, Result.ok.injEq] at hr; subst hr
    obtain ⟨r, hr_mem, hmatch, _, _⟩ := hlpm
    simp [r6Ex, slOf, Slice.from_val] at hr_mem
    subst hr_mem
    have hexp := hmatch.1
    revert hexp; decide)
  (pin := 4588625135144574130)

-- Behavioral mutant 3: performs full unicast + LPM + own-gateway check but
-- ignores `self.config.any_ip` (accepts routed unicast even when `any_ip = false`).
private def anyIp4IgnoreFlagBool (now : U64) (s4 : List Cidr4) (sr4 : List routes.Route4) (dst : U32) : Bool :=
  if dst.val / 2 ^ 24 ≠ 0 ∧ dst.val / 2 ^ 24 ≠ 127 ∧ dst.val / 2 ^ 28 < 14 then
    let best := sr4.foldl (fun (acc : Option (Nat × U32)) (r : routes.Route4) =>
      if r.expires_at.val > now.val ∧ r.prefix_len.val ≤ 32 ∧ r.gateway ≠ 0#u32 ∧
         (r.«prefix».bv &&& FictionetSpec.Ip.cidrMask4 r.prefix_len.val) =
           (dst.bv &&& FictionetSpec.Ip.cidrMask4 r.prefix_len.val) then
        match acc with
        | none => some (r.prefix_len.val, r.gateway)
        | some (bl, bg) => if r.prefix_len.val > bl then some (r.prefix_len.val, r.gateway) else some (bl, bg)
      else acc) none
    match best with
    | none => false
    | some (_, gw) => s4.any (fun c => c.address == gw)
  else false

private def anyIp4IgnoreFlag {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb) (dst : U32) : Result Bool := do
  let sr4 ← mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref h.routes4
  let s4 ← mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4
  ok (anyIp4IgnoreFlagBool h.now (s4.val.take h.v4_len.val) (sr4.val.take h.routes4_len.val) dst)

-- RFC 1122 §3.2.1.3 + static route `any_ip` acceptance for IPv4 unicast.
-- Refutes ignore-`any_ip` mutant when `any_ip = false` on a valid unicast
-- destination whose route points to an own address.
#rfc_acceptance IpLayerRoutes.any_ip_ours4_rfc
  (witness := ⟨Unit, Slice Cidr4, Slice Cidr6, Slice routes.Route4, Slice routes.Route6,
    Slice reasm.Slot, Slice U8, Slice icmp.Message, Slice U8,
    testMem, mkTestHost true r6Ex, c4Ex, r4Ex, rfl, rfl,
    by simp [mkTestHost, c4Ex, slOf, Slice.length, Slice.from_val],
    167772162#u32, trivial⟩)
  (mutant v4.Host.any_ip_ours4 := fun {M A4 A6 R4 R6 Sl Re Ms Mb} mem h dst =>
    anyIp4IgnoreFlag mem h dst)
  (refutes := fun claim => by
    let hOff := mkTestHost false r6Ex
    obtain ⟨b, hb, hacc⟩ := claim testMem hOff c4Ex r4Ex rfl rfl
      (by simp [hOff, mkTestHost, c4Ex, slOf, Slice.length, Slice.from_val])
      167772162#u32
    dsimp only at hb
    have hres : anyIp4IgnoreFlag testMem hOff 167772162#u32 = ok true := by
      unfold anyIp4IgnoreFlag
      have h1 : testMem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref hOff.routes4 = ok r4Ex := rfl
      have h2 : testMem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref hOff.v4 = ok c4Ex := rfl
      rw [h1, bind_ok, h2, bind_ok]
      have hbt : anyIp4IgnoreFlagBool hOff.now (c4Ex.val.take hOff.v4_len.val)
          (r4Ex.val.take hOff.routes4_len.val) 167772162#u32 = true := by decide
      rw [hbt]
    rw [hres, Result.ok.injEq] at hb; subst hb
    have ha := (hacc.1 rfl).1
    exact Bool.noConfusion ha)
  (pin := 6664197365937870774)

-- Behavioral mutant 4: checks `any_ip`, IPv6 unicast validity, and active route
-- match, but skips verifying that the route gateway is one of this node's own
-- IPv6 addresses.
private def anyIp6SkipHoldsBool (anyIp : Bool) (now : U64) (sr6 : List routes.Route6) (dst : U128) : Bool :=
  if anyIp = true ∧ dst ≠ 0#u128 ∧ dst ≠ 1#u128 ∧ dst.val / 2 ^ 120 ≠ 255 then
    sr6.any (fun (r : routes.Route6) =>
      decide (r.expires_at.val > now.val ∧ r.prefix_len.val ≤ 128 ∧ r.gateway ≠ 0#u128 ∧
        (r.«prefix».bv &&& FictionetSpec.Ip.cidrMask6 r.prefix_len.val) =
          (dst.bv &&& FictionetSpec.Ip.cidrMask6 r.prefix_len.val)))
  else false

private def anyIp6SkipHolds {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb) (dst : U128) : Result Bool := do
  let sr6 ← mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref h.routes6
  ok (anyIp6SkipHoldsBool h.config.any_ip h.now (sr6.val.take h.routes6_len.val) dst)

-- RFC 1122 §3.2.1.3 + static route `any_ip` acceptance for IPv6 unicast.
-- Refutes skip-`holds6` mutant when the matching route points to a foreign
-- gateway (`2001:db8::99`).
#rfc_acceptance IpLayerRoutes.any_ip_ours6_rfc
  (witness := ⟨Unit, Slice Cidr4, Slice Cidr6, Slice routes.Route4, Slice routes.Route6,
    Slice reasm.Slot, Slice U8, Slice icmp.Message, Slice U8,
    testMem, mkTestHost true r6Ex, c6Ex, r6Ex, rfl, rfl,
    by simp [mkTestHost, c6Ex, slOf, Slice.length, Slice.from_val],
    42540766411282592856903984951653826562#u128, trivial⟩)
  (mutant v6.Host.any_ip_ours6 := fun {M A4 A6 R4 R6 Sl Re Ms Mb} mem h dst =>
    anyIp6SkipHolds mem h dst)
  (refutes := fun claim => by
    let hFor := mkTestHost true r6ForeignEx
    obtain ⟨b, hb, hacc⟩ := claim testMem hFor c6Ex r6ForeignEx rfl rfl
      (by simp [hFor, mkTestHost, c6Ex, slOf, Slice.length, Slice.from_val])
      42540766411282592856903984951653826562#u128
    dsimp only at hb
    have hres : anyIp6SkipHolds testMem hFor 42540766411282592856903984951653826562#u128 = ok true := by
      unfold anyIp6SkipHolds
      have h1 : testMem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref hFor.routes6 = ok r6ForeignEx := rfl
      rw [h1, bind_ok]
      have hbt : anyIp6SkipHoldsBool hFor.config.any_ip hFor.now
          (r6ForeignEx.val.take hFor.routes6_len.val) 42540766411282592856903984951653826562#u128 = true := by
        decide
      rw [hbt]
    rw [hres, Result.ok.injEq] at hb; subst hb
    obtain ⟨_, _, gw, hgw_lpm, hgw_own⟩ := hacc.1 rfl
    obtain ⟨r, hr_mem, _, hgw_eq, _⟩ := hgw_lpm
    simp [hFor, mkTestHost, r6ForeignEx, slOf, Slice.from_val] at hr_mem
    subst hr_mem
    rw [← hgw_eq] at hgw_own
    simp [c6Ex, hFor, mkTestHost, slOf, Slice.from_val] at hgw_own)
  (pin := 8343336256062400322)

-- Behavioral mutant 5: validates IPv6 candidates and checks RFC 6724 Rule 1
-- (same address), but skips Rule 2 (scope matching) and picks the first valid
-- candidate instead.
private def firstValid6 (dst : U128) (cs : List Cidr6) : Option U128 :=
  let valid := cs.filter (fun c =>
    c.«prefix».val ≤ 128 ∧ c.address ≠ 0#u128 ∧ c.address ≠ 1#u128 ∧ c.address.val / 2 ^ 120 ≠ 255)
  match valid.find? (fun c => c.address == dst) with
  | some c => some c.address
  | none => valid.head?.map (·.address)

-- RFC 6724 §5 (Rules 1, 2, 8): IPv6 source address selection.
-- Refutes skip-Rule-2 mutant on `[fe80::1/64, 2001:db8::1/64]` for global
-- destination `2001:db8::2`, where Rule 2 requires preferring global `2001:db8::1`
-- over link-local `fe80::1`.
#rfc_acceptance IpLayerRoutes.select_source6_rfc
  (witness := ⟨c6Ex, 2#usize, 42540766411282592856903984951653826562#u128, trivial⟩)
  (mutant routes.select_source6 := fun s len dst =>
    ok (firstValid6 dst (s.val.take len.val)))
  (refutes := fun claim => by
    obtain ⟨res, hr, hsel⟩ := claim c6Ex 2#usize 42540766411282592856903984951653826562#u128
    dsimp only at hr
    have hval : firstValid6 42540766411282592856903984951653826562#u128 (c6Ex.val.take (2#usize).val) =
        some 338288524927261089654018896841347694593#u128 := by
      decide
    rw [hval, Result.ok.injEq] at hr; subst hr
    obtain ⟨c, hc_mem, _, hca, hmax⟩ := hsel
    simp [c6Ex, slOf, Slice.from_val] at hc_mem
    rcases hc_mem with rfl | rfl
    · have hnp := hmax ⟨(42540766411282592856903984951653826561#u128).bv, 64⟩
        (by simp [c6Ex, slOf, Slice.from_val])
        ⟨by decide, by decide⟩
      apply hnp
      unfold FictionetSpec.Ip.Rfc6724Prefer6
      decide
    · revert hca; decide)
  (pin := 8866743783161092637)

-- Behavioral mutant 6: validates IPv4 candidates and checks exact match, but
-- skips connected-prefix matching and returns the first valid unicast address.
private def firstValid4 (dst : U32) (cs : List Cidr4) : Option U32 :=
  let valid := cs.filter (fun c =>
    c.address.val / 2 ^ 24 ≠ 0 ∧ c.address.val / 2 ^ 24 ≠ 127 ∧ c.address.val / 2 ^ 28 < 14)
  match valid.find? (fun c => c.address == dst) with
  | some c => some c.address
  | none => valid.head?.map (·.address)

-- RFC 1122 §3.3.4.2: Multi-homed IPv4 source address selection.
-- Refutes skip-connected-prefix mutant on `[10.0.0.1/24, 192.0.2.1/24]` for
-- destination `192.0.2.5`, where `SourceSelect4` requires selecting `192.0.2.1`.
#rfc_acceptance IpLayerRoutes.select_source4_rfc
  (witness := ⟨c4Ex, 2#usize, 3221225989#u32, trivial⟩)
  (mutant routes.select_source4 := fun s len dst =>
    ok (firstValid4 dst (s.val.take len.val)))
  (refutes := fun claim => by
    obtain ⟨res, hr, hsel⟩ := claim c4Ex 2#usize 3221225989#u32
    dsimp only at hr
    have hval : firstValid4 3221225989#u32 (c4Ex.val.take (2#usize).val) = some 167772161#u32 := by
      decide
    rw [hval, Result.ok.injEq] at hr; subst hr
    obtain ⟨_, _, hpref⟩ := hsel
    have hnoexact : ¬ ∃ c ∈ (c4Ex.val.take (2#usize).val).map
        (fun c => (⟨c.address.bv, c.«prefix».val⟩ : FictionetSpec.Ip.Ip4Candidate)),
        FictionetSpec.Ip.validUnicast4 c.address ∧ c.address = (3221225989#u32).bv := by
      rintro ⟨c, hc, _, heq⟩
      simp [c4Ex, slOf, Slice.from_val] at hc
      rcases hc with rfl | rfl <;> (revert heq; decide)
    have hhaspref : ∃ c ∈ (c4Ex.val.take (2#usize).val).map
        (fun c => (⟨c.address.bv, c.«prefix».val⟩ : FictionetSpec.Ip.Ip4Candidate)),
        FictionetSpec.Ip.ip4PrefixMatches (3221225989#u32).bv c :=
      ⟨⟨(3221225985#u32).bv, 24⟩, by simp [c4Ex, slOf, Slice.from_val],
        ⟨⟨by decide, by decide, by decide⟩, by decide, by decide⟩⟩
    obtain ⟨c, hc_mem, hcm, hca, _⟩ := hpref hnoexact hhaspref
    simp [c4Ex, slOf, Slice.from_val] at hc_mem
    rcases hc_mem with rfl | rfl
    · exact absurd hcm.2.2 (by decide)
    · revert hca; decide)
  (pin := 3031260205718489124)

/-! ## IPv4 TX Fragmentation (RFC 791 section 3.2)

Behavioral mutant: computes the real fragment plan and copies the real slice,
but always passes `more_fragments := false` to `ipv4.write_fragment`. Refuted
on a 60-byte payload over MTU 68 (2 fragments: 48 B + 12 B), where RFC 791
section 3.2 requires fragment 0 to carry `MF = true`. -/

private def fragOutHdr : fictionet_proto_ip.ipv4.Outgoing :=
  { tos := 0#u8, identification := 1#u16, dont_fragment := false, ttl := 64#u8,
    protocol := 17#u8, source := 3221225985#u32, destination := 3221225986#u32 }

private def fragScratch68 : Slice U8 := slOf (List.replicate 68 0#u8) (by simp)

private def fragPay60 : Slice U8 := slOf (List.replicate 60 65#u8) (by simp)

private def fragOrigBuf80 : Slice U8 :=
  slOf (List.replicate 20 0#u8 ++ List.replicate 60 65#u8) (by simp)

private def txFragMutant (out : Slice U8) (header : fictionet_proto_ip.ipv4.Outgoing)
    (payload : Slice U8) (mtu index : Usize) : Result (Option Usize × Slice U8) := do
  if header.dont_fragment then ok (none, out)
  else
    let o ← tx_frag.plan_fragment (Slice.len payload) mtu index
    match o with
    | none => ok (none, out)
    | some plan =>
      let total ← fictionet_proto_ip.ipv4.HEADER_MIN + plan.data_len
      if Slice.len out < total then ok (none, out)
      else
        let chunk := (payload.val.drop plan.data_start.val).take plan.data_len.val
        let frameBytes := out.val.take 20 ++ chunk
        if hlen : frameBytes.length ≤ UScalar.cMax .Usize then
          let s3 : Slice U8 := Slice.from frameBytes (by
            have h32 : 4294967295 ≤ Usize.max := by scalar_tac
            have hcmax : UScalar.cMax .Usize = 4294967295 := by decide
            omega)
          -- BUG: always passes `more_fragments := false` instead of `plan.more_fragments`.
          let (b, s4) ← fictionet_proto_ip.ipv4.write_fragment s3 header false plan.offset_units
          let out2 : Slice U8 := Slice.from (out.val.setSlice! 0 s4.val)
            (by rw [List.length_setSlice!]; exact out.property)
          if b then ok (some total, out2) else ok (none, out2)
        else ok (none, out)

private theorem fragOrig_exists :
    ∃ orig : FictionetSpec.Ip.Ipv4Datagram,
      (∃ b, FictionetSpec.Ip.Ipv4Encodes orig b) ∧
      orig.header.df = false ∧ orig.header.mf = false ∧
      orig.header.fragmentOffset.toNat = 0 ∧
      orig.header.tos.toNat = fragOutHdr.tos.val ∧
      orig.header.identification.toNat = fragOutHdr.identification.val ∧
      orig.header.ttl.toNat = fragOutHdr.ttl.val ∧
      orig.header.protocol.toNat = fragOutHdr.protocol.val ∧
      orig.header.src.toNat = fragOutHdr.source.val ∧
      orig.header.dst.toNat = fragOutHdr.destination.val ∧
      orig.header.options = [] ∧
      orig.payload = List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) fragPay60.val := by
  obtain ⟨⟨b, out'⟩, _, hspec⟩ :=
    Ipv4Write.ok_of_spec (Ipv4Write.ipv4_header_write fragOrigBuf80 fragOutHdr)
  cases b with
  | false =>
    exact absurd ⟨by simp [fragOrigBuf80, slOf, Slice.length, Slice.from_val],
      by simp [fragOrigBuf80, slOf, Slice.length, Slice.from_val]⟩ hspec.2
  | true =>
    obtain ⟨_, _, _, _, d, henc, _, _, dtos, did, _, ddf, dmf, dfo, dttl, dproto, dsrc, ddst, dopts, dpay⟩ := hspec
    refine ⟨d, ⟨_, henc⟩, ddf, dmf, dfo, dtos, did, dttl, dproto, dsrc, ddst, dopts, ?_⟩
    rw [dpay, ← List.map_drop]
    simp [fragOrigBuf80, fragPay60, slOf, Slice.from_val]

#rfc_acceptance IpLayerTxFrag.tx_frag_rfc
  (witness :=
    let orig := Classical.choose fragOrig_exists
    let h := Classical.choose_spec fragOrig_exists
    ⟨fragScratch68, fragOutHdr, fragPay60, 68#usize, orig,
      rfl, by decide, by simp [fragPay60, slOf, Slice.length, Slice.from_val],
      by simp [fragScratch68, slOf, Slice.length, Slice.from_val],
      h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2, trivial⟩)
  (mutant tx_frag.write_fragment_at := txFragMutant)
  (refutes := fun claim => by
    obtain ⟨orig, henc, hdf, hmf, hoff, htos, hid, httl, hproto, hsrc, hdst, hopts, hpay⟩ :=
      fragOrig_exists
    obtain ⟨frags, hcalls, hfrag⟩ :=
      claim fragScratch68 fragOutHdr fragPay60 68#usize orig
        rfl (by decide) (by simp [fragPay60, slOf, Slice.length, Slice.from_val])
        (by simp [fragScratch68, slOf, Slice.length, Slice.from_val])
        henc hdf hmf hoff htos hid httl hproto hsrc hdst hopts hpay
    -- `Ipv4Fragmentation 68 orig frags` forces `frags.length ≥ 2` on a 60-byte payload!
    have hflen_ge2 : 2 ≤ frags.length := by
      cases frags with
      | nil => exact absurd rfl hfrag.2.1
      | cons f0 rest =>
        cases rest with
        | nil =>
          have hcat := hfrag.2.2.2.2.1
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, List.append_nil] at hcat
          have hf0 := hfrag.2.2.2.2.2 0 f0 rfl
          have hmtu68 : f0.header.totalLength.toNat ≤ 68 := hf0.2.2.2.2.2.2.1
          have htl_eq : f0.header.totalLength.toNat = f0.header.ihl.toNat * 4 + f0.payload.length :=
            hf0.2.2.2.2.2.2.2.1
          have hpay60 : f0.payload.length = 60 := by
            rw [hcat, hpay]; simp [fragPay60, slOf, Slice.from_val]
          obtain ⟨b0, hb0⟩ := hf0.1
          have hihl5 : 5 ≤ f0.header.ihl.toNat := by
            have hmean := hb0.2.2.2.2
            unfold FictionetSpec.Ip.ipv4Meaning at hmean
            dsimp only at hmean
            split at hmean
            · rename_i hge
              split at hmean
              · cases hmean
                have hlt16 : FictionetSpec.Ip.v4Ihl b0 < 16 := Nat.mod_lt _ (by decide)
                simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt16]
                exact hge.2.1
              · cases hmean
            · cases hmean
          omega
        | cons _ _ => simp
    have h0lt : 0 < frags.length := by omega
    obtain ⟨total, out', hfit, hcall0, htle, henc0⟩ := hcalls 0 h0lt
    have hmf_req : (frags[0]'h0lt).header.mf = true := by
      have hf0 := hfrag.2.2.2.2.2 0 (frags[0]'h0lt) (List.getElem?_eq_getElem h0lt)
      exact (hf0.2.2.2.2.1 (by omega)).1
    have hidx0 : UScalar.ofNat 0 hfit = 0#usize := UScalar.eq_of_val_eq (by scalar_tac)
    rw [hidx0] at hcall0
    have hmut_spec : txFragMutant fragScratch68 fragOutHdr fragPay60 68#usize 0#usize ⦃ res =>
        ∀ tot o', res = (some tot, o') → tot.val ≤ o'.length →
          ∃ d', FictionetSpec.Ip.Ipv4Encodes d' (List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) (o'.val.take tot.val)) ∧
            d'.header.mf = false ⦄ := by
      unfold txFragMutant
      have hdf_f : fragOutHdr.dont_fragment = false := rfl
      simp only [hdf_f, Bool.false_eq_true, ↓reduceIte]
      have hplen_eq : (Slice.len fragPay60).val = 60 := by simp [fragPay60, slOf, Slice.from_val]
      step with IpLayerTxFrag.plan_fragment_spec (Slice.len fragPay60) 68#usize 0#usize
        (by decide) (by omega) (by rw [hplen_eq]; decide) as ⟨o, plan, ho, hstart, hoff8, hoffle, hdlen, _, hendle, _, _, hfit_p⟩
      rw [ho]
      have hmin : fictionet_proto_ip.ipv4.HEADER_MIN = 20#usize := by
        unfold fictionet_proto_ip.ipv4.HEADER_MIN; rfl
      rw [hmin]
      step as ⟨tot, htot⟩
      have hsc_len : (Slice.len fragScratch68).val = 68 := by simp [fragScratch68, slOf, Slice.from_val]
      have hnsh : ¬ Slice.len fragScratch68 < tot := by scalar_tac
      simp only [hnsh, ↓reduceIte]
      have hdlen_eq : plan.data_len.val = 48 := by
        rw [hdlen, hplen_eq]; decide
      have hstart_eq : plan.data_start.val = 0 := by rw [hstart]; rfl
      have hfb_len : (fragScratch68.val.take 20 ++ (fragPay60.val.drop plan.data_start.val).take plan.data_len.val).length = 68 := by
        simp [fragScratch68, fragPay60, slOf, Slice.from_val, hstart_eq, hdlen_eq]
      have hfit_fb : (fragScratch68.val.take 20 ++ (fragPay60.val.drop plan.data_start.val).take plan.data_len.val).length ≤
          UScalar.cMax .Usize := by rw [hfb_len]; decide
      simp only [hfit_fb, ↓reduceDIte]
      set s3 : Slice U8 := Slice.from (fragScratch68.val.take 20 ++
        (fragPay60.val.drop plan.data_start.val).take plan.data_len.val)
        (by
          have h32 : 4294967295 ≤ Usize.max := by scalar_tac
          omega)
      step with Ipv4WriteFrag.ipv4_fragment_write s3 fragOutHdr false plan.offset_units as ⟨b, s4, hwf⟩
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        intro _ _ hne; cases hne
      | true =>
        obtain ⟨_, _, _, _, _, hs4len, _, d', henc', _, _, _, _, _, _, dmf', _⟩ := hwf
        simp only [↓reduceIte, WP.spec_ok]
        intro tot' o' heq _
        injection heq with h1 h2; injection h1 with h1; subst h1; subst h2
        have hout2_take : (Slice.from (fragScratch68.val.setSlice! 0 s4.val)
            (by rw [List.length_setSlice!]; exact fragScratch68.property)).val.take tot.val = s4.val := by
          rw [Slice.from_val]
          have hs3l : s3.length = 68 := by show s3.val.length = 68; rw [Slice.from_val]; exact hfb_len
          have hs4v : s4.val.length = 68 := hs4len.trans hs3l
          have htot68 : tot.val = 68 := by omega
          have hfv : fragScratch68.val.length = 68 := by simp [fragScratch68, slOf, Slice.from_val]
          rw [Ipv4Write.setSlice_wr _ _ _ (by omega), Ipv4Write.wr_zero,
            htot68, List.take_left' hs4v]
        rw [hout2_take]
        exact ⟨d', henc', dmf'⟩
    rw [hcall0, WP.spec_ok] at hmut_spec
    obtain ⟨d', henc', dmf'⟩ := hmut_spec total out' rfl htle
    have hm1 := henc0.2.2.2.2
    have hm2 := henc'.2.2.2.2
    rw [hm1, Option.some.injEq] at hm2
    rw [hm2, dmf'] at hmf_req
    exact Bool.noConfusion hmf_req)
  (pin := 12837191417883432582)

/-! ## Positive IPv4 and IPv6 reassembly delivery (`reasm4_delivers_rfc`, `reasm6_delivers_rfc`)

Each witness constructs a concrete 2-fragment UDP datagram (two 8-byte fragments,
16-byte total payload, `slots = 1`, `data_max = 16`, ECN = Not-ECT) in slot 0 on top of
the `Ip.build` host state `s₀`, proving positive delivery through `v4.reassembled` /
`v6.reassembled` + `Ip.held` satisfying `Ipv4Reassembly` / `Ipv6Reassembly`.
Each negative mutant replaces `v4.reassembled` / `v6.reassembled` with silent
`reasm.Reassembly.free` + `Arrival.Done` and is refuted immediately by `.Done ≠ .Held`. -/

private def reasmUdpFrag1Pay : List U8 :=
  [0x03#u8, 0xe8#u8, 0x07#u8, 0xd0#u8, 0x00#u8, 0x10#u8, 0x00#u8, 0x00#u8]

private def reasmUdpFrag2Pay : List U8 :=
  [1#u8, 2#u8, 3#u8, 4#u8, 5#u8, 6#u8, 7#u8, 8#u8]

private theorem usize16_ne_unknown : (16#usize : Usize) ≠ reasm.UNKNOWN := by
  intro h
  have hv := congrArg UScalar.val h
  have h16 : (16#usize).val = 16 := rfl
  have hmax : reasm.UNKNOWN.val = Usize.max := by
    unfold reasm.UNKNOWN core.num.Usize.MAX; simp only [UScalar.ofNatCore_val_eq]
  rw [h16, hmax] at hv
  rcases Usize.bounds_eq with h32 | h64
  · simp [U32.max, U32.numBits] at h32; omega
  · simp [U64.max, U64.numBits] at h64; omega

private def reasmV4Frag1HdrU8 : List U8 :=
  [0x45#u8, 0x00#u8, 0x00#u8, 0x1c#u8, 0x00#u8, 0x01#u8, 0x20#u8, 0x00#u8,
   0x40#u8, 0x11#u8, 0xd6#u8, 0xcc#u8, 0xc0#u8, 0x00#u8, 0x02#u8, 0x02#u8,
   0xc0#u8, 0x00#u8, 0x02#u8, 0x01#u8]

private def reasmV4Frag2HdrU8 : List U8 :=
  [0x45#u8, 0x00#u8, 0x00#u8, 0x1c#u8, 0x00#u8, 0x01#u8, 0x00#u8, 0x01#u8,
   0x40#u8, 0x11#u8, 0xf6#u8, 0xcb#u8, 0xc0#u8, 0x00#u8, 0x02#u8, 0x02#u8,
   0xc0#u8, 0x00#u8, 0x02#u8, 0x01#u8]

private def reasmV4Frag1Bytes : FictionetSpec.Ip.Bytes :=
  RfcFormIpReading.ipWire (reasmV4Frag1HdrU8 ++ reasmUdpFrag1Pay)

private def reasmV4Frag2Bytes : FictionetSpec.Ip.Bytes :=
  RfcFormIpReading.ipWire (reasmV4Frag2HdrU8 ++ reasmUdpFrag2Pay)

private def reasmV4Frag1Dg : FictionetSpec.Ip.Ipv4Datagram :=
  { header :=
      { ihl := 5#4, tos := 0#8, totalLength := 28#16, identification := 1#16,
        reservedFlag := false, df := false, mf := true, fragmentOffset := 0#13,
        ttl := 64#8, protocol := 17#8, checksum := 0xd6cc#16,
        src := 0xc0000202#32, dst := 0xc0000201#32, options := [] }
    payload := RfcFormIpReading.ipWire reasmUdpFrag1Pay }

private def reasmV4Frag2Dg : FictionetSpec.Ip.Ipv4Datagram :=
  { header :=
      { ihl := 5#4, tos := 0#8, totalLength := 28#16, identification := 1#16,
        reservedFlag := false, df := false, mf := false, fragmentOffset := 1#13,
        ttl := 64#8, protocol := 17#8, checksum := 0xf6cb#16,
        src := 0xc0000202#32, dst := 0xc0000201#32, options := [] }
    payload := RfcFormIpReading.ipWire reasmUdpFrag2Pay }

private theorem reasmV4Frag1_meaning :
    FictionetSpec.Ip.ipv4Meaning reasmV4Frag1Bytes = some reasmV4Frag1Dg := by
  unfold FictionetSpec.Ip.ipv4Meaning
  have hhl : FictionetSpec.Ip.v4HeaderLen reasmV4Frag1Bytes = 20 := by decide
  have htl : FictionetSpec.Ip.v4TotalLength reasmV4Frag1Bytes = 28 := by decide
  have hsl : FictionetSpec.Ip.slice reasmV4Frag1Bytes 20 0 = [] := rfl
  simp only [hhl, htl, Nat.sub_self, hsl, FictionetSpec.Ip.frameIpv4Options,
    FictionetSpec.Ip.interpretAll]
  decide

private theorem reasmV4Frag2_meaning :
    FictionetSpec.Ip.ipv4Meaning reasmV4Frag2Bytes = some reasmV4Frag2Dg := by
  unfold FictionetSpec.Ip.ipv4Meaning
  have hhl : FictionetSpec.Ip.v4HeaderLen reasmV4Frag2Bytes = 20 := by decide
  have htl : FictionetSpec.Ip.v4TotalLength reasmV4Frag2Bytes = 28 := by decide
  have hsl : FictionetSpec.Ip.slice reasmV4Frag2Bytes 20 0 = [] := rfl
  simp only [hhl, htl, Nat.sub_self, hsl, FictionetSpec.Ip.frameIpv4Options,
    FictionetSpec.Ip.interpretAll]
  decide

private theorem reasmV4_no_reject (b : FictionetSpec.Ip.Bytes)
    (hlen : b.length = 28) (hver : FictionetSpec.Ip.v4Version b = 4)
    (hihl : FictionetSpec.Ip.v4Ihl b = 5) (htl : FictionetSpec.Ip.v4TotalLength b = 28)
    (hcs : FictionetSpec.Ip.ChecksumVerifies (b.take 20))
    (hres : FictionetSpec.Ip.v4ReservedFlag b = false) :
    ¬ FictionetSpec.Ip.Ipv4MustReject b := by
  rintro ⟨e, he, _⟩
  have hhl : FictionetSpec.Ip.v4HeaderLen b = 20 := by unfold FictionetSpec.Ip.v4HeaderLen; omega
  have hopt : FictionetSpec.Ip.slice b 20 (FictionetSpec.Ip.v4HeaderLen b - 20) = [] := by
    rw [hhl, Nat.sub_self]; rfl
  cases e with
  | truncated =>
    unfold FictionetSpec.Ip.Ipv4HasError at he; rw [hhl, htl, hlen] at he
    rcases he with h | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  | badVersion => exact he.2 hver
  | badIhl => unfold FictionetSpec.Ip.Ipv4HasError at he; omega
  | badChecksum =>
    unfold FictionetSpec.Ip.Ipv4HasError at he; rw [hhl] at he; exact he.2.2.2 hcs
  | badTotalLength =>
    unfold FictionetSpec.Ip.Ipv4HasError at he; rw [hhl, htl] at he; omega
  | reservedFlag =>
    unfold FictionetSpec.Ip.Ipv4HasError at he; rw [hres] at he; cases he.2
  | fragmentMisaligned =>
    unfold FictionetSpec.Ip.Ipv4HasError at he; rw [hhl, htl] at he; omega
  | _ =>
    unfold FictionetSpec.Ip.Ipv4HasError at he
    rw [hopt] at he
    have hno : ∀ err, ¬ FictionetSpec.Ip.Ipv4OptionsError [] err false true := by
      intro err; unfold FictionetSpec.Ip.Ipv4OptionsError FictionetSpec.Ip.frameIpv4Options; simp
    exact hno _ he.2

private def reasmV4Slot0 : reasm.Slot :=
  { phase := .Gathering
    key := { source := 3221225986#u128, destination := 3221225985#u128, id := 1#u32,
             version := .V4, protocol := 17#u8 }
    deadline := 60000#u64
    head := 20#usize
    zero := 8#usize
    total := 16#usize
    reach := 16#usize
    ecn := 1#u8
    cast := .Unicast
    next := 0#u8
    field := 0#usize
    zero_quote := Array.make 8#usize reasmUdpFrag1Pay (by decide) }

private def reasmV4Slots : Slice reasm.Slot := slOf [reasmV4Slot0] (by decide)

private def reasmV4Mem : Slice U8 :=
  slOf (List.replicate 108 0#u8 ++ reasmV4Frag1HdrU8 ++ reasmUdpFrag1Pay ++ reasmUdpFrag2Pay ++ [1#u8, 1#u8])
    (by simp [reasmV4Frag1HdrU8, reasmUdpFrag1Pay, reasmUdpFrag2Pay])

private theorem reasmV4Mem_head :
    reasmV4Mem.val.slice 108 128 = reasmV4Frag1HdrU8 := by
  have h1 : reasmV4Mem.val = List.replicate 108 0#u8 ++
      (reasmV4Frag1HdrU8 ++ (reasmUdpFrag1Pay ++ reasmUdpFrag2Pay ++ [1#u8, 1#u8])) := by
    simp [reasmV4Mem, slOf, Slice.from_val, List.append_assoc]
  have hlen : (List.replicate 108 (0#u8)).length = 108 := List.length_replicate
  rw [h1, List.slice, List.drop_left' hlen, show 128 - 108 = 20 from rfl,
      List.take_append_of_le_length (by simp [reasmV4Frag1HdrU8]),
      List.take_of_length_le (by simp [reasmV4Frag1HdrU8])]

private theorem reasmV4Mem_data :
    reasmV4Mem.val.slice 128 144 = reasmUdpFrag1Pay ++ reasmUdpFrag2Pay := by
  have h1 : reasmV4Mem.val = (List.replicate 108 0#u8 ++ reasmV4Frag1HdrU8) ++
      ((reasmUdpFrag1Pay ++ reasmUdpFrag2Pay) ++ [1#u8, 1#u8]) := by
    simp [reasmV4Mem, slOf, Slice.from_val, List.append_assoc]
  have hlen : (List.replicate 108 (0#u8) ++ reasmV4Frag1HdrU8).length = 128 := by
    simp [reasmV4Frag1HdrU8]
  rw [h1, List.slice, List.drop_left' hlen, show 144 - 128 = 16 from rfl,
      List.take_append_of_le_length (by simp [reasmUdpFrag1Pay, reasmUdpFrag2Pay]),
      List.take_of_length_le (by simp [reasmUdpFrag1Pay, reasmUdpFrag2Pay])]

private def reasmV4Obj :
    reasm.Reassembly Unit (Slice Cidr4) (Slice Cidr6) (Slice routes.Route4) (Slice routes.Route6)
      (Slice reasm.Slot) (Slice U8) (Slice icmp.Message) (Slice U8) :=
  { memory := reasmV4Mem, slots := reasmV4Slots, count := 1#usize,
    data_max := 16#usize, holding := 1#usize, earliest := 60000#u64 }

private theorem reasmV4_witness :
    ∃ (s₀ : Ip Unit (Slice Cidr4) (Slice Cidr6) (Slice routes.Route4) (Slice routes.Route6)
        (Slice reasm.Slot) (Slice U8) (Slice icmp.Message) (Slice U8)),
      Ip.build testMem hostCfg hostLimits hostArenas hostAddrs4 hostAddrs6 emptyG4 emptyG6 = ok (some s₀) ∧
      let s : Ip Unit (Slice Cidr4) (Slice Cidr6) (Slice routes.Route4) (Slice routes.Route6)
          (Slice reasm.Slot) (Slice U8) (Slice icmp.Message) (Slice U8) := { host := s₀.host, reasm := reasmV4Obj }
      s.reasm.data_max.val ≤ U16.max - 63 ∧
      s.reasm.data_max.val % 8 = 0 ∧
      s.reasm.holding = s.reasm.count ∧
      (0#usize).val < s.reasm.count.val ∧
      testMem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok reasmV4Slots ∧
      testMem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok reasmV4Mem ∧
      s.reasm.count.val ≤ reasmV4Slots.length ∧
      s.reasm.count.val * (128 + s.reasm.data_max.val + s.reasm.data_max.val / 8) ≤ reasmV4Mem.length ∧
      ∃ (hvl : (0#usize).val < reasmV4Slots.val.length),
        (reasmV4Slots.val[(0#usize).val]'hvl).phase = .Gathering ∧
        (reasmV4Slots.val[(0#usize).val]'hvl).key.version = .V4 ∧
        (reasmV4Slots.val[(0#usize).val]'hvl).total ≠ reasm.UNKNOWN ∧
        (reasmV4Slots.val[(0#usize).val]'hvl).total.val ≤ s.reasm.data_max.val ∧
        20 ≤ (reasmV4Slots.val[(0#usize).val]'hvl).head.val ∧
        (reasmV4Slots.val[(0#usize).val]'hvl).head.val ≤ 60 ∧
        (reasmV4Slots.val[(0#usize).val]'hvl).head.val + (reasmV4Slots.val[(0#usize).val]'hvl).total.val ≤ hostCfg.mtu.val ∧
        (let off := (0#usize).val * (128 + s.reasm.data_max.val + s.reasm.data_max.val / 8)
         RfcFormIpReading.ipWire (reasmV4Mem.val.slice (off + 128 - (reasmV4Slots.val[(0#usize).val]'hvl).head.val) (off + 128)) =
           RfcFormIpReading.ipWire reasmV4Frag1HdrU8) ∧
        FictionetSpec.Ip.v4Ihl (RfcFormIpReading.ipWire reasmV4Frag1HdrU8) * 4 = (RfcFormIpReading.ipWire reasmV4Frag1HdrU8).length ∧
        (reasmV4Slots.val[(0#usize).val]'hvl).ecn.val =
          (([reasmV4Frag1Dg, reasmV4Frag2Dg]).map (fun f => f.header.tos.toNat % 4)).foldl (fun acc x => acc ||| 2 ^ x) 0 ∧
        ¬ (0 ∈ ([reasmV4Frag1Dg, reasmV4Frag2Dg]).map (fun f => f.header.tos.toNat % 4) ∧
          3 ∈ ([reasmV4Frag1Dg, reasmV4Frag2Dg]).map (fun f => f.header.tos.toNat % 4)) ∧
        (∀ f ∈ [reasmV4Frag1Dg, reasmV4Frag2Dg], ¬ FictionetSpec.Ip.Ipv4Whole f ∧
          ∃ b, ¬ FictionetSpec.Ip.Ipv4MustReject b ∧ FictionetSpec.Ip.ipv4Meaning b = some f) ∧
        (∀ a ∈ [reasmV4Frag1Dg, reasmV4Frag2Dg], ∀ b ∈ [reasmV4Frag1Dg, reasmV4Frag2Dg],
          FictionetSpec.Ip.SameIpv4Datagram a b) ∧
        reasmV4Frag1Dg ∈ [reasmV4Frag1Dg, reasmV4Frag2Dg] ∧
        FictionetSpec.Ip.fragStart reasmV4Frag1Dg = 0 ∧
        FictionetSpec.Ip.ipv4Meaning (RfcFormIpReading.ipWire reasmV4Frag1HdrU8 ++ reasmV4Frag1Dg.payload) = some reasmV4Frag1Dg ∧
        reasmV4Frag2Dg ∈ [reasmV4Frag1Dg, reasmV4Frag2Dg] ∧
        reasmV4Frag2Dg.header.mf = false ∧
        FictionetSpec.Ip.fragEnd reasmV4Frag2Dg = (reasmV4Slots.val[(0#usize).val]'hvl).total.val ∧
        (∀ k < (reasmV4Slots.val[(0#usize).val]'hvl).total.val, ∃ f ∈ [reasmV4Frag1Dg, reasmV4Frag2Dg],
          let off := (0#usize).val * (128 + s.reasm.data_max.val + s.reasm.data_max.val / 8)
          FictionetSpec.Ip.fragStart f ≤ k ∧ k < FictionetSpec.Ip.fragEnd f ∧
          (RfcFormIpReading.ipWire (reasmV4Mem.val.slice (off + 128)
            (off + 128 + (reasmV4Slots.val[(0#usize).val]'hvl).total.val)))[k]? = f.payload[k - FictionetSpec.Ip.fragStart f]?) ∧
        (∀ code < 4,
          let off := (0#usize).val * (128 + s.reasm.data_max.val + s.reasm.data_max.val / 8)
          let host := RfcFormIpReading.ipHostOf hostCfg.gateway4 hostCfg.gateway6 hostCfg.hop_limit hostCfg.mtu
            hostCfg.reassembly_timeout_ms
            (hostAddrs4.val.map fun e => (e.address, e.«prefix»))
            (hostAddrs6.val.map fun e => (e.address, e.«prefix»))
            emptyG4.val emptyG6.val
          let full := FictionetSpec.Ip.Host.reassembledEcn4 (RfcFormIpReading.ipWire reasmV4Frag1HdrU8)
            (reasmV4Slots.val[(0#usize).val]'hvl).total.val code ++
            RfcFormIpReading.ipWire (reasmV4Mem.val.slice (off + 128)
              (off + 128 + (reasmV4Slots.val[(0#usize).val]'hvl).total.val))
          FictionetSpec.Ip.Host.Accepted4 host full (RfcFormIpReading.ipCastOf (reasmV4Slots.val[(0#usize).val]'hvl).cast) ∧
          FictionetSpec.Ip.v4Protocol full ≠ 1 ∧
          host.upper4 (FictionetSpec.Ip.v4Protocol full) = true) := by
  obtain ⟨s₀, hs₀⟩ := ip_starts_net_default
  refine ⟨s₀, hs₀, ?_⟩
  dsimp only
  refine ⟨by simp [U16.max, U16.numBits]; decide, by decide, rfl, by decide, rfl, rfl,
    by decide, by simp [reasmV4Obj, reasmV4Mem, slOf, Slice.length, Slice.from_val,
      reasmV4Frag1HdrU8, reasmUdpFrag1Pay, reasmUdpFrag2Pay],
    by decide, rfl, rfl, usize16_ne_unknown, by decide, by decide, by decide, by decide,
    ?_, by decide, by decide, by decide, ?_, ?_,
    by decide, by decide, ?_, by decide, by decide, by decide, ?_, ?_⟩
  · change RfcFormIpReading.ipWire (reasmV4Mem.val.slice 108 128) = _
    rw [reasmV4Mem_head]
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · refine ⟨by unfold FictionetSpec.Ip.Ipv4Whole; decide, reasmV4Frag1Bytes,
        reasmV4_no_reject reasmV4Frag1Bytes (by decide) (by decide) (by decide) (by decide)
          (by unfold FictionetSpec.Ip.ChecksumVerifies Wire.onesSum; rw [Wire.foldCarries_eq]; decide) (by decide),
        reasmV4Frag1_meaning⟩
    · refine ⟨by unfold FictionetSpec.Ip.Ipv4Whole; decide, reasmV4Frag2Bytes,
        reasmV4_no_reject reasmV4Frag2Bytes (by decide) (by decide) (by decide) (by decide)
          (by unfold FictionetSpec.Ip.ChecksumVerifies Wire.onesSum; rw [Wire.foldCarries_eq]; decide) (by decide),
        reasmV4Frag2_meaning⟩
  · intro a ha b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      (unfold FictionetSpec.Ip.SameIpv4Datagram; decide)
  · have hcat : RfcFormIpReading.ipWire reasmV4Frag1HdrU8 ++ reasmV4Frag1Dg.payload = reasmV4Frag1Bytes := by
      simp [reasmV4Frag1Dg, reasmV4Frag1Bytes, RfcFormIpReading.ipWire, List.map_append]
    rw [hcat]; exact reasmV4Frag1_meaning
  · intro k hk
    change k < 16 at hk
    have hdata : reasmV4Mem.val.slice ((0#usize).val * (128 + reasmV4Obj.data_max.val + reasmV4Obj.data_max.val / 8) + 128)
        ((0#usize).val * (128 + reasmV4Obj.data_max.val + reasmV4Obj.data_max.val / 8) + 128 +
          (reasmV4Slots.val[(0#usize).val]'(by decide)).total.val) = reasmUdpFrag1Pay ++ reasmUdpFrag2Pay :=
      reasmV4Mem_data
    by_cases hlt8 : k < 8
    · refine ⟨reasmV4Frag1Dg, by decide, by change 0 ≤ k; omega, by change k < 8; omega, ?_⟩
      rw [hdata]
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · refine ⟨reasmV4Frag2Dg, by decide, by change 8 ≤ k; omega, by change k < 16; omega, ?_⟩
      rw [hdata]
      have : k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro code hcode
    have hdata : reasmV4Mem.val.slice ((0#usize).val * (128 + reasmV4Obj.data_max.val + reasmV4Obj.data_max.val / 8) + 128)
        ((0#usize).val * (128 + reasmV4Obj.data_max.val + reasmV4Obj.data_max.val / 8) + 128 +
          (reasmV4Slots.val[(0#usize).val]'(by decide)).total.val) = reasmUdpFrag1Pay ++ reasmUdpFrag2Pay :=
      reasmV4Mem_data
    rw [hdata]
    have hhdr_len : ∀ c < 4, (FictionetSpec.Ip.Host.header4
        (FictionetSpec.Ip.Host.reassembledEcn4 (RfcFormIpReading.ipWire reasmV4Frag1HdrU8)
            (reasmV4Slots.val[(0#usize).val]'(by decide)).total.val c ++
          RfcFormIpReading.ipWire (reasmUdpFrag1Pay ++ reasmUdpFrag2Pay))).length = 20 := by
      intro c hc
      have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> (
        unfold FictionetSpec.Ip.Host.header4 FictionetSpec.Ip.Host.reassembledEcn4
          FictionetSpec.Ip.Host.reassembled4 FictionetSpec.Ip.withChecksum
          Wire.internetChecksum Wire.onesSum
        simp only [Wire.foldCarries_eq]; decide)
    have hhl20 := hhdr_len code hcode
    have hc : code = 0 ∨ code = 1 ∨ code = 2 ∨ code = 3 := by omega
    rcases hc with rfl | rfl | rfl | rfl <;>
      refine ⟨⟨⟨by decide, by decide, by decide, by decide, by decide,
          by unfold FictionetSpec.Ip.ChecksumVerifies FictionetSpec.Ip.Host.header4
              FictionetSpec.Ip.Host.reassembledEcn4 FictionetSpec.Ip.Host.reassembled4
              FictionetSpec.Ip.withChecksum Wire.internetChecksum Wire.onesSum
             simp only [Wire.foldCarries_eq]; decide⟩,
        ⟨by decide, by decide⟩,
        ⟨by decide, by decide, by intro h; cases h⟩,
        ⟨by unfold FictionetSpec.Ip.Host.optionsFault4
            rw [List.drop_of_length_le (by omega)]
            simp [FictionetSpec.Ip.Host.optionFault, FictionetSpec.Ip.frameIpv4Options,
              FictionetSpec.Ip.interpretAll],
         by unfold FictionetSpec.Ip.Host.routeOpen4
            rw [List.drop_of_length_le (by omega)]
            simp [FictionetSpec.Ip.frameIpv4Options, FictionetSpec.Ip.interpretAll]⟩⟩, by decide, by decide⟩

#rfc_acceptance IpLayerTop.reasm4_delivers_rfc
  (witness := by
    obtain ⟨s₀, hstart, hdm, hmod, hhold, hat, hss, hbs, hcnt, hblen, hvl,
      hgath, hv4, htot, htle, h20, h60, hmtu, hhdr, hihl, hecn, hnmix, hval, hsame,
      hf1, hf0, hfm, hl1, hlmf, hlend, hcov, hdel⟩ := reasmV4_witness
    exact ⟨Unit, Slice Cidr4, Slice Cidr6, Slice routes.Route4, Slice routes.Route6,
      Slice reasm.Slot, Slice U8, Slice icmp.Message, Slice U8,
      testMem,
      testMem_slice_lawful, testMem_slice_lawful, testMem_slice_lawful, testMem_slice_lawful,
      testMem_slice_lawful, testMem_slice_lawful, testMem_slice_lawful, testMem_slice_lawful,
      hostCfg, hostLimits, hostArenas, hostAddrs4, hostAddrs6, emptyG4, emptyG6, s₀, hstart,
      { host := s₀.host, reasm := reasmV4Obj }, rfl, 0#u64, 0#usize, reasmV4Slots, reasmV4Mem,
      [reasmV4Frag1Dg, reasmV4Frag2Dg], reasmV4Frag1Dg, reasmV4Frag2Dg,
      RfcFormIpReading.ipWire reasmV4Frag1HdrU8,
      hdm, hmod, hhold, hat, hss, hbs, hcnt, hblen, hvl,
      hgath, hv4, htot, htle, h20, h60, hmtu, hhdr, hihl, hecn, hnmix, hval, hsame,
      hf1, hf0, hfm, hl1, hlmf, hlend, hcov, hdel, trivial⟩)
  (mutant v4.reassembled := fun _ s _ _ => ok (.Done, s))
  (refutes := fun claim => by
    obtain ⟨s₀, hstart, hdm, hmod, hhold, hat, hss, hbs, hcnt, hblen, hvl,
      hgath, hv4, htot, htle, h20, h60, hmtu, hhdr, hihl, hecn, hnmix, hval, hsame,
      hf1, hf0, hfm, hl1, hlmf, hlend, hcov, hdel⟩ := reasmV4_witness
    let s : Ip Unit (Slice Cidr4) (Slice Cidr6) (Slice routes.Route4) (Slice routes.Route6)
        (Slice reasm.Slot) (Slice U8) (Slice icmp.Message) (Slice U8) := { host := s₀.host, reasm := reasmV4Obj }
    obtain ⟨s', _, _, _, hrun, _, _, _⟩ :=
      claim testMem
        testMem_slice_lawful testMem_slice_lawful testMem_slice_lawful testMem_slice_lawful
        testMem_slice_lawful testMem_slice_lawful testMem_slice_lawful testMem_slice_lawful
        hostCfg hostLimits hostArenas hostAddrs4 hostAddrs6 emptyG4 emptyG6 s₀ hstart
        s rfl 0#u64 0#usize reasmV4Slots reasmV4Mem
        [reasmV4Frag1Dg, reasmV4Frag2Dg] reasmV4Frag1Dg reasmV4Frag2Dg (RfcFormIpReading.ipWire reasmV4Frag1HdrU8)
        hdm hmod hhold hat hss hbs hcnt hblen hvl
        hgath hv4 htot htle h20 h60 hmtu hhdr hihl hecn hnmix hval hsame
        hf1 hf0 hfm hl1 hlmf hlend hcov hdel
    dsimp only at hrun; rw [Result.ok.injEq, Prod.mk.injEq] at hrun; cases hrun.1)
  (pin := 9049334141244460928)

private def reasmV6PerFragU8 : List U8 :=
  [0x60#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8, 0x2c#u8, 0x40#u8,
   0x20#u8, 0x01#u8, 0x0d#u8, 0xb8#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 2#u8,
   0x20#u8, 0x01#u8, 0x0d#u8, 0xb8#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8]

private def reasmV6Frag1 : FictionetSpec.Ip.Ipv6Fragment :=
  { arrival := 0
    src := (42540766411282592856903984951653826562#u128).bv
    dst := (42540766411282592856903984951653826561#u128).bv
    ident := 1#32
    perFragment := RfcFormIpReading.ipWire reasmV6PerFragU8
    nhField := 6
    nextHeader := 17
    offset := 0
    more := true
    data := RfcFormIpReading.ipWire reasmUdpFrag1Pay }

private def reasmV6Frag2 : FictionetSpec.Ip.Ipv6Fragment :=
  { arrival := 0
    src := (42540766411282592856903984951653826562#u128).bv
    dst := (42540766411282592856903984951653826561#u128).bv
    ident := 1#32
    perFragment := RfcFormIpReading.ipWire reasmV6PerFragU8
    nhField := 6
    nextHeader := 17
    offset := 1
    more := false
    data := RfcFormIpReading.ipWire reasmUdpFrag2Pay }

private def reasmV6Slot0 : reasm.Slot :=
  { phase := .Gathering
    key := { source := 42540766411282592856903984951653826562#u128,
             destination := 42540766411282592856903984951653826561#u128,
             id := 1#u32, version := .V6, protocol := 0#u8 }
    deadline := 60000#u64
    head := 40#usize
    zero := 8#usize
    total := 16#usize
    reach := 16#usize
    ecn := 1#u8
    cast := .Unicast
    next := 17#u8
    field := 6#usize
    zero_quote := Array.make 8#usize reasmUdpFrag1Pay (by decide) }

private def reasmV6Slots : Slice reasm.Slot := slOf [reasmV6Slot0] (by decide)

private def reasmV6Mem : Slice U8 :=
  slOf (List.replicate 88 0#u8 ++ reasmV6PerFragU8 ++ reasmUdpFrag1Pay ++ reasmUdpFrag2Pay ++ [1#u8, 1#u8])
    (by simp [reasmV6PerFragU8, reasmUdpFrag1Pay, reasmUdpFrag2Pay])

private theorem reasmV6Mem_head :
    reasmV6Mem.val.slice 88 128 = reasmV6PerFragU8 := by
  have h1 : reasmV6Mem.val = List.replicate 88 0#u8 ++
      (reasmV6PerFragU8 ++ (reasmUdpFrag1Pay ++ reasmUdpFrag2Pay ++ [1#u8, 1#u8])) := by
    simp [reasmV6Mem, slOf, Slice.from_val, List.append_assoc]
  have hlen : (List.replicate 88 (0#u8)).length = 88 := List.length_replicate
  rw [h1, List.slice, List.drop_left' hlen, show 128 - 88 = 40 from rfl,
      List.take_append_of_le_length (by simp [reasmV6PerFragU8]),
      List.take_of_length_le (by simp [reasmV6PerFragU8])]

private theorem reasmV6Mem_data :
    reasmV6Mem.val.slice 128 144 = reasmUdpFrag1Pay ++ reasmUdpFrag2Pay := by
  have h1 : reasmV6Mem.val = (List.replicate 88 0#u8 ++ reasmV6PerFragU8) ++
      ((reasmUdpFrag1Pay ++ reasmUdpFrag2Pay) ++ [1#u8, 1#u8]) := by
    simp [reasmV6Mem, slOf, Slice.from_val, List.append_assoc]
  have hlen : (List.replicate 88 (0#u8) ++ reasmV6PerFragU8).length = 128 := by
    simp [reasmV6PerFragU8]
  rw [h1, List.slice, List.drop_left' hlen, show 144 - 128 = 16 from rfl,
      List.take_append_of_le_length (by simp [reasmUdpFrag1Pay, reasmUdpFrag2Pay]),
      List.take_of_length_le (by simp [reasmUdpFrag1Pay, reasmUdpFrag2Pay])]

private def reasmV6Obj :
    reasm.Reassembly Unit (Slice Cidr4) (Slice Cidr6) (Slice routes.Route4) (Slice routes.Route6)
      (Slice reasm.Slot) (Slice U8) (Slice icmp.Message) (Slice U8) :=
  { memory := reasmV6Mem, slots := reasmV6Slots, count := 1#usize,
    data_max := 16#usize, holding := 1#usize, earliest := 60000#u64 }

private theorem reasmV6_witness :
    ∃ (s₀ : Ip Unit (Slice Cidr4) (Slice Cidr6) (Slice routes.Route4) (Slice routes.Route6)
        (Slice reasm.Slot) (Slice U8) (Slice icmp.Message) (Slice U8)),
      Ip.build testMem hostCfg hostLimits hostArenas hostAddrs4 hostAddrs6 emptyG4 emptyG6 = ok (some s₀) ∧
      let s : Ip Unit (Slice Cidr4) (Slice Cidr6) (Slice routes.Route4) (Slice routes.Route6)
          (Slice reasm.Slot) (Slice U8) (Slice icmp.Message) (Slice U8) := { host := s₀.host, reasm := reasmV6Obj }
      s.reasm.data_max.val ≤ U16.max - 63 ∧
      s.reasm.data_max.val % 8 = 0 ∧
      s.reasm.holding = s.reasm.count ∧
      (0#usize).val < s.reasm.count.val ∧
      testMem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok reasmV6Slots ∧
      testMem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok reasmV6Mem ∧
      s.reasm.count.val ≤ reasmV6Slots.length ∧
      s.reasm.count.val * (128 + s.reasm.data_max.val + s.reasm.data_max.val / 8) ≤ reasmV6Mem.length ∧
      ∃ (hvl : (0#usize).val < reasmV6Slots.val.length),
        (reasmV6Slots.val[(0#usize).val]'hvl).phase = .Gathering ∧
        (reasmV6Slots.val[(0#usize).val]'hvl).key.version = .V6 ∧
        (reasmV6Slots.val[(0#usize).val]'hvl).total ≠ reasm.UNKNOWN ∧
        (reasmV6Slots.val[(0#usize).val]'hvl).head.val ≤ 128 ∧
        (reasmV6Slots.val[(0#usize).val]'hvl).total.val ≤ s.reasm.data_max.val ∧
        40 ≤ reasmV6Frag1.perFragment.length ∧
        (reasmV6Slots.val[(0#usize).val]'hvl).head.val = reasmV6Frag1.perFragment.length ∧
        (let off := (0#usize).val * (128 + s.reasm.data_max.val + s.reasm.data_max.val / 8)
         RfcFormIpReading.ipWire (reasmV6Mem.val.slice (off + 128 - (reasmV6Slots.val[(0#usize).val]'hvl).head.val) (off + 128)) =
           reasmV6Frag1.perFragment) ∧
        (reasmV6Slots.val[(0#usize).val]'hvl).field.val = reasmV6Frag1.nhField ∧
        (reasmV6Frag1.nhField = 6 ∨ (40 ≤ reasmV6Frag1.nhField ∧ reasmV6Frag1.nhField < reasmV6Frag1.perFragment.length)) ∧
        (reasmV6Slots.val[(0#usize).val]'hvl).next.val = reasmV6Frag1.nextHeader ∧
        reasmV6Frag1.perFragment.length - 40 + reasmV6Frag2.stop ≤ U16.max ∧
        (reasmV6Slots.val[(0#usize).val]'hvl).ecn.val =
          (([reasmV6Frag1, reasmV6Frag2]).map (fun f => FictionetSpec.Ip.v6TrafficClass f.perFragment % 4)).foldl
            (fun acc x => acc ||| 2 ^ x) 0 ∧
        ¬ (0 ∈ ([reasmV6Frag1, reasmV6Frag2]).map (fun f => FictionetSpec.Ip.v6TrafficClass f.perFragment % 4) ∧
          3 ∈ ([reasmV6Frag1, reasmV6Frag2]).map (fun f => FictionetSpec.Ip.v6TrafficClass f.perFragment % 4)) ∧
        reasmV6Frag1 ∈ [reasmV6Frag1, reasmV6Frag2] ∧ reasmV6Frag1.offset = 0 ∧
        reasmV6Frag2 ∈ [reasmV6Frag1, reasmV6Frag2] ∧ reasmV6Frag2.more = false ∧
        reasmV6Frag2.stop = (reasmV6Slots.val[(0#usize).val]'hvl).total.val ∧
        (∀ a ∈ [reasmV6Frag1, reasmV6Frag2], ∀ b ∈ [reasmV6Frag1, reasmV6Frag2],
          FictionetSpec.Ip.SameIpv6Packet a b) ∧
        (∀ (i j : Nat) (a b : FictionetSpec.Ip.Ipv6Fragment), i ≠ j →
          ([reasmV6Frag1, reasmV6Frag2])[i]? = some a → ([reasmV6Frag1, reasmV6Frag2])[j]? = some b →
          ¬ FictionetSpec.Ip.Ipv6Overlap false a b) ∧
        (∀ f ∈ [reasmV6Frag1, reasmV6Frag2], f.stop ≤ reasmV6Frag2.stop) ∧
        (∀ f ∈ [reasmV6Frag1, reasmV6Frag2], f.more = false → f.stop = reasmV6Frag2.stop) ∧
        (∀ k < reasmV6Frag2.stop, ∃ f ∈ [reasmV6Frag1, reasmV6Frag2], f.start ≤ k ∧ k < f.stop) ∧
        (∀ a ∈ [reasmV6Frag1, reasmV6Frag2], ∀ b ∈ [reasmV6Frag1, reasmV6Frag2], b.arrival ≤ a.arrival + 60) ∧
        (∀ f ∈ [reasmV6Frag1, reasmV6Frag2],
          let off := (0#usize).val * (128 + s.reasm.data_max.val + s.reasm.data_max.val / 8)
          FictionetSpec.Ip.slice (RfcFormIpReading.ipWire (reasmV6Mem.val.slice (off + 128)
            (off + 128 + (reasmV6Slots.val[(0#usize).val]'hvl).total.val))) f.start f.data.length = f.data) ∧
        (∀ code < 4,
          let off := (0#usize).val * (128 + s.reasm.data_max.val + s.reasm.data_max.val / 8)
          let host := RfcFormIpReading.ipHostOf hostCfg.gateway4 hostCfg.gateway6 hostCfg.hop_limit hostCfg.mtu
            hostCfg.reassembly_timeout_ms
            (hostAddrs4.val.map fun e => (e.address, e.«prefix»))
            (hostAddrs6.val.map fun e => (e.address, e.«prefix»))
            emptyG4.val emptyG6.val
          let plOrig := reasmV6Frag1.perFragment.length - 40 + reasmV6Frag2.stop
          let base := FictionetSpec.Ip.overwrite
            (FictionetSpec.Ip.overwrite reasmV6Frag1.perFragment reasmV6Frag1.nhField
              [UInt8.ofNat reasmV6Frag1.nextHeader]) 4 (FictionetSpec.Ip.natBytes 2 plOrig)
          let hdr := FictionetSpec.Ip.overwrite base 1
            [UInt8.ofNat (FictionetSpec.Ip.byteAt base 1 / 64 * 64 + code * 16 + FictionetSpec.Ip.byteAt base 1 % 16)]
          let full := hdr ++ RfcFormIpReading.ipWire (reasmV6Mem.val.slice (off + 128)
            (off + 128 + (reasmV6Slots.val[(0#usize).val]'hvl).total.val))
          ∃ pr pos, FictionetSpec.Ip.Host.Accepted6 host full pr pos ∧
            pr ≠ 58 ∧ pr ≠ 50 ∧ pr ≠ 51 ∧ host.upper6 pr = true) := by
  obtain ⟨s₀, hs₀⟩ := ip_starts_net_default
  refine ⟨s₀, hs₀, ?_⟩
  dsimp only
  refine ⟨by simp [U16.max, U16.numBits]; decide, by decide, rfl, by decide, rfl, rfl,
    by decide, by simp [reasmV6Obj, reasmV6Mem, slOf, Slice.length, Slice.from_val,
      reasmV6PerFragU8, reasmUdpFrag1Pay, reasmUdpFrag2Pay],
    by decide, rfl, rfl, usize16_ne_unknown, by decide, by decide, by decide, by decide, ?_,
    by decide, Or.inl rfl, by decide, by simp [U16.max, U16.numBits]; decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change RfcFormIpReading.ipWire (reasmV6Mem.val.slice 88 128) = _
    rw [reasmV6Mem_head]; rfl
  · intro a ha b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      (unfold FictionetSpec.Ip.SameIpv6Packet; decide)
  · intro i j a b hne hi hj
    match i, j with
    | 0, 1 => simp at hi hj; subst hi; subst hj; unfold FictionetSpec.Ip.Ipv6Overlap; decide
    | 1, 0 => simp at hi hj; subst hi; subst hj; unfold FictionetSpec.Ip.Ipv6Overlap; decide
    | 0, 0 | 1, 1 => exact absurd rfl hne
    | _ + 2, _ => simp at hi
    | _, _ + 2 => simp at hj
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> decide
  · intro f hf hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> [cases hm; rfl]
  · intro k hk
    change k < 16 at hk
    by_cases hlt8 : k < 8
    · exact ⟨reasmV6Frag1, by decide, by change 0 ≤ k; omega, by change k < 8; omega⟩
    · exact ⟨reasmV6Frag2, by decide, by change 8 ≤ k; omega, by change k < 16; omega⟩
  · intro a ha b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
  · intro f hf
    have hdata : reasmV6Mem.val.slice ((0#usize).val * (128 + reasmV6Obj.data_max.val + reasmV6Obj.data_max.val / 8) + 128)
        ((0#usize).val * (128 + reasmV6Obj.data_max.val + reasmV6Obj.data_max.val / 8) + 128 +
          (reasmV6Slots.val[(0#usize).val]'(by decide)).total.val) = reasmUdpFrag1Pay ++ reasmUdpFrag2Pay :=
      reasmV6Mem_data
    rw [hdata]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> decide
  · intro code hcode
    have hdata : reasmV6Mem.val.slice ((0#usize).val * (128 + reasmV6Obj.data_max.val + reasmV6Obj.data_max.val / 8) + 128)
        ((0#usize).val * (128 + reasmV6Obj.data_max.val + reasmV6Obj.data_max.val / 8) + 128 +
          (reasmV6Slots.val[(0#usize).val]'(by decide)).total.val) = reasmUdpFrag1Pay ++ reasmUdpFrag2Pay :=
      reasmV6Mem_data
    rw [hdata]
    have hc : code = 0 ∨ code = 1 ∨ code = 2 ∨ code = 3 := by omega
    rcases hc with rfl | rfl | rfl | rfl <;>
      exact ⟨17, 40, ⟨⟨by decide, by decide, by decide⟩, ⟨by decide, by decide⟩, by decide⟩,
        by decide, by decide, by decide, by decide⟩

#rfc_acceptance IpLayerTop.reasm6_delivers_rfc
  (witness := by
    obtain ⟨s₀, hstart, hdm, hmod, hhold, hat, hss, hbs, hcnt, hblen, hvl,
      hgath, hv6, htot, hhd, htle, h40, hhead, hhdr, hfld, hfpos, hnxt, hpl, hecn, hnmix,
      hf1, hf0, hl1, hlm, hls, hsame, hnoov, hle, hleq, hcov, hwin, hbm, hdel⟩ := reasmV6_witness
    exact ⟨Unit, Slice Cidr4, Slice Cidr6, Slice routes.Route4, Slice routes.Route6,
      Slice reasm.Slot, Slice U8, Slice icmp.Message, Slice U8,
      testMem,
      testMem_slice_lawful, testMem_slice_lawful, testMem_slice_lawful, testMem_slice_lawful,
      testMem_slice_lawful, testMem_slice_lawful, testMem_slice_lawful, testMem_slice_lawful,
      hostCfg, hostLimits, hostArenas, hostAddrs4, hostAddrs6, emptyG4, emptyG6, s₀, hstart,
      { host := s₀.host, reasm := reasmV6Obj }, rfl, 0#u64, 0#usize, reasmV6Slots, reasmV6Mem,
      [reasmV6Frag1, reasmV6Frag2], reasmV6Frag1, reasmV6Frag2,
      hdm, hmod, hhold, hat, hss, hbs, hcnt, hblen, hvl, hgath, hv6, htot, hhd, htle, h40, hhead, hhdr,
      hfld, hfpos, hnxt, hpl, hecn, hnmix, hf1, hf0, hl1, hlm, hls, hsame, hnoov, hle, hleq, hcov,
      hwin, hbm, hdel, trivial⟩)
  (mutant v6.reassembled := fun _ s _ _ => ok (.Done, s))
  (refutes := fun claim => by
    obtain ⟨s₀, hstart, hdm, hmod, hhold, hat, hss, hbs, hcnt, hblen, hvl,
      hgath, hv6, htot, hhd, htle, h40, hhead, hhdr, hfld, hfpos, hnxt, hpl, hecn, hnmix,
      hf1, hf0, hl1, hlm, hls, hsame, hnoov, hle, hleq, hcov, hwin, hbm, hdel⟩ := reasmV6_witness
    let s : Ip Unit (Slice Cidr4) (Slice Cidr6) (Slice routes.Route4) (Slice routes.Route6)
        (Slice reasm.Slot) (Slice U8) (Slice icmp.Message) (Slice U8) := { host := s₀.host, reasm := reasmV6Obj }
    obtain ⟨s', _, _, hrun, _, _⟩ :=
      claim testMem
        testMem_slice_lawful testMem_slice_lawful testMem_slice_lawful testMem_slice_lawful
        testMem_slice_lawful testMem_slice_lawful testMem_slice_lawful testMem_slice_lawful
        hostCfg hostLimits hostArenas hostAddrs4 hostAddrs6 emptyG4 emptyG6 s₀ hstart
        s rfl 0#u64 0#usize reasmV6Slots reasmV6Mem
        [reasmV6Frag1, reasmV6Frag2] reasmV6Frag1 reasmV6Frag2
        hdm hmod hhold hat hss hbs hcnt hblen hvl hgath hv6 htot hhd htle h40 hhead hhdr hfld hfpos hnxt hpl hecn hnmix
        hf1 hf0 hl1 hlm hls hsame hnoov hle hleq hcov hwin hbm hdel
    dsimp only at hrun; rw [Result.ok.injEq, Prod.mk.injEq] at hrun; cases hrun.1)
  (pin := 16012467874223725204)

#rfc_coverage (spec := IpProtoSpec, IpRoutingSpec)
  FictionetSpec.Ip.EcnReassembly => IpLayerReassemble.ecn_rfc
  FictionetSpec.Ip.Ipv4Fragmentation => IpLayerTxFrag.tx_frag_rfc
  FictionetSpec.Ip.Ipv4Reassembly => IpLayerTop.reasm4_delivers_rfc
  FictionetSpec.Ip.Ipv4FragmentsComplete => not covered
  FictionetSpec.Ip.Ipv4ReassemblyContract => not covered
  FictionetSpec.Ip.Ipv4TimedReassemblyContract => not covered
  FictionetSpec.Ip.Ipv4ReassemblyTimeoutReport => not covered
  FictionetSpec.Ip.Ipv6Reassembly => IpLayerTop.reasm6_delivers_rfc
  FictionetSpec.Ip.Ipv6Overlap => not covered
  FictionetSpec.Ip.Ipv6ReassemblyContract => not covered
  FictionetSpec.Ip.Ipv6ReassemblyReport => not covered
  -- Covered inside `FictionetSpec.Ip.Host.Whole.whole` by `IpLayerTop.ip_meets_rfc`:
  FictionetSpec.Ip.Icmp6RateLimited => not covered
  FictionetSpec.Ip.Icmp6ErrorForbidden => not covered
  FictionetSpec.Ip.Ipv6HasError => not covered
  FictionetSpec.Ip.Icmp6ChecksumVerifies => not covered
  FictionetSpec.Ip.ChecksumVerifies => not covered
  FictionetSpec.Ip.Host.WellFormed4 => not covered
  FictionetSpec.Ip.Host.Clean4 => not covered
  FictionetSpec.Ip.Host.Whole4 => not covered
  FictionetSpec.Ip.Host.IcmpAccepted4 => not covered
  FictionetSpec.Ip.Host.Addressed6 => not covered
  FictionetSpec.Ip.Host.Accepted6 => not covered
  FictionetSpec.Ip.Host.FirstHop => not covered
  FictionetSpec.Ip.LongestPrefixRoute4 => IpLayerRoutes.lookup4_rfc
  FictionetSpec.Ip.LongestPrefixRoute6 => IpLayerRoutes.lookup6_rfc
  FictionetSpec.Ip.AnyIpAccepts4 => IpLayerRoutes.any_ip_ours4_rfc
  FictionetSpec.Ip.AnyIpAccepts6 => IpLayerRoutes.any_ip_ours6_rfc
  FictionetSpec.Ip.Rfc6724SourceSelect6 => IpLayerRoutes.select_source6_rfc
  FictionetSpec.Ip.SourceSelect4 => IpLayerRoutes.select_source4_rfc
  FictionetSpec.Ip.routeMatches4 => not covered
  FictionetSpec.Ip.routeMatches6 => not covered
  FictionetSpec.Ip.validUnicast4 => not covered
  FictionetSpec.Ip.validUnicast6 => not covered
  FictionetSpec.Ip.rfc6724CandidateValid6 => not covered
  FictionetSpec.Ip.Rfc6724Prefer6 => not covered
  FictionetSpec.Ip.ip4PrefixMatches => not covered
  -- Moved here from the codec's list (`protocols/ip/verification/Acceptance.lean`) on 2026-11-24, when
  -- the IP spec was split: host, router and layer rules of `IpProtoSpec`, which relate octets to a
  -- node's state, configuration, clock or choices. A trailing note, where there is one, names the step
  -- of `FictionetSpec.Ip.Host.Whole.whole` through which `IpLayerTop.ip_meets_rfc` reaches the rule;
  -- the rows without one have not been traced to a step of the layer's top theorem yet.
  FictionetSpec.Ip.EchoReplyFor => not covered
  FictionetSpec.Ip.Icmp4AllowedAction => not covered
  FictionetSpec.Ip.Icmp4ErrorFor => not covered
  FictionetSpec.Ip.Icmp4ErrorForbidden => not covered
  FictionetSpec.Ip.Icmp4ErrorResponse => not covered
  FictionetSpec.Ip.Icmp4ErrorSuppressed => not covered
  FictionetSpec.Ip.Icmp4Quote => not covered
  FictionetSpec.Ip.Icmp6AllowedAction => not covered
  FictionetSpec.Ip.Icmp6EchoReplyFor => not covered
  FictionetSpec.Ip.Icmp6ErrorFor => not covered
  FictionetSpec.Ip.Icmp6ErrorResponse => not covered
  FictionetSpec.Ip.Icmp6ForwardReport => not covered
  FictionetSpec.Ip.Icmp6MessageAction => not covered
  FictionetSpec.Ip.Icmp6NotForCongestion => not covered
  FictionetSpec.Ip.Icmp6Quote => not covered
  FictionetSpec.Ip.Icmp6RejectionReport => not covered
  FictionetSpec.Ip.Icmp6ReportFor => not covered
  FictionetSpec.Ip.Icmp6SourceAddress => not covered
  FictionetSpec.Ip.Ipv4DeadlineTrace => not covered
  FictionetSpec.Ip.Ipv4DestinationOptions => not covered
  FictionetSpec.Ip.Ipv4DestinedForHost => not covered -- Layer rule, proved by IpLayerTop.ip_meets_rfc (layers/ip/verification/IpLayerTop.lean) through Host.Whole.whole's recv4 -> Recv4 -> Accepted4 -> Addressed4, with the bridge FictionetSpec.Ip.Host.addressed4_iff (rfc/ip/IpHostRules.lean). RFC 1122 3.2.1.3: "A host MUST silently discard an incoming datagram that is not destined for the host."
  FictionetSpec.Ip.Ipv4DfDiscardReport => not covered
  FictionetSpec.Ip.Ipv4ForwardedOptions => not covered
  FictionetSpec.Ip.Ipv4HostAccepts => not covered
  FictionetSpec.Ip.Ipv4HostDelivery => not covered
  FictionetSpec.Ip.Ipv4HostMaySend => not covered -- Layer rule, proved by IpLayerTop.ip_meets_rfc (layers/ip/verification/IpLayerTop.lean) through Host.Whole.whole's send4 -> Ipv4Send -> Ipv4Sendable -> Ipv4Built, on the ipSendOk request domain; the layer never sends to a link-layer broadcast, so the 3.3.6 clause does not bind. RFC 1122 3.2.1.7: "A host MUST NOT send a datagram with a Time-to-Live (TTL) value of zero"; 3.2.1.3: "the IP source address MUST be one of its own IP addresses (but not a broadcast or multicast address)".
  FictionetSpec.Ip.Ipv4IdentificationUnique => not covered -- Layer rule, proved by IpLayerTop.ip_meets_rfc (layers/ip/verification/IpLayerTop.lean): Host.Whole.whole's send4 and out steps require Ipv4IdentificationUnique cfg.mdl. RFC 6864 4.3: "Sources emitting non-atomic datagrams MUST NOT repeat IPv4 ID values within one MDL for a given source address/destination address/protocol tuple."
  FictionetSpec.Ip.Ipv4IncompleteRouteAllowed => not covered
  FictionetSpec.Ip.Ipv4MustNotFragment => not covered
  FictionetSpec.Ip.Ipv4OriginatedOptions => not covered
  FictionetSpec.Ip.Ipv4ReassemblyTimeoutRecommended => not covered
  FictionetSpec.Ip.Ipv4RouterAlertAction => not covered
  FictionetSpec.Ip.Ipv4SourceInvalid => not covered
  FictionetSpec.Ip.Ipv4TtlExpires => not covered
  FictionetSpec.Ip.Ipv4TtlForward => not covered
  FictionetSpec.Ip.Ipv4WholeProcessing => not covered
  FictionetSpec.Ip.Ipv4WithinTimeout => not covered
  FictionetSpec.Ip.Ipv6AtomicProcessing => not covered
  FictionetSpec.Ip.Ipv6DestinedForNode => not covered -- Layer rule, proved by IpLayerTop.ip_meets_rfc (layers/ip/verification/IpLayerTop.lean) through Host.Whole.whole's Accepted6 -> Addressed6, with the bridge FictionetSpec.Ip.Host.addressed6_iff (rfc/ip/IpHostRules.lean, under cfg.Valid). RFC 4291 2.5.3: "A packet received on an interface with a destination address of loopback must be dropped"; 2.8: "A host is required to recognize the following addresses as identifying itself".
  FictionetSpec.Ip.Ipv6Forward => not covered
  FictionetSpec.Ip.Ipv6Fragmentation => not covered
  FictionetSpec.Ip.Ipv6FragmenterContract => not covered
  FictionetSpec.Ip.Ipv6HostDelivery => not covered -- Layer rule, proved by IpLayerTop.ip_meets_rfc (layers/ip/verification/IpLayerTop.lean) through Host.Whole.whole's Recv6 -> Accepted6 -> Addressed6, with the bridges FictionetSpec.Ip.Host.addressed6_iff and hostDelivery6 (rfc/ip/IpHostRules.lean). RFC 8200 4: extension headers "are not processed by any node along a packet's delivery path, until the packet reaches the node ... identified in the Destination Address field".
  FictionetSpec.Ip.Ipv6IdentificationUnique => not covered -- Layer rule, required by Host.Whole.whole's send6 and Answer6 steps, which IpLayerTop.ip_meets_rfc (layers/ip/verification/IpLayerTop.lean) refines; the layer never fragments on send or sets an Identification on a reply, so the proof takes the single-frame branch and never discharges the uniqueness conjunct. RFC 8200 4.5: "The Identification must be different than that of any other fragmented packet sent recently with the same Source Address and Destination Address."
  FictionetSpec.Ip.Ipv6MustNotForward => not covered
  FictionetSpec.Ip.Ipv6NodeMaySend => not covered
  FictionetSpec.Ip.Ipv6PacketPaddingPreferred => not covered
  FictionetSpec.Ip.Ipv6PaddingPreferred => not covered
  FictionetSpec.Ip.Ipv6PointToPointLoop => not covered
  FictionetSpec.Ip.Ipv6RecommendedOrder => not covered
  FictionetSpec.Ip.Ipv6ResponseRouting => not covered
  FictionetSpec.Ip.Ipv6RouterAlertAction => not covered
  FictionetSpec.Ip.Ipv6SourceInvalid => not covered
  FictionetSpec.Ip.Ipv6Split => not covered
  FictionetSpec.Ip.Ipv6UdpDefaultChecksum => not covered
  FictionetSpec.Ip.Ipv6UdpDefaultSendChecksum => not covered
  FictionetSpec.Ip.Ipv6UdpReceiveChecksum => not covered
  FictionetSpec.Ip.Ipv6UdpSendChecksum => not covered
  FictionetSpec.Ip.Ipv6UdpZeroChecksumTo => not covered
  FictionetSpec.Ip.Ipv6UpperPayloadFits => not covered
  FictionetSpec.Ip.JumboTcpMssReceived => not covered
  FictionetSpec.Ip.JumboTcpMssSent => not covered
  FictionetSpec.Ip.JumboTcpUrgentSend => not covered
  FictionetSpec.Ip.OriginatedRecordRoute => not covered
  FictionetSpec.Ip.OriginatedSourceRoute => not covered
  FictionetSpec.Ip.OriginatedTimestamp => not covered
  FictionetSpec.Ip.RecordRouteStep => not covered
  FictionetSpec.Ip.ReturnRouteRule => not covered
  FictionetSpec.Ip.ReturnSourceRoute => not covered
  FictionetSpec.Ip.SourceRouteStep => not covered
  FictionetSpec.Ip.StandardTime => not covered
  FictionetSpec.Ip.StandardTimestamp => not covered
  FictionetSpec.Ip.StrictNextHopReachable => not covered
  FictionetSpec.Ip.TimestampReplyFor => not covered
  FictionetSpec.Ip.TimestampStamped => not covered
  FictionetSpec.Ip.TimestampStep => not covered
  FictionetSpec.Ip.TimestampValue => not covered
  FictionetSpec.Ip.TunnelIngress => not covered
  FictionetSpec.Ip.v4ReplyTargetForbidden => not covered
  FictionetSpec.Ip.Icmp4ErrorContext.arrivalNetwork => not covered
  FictionetSpec.Ip.Icmp4ErrorContext.requiredOptionAbsent => not covered
  FictionetSpec.Ip.Icmp4ErrorContext.srcIsBroadcast => not covered
  FictionetSpec.Ip.Ipv4Error.AllowedReport => not covered
  FictionetSpec.Ip.Ipv4HostConfig.directedBroadcast => not covered
  FictionetSpec.Ip.Ipv4HostConfig.memberOf => not covered
  FictionetSpec.Ip.Ipv4HostConfig.ownAddress => not covered -- Layer configuration, used through Ipv4DestinedForHost: proved by IpLayerTop.ip_meets_rfc (layers/ip/verification/IpLayerTop.lean), where hostAddresses sets ownAddress to the configured local4 addresses, with the bridge addressed4_iff (rfc/ip/IpHostRules.lean). RFC 1122 3.2.1.3: "An incoming datagram is destined for the host if the datagram's destination address field is: (1) (one of) the host's IP address(es)".
  FictionetSpec.Ip.Ipv6Error.AllowedReport => not covered
  FictionetSpec.Ip.Ipv6NodeAddresses.memberOf => not covered -- Layer configuration, used through Ipv6DestinedForNode: proved by IpLayerTop.ip_meets_rfc (layers/ip/verification/IpLayerTop.lean) via Addressed6 and addressed6_iff (rfc/ip/IpHostRules.lean), only for the fixed groups6 of ipHostOf (the all-nodes groups and each address's solicited-node group; the layer cannot join others). RFC 4291 2.8: a host recognizes as itself the "Multicast addresses of all other groups to which the node belongs".
  FictionetSpec.Ip.Ipv6NodeAddresses.ownAnycast => not covered
  FictionetSpec.Ip.Ipv6NodeAddresses.ownUnicast => not covered
  FictionetSpec.Ip.Ipv6NodeAddresses.ownUnicastOnIface => not covered -- Layer configuration, used by Ipv6DestinedForNode and Icmp6EchoReplyFor: reached in IpLayerTop.ip_meets_rfc (layers/ip/verification/IpLayerTop.lean) through Host.Whole.whole's Answer6 -> Icmp6AllowedAction; nodeAddresses sets it to all of own6, so the arrival-interface restriction is not represented. RFC 4443 4.2: the Echo Reply source "MUST be a unicast address belonging to the interface on which the Echo Request message was received".
  FictionetSpec.Ip.Ipv6NodeAddresses.unicastDst => not covered -- Layer rule, proved by IpLayerTop.ip_meets_rfc (layers/ip/verification/IpLayerTop.lean) through Host.Whole.whole's reject6 -> Reject6 -> Icmp6RejectionReport -> Icmp6ReportFor -> Icmp6ErrorResponse -> Icmp6SourceAddress. RFC 4443 2.2 (a): "If the message is a response to a message sent to one of the node's unicast addresses, the Source Address of the reply MUST be that same address."

end IpLayerAcceptance

/-! The shape of the top theorem (`#stack_shape`, checks B and C of
`crm/ideas/stack-acceptance-proposal-fable-20261123.md`): accepted. -/

/--
info: #stack_shape IpLayerTop.ip_meets_rfc: accepted
constructor: start, fictionet_layer_ip.Ip.build on [mem, config, limits, arenas, addrs4, addrs6, groups4, groups6] builds s₀
form: Machines.Calls.MeetsRfc
storage: hA4, Machines.Storage.SliceLawful
storage: hA6, Machines.Storage.SliceLawful
storage: hR4, Machines.Storage.SliceLawful
storage: hR6, Machines.Storage.SliceLawful
storage: hSl, Machines.Storage.SliceLawful
storage: hRe, Machines.Storage.SliceLawful
storage: hMs, Machines.Storage.SliceLawful
storage: hMb, Machines.Storage.SliceLawful
starts: IpLayerAcceptance.ip_starts_net_default
-/
#guard_msgs in
#stack_shape IpLayerTop.ip_meets_rfc (starts := IpLayerAcceptance.ip_starts_net_default)

/-! The report of checks C5, C6, C7 and of the readings' configuration (B3, E):
`#stack_shape_report` (`RfcAcceptance.lean`, "The shape report";
`crm/ideas/spec-hole-classes-sweep-20261124.md`). Report only: it prints its
findings and fails no build, so it has no `#guard_msgs`. -/
#stack_shape_report IpLayerTop.ip_meets_rfc
