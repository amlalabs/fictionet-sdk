import UdpLayer.Lemmas.Bridge
import UdpLayer.Step.New

/-! # What `Udp::new` makes

When `Udp.new mem config host arenas = ok (some s)`, the returned layer and its
initial configuration `udpNewCfg` and RFC host facts `udpNewFacts` are fixed by
`config`, `host`, and `arenas`:

* `udp_new_made`: every field of the configuration (`addrs` reading as the arena
  addresses with `any_ip = false` and no group addresses, `s6`, `s4` matching
  both `source4_of` and the first nonzero IPv4 address when `host.source4 = 0`,
  `z4`, `z6`, `cap`, `slotCount`, `ephemeralKey`, `boot`), `CfgOk`,
  `LayerFactsOf`, and the constructed layer's fields.
* `udp_new_rows`: under `RowsLawful`, the constructed layer keeps the arena's
  row count and populated slot count.
* `udp_new_made_of_fields`: any configuration `c₀` and facts `facts₀` matching
  the constructed layer's fields and `udpNewFacts` equal `udpNewCfg` and satisfy
  `UdpNewMade`.
* `udp_new_slotCount_eq_count`: the populated slot count equals the row count
  if and only if every row below the count holds a socket. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpLayerSim

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- The address lists read from the arena passed to `Udp.new`. -/
def udpNewAddrs (arenas : memory.Arenas X M P R AD) : UdpEffect.AddressLists :=
  { v4 := Udp.Host.readOr (mem.AddressListInst.ipv4 arenas.addresses) (Slice.new U32)
    v6 := Udp.Host.readOr (mem.AddressListInst.ipv6 arenas.addresses) (Slice.new U128)
    any_ip := Udp.Host.readOr (mem.AddressListInst.any_ip arenas.addresses) false }

/-- The interface IPv4 source read by `Udp.new` from `host.source4` and the arena addresses. -/
def udpNewSource4 (host : memory.HostConfig) (arenas : memory.Arenas X M P R AD) : U32 :=
  Udp.Host.readOr (source4_of mem.AddressListInst host.source4 arenas.addresses) host.source4

/-- The configuration of a layer returned by `Udp.new`, matching `new_sim`,
`udp_meets_rfc_with_relation`, and the stack's retained-bundle constructor bridge. -/
noncomputable def udpNewCfg (config : memory.Config) (host : memory.HostConfig)
    (arenas : memory.Arenas X M P R AD) (s : Udp X M P R AD) : UdpLayerSim.Cfg :=
  { s4 := udpNewSource4 mem host arenas
    s6 := host.source6
    z4 := host.size4_max
    z6 := host.size6_max
    cap := config.payload_bytes.val
    ephemeralKey := host.ephemeral_key
    slotCount := Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst arenas.rows
    addrs := udpNewAddrs mem arenas
    boot := s.bootstrap.mode }

/-- The RFC host facts of a layer returned by `Udp.new`, matching `udp_meets_rfc` and
the stack's retained-bundle constructor bridge. -/
noncomputable def udpNewFacts (config : memory.Config) (host : memory.HostConfig)
    (arenas : memory.Arenas X M P R AD) : Udp.Host.Facts :=
  let v4 := Udp.Host.readOr ((fun a => a.val) <$> mem.AddressListInst.ipv4 arenas.addresses) []
  let v6 := Udp.Host.readOr ((fun a => a.val) <$> mem.AddressListInst.ipv6 arenas.addresses) []
  Udp.Host.udpLayerFacts (udpNewSource4 mem host arenas) host.source6 v4 v6
    host.size4_max host.size6_max config.payload_bytes host.ephemeral_key
    (Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst arenas.rows)
    ephemeral_draw

/-- Every configuration, address, field, and RFC-fact consequence of `Udp.new` succeeding. -/
structure UdpNewMade (config : memory.Config) (host : memory.HostConfig)
    (arenas : memory.Arenas X M P R AD) (s : Udp X M P R AD)
    (c : UdpLayerSim.Cfg) (facts : Udp.Host.Facts) : Prop where
  /-- The arena row count succeeds and is at least the configured socket count. -/
  places : ∃ n, mem.fictionet_corelayerRowsSelf_RowsSocketInst.count arenas.rows = ok n ∧
    config.sockets.val ≤ n.val
  /-- Each queue has at least one entry. -/
  entries : config.entries ≠ 0#usize
  /-- Each queue holds at least the RFC minimum receive buffer (1452 octets). -/
  minBuffer : Udp.Host.minReceiveBuffer false ≤ config.payload_bytes.val
  /-- The configuration's address lists are what the arena reads as. -/
  addrs : UdpEffect.ReadsAs mem.AddressListInst arenas.addresses c.addrs
  /-- `any_ip` is off at construction. -/
  anyIp : c.addrs.any_ip = false
  /-- No host address in the arena is a group address. -/
  noGroup : UdpEffect.anyGroupOf c.addrs = false
  /-- The IPv6 interface source is the configured one. -/
  s6 : c.s6 = host.source6
  /-- `source4_of` succeeds and returns `c.s4`. -/
  s4Run : source4_of mem.AddressListInst host.source4 arenas.addresses = ok c.s4
  /-- The IPv4 interface source is the configured one when nonzero, otherwise the first nonzero
  IPv4 address in the arena (matching `source4_of` because no arena address is a group address). -/
  s4 : c.s4 = (if host.source4 ≠ 0#u32 then host.source4
    else (c.addrs.v4.val.find? (· ≠ 0#u32)).getD 0#u32)
  /-- The first-hop IPv4 and IPv6 maximum send sizes are the configured ones. -/
  sizes : c.z4 = host.size4_max ∧ c.z6 = host.size6_max
  /-- The receive and send queue payload capacity is the configured one. -/
  cap : c.cap = config.payload_bytes.val
  /-- The slot count is the number of populated rows in the arena. -/
  slotCount : c.slotCount = Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst arenas.rows
  /-- Populated rows never exceed the arena's row count. -/
  slotCountLe : ∀ n, mem.fictionet_corelayerRowsSelf_RowsSocketInst.count arenas.rows = ok n →
    c.slotCount ≤ n.val
  /-- The ephemeral-port key is the configured one. -/
  ephemeralKey : c.ephemeralKey = host.ephemeral_key
  /-- The bootstrap capability is the memory's configured mode. -/
  boot : mem.BOOTSTRAP = ok c.boot
  /-- The configuration satisfies `CfgOk`. -/
  cfgOk : UdpLayerSim.CfgOk c
  /-- The RFC host facts agree with `c` on every field. -/
  layerFacts : LayerFactsOf c facts
  /-- The RFC host facts are `udpNewFacts` read from the constructor arguments. -/
  factsEq : facts = udpNewFacts mem config host arenas
  /-- The constructed layer keeps the arena's address storage. -/
  layerAddresses : s.addresses = arenas.addresses
  /-- The constructed layer's IPv4 source matches `c.s4`. -/
  layerSource4 : s.source4 = c.s4
  /-- The constructed layer's IPv6 source matches `host.source6`. -/
  layerSource6 : s.source6 = host.source6
  /-- The constructed layer's IPv4 maximum send size matches `host.size4_max`. -/
  layerSize4Max : s.size4_max = host.size4_max
  /-- The constructed layer's IPv6 maximum send size matches `host.size6_max`. -/
  layerSize6Max : s.size6_max = host.size6_max
  /-- The constructed layer's ephemeral key matches `host.ephemeral_key`. -/
  layerEphemeralKey : s.ephemeral_key = host.ephemeral_key
  /-- The constructed layer starts with zero ephemeral draws. -/
  layerEphemeralBinds : s.ephemeral_binds = 0#u64
  /-- The constructed layer's bootstrap mode matches `c.boot`. -/
  layerBootstrap : s.bootstrap.mode = c.boot
  /-- The constructed layer starts with no pending send error. -/
  layerSendError : s.send_error = none
  /-- The constructed layer starts with no recorded path size notice. -/
  layerTooBig : s.too_big = none

private theorem find_source4Test_eq_ne_zero (xs : List U32)
    (hNoGroup : ∀ x ∈ xs, UdpEffect.isGroup4 x = false) :
    xs.find? UdpEffect.source4Test = xs.find? (· ≠ 0#u32) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : UdpEffect.isGroup4 x = false := hNoGroup x List.mem_cons_self
    have hrest := ih (fun y hy => hNoGroup y (List.mem_cons_of_mem x hy))
    simp only [List.find?, UdpEffect.source4Test, hx]
    by_cases h0 : x = 0#u32
    · subst h0
      simp [hrest]
    · have hbne : (x != 0#u32) = true := bne_iff_ne.mpr h0
      simp [h0, hbne]

private theorem source4Of_eq_find_ne_zero (source4 : U32) (ad : UdpEffect.AddressLists)
    (hNoGroup : UdpEffect.anyGroupOf ad = false) :
    UdpEffect.source4Of source4 ad =
      (if source4 ≠ 0#u32 then source4 else (ad.v4.val.find? (· ≠ 0#u32)).getD 0#u32) := by
  have hv4 : ∀ x ∈ ad.v4.val, UdpEffect.isGroup4 x = false := by
    simp only [UdpEffect.anyGroupOf, Bool.or_eq_false_iff, List.any_eq_false] at hNoGroup
    intro x hx
    exact Bool.eq_false_iff.mpr (hNoGroup.1 x hx)
  unfold UdpEffect.source4Of
  by_cases h0 : source4 = 0#u32
  · subst h0
    simp [find_source4Test_eq_ne_zero ad.v4.val hv4]
  · simp [h0]

private theorem readsAs_det {AD : Type} {inst : memory.AddressList AD} {ad : AD}
    {a b : UdpEffect.AddressLists}
    (ha : UdpEffect.ReadsAs inst ad a) (hb : UdpEffect.ReadsAs inst ad b) : a = b := by
  obtain ⟨v4a, v6a, anya⟩ := a
  obtain ⟨v4b, v6b, anyb⟩ := b
  have h4 := Library.ok_inj (ha.ipv4.symm.trans hb.ipv4)
  have h6 := Library.ok_inj (ha.ipv6.symm.trans hb.ipv6)
  have ha' := Library.ok_inj (ha.any_ip.symm.trans hb.any_ip)
  subst h4; subst h6; subst ha'
  rfl

private theorem list_length_filter_eq_iff {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length = l.length ↔ ∀ x ∈ l, p x = true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases hpa : p a with
    | true =>
      simp only [List.filter_cons, hpa, ↓reduceIte, List.length_cons, Nat.succ.injEq,
        List.mem_cons, forall_eq_or_imp, true_and]
      exact ih
    | false =>
      simp only [List.filter_cons, hpa, Bool.false_eq_true, ↓reduceIte, List.length_cons,
        List.mem_cons, forall_eq_or_imp, Bool.false_eq_true, false_and, iff_false]
      have hle := List.length_filter_le p l
      omega

/-- Every configuration, address, field, and RFC-fact property of a layer constructed
by `Udp.new`. -/
theorem udp_new_made
    (config : memory.Config) (host : memory.HostConfig) (arenas : memory.Arenas X M P R AD)
    (s : Udp X M P R AD) (start : Udp.new mem config host arenas = ok (some s)) :
    UdpNewMade mem config host arenas s
      (udpNewCfg mem config host arenas s) (udpNewFacts mem config host arenas) := by
  obtain ⟨b, ad, n, takes, state⟩ := new_start mem start
  have had := takes.addresses
  have hAddrsEq : udpNewAddrs mem arenas = ad := by
    unfold udpNewAddrs
    rw [Udp.Host.readOr_ok _ had.ipv4, Udp.Host.readOr_ok _ had.ipv6,
      Udp.Host.readOr_ok _ had.any_ip]
  have hs4Run : source4_of mem.AddressListInst host.source4 arenas.addresses =
      ok (UdpEffect.source4Of host.source4 ad) :=
    UdpEffect.source4_of_eq had host.source4
  have hs4Eq : udpNewSource4 mem host arenas = UdpEffect.source4Of host.source4 ad := by
    unfold udpNewSource4
    exact Udp.Host.readOr_ok _ hs4Run
  have hBootEq : s.bootstrap.mode = b := by
    rw [state.fields]
  have hbgv := anyGroupOf_false ad takes.no_group
  have hi4a := (source4Of_spec host.source4 ad).1
  have hi4b := (source4Of_spec host.source4 ad).2
  set i4 := UdpEffect.source4Of host.source4 ad with hi4def
  have hi4ok : i4 ≠ 0#u32 → group4 i4 = ok false := by
    intro hne
    by_cases hh : host.source4 = 0#u32
    · exact (hi4b hh).1 hne
    · rw [hi4a hh]; exact takes.source4 hh
  have hv4 : i4 = 0#u32 → ∀ x ∈ ad.v4.val, x = 0#u32 := by
    intro h0 x hx
    have hh : host.source4 = 0#u32 := by
      by_contra hh; exact absurd (hi4a hh ▸ h0) hh
    rcases (hi4b hh).2 h0 x hx with h | h
    · exact h
    · rw [hbgv.1 x hx, Result.ok.injEq] at h; cases h
  have hCfgEq : udpNewCfg mem config host arenas s =
      { s4 := i4, s6 := host.source6, z4 := host.size4_max, z6 := host.size6_max,
        cap := config.payload_bytes.val, ephemeralKey := host.ephemeral_key,
        slotCount := Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst arenas.rows,
        addrs := ad, boot := b } := by
    unfold udpNewCfg
    rw [hs4Eq, hAddrsEq, hBootEq]
  have hCfgOk : UdpLayerSim.CfgOk (udpNewCfg mem config host arenas s) := by
    rw [hCfgEq]
    exact
      { min_receive_buffer := takes.payload
        s4_not_group := hi4ok
        s6_not_group := takes.source6
        addrs4 := fun x hx => ⟨hbgv.1 x hx, fun h0 => hv4 h0 x hx⟩
        addrs6_not_group := hbgv.2 }
  have hv4Read : Udp.Host.readOr ((fun a => a.val) <$> mem.AddressListInst.ipv4 arenas.addresses) [] =
      ad.v4.val := by
    rw [had.ipv4]
    exact Udp.Host.readOr_ok _ (by
      rw [show (ok ad.v4 : Result _) = pure ad.v4 from rfl, map_pure]; rfl)
  have hv6Read : Udp.Host.readOr ((fun a => a.val) <$> mem.AddressListInst.ipv6 arenas.addresses) [] =
      ad.v6.val := by
    rw [had.ipv6]
    exact Udp.Host.readOr_ok _ (by
      rw [show (ok ad.v6 : Result _) = pure ad.v6 from rfl, map_pure]; rfl)
  have hLayerFacts : LayerFactsOf (udpNewCfg mem config host arenas s)
      (udpNewFacts mem config host arenas) := by
    rw [hCfgEq]
    unfold udpNewFacts
    dsimp only
    rw [hs4Eq, hv4Read, hv6Read]
    exact udpLayerFacts_eq mem.fictionet_corelayerRowsSelf_RowsSocketInst config host arenas i4 ad b
      takes.any_ip
  have hSlotLe : ∀ m, mem.fictionet_corelayerRowsSelf_RowsSocketInst.count arenas.rows = ok m →
      (udpNewCfg mem config host arenas s).slotCount ≤ m.val := by
    intro m hm
    show Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst arenas.rows ≤ m.val
    rw [udpSlotCount_eq mem.fictionet_corelayerRowsSelf_RowsSocketInst arenas.rows m hm]
    calc ((List.range m.val).filter _).length ≤ (List.range m.val).length :=
          List.length_filter_le _ _
      _ = m.val := List.length_range
  refine
    { places := ⟨n, takes.count, takes.sockets⟩
      entries := takes.entries
      minBuffer := takes.payload
      addrs := by show UdpEffect.ReadsAs _ _ (udpNewAddrs mem arenas); rw [hAddrsEq]; exact had
      anyIp := by show (udpNewAddrs mem arenas).any_ip = false; rw [hAddrsEq]; exact takes.any_ip
      noGroup := by show UdpEffect.anyGroupOf (udpNewAddrs mem arenas) = false; rw [hAddrsEq]; exact takes.no_group
      s6 := rfl
      s4Run := by show source4_of _ _ _ = ok (udpNewSource4 mem host arenas); rw [hs4Eq]; exact hs4Run
      s4 := by
        rw [hCfgEq]
        exact source4Of_eq_find_ne_zero host.source4 ad takes.no_group
      sizes := ⟨rfl, rfl⟩
      cap := rfl
      slotCount := rfl
      slotCountLe := hSlotLe
      ephemeralKey := rfl
      boot := by show mem.BOOTSTRAP = ok s.bootstrap.mode; rw [hBootEq]; exact takes.mode
      cfgOk := hCfgOk
      layerFacts := hLayerFacts
      factsEq := rfl
      layerAddresses := by rw [state.fields]
      layerSource4 := by show s.source4 = udpNewSource4 mem host arenas; rw [state.fields, hs4Eq]
      layerSource6 := by rw [state.fields]
      layerSize4Max := by rw [state.fields]
      layerSize6Max := by rw [state.fields]
      layerEphemeralKey := by rw [state.fields]
      layerEphemeralBinds := by rw [state.fields]
      layerBootstrap := rfl
      layerSendError := by rw [state.fields]
      layerTooBig := by rw [state.fields] }

/-- Under `RowsLawful`, `Udp.new` preserves the arena's row count and populated slot count. -/
theorem udp_new_rows
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (config : memory.Config) (host : memory.HostConfig) (arenas : memory.Arenas X M P R AD)
    (s : Udp X M P R AD) {n : Usize}
    (start : Udp.new mem config host arenas = ok (some s))
    (hCount : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count arenas.rows = ok n) :
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n ∧
      Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst s.rows =
        Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst arenas.rows := by
  obtain ⟨hagree, hwrite, hpast, hnone⟩ := hRows
  have hRowsOk : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst :=
    { law := RowsLaw.of_chain _ ⟨hagree, hwrite⟩, past := hpast, none_back := hnone }
  obtain ⟨_, _, n', takes, state⟩ := new_start mem start
  obtain rfl := Library.ok_inj (hCount.symm.trans takes.count)
  have hr := state.rows hRowsOk
  exact ⟨hr.count, hr.slots⟩

/-- Any configuration `c₀` and facts `facts₀` matching the constructed layer's fields,
`udpNewFacts`, `LayerFactsOf`, and the arena's `udpSlotCount` equal `udpNewCfg` and satisfy
`UdpNewMade`. -/
theorem udp_new_made_of_fields
    (config : memory.Config) (host : memory.HostConfig) (arenas : memory.Arenas X M P R AD)
    (s : Udp X M P R AD) (c₀ : UdpLayerSim.Cfg) (facts₀ : Udp.Host.Facts)
    (start : Udp.new mem config host arenas = ok (some s))
    (hFacts : facts₀ = udpNewFacts mem config host arenas)
    (hLayerFacts : LayerFactsOf c₀ facts₀)
    (hSlots : c₀.slotCount = Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst arenas.rows)
    (hSource4 : s.source4 = c₀.s4)
    (hSource6 : s.source6 = c₀.s6)
    (hSize4 : s.size4_max = c₀.z4)
    (hSize6 : s.size6_max = c₀.z6)
    (hAddrs : UdpEffect.ReadsAs mem.AddressListInst s.addresses c₀.addrs)
    (hKey : s.ephemeral_key = c₀.ephemeralKey)
    (hBoot : s.bootstrap.mode = c₀.boot) :
    c₀ = udpNewCfg mem config host arenas s ∧ UdpNewMade mem config host arenas s c₀ facts₀ := by
  have made := udp_new_made mem config host arenas s start
  have hCap : c₀.cap = config.payload_bytes.val := by
    have hBuf := hLayerFacts.send_buffer
    rw [hFacts] at hBuf
    exact Option.some.inj hBuf.symm
  have hAddrsEq : c₀.addrs = (udpNewCfg mem config host arenas s).addrs := by
    rw [made.layerAddresses] at hAddrs
    exact readsAs_det hAddrs made.addrs
  have hCfgEq : c₀ = udpNewCfg mem config host arenas s := by
    cases c₀
    simp only [udpNewCfg] at hSlots hSource4 hSource6 hSize4 hSize6 hKey hBoot hCap hAddrsEq ⊢
    congr
    · exact hSource4.symm.trans made.layerSource4
    · exact hSource6.symm.trans made.layerSource6
    · exact hSize4.symm.trans made.layerSize4Max
    · exact hSize6.symm.trans made.layerSize6Max
    · exact hKey.symm.trans made.layerEphemeralKey
    · exact hBoot.symm.trans made.layerBootstrap
  subst hCfgEq
  subst hFacts
  exact ⟨rfl, made⟩

/-- The arena's populated slot count equals its row count `n.val` if and only if every row
below `n` holds a socket. -/
theorem udp_new_slotCount_eq_count {R' T : Type} (rowsI : fictionet_core.layer.Rows R' T)
    (rows : R') {n : Usize} (hCount : rowsI.count rows = ok n) :
    Udp.Host.udpSlotCount rowsI rows = n.val ↔
      ∀ i : Usize, i.val < n.val → ∃ sock, rowsI.row rows i = ok (some sock) := by
  rw [udpSlotCount_eq rowsI rows n hCount]
  have hIff := list_length_filter_eq_iff
    (fun i => @decide (∃ (hi : i < 2 ^ UScalarTy.Usize.numBits) (s : T),
      rowsI.row rows (UScalar.ofNatCore i hi) = ok (some s)) (Classical.propDecidable _))
    (List.range n.val)
  rw [List.length_range] at hIff
  rw [hIff]
  constructor
  · intro hAll i hi
    have hMem := hAll i.val (List.mem_range.mpr hi)
    simp only [decide_eq_true_eq] at hMem
    obtain ⟨hBound, sock, hRow⟩ := hMem
    have hEq : UScalar.ofNatCore i.val hBound = i := UScalar.eq_of_val_eq rfl
    rw [hEq] at hRow
    exact ⟨sock, hRow⟩
  · intro hAll i hi
    have hlt : i < n.val := List.mem_range.mp hi
    have hBound : i < 2 ^ UScalarTy.Usize.numBits := by
      have hn : n.val < 2 ^ UScalarTy.Usize.numBits := n.hBounds
      omega
    obtain ⟨sock, hRow⟩ := hAll (UScalar.ofNatCore i hBound) (by simpa using hlt)
    simp only [decide_eq_true_eq]
    exact ⟨hBound, sock, hRow⟩

#print axioms udp_new_made
#print axioms udp_new_rows
#print axioms udp_new_made_of_fields
#print axioms udp_new_slotCount_eq_count

end UdpLayerTop
