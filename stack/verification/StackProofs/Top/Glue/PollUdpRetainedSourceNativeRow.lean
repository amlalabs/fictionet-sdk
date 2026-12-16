import StackProofs.Top.Glue.PollUdpConfiguredSync

/-! Per-row native retained-source readback for `Socket.check_source` and
`Queue.check_sources` without assuming `QueueSourcesCompatible` at the target.

Proves the exact equivalence between the native source-check cache
(`UdpEffect.holdsOf`, `UdpEffect.checkOf`) and `hostAddressesOf cNew` under
`CfgOk cNew`, defines the 5-way pointwise `RetainedSendStatus` and positional
`RetainedSendEntry` / `RetainedRowReceipt` receipts, and lifts per-row
`UdpQueue.SameBut` and `StrictRechecked` readback across `Socket.check_source`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section RetainedSourceRowReadback

variable {UM U P Rows Addr : Type}

private theorem toAddress_v4_inj' {x y : Std.Array U8 4#usize}
    (h : toAddress (.V4 x) = toAddress (.V4 y)) : x = y := by
  unfold toAddress at h; exact Std.Array.ext _ _ (octs_inj (Udp.Host.Address.v4.inj h))

private theorem toAddress_v6_inj' {x y : Std.Array U8 16#usize}
    (h : toAddress (.V6 x) = toAddress (.V6 y)) : x = y := by
  unfold toAddress at h; exact Std.Array.ext _ _ (octs_inj (Udp.Host.Address.v6.inj h))

private theorem addr_v4_ne_zero_of_zero_false {u : Std.Array U8 4#usize}
    (h : (toAddress (.V4 u)).zero = false) : core.num.U32.from_be_bytes u ≠ 0#u32 := by
  intro h0
  have hbytes : u = core.num.U32.to_be_bytes 0#u32 := by rw [← h0, to_from_u32]
  rw [hbytes] at h
  have h0b : (core.num.U32.to_be_bytes 0#u32).val = [0#u8, 0#u8, 0#u8, 0#u8] := by
    rw [CodecMeaning.u32_to_be_bytes]; decide
  have hz : (toAddress (.V4 (core.num.U32.to_be_bytes 0#u32))).zero = true := by
    simp [toAddress, Udp.Host.Address.zero, Udp.Host.Address.octets, h0b]
  rw [hz] at h; cases h

private theorem addr_v6_ne_zero_of_zero_false {u : Std.Array U8 16#usize}
    (h : (toAddress (.V6 u)).zero = false) : core.num.U128.from_be_bytes u ≠ 0#u128 := by
  intro h0
  have hbytes : u = core.num.U128.to_be_bytes 0#u128 := by rw [← h0, to_from_u128]
  rw [hbytes] at h
  have h0b : (core.num.U128.to_be_bytes 0#u128).val = List.replicate 16 0#u8 := by
    rw [CodecMeaning.u128_to_be_bytes]; decide
  have hz : (toAddress (.V6 (core.num.U128.to_be_bytes 0#u128))).zero = true := by
    simp [toAddress, Udp.Host.Address.zero, Udp.Host.Address.octets, h0b]
  rw [hz] at h; cases h

/-- Exact equivalence between `UdpEffect.holdsOf` and `hostAddressesOf c` for
every nonzero local address under `CfgOk c`. -/
theorem holdsOf_iff_mem_hostAddressesOf {c : Cfg} (hOk : CfgOk c)
    {l : fictionet_core.addresses.Address} (hNonzero : (toAddress l).zero = false) :
    UdpEffect.holdsOf c.s4 c.s6 c.addrs l = true ↔ toAddress l ∈ hostAddressesOf c := by
  cases l with
  | V4 u =>
    have hne0 := addr_v4_ne_zero_of_zero_false hNonzero
    constructor
    · intro hh
      simp only [UdpEffect.holdsOf, hOk.no_any_ip, Bool.false_and, Bool.or_false,
        Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq,
        UdpEffect.any_heldTest4_iff] at hh
      simp only [hostAddressesOf, List.mem_append, List.mem_map, List.mem_filter, bne_iff_ne]
      rcases hh with ⟨⟨hS4, _⟩, hEq⟩ | ⟨hN, hIn⟩
      · left; left; left; rw [← hEq]; simp [hne0, to_from_u32]
      · left; right; exact ⟨core.num.U32.from_be_bytes u, ⟨hIn, hN⟩, by rw [to_from_u32]⟩
    · intro hm
      simp only [hostAddressesOf, List.mem_append, List.mem_map, List.mem_filter, bne_iff_ne] at hm
      simp only [UdpEffect.holdsOf, hOk.no_any_ip, Bool.false_and, Bool.or_false,
        Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq,
        UdpEffect.any_heldTest4_iff]
      rcases hm with ((h1 | h2) | ⟨x, ⟨hxIn, hxNe⟩, hxEq⟩) | ⟨x, _, hxEq⟩
      · by_cases h0 : c.s4 = 0#u32
        · simp [h0] at h1
        · simp only [h0, ↓reduceIte, List.mem_singleton] at h1
          have hng : UdpEffect.isGroup4 c.s4 = false := by
            have := hOk.s4_not_group h0; rw [UdpEffect.group4_eq] at this; exact Library.ok_inj this
          left; exact ⟨⟨h0, by simp [hng]⟩, by rw [toAddress_v4_inj' h1, from_to_u32]⟩
      · by_cases h0 : c.s6 = 0#u128 <;> simp [h0, toAddress] at h2
      · right; rw [toAddress_v4_inj' hxEq.symm, from_to_u32]; exact ⟨hxNe, hxIn⟩
      · simp [toAddress] at hxEq
  | V6 u =>
    have hne0 := addr_v6_ne_zero_of_zero_false hNonzero
    constructor
    · intro hh
      simp only [UdpEffect.holdsOf, hOk.no_any_ip, Bool.false_and, Bool.or_false,
        Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq,
        UdpEffect.any_heldTest6_iff] at hh
      simp only [hostAddressesOf, List.mem_append, List.mem_map, List.mem_filter, bne_iff_ne]
      rcases hh with ⟨⟨hS6, _⟩, hEq⟩ | ⟨hN, hIn⟩
      · left; left; right; rw [← hEq]; simp [hne0, to_from_u128]
      · right; exact ⟨core.num.U128.from_be_bytes u, ⟨hIn, hN⟩, by rw [to_from_u128]⟩
    · intro hm
      simp only [hostAddressesOf, List.mem_append, List.mem_map, List.mem_filter, bne_iff_ne] at hm
      simp only [UdpEffect.holdsOf, hOk.no_any_ip, Bool.false_and, Bool.or_false,
        Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq,
        UdpEffect.any_heldTest6_iff]
      rcases hm with ((h1 | h2) | ⟨x, _, hxEq⟩) | ⟨x, ⟨hxIn, hxNe⟩, hxEq⟩
      · by_cases h0 : c.s4 = 0#u32 <;> simp [h0, toAddress] at h1
      · by_cases h0 : c.s6 = 0#u128
        · simp [h0] at h2
        · simp only [h0, ↓reduceIte, List.mem_singleton] at h2
          have hng : UdpEffect.isGroup6 c.s6 = false := by
            have := hOk.s6_not_group h0; rw [UdpEffect.group6_eq] at this; exact Library.ok_inj this
          left; exact ⟨⟨h0, by simp [hng]⟩, by rw [toAddress_v6_inj' h2, from_to_u128]⟩
      · simp [toAddress] at hxEq
      · right; rw [toAddress_v6_inj' hxEq.symm, from_to_u128]; exact ⟨hxNe, hxIn⟩

/-- Exact equivalence between `UdpEffect.checkOf = .Held` and `hostAddressesOf c`
for every nonzero local address under `CfgOk c`. -/
theorem checkOf_held_iff_mem_hostAddressesOf {c : Cfg} (hOk : CfgOk c)
    {l : fictionet_core.addresses.Address} (hNonzero : (toAddress l).zero = false) :
    UdpEffect.checkOf c.s4 c.s6 c.addrs l = .Held ↔ toAddress l ∈ hostAddressesOf c := by
  have hCheck : UdpEffect.checkHeld c.s4 c.s6 c.addrs l = UdpEffect.holdsOf c.s4 c.s6 c.addrs l := by
    cases l with
    | V4 u => simp [UdpEffect.checkHeld, addr_v4_ne_zero_of_zero_false hNonzero]
    | V6 u => simp [UdpEffect.checkHeld, addr_v6_ne_zero_of_zero_false hNonzero]
  rw [← holdsOf_iff_mem_hostAddressesOf hOk hNonzero, ← hCheck]
  unfold UdpEffect.checkOf
  cases UdpEffect.checkHeld c.s4 c.s6 c.addrs l <;> simp

/-- Exact equivalence between `UdpEffect.checkOf = .Unchecked` and absence from
`hostAddressesOf c` for every nonzero local address under `CfgOk c`. -/
theorem checkOf_unchecked_iff_not_mem_hostAddressesOf {c : Cfg} (hOk : CfgOk c)
    {l : fictionet_core.addresses.Address} (hNonzero : (toAddress l).zero = false) :
    UdpEffect.checkOf c.s4 c.s6 c.addrs l = .Unchecked ↔ toAddress l ∉ hostAddressesOf c := by
  rw [← checkOf_held_iff_mem_hostAddressesOf hOk hNonzero]
  unfold UdpEffect.checkOf
  cases UdpEffect.checkHeld c.s4 c.s6 c.addrs l <;> simp

/-- A nonzero local address absent from `hostAddressesOf c` fails `source_ok`. -/
theorem source_ok_false_of_not_mem_hostAddressesOf {c : Cfg}
    {l r : fictionet_core.addresses.Address} (hNonzero : (toAddress l).zero = false)
    (hAbsent : toAddress l ∉ hostAddressesOf c) :
    source_ok l r c.s4 c.s6 = ok false := by
  cases l with
  | V4 u =>
    have hne0 := addr_v4_ne_zero_of_zero_false hNonzero
    have hneS4 : core.num.U32.from_be_bytes u ≠ c.s4 := by
      intro hEq; apply hAbsent
      have hS4ne : c.s4 ≠ 0#u32 := hEq ▸ hne0
      simp only [hostAddressesOf, List.mem_append, hS4ne, ↓reduceIte, List.mem_singleton]
      left; left; left; rw [← hEq, to_from_u32]
    cases r with
    | V4 _ => unfold source_ok; simp [lift, hne0, hneS4, UdpEffect.group4_eq]
    | V6 _ => unfold source_ok; rfl
  | V6 u =>
    have hne0 := addr_v6_ne_zero_of_zero_false hNonzero
    have hneS6 : core.num.U128.from_be_bytes u ≠ c.s6 := by
      intro hEq; apply hAbsent
      have hS6ne : c.s6 ≠ 0#u128 := hEq ▸ hne0
      simp only [hostAddressesOf, List.mem_append, hS6ne, ↓reduceIte, List.mem_singleton]
      left; left; right; rw [← hEq, to_from_u128]
    cases r with
    | V4 _ => unfold source_ok; rfl
    | V6 _ => unfold source_ok; simp [lift, hne0, hneS6, UdpEffect.group6_eq]

/-- A source accepted by the ordinary send path is named and its native
enqueue marks it as held. -/
theorem accepted_named_source_check {c : Cfg} {loc dst : fictionet_core.addresses.Address}
    {A : Udp.IpAddrs} (hCfg : CfgOk c) (hSource : SourceFacts c loc dst A) :
    namedSource loc = true ∧ UdpEffect.checkOf c.s4 c.s6 c.addrs loc = .Held := by
  refine ⟨?_, (checkOf_held_iff_mem_hostAddressesOf hCfg hSource.not_zero).mpr hSource.host⟩
  have hHost := hSource.host
  have hGroup := hSource.not_group
  obtain ⟨g, hRun, hg⟩ := group_spec loc
  rw [hGroup] at hg
  subst g
  cases loc with
  | V4 a =>
    have hn : core.num.U32.from_be_bytes a ≠ 0#u32 := by
      rcases (mem_hostAddressesOf_v4 c a).mp hHost with ⟨hn, hEq⟩ | ⟨hn, _⟩
      · rw [hEq]
        exact hn
      · exact hn
    simp only [lift, bind_ok, UdpEffect.group4_eq, Result.ok.injEq] at hRun
    simp [namedSource, hn, hRun]
  | V6 a =>
    have hn : core.num.U128.from_be_bytes a ≠ 0#u128 := by
      rcases (mem_hostAddressesOf_v6 c a).mp hHost with ⟨hn, hEq⟩ | ⟨hn, _⟩
      · rw [hEq]
        exact hn
      · exact hn
    simp only [lift, bind_ok, UdpEffect.group6_eq, Result.ok.injEq] at hRun
    simp [namedSource, hn, hRun]

/-- Pointwise current-source classification of a queued send entry `m'` after
`Udp.check_sources` against target configuration `cNew`, keeping both bootstrap
modes explicit and preserving historical addresses for implicit-source requests
whose address remains held under a different default. -/
inductive RetainedSendStatus (cOld cNew : Cfg) (m' : Meta) (ps : Udp.Host.PendingSend) : Prop where
  | bootstrapActive (o : Outbound)
      (hEntry : m'.entry = .Outbound o.srcPort .Unspecified o.tos o.ttl o.df)
      (hBoot : BootSource cNew m' ps.request .Unspecified)
      (hNotEnded : ps.taken.ended = false)
  | bootstrapRevoked (o : Outbound)
      (hEntry : m'.entry = .Outbound o.srcPort .Revoked o.tos o.ttl o.df)
      (hRev : RevokedSource cNew m' ps.request .Revoked)
      (hEnded : ps.taken.ended = true)
  | ordinaryHeldCurrent (o : Outbound)
      (hEntry : m'.entry = .Outbound o.srcPort .Held o.tos o.ttl o.df)
      (hNonzero : (toAddress m'.local).zero = false)
      (hFam : same_family m'.local m'.remote = ok true)
      (hMem : toAddress m'.local ∈ hostAddressesOf cNew)
      (hChecked : CheckedSource cNew m' .Held)
      (hSendSrc : Udp.Host.sendSource (sendFactsOf cNew [] [] ps.request) ps.request = some (toAddress m'.local))
      (hNotEnded : ps.taken.ended = false)
  | ordinaryHeldImplicitDrift (o : Outbound)
      (hEntry : m'.entry = .Outbound o.srcPort .Held o.tos o.ttl o.df)
      (hNonzero : (toAddress m'.local).zero = false)
      (hFam : same_family m'.local m'.remote = ok true)
      (hReqNone : ps.request.source = none)
      (hHistSrc : Udp.Host.sendSource (sendFactsOf cOld [] [] ps.request) ps.request = some (toAddress m'.local))
      (hMem : toAddress m'.local ∈ hostAddressesOf cNew)
      (hDrift : (sendFactsOf cNew [] [] ps.request).chosenSource ≠ some (toAddress m'.local))
      (hChecked : CheckedSource cNew m' .Held)
      (hResolved : resolved m'.local cNew.s4 cNew.s6 = ok m'.local)
      (hNotEnded : ps.taken.ended = false)
  | ordinaryLost (o : Outbound)
      (hEntry : m'.entry = .Outbound o.srcPort o.check o.tos o.ttl o.df)
      (hNonzero : (toAddress m'.local).zero = false)
      (hFam : same_family m'.local m'.remote = ok true)
      (hAbsent : toAddress m'.local ∉ hostAddressesOf cNew)
      (hCheck : UdpEffect.checkOf cNew.s4 cNew.s6 cNew.addrs m'.local = .Unchecked ∧
        (o.check = .Unchecked ∨ o.check = .Withdrawn))
      (hSourceOk : source_ok m'.local m'.remote cNew.s4 cNew.s6 = ok false)
      (hNotEnded : ps.taken.ended = false)

/-- Positional TX entry readback across `Udp.check_sources`, pairing the
pre-check `m` and post-check `m'` metadata with the unchanged payload buffer
`pay` and pending send `ps`. -/
structure RetainedSendEntry (cOld cNew : Cfg) (pay : List U8) (m m' : Meta)
    (ps : Udp.Host.PendingSend) : Prop where
  sameBut : UdpQueue.SameBut cNew.s4 cNew.s6 cNew.addrs m m'
  strict : StrictRechecked cNew.s4 cNew.s6 cNew.addrs m m'
  histSend : SendOf cOld pay m ps.taken
  localEq : m'.local = m.local
  remoteEq : m'.remote = m.remote
  portEq : m'.port = m.port
  offsetEq : m'.offset = m.offset
  lenEq : m'.len = m.len
  outbound : ∃ o : Outbound,
    m'.entry = .Outbound o.srcPort o.check o.tos o.ttl o.df ∧
    o.srcPort.val = ps.request.srcPort ∧
    o.tos.val = Udp.Host.sendTos ps.request.tos ∧
    o.ttl.map (fun t => (⟨t.bv⟩ : UInt8)) = ps.request.ttl ∧
    Udp.Host.udpDfMode o.df = ps.request.dfMode
  destination : toAddress m'.remote = ps.request.destination
  dst_port : m'.port.val = ps.request.dstPort
  data : octs (octetsOf pay m') = ps.request.data
  no_options : ps.request.options = [] ∧ ps.request.receiverLimit = none
  reported : ps.reportedSource = some (toAddress m'.local)
  fits : m'.len.val + 8 ≤ Udp.maxLength
  ended : ps.taken.ended = revokedEntry m'
  status : RetainedSendStatus cOld cNew m' ps

/-- The exact refresh pass marks a previously accepted named source when its
address disappears, keeping the other fields of the same pending send. -/
theorem RetainedSendEntry.withdrawn {cOld cNew : Cfg} {pay : List U8} {m m' : Meta}
    {ps : Udp.Host.PendingSend} (h : RetainedSendEntry cOld cNew pay m m' ps)
    {o : Outbound} (hEntry : m.entry = .Outbound o.srcPort o.check o.tos o.ttl o.df)
    (hTag : o.check = .Held ∨ o.check = .Withdrawn)
    (hNamed : namedSource m.local = true)
    (hFamily : same_family m.local m.remote = ok true)
    (hAbsent : UdpEffect.checkOf cNew.s4 cNew.s6 cNew.addrs m'.local = .Unchecked) :
    m'.entry = .Outbound o.srcPort .Withdrawn o.tos o.ttl o.df := by
  rw [h.localEq] at hAbsent
  exact h.strict.withdrawn hEntry hTag hNamed hFamily hAbsent

/-- Per-row socket readback across `Socket.check_source` without assuming target
queue-source compatibility. -/
structure RetainedRowReceipt (mem : memory.Memory UM U P Rows Addr)
    (cOld cNew : Cfg) (q : Udp.Host.Run) (ups : List Up') (j : Usize)
    (sock sock' : Socket U P) (pending : List Udp.Host.PendingSend) : Prop where
  port : sock'.port = sock.port
  address : sock'.address = sock.address
  remote : sock'.remote = sock.remote
  rx : sock'.rx = sock.rx
  deferred : sock'.deferred = sock.deferred
  bootstrap : sock'.bootstrap = sock.bootstrap
  wait_v6 : sock'.wait_v6 = sock.wait_v6
  tx_payload : sock'.tx.payload = sock.tx.payload
  tx_start : sock'.tx.start = sock.tx.start
  tx_len : sock'.tx.len = sock.tx.len
  tx_tail : sock'.tx.tail = sock.tx.tail
  checkedCache :
    match sock.address with
    | none =>
        sock'.checked4 = UdpEffect.checkOf cNew.s4 cNew.s6 cNew.addrs (.V4 (Array.repeat 4#usize 0#u8)) ∧
        sock'.checked6 = UdpEffect.checkOf cNew.s4 cNew.s6 cNew.addrs (.V6 (Array.repeat 16#usize 0#u8))
    | some (.V4 o) =>
        sock'.checked4 = UdpEffect.checkOf cNew.s4 cNew.s6 cNew.addrs (.V4 o) ∧
        sock'.checked6 = .Unchecked
    | some (.V6 o) =>
        sock'.checked4 = .Unchecked ∧
        sock'.checked6 = UdpEffect.checkOf cNew.s4 cNew.s6 cNew.addrs (.V6 o)
  handle : handlePort ups j = if sock'.port = 0#u16 then nullPort else portOfSock sock'
  rxQueue : ∃ es met pay, RxQueue mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsRefSelf_PayloadSliceU8Inst cNew q.host.held sock' es met pay
  txReadback : ∃ es es' met met' pay,
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock.tx es met pay ∧
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock'.tx es' met' pay ∧
    cNew.cap ≤ pay.length ∧
    es.length = pending.length ∧
    es'.length = pending.length ∧
    List.Forall₂ (UdpQueue.SameBut cNew.s4 cNew.s6 cNew.addrs) es es' ∧
    List.Forall₂ (StrictRechecked cNew.s4 cNew.s6 cNew.addrs) es es' ∧
    ∀ k (hk1 : k < es.length) (hk2 : k < es'.length) (hkp : k < pending.length),
      RetainedSendEntry cOld cNew pay.val es[k] es'[k] pending[k]

private theorem checkedSource_of_hostAddr' {cNew : Cfg} (hOk : CfgOk cNew)
    {l r : fictionet_core.addresses.Address} (hFam : same_family l r = ok true)
    (hNonzero : (toAddress l).zero = false) (hMem : toAddress l ∈ hostAddressesOf cNew) :
    resolved l cNew.s4 cNew.s6 = ok l ∧
    UdpEffect.checkOf cNew.s4 cNew.s6 cNew.addrs l = .Held ∧
    (source_ok l r cNew.s4 cNew.s6 = ok true ∨ OtherAddr cNew.addrs l r) := by
  have hHeld : UdpEffect.checkOf cNew.s4 cNew.s6 cNew.addrs l = .Held :=
    (checkOf_held_iff_mem_hostAddressesOf hOk hNonzero).mpr hMem
  cases l with
  | V4 u =>
    have hne0 := addr_v4_ne_zero_of_zero_false hNonzero
    cases r with
    | V6 _ => simp [same_family] at hFam
    | V4 v =>
      refine ⟨by unfold resolved; simp [lift, hne0], hHeld, ?_⟩
      by_cases hEq : core.num.U32.from_be_bytes u = cNew.s4
      · have hS4ne : cNew.s4 ≠ 0#u32 := hEq ▸ hne0
        have hng : UdpEffect.isGroup4 cNew.s4 = false := by
          have := hOk.s4_not_group hS4ne; rw [UdpEffect.group4_eq] at this; exact Library.ok_inj this
        left; unfold source_ok; simp [lift, hS4ne, hEq, UdpEffect.group4_eq, hng]
      · right
        have hH := (holdsOf_iff_mem_hostAddressesOf hOk hNonzero).mpr hMem
        simp only [UdpEffect.holdsOf, hOk.no_any_ip, Bool.false_and, Bool.or_false,
          Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq,
          UdpEffect.any_heldTest4_iff] at hH
        rcases hH with ⟨_, hSame⟩ | hIn
        · exact absurd hSame hEq
        · exact hIn
  | V6 u =>
    have hne0 := addr_v6_ne_zero_of_zero_false hNonzero
    cases r with
    | V4 _ => simp [same_family] at hFam
    | V6 v =>
      refine ⟨by unfold resolved; simp [lift, hne0], hHeld, ?_⟩
      by_cases hEq : core.num.U128.from_be_bytes u = cNew.s6
      · have hS6ne : cNew.s6 ≠ 0#u128 := hEq ▸ hne0
        have hng : UdpEffect.isGroup6 cNew.s6 = false := by
          have := hOk.s6_not_group hS6ne; rw [UdpEffect.group6_eq] at this; exact Library.ok_inj this
        left; unfold source_ok; simp [lift, hS6ne, hEq, UdpEffect.group6_eq, hng]
      · right
        have hH := (holdsOf_iff_mem_hostAddressesOf hOk hNonzero).mpr hMem
        simp only [UdpEffect.holdsOf, hOk.no_any_ip, Bool.false_and, Bool.or_false,
          Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq,
          UdpEffect.any_heldTest6_iff] at hH
        rcases hH with ⟨_, hSame⟩ | hIn
        · exact absurd hSame hEq
        · exact hIn

/-- Build a complete `RetainedSendEntry` from `StrictRechecked` and historical
`SendOf cOld` without assuming `QueueSourcesCompatible` at `cNew`. -/
theorem retainedSendEntry_of_strictRechecked {cOld cNew : Cfg} {pay : List U8}
    {m m' : Meta} {ps : Udp.Host.PendingSend}
    (hOkOld : CfgOk cOld) (hOkNew : CfgOk cNew) (hBoot : cNew.boot = cOld.boot)
    (hRec : StrictRechecked cNew.s4 cNew.s6 cNew.addrs m m')
    (hSend : SendOf cOld pay m ps.taken) :
    RetainedSendEntry cOld cNew pay m m' ps := by
  have hSame := hRec.sameBut
  have hRec' := hRec
  unfold StrictRechecked UdpQueue.QueueRechecked at hRec'
  obtain ⟨hRest, hEnt⟩ := hRec'
  have hLoc : m'.local = m.local := by rw [hRest]
  have hRem : m'.remote = m.remote := by rw [hRest]
  have hPort : m'.port = m.port := by rw [hRest]
  have hOff : m'.offset = m.offset := by rw [hRest]
  have hLen : m'.len = m.len := by rw [hRest]
  have hOct : octetsOf pay m' = octetsOf pay m := by simp [octetsOf, hOff, hLen]
  obtain ⟨o, ho⟩ := hSend.outbound
  rw [ho.entry] at hEnt
  rcases ho.source with hcs | hbs | hrv
  · have hEnt' : ∃ sc', m'.entry = .Outbound o.srcPort sc' o.tos o.ttl o.df ∧
        (same_family m.local m.remote = ok true →
          recheckOf m.local o.check (UdpEffect.checkOf cNew.s4 cNew.s6 cNew.addrs m.local) = sc') := by
      cases hsc : o.check with
      | Unspecified => exact absurd hsc hcs.specified
      | Revoked => exact absurd hsc hcs.not_revoked
      | Unchecked | Held | Withdrawn => simpa [hsc] using hEnt
    obtain ⟨sc', hM'Ent, hChk⟩ := hEnt'
    have hsf : same_family m.local m.remote = ok true := by
      rcases hcs.held with h5 | ⟨hoth, -⟩
      · revert h5; unfold source_ok
        rcases m.local with x | x <;> rcases m.remote with y | y <;> simp [same_family]
      · exact (check_held_of_other cOld.s4 cOld.s6 cOld.addrs m.local m.remote hoth).2
    obtain ⟨_, hSF⟩ := src_facts hOkOld (hcs.held.imp id And.left) hcs.resolved
    have hNotZero : (toAddress m.local).zero = false := hSF.not_zero
    have hNotEnded : ps.taken.ended = false := by
      rw [hSend.ended]; exact (revokedEntry_false ho.entry hcs.not_revoked).symm
    have hScEq : sc' =
        recheckOf m.local o.check (UdpEffect.checkOf cNew.s4 cNew.s6 cNew.addrs m.local) :=
      (hChk hsf).symm
    have hScNeRev : sc' ≠ .Revoked := by
      rw [hScEq]
      exact recheckOf_not_revoked _ _ _ (check_not_revoked _ _ _ _)
    have hEnded' : ps.taken.ended = revokedEntry m' := by
      rw [hNotEnded]; exact revokedEntry_false hM'Ent hScNeRev
    have hStatus : RetainedSendStatus cOld cNew m' ps := by
      by_cases hMem : toAddress m.local ∈ hostAddressesOf cNew
      · obtain ⟨hResNew, hHeldNew, hSrcOrOth⟩ := checkedSource_of_hostAddr' hOkNew hsf hNotZero hMem
        have hScHeld : sc' = .Held := by rw [hScEq, hHeldNew, recheckOf_held]
        have hM'Held : m'.entry = .Outbound o.srcPort .Held o.tos o.ttl o.df := by rw [hM'Ent, hScHeld]
        have hChkNew : CheckedSource cNew m' .Held :=
          ⟨(by intro h; cases h), (by intro h; cases h), by rw [hLoc]; exact hResNew,
            by rw [hLoc, hRem]; exact hSrcOrOth.imp id (fun hoth => ⟨hoth, rfl⟩)⟩
        cases hReqSrc : ps.taken.req.source with
        | some reqA =>
          have hEqA : reqA = toAddress m.local := by
            have hs := hSend.source; simp [Udp.Host.sendSource, hReqSrc] at hs; exact hs
          have hSendSrcNew : Udp.Host.sendSource (sendFactsOf cNew [] [] ps.request) ps.request =
              some (toAddress m'.local) := by
            show Udp.Host.sendSource (sendFactsOf cNew [] [] ps.taken.req) ps.taken.req = _
            simp [Udp.Host.sendSource, hReqSrc, hEqA, hLoc]
          exact .ordinaryHeldCurrent { o with check := .Held } hM'Held
            (by rw [hLoc]; exact hNotZero) (by rw [hLoc, hRem]; exact hsf)
            (by rw [hLoc]; exact hMem) hChkNew hSendSrcNew hNotEnded
        | none =>
          by_cases hDef : (sendFactsOf cNew [] [] ps.request).chosenSource = some (toAddress m.local)
          · exact .ordinaryHeldCurrent { o with check := .Held } hM'Held
              (by rw [hLoc]; exact hNotZero) (by rw [hLoc, hRem]; exact hsf)
              (by rw [hLoc]; exact hMem) hChkNew
              (by
                show Udp.Host.sendSource (sendFactsOf cNew [] [] ps.taken.req) ps.taken.req = _
                simp [Udp.Host.sendSource, hReqSrc]; rw [hLoc]; exact hDef) hNotEnded
          · exact .ordinaryHeldImplicitDrift { o with check := .Held } hM'Held
              (by rw [hLoc]; exact hNotZero) (by rw [hLoc, hRem]; exact hsf)
              hReqSrc (by rw [hLoc]; exact hSend.source) (by rw [hLoc]; exact hMem)
              (by rw [hLoc]; exact hDef) hChkNew (by rw [hLoc]; exact hResNew) hNotEnded
      · have hUnchk : UdpEffect.checkOf cNew.s4 cNew.s6 cNew.addrs m.local = .Unchecked :=
          (checkOf_unchecked_iff_not_mem_hostAddressesOf hOkNew hNotZero).mpr hMem
        have hTag : sc' = .Unchecked ∨ sc' = .Withdrawn := by
          rw [hScEq, hUnchk]
          exact recheckOf_unchecked _ _
        exact .ordinaryLost { o with check := sc' } hM'Ent
          (by rw [hLoc]; exact hNotZero) (by rw [hLoc, hRem]; exact hsf)
          (by rw [hLoc]; exact hMem) ⟨by rw [hLoc]; exact hUnchk, hTag⟩
          (by rw [hLoc, hRem]; exact source_ok_false_of_not_mem_hostAddressesOf hNotZero hMem) hNotEnded
    exact ⟨hSame, hRec, hSend, hLoc, hRem, hPort, hOff, hLen,
      ⟨{ o with check := sc' }, hM'Ent, ho.src_port, ho.tos, ho.ttl, ho.df⟩,
      by rw [hRem]; exact hSend.destination, by rw [hPort]; exact hSend.dst_port,
      by rw [hOct]; exact hSend.data, hSend.no_options, by rw [hLoc]; exact hSend.reported,
      by rw [hLen]; exact hSend.fits, hEnded', hStatus⟩
  · have hmEq : m' = m := by
      have hme : m'.entry = m.entry := by simpa [hbs.unspecified, ho.entry] using hEnt
      rw [hRest, hme]
    subst hmEq
    have hNotEnded : ps.taken.ended = false := by
      rw [hSend.ended]; exact (revokedEntry_false ho.entry (by rw [hbs.unspecified]; intro h; cases h)).symm
    have hBootNew : BootSource cNew m' ps.request .Unspecified :=
      ⟨rfl, hBoot.trans hbs.acquiring, hbs.v4, hbs.zero, hbs.boot_send, hbs.asked⟩
    exact ⟨hSame, hRec, hSend, rfl, rfl, rfl, rfl, rfl,
      ⟨o, ho.entry, ho.src_port, ho.tos, ho.ttl, ho.df⟩,
      hSend.destination, hSend.dst_port, hSend.data, hSend.no_options, hSend.reported, hSend.fits,
      hSend.ended, .bootstrapActive o (hbs.unspecified ▸ ho.entry) hBootNew hNotEnded⟩
  · have hmEq : m' = m := by
      have hme : m'.entry = m.entry := by simpa [hrv.revoked, ho.entry] using hEnt
      rw [hRest, hme]
    subst hmEq
    have hEnded : ps.taken.ended = true := by
      rw [hSend.ended]; exact (revokedEntry_iff ho.entry).mpr hrv.revoked
    have hb := hrv.boot
    have hRevNew : RevokedSource cNew m' ps.request .Revoked :=
      ⟨rfl, ⟨hb.unspecified, hBoot.trans hb.acquiring, hb.v4, hb.zero, hb.boot_send, hb.asked⟩⟩
    exact ⟨hSame, hRec, hSend, rfl, rfl, rfl, rfl, rfl,
      ⟨o, ho.entry, ho.src_port, ho.tos, ho.ttl, ho.df⟩,
      hSend.destination, hSend.dst_port, hSend.data, hSend.no_options, hSend.reported, hSend.fits,
      hSend.ended, .bootstrapRevoked o (hrv.revoked ▸ ho.entry) hRevNew hEnded⟩

/-- Per-row `Socket.check_source` readback producing `RetainedRowReceipt`
(both `SameBut` and `StrictRechecked`, positional metadata/payload readback,
and pointwise `RetainedSendStatus`) without `QueueSourcesCompatible`. -/
theorem socket_check_source_retained_row {mem : memory.Memory UM U P Rows Addr}
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    {cOld cNew : Cfg} (hOkOld : CfgOk cOld) (hOkNew : CfgOk cNew)
    (hCap : cNew.cap = cOld.cap) (hBoot : cNew.boot = cOld.boot)
    {q : Udp.Host.Run} {ups : List Up'} {j : Usize}
    {sock : Socket U P} {pending : List Udp.Host.PendingSend}
    (hRow : Row mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      cOld q ups j sock (pending.map Udp.Host.PendingSend.taken))
    (ad : Addr) (reads : UdpEffect.ReadsAs mem.AddressListInst ad cNew.addrs) :
    ∃ sock', Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst
        mem.AddressListInst sock cNew.s4 cNew.s6 ad = ok sock' ∧
      RetainedRowReceipt mem cOld cNew q ups j sock sock' pending := by
  obtain ⟨es, met, pay, ht⟩ := hRow.tx
  obtain ⟨t', met', hCheck⟩ :=
    check_sources_loop_spec mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.AddressListInst hM cNew.s4 cNew.s6 ad cNew.addrs reads sock.tx.start sock.tx.len (Slice.len met)
      (by rw [slice_len_val]; exact ht.view.entries) (by rw [slice_len_val]; exact ht.view.room)
      (by rw [slice_len_val]; exact ht.view.start) (by rw [slice_len_val]; exact ht.view.fitsM)
      es ht.view.len.symm sock.tx.len.val 0#usize sock.tx.meta met (by simp) (by scalar_tac) ht.view.hmeta
      (by rw [slice_len_val]) (fun k hk _ => by rw [slice_len_val]; exact ht.view.slots k hk)
  have hloop := hCheck.call
  have hmt' := hCheck.metas
  have hml' := hCheck.length
  have hafter := hCheck.after
  have hex : ∀ k (hk : k < es.length), ∃ m', met'.val[(sock.tx.start.val + k) % met.length]? = some m' ∧
      StrictRechecked cNew.s4 cNew.s6 cNew.addrs es[k] m' := fun k hk => by
    have := hafter k hk (Nat.zero_le _); rwa [slice_len_val] at this
  choose gM hgSlot hgRec using hex
  let es' := List.ofFn (fun i : Fin es.length => gM i.val i.isLt)
  have hEsLen : es'.length = es.length := by simp [es']
  have hLenPend : es.length = pending.length := by
    have h1 := List.Forall₂.length_eq ht.sends; simp at h1; exact h1
  have hStrict : List.Forall₂ (StrictRechecked cNew.s4 cNew.s6 cNew.addrs) es es' := by
    rw [List.forall₂_iff_get]
    refine ⟨hEsLen.symm, fun k hk1 _ => ?_⟩
    simp only [List.get_eq_getElem, es', List.getElem_ofFn]; exact hgRec k hk1
  have hSameBut : List.Forall₂ (SameBut cNew.s4 cNew.s6 cNew.addrs) es es' :=
    hStrict.imp (fun _ _ h => UdpQueue.QueueRechecked.sameBut h)
  have hLayout : UdpRing.Layout pay.length sock.tx.tail.val (es'.map UdpQueue.run) := by
    have hRuns : es'.map UdpQueue.run = es.map UdpQueue.run := by
      apply List.ext_getElem (by simp [hEsLen])
      intro k hk1 _; simp only [List.getElem_map, es', List.getElem_ofFn]
      have ⟨hR, _⟩ := hgRec k (by simpa [hEsLen] using hk1); unfold UdpQueue.run; rw [hR]
    rw [hRuns]; exact ht.view.layout
  have hView' : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      { sock.tx with «meta» := t' } es' met' pay :=
    ⟨hmt', ht.view.hpay, hml' ▸ ht.view.entries, (by rw [hEsLen]; exact ht.view.len),
      hml' ▸ ht.view.room, hml' ▸ ht.view.start,
      (fun k hk => by rw [hml']; simp only [es', List.getElem_ofFn]; exact hgSlot k (hEsLen ▸ hk)),
      hLayout, ht.view.fitsP, hml' ▸ ht.view.fitsM⟩
  have hQCall : Queue.check_sources mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst
      mem.AddressListInst sock.tx cNew.s4 cNew.s6 ad = ok { sock.tx with «meta» := t' } := by
    unfold Queue.check_sources; simp only [ht.view.hmeta, bind_ok, hloop]
  have hPosEntry : ∀ k (hk1 : k < es.length) (hk2 : k < es'.length) (hkp : k < pending.length),
      RetainedSendEntry cOld cNew pay.val es[k] es'[k] pending[k] := by
    intro k hk1 hk2 hkp
    have hSendK : SendOf cOld pay.val es[k] pending[k].taken := by
      have hGet := (List.forall₂_iff_get.mp ht.sends).2 k hk1 (by simpa using hkp)
      simpa using hGet
    have hRecK : StrictRechecked cNew.s4 cNew.s6 cNew.addrs es[k] es'[k] := by
      simpa only [es', List.getElem_ofFn] using hgRec k hk1
    exact retainedSendEntry_of_strictRechecked hOkOld hOkNew hBoot hRecK hSendK
  obtain ⟨esR, metR, payR, hrq⟩ := hRow.rx
  have buildReceipt : ∀ (sOut : Socket U P),
      sOut.port = sock.port → sOut.address = sock.address → sOut.remote = sock.remote →
      sOut.rx = sock.rx → sOut.deferred = sock.deferred → sOut.bootstrap = sock.bootstrap →
      sOut.wait_v6 = sock.wait_v6 → sOut.tx = { sock.tx with «meta» := t' } →
      (match sock.address with
        | none =>
            sOut.checked4 = UdpEffect.checkOf cNew.s4 cNew.s6 cNew.addrs (.V4 (Array.repeat 4#usize 0#u8)) ∧
            sOut.checked6 = UdpEffect.checkOf cNew.s4 cNew.s6 cNew.addrs (.V6 (Array.repeat 16#usize 0#u8))
        | some (.V4 o) =>
            sOut.checked4 = UdpEffect.checkOf cNew.s4 cNew.s6 cNew.addrs (.V4 o) ∧
            sOut.checked6 = .Unchecked
        | some (.V6 o) =>
            sOut.checked4 = .Unchecked ∧
            sOut.checked6 = UdpEffect.checkOf cNew.s4 cNew.s6 cNew.addrs (.V6 o)) →
      RetainedRowReceipt mem cOld cNew q ups j sock sOut pending := by
    intro sOut hp ha hr hrx hd hb hw htxEq hCache
    have hpo : portOfSock sOut = portOfSock sock := by simp [portOfSock, hp, ha, hr]
    have hent : heldOfEntry sOut payR.val = heldOfEntry sock payR.val := by
      funext m; simp [heldOfEntry, hpo, hp]
    refine ⟨hp, ha, hr, hrx, hd, hb, hw, by rw [htxEq], by rw [htxEq], by rw [htxEq], by rw [htxEq],
      hCache, by rw [hRow.handle, hp, hpo],
      ⟨esR, metR, payR, ⟨by rw [hrx]; exact hrq.view, hCap ▸ hrq.cap, hrq.datagrams,
        fun e => hrq.unbound (by rw [← hp]; exact e),
        fun e => by rw [hent, hpo]; exact hrq.held (by rw [← hp]; exact e)⟩⟩,
      ⟨es, es', met, met', pay, ht.view, by rw [htxEq]; exact hView', hCap ▸ ht.cap,
        hLenPend, hEsLen.trans hLenPend, hSameBut, hStrict, hPosEntry⟩⟩
  rcases ha : sock.address with _ | a'
  · let sOut : Socket U P :=
      { sock with
        address := none,
        checked4 := UdpEffect.checkOf cNew.s4 cNew.s6 cNew.addrs (.V4 (Array.repeat 4#usize 0#u8)),
        checked6 := UdpEffect.checkOf cNew.s4 cNew.s6 cNew.addrs (.V6 (Array.repeat 16#usize 0#u8)),
        tx := { sock.tx with «meta» := t' } }
    exact ⟨sOut, (by unfold Socket.check_source; simp [ha, UdpEffect.check_eq reads, hQCall, sOut]),
      buildReceipt sOut rfl ha.symm rfl rfl rfl rfl rfl rfl (by simp [ha, sOut])⟩
  · rcases a' with o | o
    · let sOut : Socket U P :=
        { sock with
          checked4 := UdpEffect.checkOf cNew.s4 cNew.s6 cNew.addrs (.V4 o),
          checked6 := .Unchecked,
          tx := { sock.tx with «meta» := t' } }
      exact ⟨sOut, (by unfold Socket.check_source; simp [ha, UdpEffect.check_eq reads, hQCall, sOut]),
        buildReceipt sOut rfl rfl rfl rfl rfl rfl rfl rfl (by simp [ha, sOut])⟩
    · let sOut : Socket U P :=
        { sock with
          checked4 := .Unchecked,
          checked6 := UdpEffect.checkOf cNew.s4 cNew.s6 cNew.addrs (.V6 o),
          tx := { sock.tx with «meta» := t' } }
      exact ⟨sOut, (by unfold Socket.check_source; simp [ha, UdpEffect.check_eq reads, hQCall, sOut]),
        buildReceipt sOut rfl rfl rfl rfl rfl rfl rfl rfl (by simp [ha, sOut])⟩

end RetainedSourceRowReadback

#print axioms holdsOf_iff_mem_hostAddressesOf
#print axioms accepted_named_source_check
#print axioms RetainedSendEntry.withdrawn
#print axioms checkOf_held_iff_mem_hostAddressesOf
#print axioms checkOf_unchecked_iff_not_mem_hostAddressesOf
#print axioms source_ok_false_of_not_mem_hostAddressesOf
#print axioms retainedSendEntry_of_strictRechecked
#print axioms socket_check_source_retained_row

end StackGlue.Poll
