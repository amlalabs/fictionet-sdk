import IpLayerHost

/-! # The ICMP output ring (`icmp::Icmp`) and error rate limit (`icmp::Limit`)

Connects `icmp::Icmp` to `RfcFormIpHost`'s `State.owed : List StackBoundary.Frame`:
`Owes` states that the ring holds exactly the owed frames in order, each within
`q.size` octets (`q.size ≤ mtu`). Proves `front`, `pop_into`, `pop`, `slot`
(full and room), and `push`.

Connects `icmp::Limit` (`BURST = 10`, `PER_SECOND = 10`, `COST = 1000`) to
`rfc/ip`'s `Icmp6RateLimited 10 10`: `LimitInv` ties the token bucket to the
list `past : List Nat` of past ICMPv6 error emission timestamps (in
milliseconds), proving that whenever `Limit.take` returns `true`,
`Icmp6RateLimited 10 10 ((past ++ [now.val]).map (· / 1000))` holds (RFC 4443
section 2.4 (f)). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerQueue

/-! ## The ICMP output ring -/

/-- The frame stored in slot `k` of the ring, given message metadata `m` and
the flat byte arena `bs` with stride `size`. -/
def frameAt (m : icmp.Message) (bs : Slice U8) (size k : Nat) : StackBoundary.Frame :=
  ⟨addrOf m.hop, wire ((bs.val.drop (k * size)).take m.len.val), 0⟩

/-- The ring `q` owes exactly the frames `fs`, in FIFO order, in memory `mem`:
* `count > 0`, `start < count`, `len ≤ count`, `count * size ≤ Usize.max`,
  `size ≤ U32.max`;
* the metadata arena has length `≥ count` and the byte arena has length
  `≥ count * size`;
* each of the `len` active slots holds a message of length `≤ size` whose
  frame is `fs[i]`. -/
def Owes {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (fs : List StackBoundary.Frame) : Prop :=
  0 < q.count.val ∧ q.start.val < q.count.val ∧ q.len.val ≤ q.count.val ∧
  q.count.val * q.size.val ≤ Usize.max ∧ q.size.val ≤ U32.max ∧
  fs.length = q.len.val ∧
  ∃ (ms : Slice icmp.Message) (bs : Slice U8),
    mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref q.queue = ok ms ∧
    mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref q.bytes = ok bs ∧
    q.count.val ≤ ms.length ∧ q.count.val * q.size.val ≤ bs.length ∧
    ∀ (i : Nat) (hi : i < fs.length),
      ∃ m, ms.val[(q.start.val + i) % q.count.val]? = some m ∧
        m.len.val ≤ q.size.val ∧ fs[i] = frameAt m bs q.size.val ((q.start.val + i) % q.count.val)

theorem length_u32_ok (n : Usize) (h : n.val ≤ U32.max) :
    fictionet_interface_datagrams.length n = ok (UScalar.cast .U32 n) ∧
      (UScalar.cast .U32 n : U32).val = n.val := by
  have hcast : (UScalar.cast .U32 n : U32).val = n.val := by
    rw [UScalar.cast_val_eq]
    have hlt : n.val < 2 ^ UScalarTy.U32.numBits := by
      have : U32.max < 2 ^ UScalarTy.U32.numBits := by simp [U32.max, U32.numBits]
      omega
    exact Nat.mod_eq_of_lt hlt
  have hstep : fictionet_interface_datagrams.length n ⦃ r => r = UScalar.cast .U32 n ⦄ := by
    unfold fictionet_interface_datagrams.length
    simp only [lift, bind_ok]
    split_ifs with hgt
    · exfalso
      have hmax : (UScalar.cast UScalarTy.Usize core.num.U32.MAX : Usize).val = U32.max := by
        rw [UScalar.cast_val_eq]
        have h1 : core.num.U32.MAX.val = U32.max := by simp [U32.max, U32.numBits]; rfl
        rw [h1]
        exact Nat.mod_eq_of_lt (by scalar_tac)
      have hgt' : (UScalar.cast UScalarTy.Usize core.num.U32.MAX : Usize).val < n.val := by scalar_tac
      omega
    · rw [WP.spec_ok]
  obtain ⟨r, hr, rfl⟩ := ok_of_spec hstep
  exact ⟨hr, hcast⟩

/-- `Icmp.front` answers `none` when nothing is owed, else `some hd` matching
the head frame's length, next hop, `bytes`, TOS 0, and `least = 0`. -/
theorem front_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (fs : List StackBoundary.Frame)
    (h : Owes mem q fs) :
    ∃ o, icmp.Icmp.front mem q = ok o ∧
      (fs = [] → o = none) ∧
      ∀ f rest, fs = f :: rest →
        ∃ hd, o = some hd ∧ hd.len.val = f.bytes.length ∧ hd.len.val ≤ q.size.val ∧
          addrOf hd.requested.next_hop = f.nextHop ∧
          hd.requested.bytes.val = f.bytes.length ∧
          hd.requested.tos.val = f.tos ∧ hd.least.val = 0 := by
  obtain ⟨hc, hs, hl, _, hsz32, hlen, ms, bs, hms, hbs, hmsl, hbsl, hslot⟩ := h
  unfold icmp.Icmp.front
  by_cases hz : q.len = 0#usize
  · refine ⟨none, by simp [hz], fun _ => rfl, ?_⟩
    intro f rest hf
    have : q.len.val = 0 := by rw [hz]; rfl
    rw [hf] at hlen; simp at hlen; omega
  · have hpos : 0 < q.len.val := by
      have : q.len.val ≠ 0 := fun e => hz (UScalar.eq_of_val_eq (by rw [e]; rfl))
      omega
    have hidx : q.start.val < ms.length := by omega
    obtain ⟨m, hm, hmv⟩ := ok_of_spec (Slice.index_usize_spec ms q.start hidx)
    obtain ⟨m', hm', hml, hf0⟩ := hslot 0 (by omega)
    simp only [Nat.add_zero, Nat.mod_eq_of_lt hs,
      List.getElem?_eq_getElem (show q.start.val < ms.val.length by simpa [Slice.length] using hidx),
      Option.some.injEq] at hm'
    have hmm : m = m' := by rw [hmv, ← hm']
    subst hmm
    obtain ⟨hlu, hluv⟩ := length_u32_ok m.len (by omega)
    let hd0 : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32) :=
      { len := m.len,
        requested := { next_hop := m.hop, bytes := UScalar.cast .U32 m.len, tos := 0#u8 },
        least := 0#usize }
    have hfirst : icmp.Icmp.first mem q = ok hd0 := by
      unfold icmp.Icmp.first
      rw [hms]; simp only [bind_ok, hm, hlu, hd0]
    refine ⟨some hd0, by simp [hz, hfirst], ?_, ?_⟩
    · intro hnil; rw [hnil] at hlen; simp at hlen; omega
    · intro f rest hf
      subst hf
      simp only [List.getElem_cons_zero, Nat.add_zero, Nat.mod_eq_of_lt hs] at hf0
      have hblen : f.bytes.length = m.len.val := by
        rw [hf0]
        simp only [frameAt, wire_length, List.length_take, List.length_drop]
        have hmul : (q.start.val + 1) * q.size.val ≤ q.count.val * q.size.val :=
          Nat.mul_le_mul_right _ (by omega)
        have : q.start.val * q.size.val + q.size.val ≤ bs.val.length := by
          simp only [Slice.length] at hbsl
          rw [Nat.add_mul, Nat.one_mul] at hmul; omega
        omega
      refine ⟨hd0, rfl, hblen.symm, hml, ?_, by simp only [hd0]; rw [hluv, hblen], ?_, rfl⟩
      · rw [hf0]; rfl
      · rw [hf0]; rfl

/-- `Icmp.pop` drops the head frame from `Owes`. -/
theorem pop_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (f : StackBoundary.Frame) (rest : List StackBoundary.Frame)
    (h : Owes mem q (f :: rest)) :
    ∃ q', icmp.Icmp.pop mem q = ok q' ∧ Owes mem q' rest ∧
      q'.count = q.count ∧ q'.size = q.size := by
  obtain ⟨hc, hs, hl, hcs, hsz32, hlen, ms, bs, hms, hbs, hmsl, hbsl, hslot⟩ := h
  have hne : q.len ≠ 0#usize := by
    intro e; have : q.len.val = 0 := by rw [e]; rfl
    simp at hlen; omega
  have hstep : icmp.Icmp.pop mem q ⦃ q' =>
      Owes mem q' rest ∧ q'.count = q.count ∧ q'.size = q.size ⦄ := by
    unfold icmp.Icmp.pop
    simp only [hne, ↓reduceIte]
    step as ⟨s1, hs1⟩
    have hns_val : (if s1 < q.count then s1 else 0#usize).val = (q.start.val + 1) % q.count.val := by
      split_ifs with hlt
      · have : s1.val < q.count.val := by scalar_tac
        rw [hs1] at this ⊢; exact (Nat.mod_eq_of_lt this).symm
      · have hge : q.count.val ≤ q.start.val + 1 := by scalar_tac
        have heq : q.start.val + 1 = q.count.val := by omega
        rw [heq, Nat.mod_self]; rfl
    let nextStart : Usize := if s1 < q.count then s1 else 0#usize
    have hbranch : (if s1 < q.count then ok s1 else ok 0#usize) = ok nextStart := by
      dsimp only [nextStart]; split_ifs <;> rfl
    rw [hbranch]; simp only [bind_ok]
    step as ⟨l1, hl1⟩
    refine ⟨hc, ?_, by show l1.val ≤ q.count.val; omega, hcs, hsz32,
      by show rest.length = l1.val; simp only [List.length_cons] at hlen; omega,
      ms, bs, hms, hbs, hmsl, hbsl, ?_⟩
    · show nextStart.val < q.count.val
      rw [hns_val]; exact Nat.mod_lt _ hc
    · intro i hi
      have hi' : i + 1 < (f :: rest).length := by simpa using Nat.succ_lt_succ hi
      obtain ⟨m, hm, hml, hfi⟩ := hslot (i + 1) hi'
      have hmod : (nextStart.val + i) % q.count.val = (q.start.val + (i + 1)) % q.count.val := by
        rw [hns_val, Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 i]
      show ∃ m, ms.val[(nextStart.val + i) % q.count.val]? = some m ∧
        m.len.val ≤ q.size.val ∧ rest[i] = frameAt m bs q.size.val ((nextStart.val + i) % q.count.val)
      rw [hmod]
      exact ⟨m, hm, hml, by simpa using hfi⟩
  exact ok_of_spec hstep

/-- `Icmp.pop_into` copies the head frame's octets into `out` (when `out.length = f.bytes.length`)
and pops the ring. -/
theorem pop_into_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (f : StackBoundary.Frame) (rest : List StackBoundary.Frame)
    (out : Slice U8) (h : Owes mem q (f :: rest)) (hout : out.length = f.bytes.length) :
    ∃ q' out', icmp.Icmp.pop_into mem q out = ok (q', out') ∧
      out'.length = f.bytes.length ∧ wire out'.val = f.bytes ∧
      Owes mem q' rest ∧ q'.count = q.count ∧ q'.size = q.size := by
  obtain ⟨q', hpop, howes', hcnt, hsz⟩ := pop_spec mem q f rest h
  obtain ⟨hc, hs, hl, hcs, hsz32, hlen, ms, bs, hms, hbs, hmsl, hbsl, hslot⟩ := h
  have hne : q.len ≠ 0#usize := by
    intro e; have : q.len.val = 0 := by rw [e]; rfl
    simp at hlen; omega
  have hidx : q.start.val < ms.length := by omega
  obtain ⟨m, hm, hmv⟩ := ok_of_spec (Slice.index_usize_spec ms q.start hidx)
  obtain ⟨m', hm', hml, hf0⟩ := hslot 0 (by simp)
  simp only [Nat.add_zero, Nat.mod_eq_of_lt hs,
    List.getElem?_eq_getElem (show q.start.val < ms.val.length by simpa [Slice.length] using hidx),
    Option.some.injEq] at hm'
  have hmm : m = m' := by rw [hmv, ← hm']
  subst hmm
  simp only [List.getElem_cons_zero, Nat.add_zero, Nat.mod_eq_of_lt hs] at hf0
  have hmul_le : (q.start.val + 1) * q.size.val ≤ q.count.val * q.size.val :=
    Nat.mul_le_mul_right _ (by omega)
  have hfrom_bound : q.start.val * q.size.val + q.size.val ≤ bs.length := by
    rw [Nat.add_mul, Nat.one_mul] at hmul_le; omega
  have hblen : f.bytes.length = m.len.val := by
    rw [hf0]
    simp only [frameAt, wire_length, List.length_take, List.length_drop]
    simp only [Slice.length] at hfrom_bound; omega
  have hmul_max : q.start.val * q.size.val ≤ Usize.max := by
    have : q.start.val * q.size.val ≤ q.count.val * q.size.val := Nat.mul_le_mul_right _ (by omega)
    omega
  have hlen_eq : Slice.len out = m.len := UScalar.eq_of_val_eq (by
    show out.length = m.len.val; omega)
  have hstep : icmp.Icmp.pop_into mem q out ⦃ res =>
      res.1 = q' ∧ res.2.length = f.bytes.length ∧ wire res.2.val = f.bytes ⦄ := by
    unfold icmp.Icmp.pop_into
    simp only [hne, ↓reduceIte, hms, bind_ok, hm]
    step as ⟨fr, hfr⟩
    simp only [hlen_eq, ↓reduceIte, hbs, bind_ok]
    step as ⟨en, hen⟩
    have hle_fe : fr ≤ en := by show fr.val ≤ en.val; omega
    have hle_eb : en.val ≤ bs.length := by omega
    step with core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
      { start := fr, «end» := en } bs hle_fe hle_eb as ⟨sl, hslv, hsll⟩
    have hcopy : out.length = sl.length := by omega
    step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 out sl hcopy
      as ⟨out', hout'v⟩
    rw [hpop]; simp only [bind_ok, WP.spec_ok]
    refine ⟨trivial, by rw [hout'v]; omega, ?_⟩
    rw [hf0, frameAt, hout'v, hslv]
    have heq : bs.val.slice fr.val en.val = (bs.val.drop (q.start.val * q.size.val)).take m.len.val := by
      simp only [List.slice, hfr, hen, Nat.add_sub_cancel_left]
    rw [heq]
  obtain ⟨⟨r1, r2⟩, hok, rfl, hlen', hwire⟩ := ok_of_spec hstep
  exact ⟨r1, r2, hok, hlen', hwire, howes', hcnt, hsz⟩

/-- Read the octets of an occupied physical ring place. -/
theorem message_bytes_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (ms : Slice icmp.Message) (bs : Slice U8)
    (hms : mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref q.queue = ok ms)
    (hbs : mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref q.bytes = ok bs)
    (messageRoom : q.count.val ≤ ms.length) (byteRoom : q.count.val * q.size.val ≤ bs.length)
    (arenaBound : q.count.val * q.size.val ≤ Usize.max)
    (at_ : Usize) (active : at_.val < q.count.val) (m : icmp.Message)
    (metadata : ms.val[at_.val]? = some m) (size : m.len.val ≤ q.size.val) :
    ∃ sl, icmp.Icmp.message_bytes mem q at_ = ok sl ∧
      wire sl.val = (frameAt m bs q.size.val at_.val).bytes := by
  have index : at_.val < ms.val.length := by
    have : at_.val < ms.length := by omega
    simpa only [Slice.length] using this
  obtain ⟨actual, read, exactMeta⟩ := ok_of_spec (Slice.index_usize_spec ms at_ (by omega))
  have present : actual = m := by
    rw [List.getElem?_eq_getElem index, Option.some.injEq] at metadata
    exact exactMeta.trans metadata
  have readMessage : Slice.index_usize ms at_ = ok m := read.trans (congrArg ok present)
  have fullPlace : (at_.val + 1) * q.size.val ≤ q.count.val * q.size.val :=
    Nat.mul_le_mul_right _ (by omega)
  have byteEnd : at_.val * q.size.val + q.size.val ≤ bs.length := by
    rw [Nat.add_mul, Nat.one_mul] at fullPlace
    omega
  have startFits : at_.val * q.size.val ≤ Usize.max := by
    exact le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt active)) arenaBound
  have run : icmp.Icmp.message_bytes mem q at_ ⦃ sl =>
      wire sl.val = (frameAt m bs q.size.val at_.val).bytes ⦄ := by
    unfold icmp.Icmp.message_bytes
    simp only [hms, bind_ok, readMessage]
    step as ⟨first, firstValue⟩
    simp only [hbs, bind_ok]
    step as ⟨last, lastValue⟩
    have ordered : first ≤ last := by show first.val ≤ last.val; omega
    have endFits : last.val ≤ bs.length := by omega
    step with core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
      { start := first, «end» := last } bs ordered endFits as ⟨sl, output, _⟩
    rw [frameAt, output]
    simp only [List.slice, firstValue, lastValue, Nat.add_sub_cancel_left]
  exact ok_of_spec run

/-- `Icmp.first_bytes` reads the head frame's octets in place. -/
theorem first_bytes_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (f : StackBoundary.Frame) (rest : List StackBoundary.Frame)
    (h : Owes mem q (f :: rest)) :
    ∃ sl, icmp.Icmp.first_bytes mem q = ok sl ∧ wire sl.val = f.bytes := by
  obtain ⟨_, start, _, bound, _, _, ms, bs, hms, hbs, messages, bytes, slots⟩ := h
  obtain ⟨m, read, size, frame⟩ := slots 0 (by simp)
  simp only [List.getElem_cons_zero, Nat.add_zero, Nat.mod_eq_of_lt start] at read frame
  obtain ⟨sl, actual, payload⟩ :=
    message_bytes_spec mem q ms bs hms hbs messages bytes bound q.start start m read size
  exact ⟨sl, actual, payload.trans (congrArg StackBoundary.Frame.bytes frame).symm⟩

open IpLayerHost in
/-- IPv6 queue revalidation reads the saved datagram and selects its current
next hop. An IPv4 entry keeps its stored hop. -/
theorem revalidated_owed_hop_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (addresses : Slice Cidr6)
    (addressRead : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok addresses)
    (addressFits : host.v6_len.val ≤ addresses.length) (noStatic : host.routes6_len = 0#usize)
    (place : Usize) (old : fictionet_core.addresses.Address) (now : U64)
    (packet : Slice U8) (decoded : Option fictionet_proto_ip.ipv6.Fixed)
    (read : icmp.Icmp.message_bytes mem host.icmp place = ok packet)
    (parse : fictionet_proto_ip.ipv6.fixed packet = ok decoded) :
    Host.revalidated_owed_hop mem host place old now ⦃ chosen =>
      chosen = match old with
      | .V4 octets => some (.V4 octets)
      | .V6 _ => decoded.bind fun header =>
        if (header.source = 0#u128 ∧ header.destination = mld.ALL_MLDV2_ROUTERS) ∨
            ((addresses.val.take host.v6_len.val).any (fun c => decide (c.address = header.source))) = true
        then (hop6Of host.config.gateway6 (addresses.val.take host.v6_len.val) header.destination).map
          (fun hop => .V6 (core.num.U128.to_be_bytes hop))
        else none ⦄ := by
  unfold Host.revalidated_owed_hop
  cases old with
  | V4 octets => simp only [bind_ok, ↓reduceIte, WP.spec_ok]
  | V6 octets =>
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, read, parse]
    cases decoded with
    | none => simp only [Option.bind_none, WP.spec_ok]
    | some header =>
      simp only [Option.bind_some]
      by_cases unspecified : header.source = 0#u128 ∧ header.destination = mld.ALL_MLDV2_ROUTERS
      · rw [ite_eq_left (Or.inl unspecified)]
        have special : (if header.source = 0#u128
            then ok (header.destination = mld.ALL_MLDV2_ROUTERS) else ok false : Result Bool) = ok true := by
          simp [unspecified.1, unspecified.2]
        rw [special, bind_ok]
        simp only [↓reduceIte]
        exact next_hop6_at_spec mem host addresses addressRead addressFits noStatic header.destination now
      · have ordinary : (if header.source = 0#u128
          then ok (header.destination = mld.ALL_MLDV2_ROUTERS) else ok false : Result Bool) = ok false := by
          by_cases zero : header.source = 0#u128
          · have notMld : header.destination ≠ mld.ALL_MLDV2_ROUTERS :=
              fun destination => unspecified ⟨zero, destination⟩
            simp [zero, notMld]
          · simp [zero]
        rw [ordinary, bind_ok]
        simp only [Bool.false_eq_true, ↓reduceIte, unspecified, false_or]
        obtain ⟨held, heldRun, heldExact⟩ :=
          ok_of_spec (holds6_spec mem host addresses addressRead addressFits header.source)
        rw [heldRun, bind_ok, ← heldExact]
        cases held with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        | true =>
          simp only [↓reduceIte]
          exact next_hop6_at_spec mem host addresses addressRead addressFits noStatic header.destination now

#print axioms revalidated_owed_hop_spec

/-- Change only the next hop in the metadata of an occupied physical place. -/
theorem write_message_hop_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (laws : MemLaws mem)
    (queue : Ms) (arena : Slice icmp.Message)
    (arenaRead : mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref queue = ok arena)
    (place : Usize) (inBounds : place.val < arena.length)
    (message : icmp.Message) (read : arena.val[place.val]? = some message)
    (hop : fictionet_core.addresses.Address) :
    ∃ queue' arena',
      (do
        let (writable, writeArena) ← mem.coreconvertAsMutSelf_MessagesSliceMessageInst.as_mut queue
        let (stored, writePlace) ← Slice.index_mut_usize writable place
        ok (writeArena (writePlace { stored with hop := hop }))) = ok queue' ∧
      mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref queue' = ok arena' ∧
      arena'.length = arena.length ∧
      arena'.val = arena.val.set place.val { message with hop := hop } := by
  obtain ⟨writeArena, mutableArena, readBack⟩ := laws.mutM queue arena arenaRead
  obtain ⟨⟨stored, writePlace⟩, mutablePlace, storedAt, back⟩ :=
    ok_of_spec (Slice.index_mut_usize_spec arena place inBounds)
  have index : place.val < arena.val.length := by simpa only [Slice.length] using inBounds
  have selected : stored = message := by
    rw [List.getElem?_eq_getElem index, Option.some.injEq] at read
    exact storedAt.trans read
  let updated := writePlace { message with hop := hop }
  have slots : updated.val = arena.val.set place.val { message with hop := hop } := by
    simp only [updated, back, Slice.set_val_eq]
  have sameLength : updated.length = arena.length := by
    simp only [Slice.length, slots, List.length_set]
  refine ⟨writeArena updated, updated, ?_, readBack updated sameLength, sameLength, slots⟩
  simp only [mutableArena, mutablePlace, selected, bind_ok, uncurry_apply_pair, updated]

#print axioms write_message_hop_spec

/-- `Icmp.next` returns `q.count` when full, else `(q.start + q.len) % q.count`. -/
theorem next_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (_hc : 0 < q.count.val) (hs : q.start.val < q.count.val) (hl : q.len.val ≤ q.count.val)
    (hadd : q.count.val + q.count.val ≤ Usize.max) :
    ∃ r, icmp.Icmp.next mem q = ok r ∧
      (q.len.val = q.count.val → r = q.count) ∧
      (q.len.val < q.count.val → r.val = (q.start.val + q.len.val) % q.count.val ∧ r.val < q.count.val) := by
  have hstep : icmp.Icmp.next mem q ⦃ r =>
      (q.len.val = q.count.val → r = q.count) ∧
      (q.len.val < q.count.val → r.val = (q.start.val + q.len.val) % q.count.val ∧ r.val < q.count.val) ⦄ := by
    unfold icmp.Icmp.next
    by_cases hfull : q.len >= q.count
    · have heq : q.len.val = q.count.val := by scalar_tac
      simp only [hfull, ↓reduceIte, WP.spec_ok]
      exact ⟨fun _ => trivial, fun hlt => by omega⟩
    · have hlt : q.len.val < q.count.val := by scalar_tac
      simp only [hfull, ↓reduceIte]
      step as ⟨a, ha⟩
      by_cases hwrap : a >= q.count
      · simp only [hwrap, ↓reduceIte]
        step as ⟨b, hb⟩
        refine ⟨fun h => by omega, fun _ => ?_⟩
        have hge : q.count.val ≤ q.start.val + q.len.val := by scalar_tac
        have hlt2 : q.start.val + q.len.val < q.count.val + q.count.val := by omega
        have hmod : (q.start.val + q.len.val) % q.count.val = q.start.val + q.len.val - q.count.val := by
          have := Nat.mod_eq_sub_mod hge
          rw [this, Nat.mod_eq_of_lt (by omega)]
        exact ⟨by omega, by omega⟩
      · simp only [hwrap, ↓reduceIte, WP.spec_ok]
        have hlt1 : q.start.val + q.len.val < q.count.val := by scalar_tac
        exact ⟨fun h => by omega, fun _ => ⟨by rw [ha, Nat.mod_eq_of_lt hlt1], by omega⟩⟩
  exact ok_of_spec hstep

/-- When the ring is full, `Icmp.slot` returns `none` and changes nothing. -/
theorem slot_full {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (fs : List StackBoundary.Frame)
    (h : Owes mem q fs) (hadd : q.count.val + q.count.val ≤ Usize.max)
    (hfull : q.len.val = q.count.val) :
    ∃ back, icmp.Icmp.slot mem q = ok (none, back) ∧ ∀ o, back o = q := by
  obtain ⟨hc, hs, hl, _⟩ := h
  obtain ⟨r, hr, hrf, _⟩ := next_spec mem q hc hs hl hadd
  have hrc := hrf hfull
  unfold icmp.Icmp.slot
  refine ⟨fun _ => q, ?_, fun _ => rfl⟩
  simp [hr, hrc]

/-- When the ring has room (`q.len < q.count`), `Icmp.slot` hands out a mutable
`q.size`-octet slice, writing back into the ring and calling `Icmp.push` appends
the new frame to `Owes`. -/
theorem slot_push {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (ml : MemLaws mem)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (fs : List StackBoundary.Frame)
    (h : Owes mem q fs) (hadd : q.count.val + q.count.val ≤ Usize.max)
    (hroom : q.len.val < q.count.val) :
    ∃ (sl : Slice U8) (back : Option (Slice U8) → icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe),
      icmp.Icmp.slot mem q = ok (some sl, back) ∧ sl.length = q.size.val ∧
      (∀ (s' : Slice U8), s'.length = q.size.val →
        Owes mem (back (some s')) fs ∧
        (back (some s')).count = q.count ∧ (back (some s')).size = q.size ∧
        (back (some s')).start = q.start ∧ (back (some s')).len = q.len ∧
        ∀ (n : Usize) (hop : fictionet_core.addresses.Address), n.val ≤ q.size.val →
          ∃ q', icmp.Icmp.push mem (back (some s')) n hop = ok q' ∧
            Owes mem q' (fs ++ [⟨addrOf hop, wire (s'.val.take n.val), 0⟩]) ∧
            q'.count = q.count ∧ q'.size = q.size) := by
  obtain ⟨hc, hs, hl, hcs, hsz32, hlen, ms, bs, hms, hbs, hmsl, hbsl, hslot⟩ := h
  obtain ⟨at', hat', _, hat_room⟩ := next_spec mem q hc hs hl hadd
  obtain ⟨hatv, hatlt⟩ := hat_room hroom
  have hat_ne : at' ≠ q.count := fun e => by
    have : at'.val = q.count.val := congrArg UScalar.val e
    omega
  have hmul_le : (at'.val + 1) * q.size.val ≤ q.count.val * q.size.val :=
    Nat.mul_le_mul_right _ (by omega)
  have hfrom_bound : at'.val * q.size.val + q.size.val ≤ bs.length := by
    rw [Nat.add_mul, Nat.one_mul] at hmul_le; omega
  have hmul_max : at'.val * q.size.val ≤ Usize.max := by
    have : at'.val * q.size.val ≤ q.count.val * q.size.val := Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨fr, hfr, hfrv⟩ := ok_of_spec (UScalar.mul_spec (x := at') (y := q.size) (by scalar_tac))
  obtain ⟨backB, hmutB, hrefB⟩ := ml.mutB q.bytes bs hbs
  obtain ⟨en, hen, henv⟩ := ok_of_spec (UScalar.add_spec (x := fr) (y := q.size) (by scalar_tac))
  obtain ⟨⟨sl, idxBack⟩, hidxMut, hslv, hsll, hidxBack⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
      { start := fr, «end» := en } bs (by scalar_tac) (by scalar_tac))
  simp only [] at hsll
  have hsl_len : sl.length = q.size.val := by omega
  let slotBack : Option (Slice U8) → icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe := fun o =>
    let s2 := match o with | some s3 => s3 | none => sl
    { q with bytes := backB (idxBack s2) }
  have hslot_ok : icmp.Icmp.slot mem q = ok (some sl, slotBack) := by
    unfold icmp.Icmp.slot
    simp only [hat', bind_ok, hat_ne, ↓reduceIte, hfr, hmutB, hen,
      Slice.index_mut_SliceIndexRangeUsizeSliceInst]
    change (do
      let (s1, index_mut_back) ←
        core.slice.index.SliceIndexRangeUsizeSlice.index_mut { start := fr, «end» := en } bs
      ok (some s1, fun o =>
        { q with bytes := backB (index_mut_back (match o with | some s3 => s3 | _ => s1)) })) =
      ok (some sl, slotBack)
    rw [hidxMut]; simp only [bind_ok]
    change ok (some sl, fun o =>
        { q with bytes := backB (idxBack (match o with | some s3 => s3 | _ => sl)) }) =
      ok (some sl, slotBack)
    congr 2
    funext o; cases o <;> rfl
  refine ⟨sl, slotBack, hslot_ok, hsl_len, ?_⟩
  intro s' hs'len
  let bs' := idxBack s'
  have hbs'_val : bs'.val = bs.val.setSlice! fr.val s'.val := by
    dsimp only [bs']; rw [hidxBack s', Slice.setSlice!_val]
  have hbs'_len : bs'.length = bs.length := by
    simp only [Slice.length] at hbs'_val ⊢
    rw [hbs'_val, List.length_setSlice!]
  have hbs'_vlen : bs'.val.length = bs.val.length := hbs'_len
  have hs'_vlen : s'.val.length = q.size.val := hs'len
  have hfit_bs : fr.val + s'.val.length ≤ bs.val.length := by
    simp only [Slice.length] at hfrom_bound; omega
  have hbs'_eq : bs'.val = bs.val.take fr.val ++ s'.val ++ bs.val.drop (fr.val + s'.val.length) := by
    rw [hbs'_val, List.setSlice!, Nat.min_eq_left (by omega), List.take_length]
  have hlt1 : (bs.val.take fr.val).length = fr.val := by simp; omega
  have hlt2 : (bs.val.take fr.val ++ s'.val).length = fr.val + s'.val.length := by simp [hlt1]
  have hbs'_ref : mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref (backB bs') = ok bs' :=
    hrefB bs' hbs'_len
  have hss_out : ∀ (p : Nat) (hp : p < bs'.val.length),
      ¬ (fr.val ≤ p ∧ p < fr.val + s'.val.length) →
      bs'.val[p]'hp = bs.val[p]'(by omega) := by
    intro p hp hout
    by_cases h1 : p < fr.val
    · simp only [hbs'_eq]
      rw [List.getElem_append_left (by rw [hlt2]; omega),
        List.getElem_append_left (by rw [hlt1]; omega), List.getElem_take]
    · have h2 : fr.val + s'.val.length ≤ p := by omega
      simp only [hbs'_eq]
      rw [List.getElem_append_right (by rw [hlt2]; omega), List.getElem_drop]
      have hidx_eq : fr.val + s'.val.length + (p - (bs.val.take fr.val ++ s'.val).length) = p := by
        rw [hlt2]; omega
      simp only [hidx_eq]
  have hss_in : ∀ (p : Nat) (hp : p < bs'.val.length)
      (h1 : fr.val ≤ p) (h2 : p < fr.val + s'.val.length),
      bs'.val[p]'hp = s'.val[p - fr.val]'(by omega) := by
    intro p hp h1 h2
    simp only [hbs'_eq]
    rw [List.getElem_append_left (by rw [hlt2]; omega),
      List.getElem_append_right (by rw [hlt1]; omega)]
    simp only [hlt1]
  have hdisj : ∀ (k : Nat), k < q.count.val → k ≠ at'.val →
      (bs'.val.drop (k * q.size.val)).take q.size.val =
        (bs.val.drop (k * q.size.val)).take q.size.val := by
    intro k hk hne
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop]; simp only [Slice.length] at hbs'_len; rw [hbs'_len]
    · intro j hj1 hj2
      simp only [List.length_take, List.length_drop] at hj1
      have hj : j < q.size.val := by omega
      simp only [List.getElem_take, List.getElem_drop]
      have hpos_ne : ¬ (fr.val ≤ k * q.size.val + j ∧ k * q.size.val + j < fr.val + s'.val.length) := by
        rw [hfrv, show s'.val.length = q.size.val from hs'len]
        intro ⟨h1, h2⟩
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have : (k + 1) * q.size.val ≤ at'.val * q.size.val := Nat.mul_le_mul_right _ hlt
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        · have : (at'.val + 1) * q.size.val ≤ k * q.size.val := Nat.mul_le_mul_right _ hgt
          rw [Nat.add_mul, Nat.one_mul] at this; omega
      exact hss_out (k * q.size.val + j) (by omega) hpos_ne
  have htake_eq : ∀ (k len' : Nat), k < q.count.val → k ≠ at'.val → len' ≤ q.size.val →
      (bs'.val.drop (k * q.size.val)).take len' = (bs.val.drop (k * q.size.val)).take len' := by
    intro k len' hk hne hle
    have h1 := congrArg (List.take len') (hdisj k hk hne)
    simpa [List.take_take, Nat.min_eq_left hle] using h1
  have hslot_ne : ∀ (i : Nat), i < q.len.val → (q.start.val + i) % q.count.val ≠ at'.val := by
    intro i hi heq
    rw [hatv] at heq
    have hd1 := Nat.div_add_mod (q.start.val + i) q.count.val
    have hd2 := Nat.div_add_mod (q.start.val + q.len.val) q.count.val
    have hqle : (q.start.val + i) / q.count.val ≤ (q.start.val + q.len.val) / q.count.val :=
      Nat.div_le_div_right (by omega)
    have hmul : q.count.val * ((q.start.val + q.len.val) / q.count.val - (q.start.val + i) / q.count.val) =
        q.len.val - i := by
      rw [Nat.mul_sub]; omega
    by_cases hzd : (q.start.val + q.len.val) / q.count.val - (q.start.val + i) / q.count.val = 0
    · rw [hzd, Nat.mul_zero] at hmul; omega
    · have hge1 : 1 ≤ (q.start.val + q.len.val) / q.count.val - (q.start.val + i) / q.count.val := by omega
      have hgec := Nat.mul_le_mul_left q.count.val hge1
      rw [Nat.mul_one, hmul] at hgec
      omega
  have howes_back : Owes mem (slotBack (some s')) fs := by
    refine ⟨hc, hs, hl, hcs, hsz32, hlen, ms, bs', hms, hbs'_ref, hmsl, by rw [hbs'_len]; exact hbsl, ?_⟩
    intro i hi
    obtain ⟨m, hm, hml, hfi⟩ := hslot i hi
    refine ⟨m, hm, hml, ?_⟩
    rw [hfi]
    simp only [frameAt, slotBack]
    congr 2
    exact (htake_eq _ m.len.val (Nat.mod_lt _ hc) (hslot_ne i (by omega)) hml).symm
  refine ⟨howes_back, rfl, rfl, rfl, rfl, ?_⟩
  intro n hop hn
  have hnext_back : icmp.Icmp.next mem (slotBack (some s')) = ok at' := by
    unfold icmp.Icmp.next at hat' ⊢
    exact hat'
  obtain ⟨backM, hmutM, hrefM⟩ := ml.mutM q.queue ms hms
  obtain ⟨ms', hupd, hms'eq⟩ := ok_of_spec
    (Slice.update_spec ms at' ({ len := n, hop := hop } : icmp.Message) (by omega))
  have hms'v : ms'.val = ms.val.set at'.val ({ len := n, hop := hop } : icmp.Message) := by
    rw [hms'eq]; simp [Slice.set, Slice.setAtNat]
  have hms'_len : ms'.length = ms.length := by
    simp only [Slice.length]; rw [hms'v, List.length_set]
  obtain ⟨l1, hl1, hl1v⟩ := ok_of_spec (UScalar.add_spec (x := q.len) (y := 1#usize) (by scalar_tac))
  have hl1v' : l1.val = q.len.val + 1 := hl1v
  have hms'_ref : mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref (backM ms') = ok ms' :=
    hrefM ms' hms'_len
  let q' : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe :=
    { slotBack (some s') with queue := backM ms', len := l1 }
  have hpush : icmp.Icmp.push mem (slotBack (some s')) n hop = ok q' := by
    unfold icmp.Icmp.push
    rw [hnext_back]; simp only [bind_ok]
    have hne' : ¬ at' = (slotBack (some s')).count := hat_ne
    simp only [hne', ↓reduceIte]
    show (do
      let (s, as_mut_back) ← mem.coreconvertAsMutSelf_MessagesSliceMessageInst.as_mut q.queue
      let s1 ← Slice.update s at' ({ len := n, hop := hop } : icmp.Message)
      let i ← q.len + 1#usize
      let t := as_mut_back s1
      ok { slotBack (some s') with queue := t, len := i }) = ok q'
    rw [hmutM]; simp only [bind_ok]
    change (do
      let s1 ← Slice.update ms at' ({ len := n, hop := hop } : icmp.Message)
      let i ← q.len + 1#usize
      ok { slotBack (some s') with queue := backM s1, len := i }) = ok q'
    rw [hupd]; simp only [bind_ok]
    rw [hl1]; simp only [bind_ok]
    rfl
  refine ⟨q', hpush, ?_, rfl, rfl⟩
  refine ⟨hc, hs, by show l1.val ≤ q.count.val; omega, hcs, hsz32,
    by show (fs ++ [_]).length = l1.val; simp [hlen, hl1v'],
    ms', bs', hms'_ref, hbs'_ref, by rw [hms'_len]; exact hmsl, by rw [hbs'_len]; exact hbsl, ?_⟩
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hilt : i < fs.length
  · obtain ⟨m, hm, hml, hfi⟩ := hslot i hilt
    have hne := hslot_ne i (by omega)
    refine ⟨m, ?_, hml, ?_⟩
    · show ms'.val[(q.start.val + i) % q.count.val]? = some m
      rw [hms'v, List.getElem?_set_ne (by omega)]
      exact hm
    · rw [List.getElem_append_left hilt, hfi]
      simp only [frameAt, q', slotBack]
      congr 2
      exact (htake_eq _ m.len.val (Nat.mod_lt _ hc) hne hml).symm
  · have hieq : i = fs.length := by omega
    subst hieq
    refine ⟨{ len := n, hop := hop }, ?_, hn, ?_⟩
    · show ms'.val[(q.start.val + fs.length) % q.count.val]? = some _
      rw [hlen, ← hatv, hms'v, List.getElem?_set_self (by simp only [Slice.length] at hmsl; omega)]
    · rw [List.getElem_append_right (le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero, frameAt, q', slotBack, hlen, ← hatv]
      congr 2
      apply List.ext_getElem
      · simp only [List.length_take, List.length_drop]
        simp only [Slice.length] at hbs'_len hfrom_bound
        rw [hbs'_len, show s'.val.length = q.size.val from hs'len]; omega
      · intro j hj1 hj2
        simp only [List.length_take] at hj1
        have hjn : j < n.val := by omega
        simp only [List.getElem_take, List.getElem_drop]
        rw [hss_in (at'.val * q.size.val + j) (by simp only [Slice.length] at hbs'_len hfrom_bound; omega)
          (by rw [hfrv]; omega) (by rw [hfrv, show s'.val.length = q.size.val from hs'len]; omega)]
        congr 1
        rw [hfrv]; omega

private theorem bind_pair_ok {α β γ : Type} {m : Result (α × β)} {a : α} {b : β}
    {f : α → β → Result γ} (hm : m = ok (a, b)) :
    (do let (x, y) ← m; f x y) = f a b := by
  rw [hm, bind_ok]; rfl

/-! ## `icmp::Limit` vs `Icmp6RateLimited 10 10` (RFC 4443 2.4 (f)) -/

/-- Token-bucket invariant linking `lim : icmp.Limit` (100 ms ticks, `BURST = 10`,
refill +1 per 100 ms tick) to the history `past` of ICMPv6 error origination
timestamps (in milliseconds), giving an exact mathematical bijection with
`Icmp6RateLimited 9 1 (past.map (· / 100))` (RFC 4443 2.4 (f)):
* `lim.tokens ≤ 10` (`BURST`),
* every recorded time `x ∈ past` has `x / 100 ≤ lim.last.val / 100`,
* `Icmp6RateLimited 9 1 (past.map (· / 100))` holds,
* upper potential: for every tick `t`, `count(past, ≥ t) + lim.tokens ≤ 10 + (last/100 - t)`,
* tightness: whenever `lim.tokens < 10`, some tick `t ≤ last/100` achieves equality,
  so `Limit.take` returns `false` if and only if appending `now` violates `Icmp6RateLimited 9 1`. -/
def LimitInv (lim : icmp.Limit) (past : List Nat) : Prop :=
  lim.tokens.val ≤ 10 ∧
  (∀ x ∈ past, x / 100 ≤ lim.last.val / 100) ∧
  Icmp6RateLimited 9 1 (past.map (· / 100)) ∧
  (∀ t, (past.filter (fun x => decide (t ≤ x / 100))).length + lim.tokens.val ≤
    10 + (lim.last.val / 100 - t)) ∧
  (lim.tokens.val < 10 →
    ∃ t, t ≤ lim.last.val / 100 ∧
      (past.filter (fun x => decide (t ≤ x / 100))).length + lim.tokens.val =
        10 + (lim.last.val / 100 - t))

theorem limitInv_new :
    icmp.Limit.new = ok { tokens := 10#u64, last := 0#u64 } ∧
      LimitInv { tokens := 10#u64, last := 0#u64 } [] := by
  have hB : icmp.BURST = 10#u64 := by unfold icmp.BURST; rfl
  refine ⟨by unfold icmp.Limit.new icmp.Limit.with_burst; rw [hB],
    by refine ⟨by decide, by simp, fun _ _ => by simp, fun _ => by simp, fun h => absurd h (by decide)⟩⟩

theorem limitInv_rateLimited (lim : icmp.Limit) (past : List Nat)
    (h : LimitInv lim past) : Icmp6RateLimited 9 1 (past.map (· / 100)) := h.2.2.1

/-- `icmp.Limit.allows` at `ErrorRate.DEFAULT` (`BURST = 10`, `PER_SECOND = 10`,
so one tick is 100 ms) always succeeds for a token count `≤ 10`: it answers
whether a token is left, keeps the count `≤ 10`, and when `now` is not in an
earlier tick than `lim.last`, refills to `min 10 (tokens + elapsed ticks)` and
moves `last` into `now`'s tick. -/
theorem limit_allows_spec (lim : icmp.Limit) (now : U64) (htok : lim.tokens.val ≤ 10) :
    icmp.Limit.allows lim now icmp.ErrorRate.DEFAULT ⦃ r =>
      (r.1 = true ↔ r.2.tokens.val ≠ 0) ∧ r.2.tokens.val ≤ 10 ∧
      (lim.last.val / 100 ≤ now.val / 100 →
        r.2.last.val / 100 = now.val / 100 ∧
        r.2.tokens.val = min 10 (lim.tokens.val + (now.val / 100 - lim.last.val / 100))) ⦄ := by
  have hB : icmp.BURST = 10#u64 := by unfold icmp.BURST; rfl
  have hP : icmp.PER_SECOND = 10#u64 := by unfold icmp.PER_SECOND; rfl
  have hM : fictionet_core.MILLIS_PER_SECOND = 1000#u64 := by
    unfold fictionet_core.MILLIS_PER_SECOND; rfl
  have hbne : ∀ x : U64, ((x != 0#u64) = true ↔ x.val ≠ 0) := fun x => by
    rw [bne_iff_ne]
    exact ⟨fun h e => h (UScalar.eq_of_val_eq (by rw [e]; rfl)), fun h e => h (by rw [e]; rfl)⟩
  have h10 : (10#u64 : U64).val = 10 := rfl
  unfold icmp.Limit.allows
  simp only [icmp.ErrorRate.DEFAULT, hB, hP, hM]
  have hng : ¬ (lim.tokens > 10#u64) := by scalar_tac
  simp only [hng, ↓reduceIte, bind_ok, lift]
  step*
  have hn : now_tick.val = now.val / 100 := by
    rw [now_tick_post, i3_post]; simp only [UScalar.cast_val_eq]; scalar_tac
  have hl : last_tick.val = lim.last.val / 100 := by
    rw [last_tick_post, i7_post]; simp only [UScalar.cast_val_eq]; scalar_tac
  by_cases hgt : now_tick > last_tick
  · have hgtv : lim.last.val / 100 < now.val / 100 := by scalar_tac
    simp only [hgt, ↓reduceIte]
    step as ⟨el, hel⟩
    step as ⟨rm, hrm⟩
    have hrmc : (UScalar.cast UScalarTy.U128 rm : U128).val = rm.val := by
      simp only [UScalar.cast_val_eq]; scalar_tac
    by_cases hge : el ≥ UScalar.cast UScalarTy.U128 rm
    · have hgev : rm.val ≤ el.val := by scalar_tac
      simp only [hge, ↓reduceIte, bind_ok, WP.spec_ok]
      refine ⟨hbne _, by omega, fun _ => ⟨trivial, by omega⟩⟩
    · have hltv : el.val < rm.val := by scalar_tac
      have hec : (UScalar.cast UScalarTy.U64 el : U64).val = el.val := by
        simp only [UScalar.cast_val_eq]; scalar_tac
      simp only [hge, ↓reduceIte]
      step as ⟨sum, hsum⟩
      refine ⟨hbne _, by omega, fun _ => by omega⟩
  · have hlev : now.val / 100 ≤ lim.last.val / 100 := by scalar_tac
    simp only [hgt, ↓reduceIte, bind_ok]
    change (ok ((lim.tokens != 0#u64), ({ tokens := lim.tokens, last := lim.last } : icmp.Limit))) ⦃ _ ⦄
    rw [WP.spec_ok]
    exact ⟨hbne _, htok, fun _ => ⟨show lim.last.val / 100 = now.val / 100 by omega,
      show lim.tokens.val = min 10 (lim.tokens.val + (now.val / 100 - lim.last.val / 100)) by omega⟩⟩

/-- `icmp.Limit.take` always succeeds (`ok (allowed, lim')`) for any token count
`≤ 10` (used for the separate IPv4 error rate limit `host.limit4`). -/
theorem limit_take_ok (lim : icmp.Limit) (now : U64) (htok : lim.tokens.val ≤ 10) :
    ∃ allowed lim', icmp.Limit.take lim now = ok (allowed, lim') ∧ lim'.tokens.val ≤ 10 := by
  obtain ⟨⟨b, l1⟩, hal, hb, hl1, _⟩ := ok_of_spec (limit_allows_spec lim now htok)
  have htake : icmp.Limit.take lim now ⦃ res => res.2.tokens.val ≤ 10 ⦄ := by
    unfold icmp.Limit.take icmp.Limit.take_with_rate
    rw [bind_pair_ok hal]
    have hl1' : l1.tokens.val ≤ 10 := hl1
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]; exact hl1
    · simp only [↓reduceIte]
      have hpos : l1.tokens.val ≠ 0 := hb.mp rfl
      step as ⟨r, hr⟩
      show r.val ≤ 10; omega
  obtain ⟨⟨b', l'⟩, hok, hle⟩ := ok_of_spec htake
  exact ⟨b', l', hok, hle⟩

/-- `icmp.Limit.take` always succeeds (`ok (allowed, lim')`), updates `lim'.last`
monotonically in 100 ms ticks, and when `lim.last.val / 100 ≤ now.val / 100`:
* if `allowed = true`: `LimitInv lim' (past ++ [now.val])` and
  `Icmp6RateLimited 9 1 ((past ++ [now.val]).map (· / 100))` hold;
* if `allowed = false`: `LimitInv lim' past` holds AND
  `¬ Icmp6RateLimited 9 1 ((past ++ [now.val]).map (· / 100))` (exact iff!). -/
theorem limit_take_spec (lim : icmp.Limit) (past : List Nat) (now : U64)
    (hinv : LimitInv lim past) (hmono : lim.last.val / 100 ≤ now.val / 100) :
    ∃ allowed lim', icmp.Limit.take lim now = ok (allowed, lim') ∧
      lim'.last.val / 100 = now.val / 100 ∧
      (allowed = true →
        LimitInv lim' (past ++ [now.val]) ∧
          Icmp6RateLimited 9 1 ((past ++ [now.val]).map (· / 100))) ∧
      (allowed = false →
        LimitInv lim' past ∧
          ¬ Icmp6RateLimited 9 1 ((past ++ [now.val]).map (· / 100))) := by
  obtain ⟨htok, hle, hrl, hpot, htight⟩ := hinv
  obtain ⟨⟨b, ⟨mid, last'⟩⟩, hal_ok, hb, _, hpost⟩ := ok_of_spec (limit_allows_spec lim now htok)
  obtain ⟨hlast', hmid_eq⟩ := hpost hmono
  dsimp only at hb hlast' hmid_eq
  have hmid10 : mid.val ≤ 10 := by omega
  have hle' : ∀ x ∈ past, x / 100 ≤ last'.val / 100 := fun x hx => by have := hle x hx; omega
  have hpot_mid : ∀ t, (past.filter (fun x => decide (t ≤ x / 100))).length + mid.val ≤
      10 + (last'.val / 100 - t) := by
    intro t
    by_cases htl : t ≤ lim.last.val / 100
    · have := hpot t; omega
    · have hempty : past.filter (fun x => decide (t ≤ x / 100)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx; have := hle x hx; simp; omega
      rw [hempty]; simp; omega
  have htight_mid : mid.val < 10 →
      ∃ t, t ≤ last'.val / 100 ∧
        (past.filter (fun x => decide (t ≤ x / 100))).length + mid.val =
          10 + (last'.val / 100 - t) := by
    intro hlt10
    have hlt_old : lim.tokens.val < 10 := by omega
    obtain ⟨t0, ht0_le, ht0_eq⟩ := htight hlt_old
    refine ⟨t0, by omega, by omega⟩
  have htake : icmp.Limit.take lim now ⦃ res =>
      res.2.last.val / 100 = now.val / 100 ∧
      (res.1 = true →
        LimitInv res.2 (past ++ [now.val]) ∧
          Icmp6RateLimited 9 1 ((past ++ [now.val]).map (· / 100))) ∧
      (res.1 = false →
        LimitInv res.2 past ∧
          ¬ Icmp6RateLimited 9 1 ((past ++ [now.val]).map (· / 100))) ⦄ := by
    unfold icmp.Limit.take icmp.Limit.take_with_rate
    rw [bind_pair_ok hal_ok]
    by_cases hz : mid = 0#u64
    · have hmid0 : mid.val = 0 := by rw [hz]; rfl
      have hbf : b = false := by cases b <;> simp_all
      subst hbf
      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      refine ⟨hlast', fun h => h.elim, fun _ => ⟨⟨hmid10, hle', hrl, hpot_mid, htight_mid⟩, ?_⟩⟩
      intro hrl_bad
      obtain ⟨t0, ht0_le, ht0_eq⟩ := htight_mid (by omega)
      have hspec := hrl_bad t0 (now.val / 100 - t0 + 1)
      have hsub : ((past ++ [now.val]).map (· / 100)).filter
          (fun x => decide (t0 ≤ x ∧ x < t0 + (now.val / 100 - t0 + 1))) =
          ((past ++ [now.val]).filter (fun x => decide (t0 ≤ x / 100))).map (· / 100) := by
        rw [List.filter_map]
        congr 1
        apply List.filter_congr
        intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        have hxl : x / 100 ≤ now.val / 100 := by
          rcases hx with hx | rfl
          · have := hle x hx; omega
          · exact le_refl _
        simp only [Function.comp_apply, decide_eq_decide]
        omega
      rw [hsub, List.length_map, List.filter_append, List.length_append] at hspec
      have h1 : ([now.val].filter (fun x => decide (t0 ≤ x / 100))).length = 1 := by
        simp [show t0 ≤ now.val / 100 by omega]
      rw [h1] at hspec
      omega
    · have hpos : 0 < mid.val := by
        have : mid.val ≠ 0 := fun e => hz (UScalar.eq_of_val_eq (by rw [e]; rfl))
        omega
      have hbt : b = true := hb.mpr (by omega)
      subst hbt
      simp only [↓reduceIte]
      step as ⟨rem, hrem⟩
      have hremv : rem.val = mid.val - 1 := by omega
      refine ⟨hlast', ?_, fun h => Bool.noConfusion h⟩
      intro _
      have hle_app : ∀ x ∈ past ++ [now.val], x / 100 ≤ last'.val / 100 := by
        intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hle' x hx
        · omega
      have hpot_app : ∀ t, ((past ++ [now.val]).filter (fun x => decide (t ≤ x / 100))).length + rem.val ≤
          10 + (last'.val / 100 - t) := by
        intro t
        rw [List.filter_append, List.length_append]
        by_cases htn : t ≤ now.val / 100
        · have h1 : ([now.val].filter (fun x => decide (t ≤ x / 100))).length = 1 := by simp [htn]
          rw [h1]; have := hpot_mid t; omega
        · have h0 : ([now.val].filter (fun x => decide (t ≤ x / 100))).length = 0 := by simp [htn]
          have hempty : past.filter (fun x => decide (t ≤ x / 100)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro x hx; have := hle' x hx; simp; omega
          rw [h0, hempty]; simp; omega
      have htight_app : rem.val < 10 →
          ∃ t, t ≤ last'.val / 100 ∧
            ((past ++ [now.val]).filter (fun x => decide (t ≤ x / 100))).length + rem.val =
              10 + (last'.val / 100 - t) := by
        intro _
        by_cases hm10 : mid.val = 10
        · refine ⟨now.val / 100, by omega, ?_⟩
          rw [List.filter_append, List.length_append]
          have h1 : ([now.val].filter (fun x => decide (now.val / 100 ≤ x / 100))).length = 1 := by simp
          have h0 : (past.filter (fun x => decide (now.val / 100 ≤ x / 100))).length = 0 := by
            have := hpot_mid (now.val / 100)
            omega
          rw [h0, h1]; omega
        · obtain ⟨t0, ht0_le, ht0_eq⟩ := htight_mid (by omega)
          refine ⟨t0, ht0_le, ?_⟩
          rw [List.filter_append, List.length_append]
          have h1 : ([now.val].filter (fun x => decide (t0 ≤ x / 100))).length = 1 := by
            simp [show t0 ≤ now.val / 100 by omega]
          rw [h1]; omega
      have hrl_app : Icmp6RateLimited 9 1 ((past ++ [now.val]).map (· / 100)) := by
        intro t w
        have hsub : ∀ (l : List Nat),
            ((l.map (· / 100)).filter (fun x => decide (t ≤ x ∧ x < t + w))).length ≤
              (l.filter (fun x => decide (t ≤ x / 100))).length := by
          intro l
          induction l with
          | nil => simp
          | cons a rest ih =>
            simp only [List.map_cons, List.filter_cons]
            split_ifs with h1 h2
            · simp only [List.length_cons]; omega
            · exfalso; simp only [decide_eq_true_eq] at h1 h2; omega
            · simp only [List.length_cons]; omega
            · exact ih
        by_cases hin : t ≤ now.val / 100 ∧ now.val / 100 < t + w
        · have hbound := hsub (past ++ [now.val])
          have hp := hpot_app t
          omega
        · rw [List.map_append, List.filter_append, List.length_append]
          have h0 : (([now.val].map (· / 100)).filter (fun x => decide (t ≤ x ∧ x < t + w))).length = 0 := by
            simp [hin]
          rw [h0, Nat.add_zero]
          exact hrl t w
      exact ⟨⟨by show rem.val ≤ 10; omega, hle_app, hrl_app, hpot_app, htight_app⟩, hrl_app⟩
  obtain ⟨⟨allowed, lim'⟩, hok, hrest⟩ := ok_of_spec htake
  exact ⟨allowed, lim', hok, hrest⟩

/-- `icmp.Icmp.new` establishes `Owes mem q []` from lawful message and peer
arenas and validated `memory.Layout` bounds. -/
theorem icmp_new_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (hlaws : MemLaws mem)
    (lawPe : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_PeersSlicePeerInst
      mem.coreconvertAsMutSelf_PeersSlicePeerInst)
    (queue : Ms) (bytes : Mb) (peers : Pe) (layout : memory.Layout)
    (hcnt_pos : 0 < layout.messages.val)
    (hsize_u32 : layout.message_bytes.val ≤ U32.max)
    (hmul : layout.messages.val * layout.message_bytes.val ≤ Usize.max)
    (hms_fit : ∀ ms, mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref queue = ok ms →
      layout.messages.val ≤ ms.length)
    (hbs_fit : ∀ bs, mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref bytes = ok bs →
      layout.messages.val * layout.message_bytes.val ≤ bs.length) :
    ∃ q, icmp.Icmp.new mem queue bytes peers layout = ok q ∧
      Owes mem q [] ∧ q.count = layout.messages ∧ q.size = layout.message_bytes := by
  obtain ⟨ms0, hms0⟩ := hlaws.refM queue
  obtain ⟨bs0, hbs0⟩ := hlaws.refB bytes
  obtain ⟨back, hmut, hback⟩ := hlaws.mutM queue ms0 hms0
  obtain ⟨ps0, backP, _, hmutP, _⟩ := lawPe peers
  have hclone : icmp.Message.Insts.CoreCloneClone.clone icmp.NO_MESSAGE ⦃ v => v = icmp.NO_MESSAGE ⦄ := by
    unfold icmp.Message.Insts.CoreCloneClone.clone; simp only [WP.spec_ok]
  obtain ⟨ms1, hfill, hms1_len, _⟩ :=
    ok_of_spec (core.slice.Slice.fill.spec icmp.Message.Insts.CoreCloneClone ms0 icmp.NO_MESSAGE hclone)
  have hcloneP : icmp.Peer.Insts.CoreCloneClone.clone icmp.NO_PEER ⦃ v => v = icmp.NO_PEER ⦄ := by
    unfold icmp.Peer.Insts.CoreCloneClone.clone; simp only [WP.spec_ok]
  obtain ⟨ps1, hfillP, _, _⟩ :=
    ok_of_spec (core.slice.Slice.fill.spec icmp.Peer.Insts.CoreCloneClone ps0 icmp.NO_PEER hcloneP)
  have href1 := hback ms1 hms1_len
  unfold icmp.Icmp.new
  rw [bind_pair_ok hmut, hfill, bind_ok, bind_pair_ok hmutP, hfillP, bind_ok]
  refine ⟨_, rfl, ?_, rfl, rfl⟩
  refine ⟨hcnt_pos, by simpa using hcnt_pos, by scalar_tac, hmul, hsize_u32, rfl,
    ms1, bs0, href1, hbs0, by rw [hms1_len]; exact hms_fit ms0 hms0, hbs_fit bs0 hbs0,
    fun i hi => by simp at hi⟩

end IpLayerQueue
