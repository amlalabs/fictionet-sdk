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
def Owes {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb) (fs : List StackBoundary.Frame) : Prop :=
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
theorem front_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb) (fs : List StackBoundary.Frame)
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
theorem pop_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb) (f : StackBoundary.Frame) (rest : List StackBoundary.Frame)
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
theorem pop_into_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb) (f : StackBoundary.Frame) (rest : List StackBoundary.Frame)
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

/-- `Icmp.next` returns `q.count` when full, else `(q.start + q.len) % q.count`. -/
theorem next_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb)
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
theorem slot_full {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb) (fs : List StackBoundary.Frame)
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
theorem slot_push {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb) (ml : MemLaws mem)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb) (fs : List StackBoundary.Frame)
    (h : Owes mem q fs) (hadd : q.count.val + q.count.val ≤ Usize.max)
    (hroom : q.len.val < q.count.val) :
    ∃ (sl : Slice U8) (back : Option (Slice U8) → icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb),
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
  let slotBack : Option (Slice U8) → icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb := fun o =>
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
  let q' : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb :=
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

/-! ## `icmp::Limit` vs `Icmp6RateLimited 10 10` (RFC 4443 2.4 (f)) -/

/-- Token-bucket invariant linking `lim : icmp.Limit` to the history `past` of
ICMPv6 error origination timestamps (in milliseconds), proving the true
second-scale `Icmp6RateLimited 10 10 (past.map (· / 1000))` (RFC 4443 2.4 (f)):
* `lim.tokens ≤ 10000` (`BURST * COST`),
* every recorded time `x ∈ past` is `≤ lim.last.val`,
* `Icmp6RateLimited 10 10 (past.map (· / 1000))` holds,
* potential bound: for every millisecond start `t`, the number of recorded
  errors at or after `t` times `1000` (`COST`) plus `lim.tokens` is at most
  `10000 + 10 * (lim.last - t)`. -/
def LimitInv (lim : icmp.Limit) (past : List Nat) : Prop :=
  lim.tokens.val ≤ 10000 ∧
  (∀ x ∈ past, x ≤ lim.last.val) ∧
  Icmp6RateLimited 10 10 (past.map (· / 1000)) ∧
  (∀ t, (past.filter (fun x => decide (t ≤ x))).length * 1000 + lim.tokens.val ≤
    10000 + 10 * (lim.last.val - t))

theorem limitInv_new :
    icmp.Limit.new = ok { tokens := 10000#u64, last := 0#u64 } ∧
      LimitInv { tokens := 10000#u64, last := 0#u64 } [] := by
  have hmul : icmp.BURST * icmp.COST = ok 10000#u64 := by
    have h : icmp.BURST * icmp.COST ⦃ x => x = 10000#u64 ⦄ := by
      unfold icmp.BURST icmp.COST
      step as ⟨x, hx⟩
      exact UScalar.eq_of_val_eq (by rw [hx]; rfl)
    obtain ⟨x, hx, rfl⟩ := ok_of_spec h
    exact hx
  refine ⟨by unfold icmp.Limit.new; rw [hmul]; simp,
    by refine ⟨by decide, by simp, fun _ _ => by simp, fun _ => by simp⟩⟩

theorem limitInv_rateLimited (lim : icmp.Limit) (past : List Nat)
    (h : LimitInv lim past) : Icmp6RateLimited 10 10 (past.map (· / 1000)) := h.2.2.1

/-- `icmp.Limit.take` always succeeds (`ok (allowed, lim')`), updates `lim'.last`
to `max lim.last now`, preserves `LimitInv` without recording (e.g. IPv4 errors
or dropped errors), and when `allowed = true` with `lim.last.val ≤ now.val`
also preserves `LimitInv lim' (past ++ [now.val])`, yielding the true
second-scale `Icmp6RateLimited 10 10 ((past ++ [now.val]).map (· / 1000))`
(RFC 4443 section 2.4 (f)). -/
theorem limit_take_spec (lim : icmp.Limit) (past : List Nat) (now : U64)
    (hinv : LimitInv lim past) :
    ∃ allowed lim', icmp.Limit.take lim now = ok (allowed, lim') ∧
      lim'.last.val = max lim.last.val now.val ∧
      LimitInv lim' past ∧
      (allowed = true → lim.last.val ≤ now.val →
        LimitInv lim' (past ++ [now.val]) ∧
          Icmp6RateLimited 10 10 ((past ++ [now.val]).map (· / 1000))) := by
  obtain ⟨htok, hle, hrl, hpot⟩ := hinv
  have hB : icmp.BURST = 10#u64 := by unfold icmp.BURST; rfl
  have hP : icmp.PER_SECOND = 10#u64 := by unfold icmp.PER_SECOND; rfl
  have hC : icmp.COST = 1000#u64 := by unfold icmp.COST; rfl
  -- Step 1: refill computation
  have hrefill :
      (if now > lim.last then do
        let elapsed ← now - lim.last
        let full ← icmp.BURST * icmp.COST
        let room ← full - lim.tokens
        if elapsed >= room then ok (full, now)
        else
          let gained ← elapsed * icmp.PER_SECOND
          let i2 ← if gained >= room then ok full else lim.tokens + gained
          ok (i2, now)
       else ok (lim.tokens, lim.last)) ⦃ pair =>
        pair.2.val = max lim.last.val now.val ∧
        pair.1.val ≤ 10000 ∧
        pair.1.val ≤ lim.tokens.val + 10 * (pair.2.val - lim.last.val) ⦄ := by
    by_cases hgt : now > lim.last
    · simp only [hgt, ↓reduceIte, hB, hP, hC]
      have hgtv : lim.last.val < now.val := by scalar_tac
      step as ⟨el, hel⟩
      step as ⟨full, hfull⟩
      have hfv : full.val = 10000 := by rw [hfull]
      step as ⟨rm, hrm⟩
      by_cases hge : el >= rm
      · simp only [hge, ↓reduceIte, WP.spec_ok]
        have hgev : rm.val ≤ el.val := by scalar_tac
        exact ⟨by omega, by omega, by omega⟩
      · simp only [hge, ↓reduceIte]
        have hlt_el : el.val < rm.val := by scalar_tac
        step as ⟨gn, hgn⟩
        by_cases hgn_ge : gn >= rm
        · simp only [hgn_ge, ↓reduceIte, bind_ok, WP.spec_ok]
          have : rm.val ≤ gn.val := by scalar_tac
          exact ⟨by omega, by omega, by omega⟩
        · simp only [hgn_ge, ↓reduceIte]
          have hgn_lt : gn.val < rm.val := by scalar_tac
          step as ⟨sum, hsum⟩
          exact ⟨by omega, by omega, by omega⟩
    · simp only [hgt, ↓reduceIte, WP.spec_ok]
      have hlev : now.val ≤ lim.last.val := by scalar_tac
      exact ⟨by omega, htok, by omega⟩
  obtain ⟨⟨mid, last'⟩, hm_ok, hlast', hmid10, hmid_inc⟩ := ok_of_spec hrefill
  dsimp only at hlast' hmid10 hmid_inc
  have hpot_mid : ∀ t, (past.filter (fun x => decide (t ≤ x))).length * 1000 + mid.val ≤
      10000 + 10 * (last'.val - t) := by
    intro t
    by_cases htl : t ≤ lim.last.val
    · have := hpot t
      omega
    · have hempty : past.filter (fun x => decide (t ≤ x)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        have := hle x hx
        simp; omega
      rw [hempty]; simp; omega
  have hle' : ∀ x ∈ past, x ≤ last'.val := fun x hx => by have := hle x hx; omega
  have htake : icmp.Limit.take lim now ⦃ res =>
      res.2.last.val = max lim.last.val now.val ∧
      LimitInv res.2 past ∧
      (res.1 = true → lim.last.val ≤ now.val →
        LimitInv res.2 (past ++ [now.val]) ∧
          Icmp6RateLimited 10 10 ((past ++ [now.val]).map (· / 1000))) ⦄ := by
    unfold icmp.Limit.take
    rw [hm_ok]; simp only [bind_ok]
    change (if mid < icmp.COST then ok (false, ({ tokens := mid, last := last' } : icmp.Limit))
      else do let i2 ← mid - icmp.COST; ok (true, ({ tokens := i2, last := last' } : icmp.Limit))) ⦃ _ ⦄
    have hcv : icmp.COST.val = 1000 := by rw [hC]; rfl
    by_cases hlt : mid < icmp.COST
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      exact ⟨hlast', ⟨hmid10, hle', hrl, hpot_mid⟩, fun h => Bool.noConfusion h⟩
    · simp only [hlt, ↓reduceIte]
      have hge1000 : 1000 ≤ mid.val := by scalar_tac
      step as ⟨rem, hrem⟩
      have hremv : rem.val = mid.val - 1000 := by rw [hrem, hcv]
      refine ⟨hlast', ⟨by show rem.val ≤ 10000; omega, hle', hrl,
        fun t => by have := hpot_mid t; show _ + rem.val ≤ 10000 + 10 * (last'.val - t); omega⟩, ?_⟩
      intro _ hmono
      clear hm_ok hB hP hC hcv hrem hlt hmid_inc
      have hlast_eq : last'.val = now.val := by omega
      have hle_app : ∀ x ∈ past ++ [now.val], x ≤ last'.val := by
        intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hle' x hx
        · omega
      have hpot_app : ∀ t, ((past ++ [now.val]).filter (fun x => decide (t ≤ x))).length * 1000 + rem.val ≤
          10000 + 10 * (last'.val - t) := by
        intro t
        rw [List.filter_append, List.length_append]
        by_cases htn : t ≤ now.val
        · have h1 : ([now.val].filter (fun x => decide (t ≤ x))).length = 1 := by simp [htn]
          rw [h1, Nat.add_mul, Nat.one_mul, Nat.add_assoc, hremv, Nat.add_sub_of_le hge1000]
          exact hpot_mid t
        · have h0 : ([now.val].filter (fun x => decide (t ≤ x))).length = 0 := by simp [htn]
          have hempty : past.filter (fun x => decide (t ≤ x)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro x hx
            have := hle' x hx
            simp; omega
          rw [h0, hempty]; simp; omega
      have hrl_app : Icmp6RateLimited 10 10 ((past ++ [now.val]).map (· / 1000)) := by
        intro t w
        have hsub : ∀ (l : List Nat),
            ((l.map (· / 1000)).filter (fun x => decide (t ≤ x ∧ x < t + w))).length ≤
              (l.filter (fun x => decide (t * 1000 ≤ x))).length := by
          intro l
          induction l with
          | nil => simp
          | cons a rest ih =>
            simp only [List.map_cons, List.filter_cons]
            split_ifs with h1 h2
            · simp only [List.length_cons]; omega
            · exfalso
              simp only [decide_eq_true_eq] at h1 h2
              omega
            · simp only [List.length_cons]; omega
            · exact ih
        by_cases hin : t ≤ now.val / 1000 ∧ now.val / 1000 < t + w
        · have hbound := hsub (past ++ [now.val])
          have hp := hpot_app (t * 1000)
          rw [hlast_eq] at hp
          have hmul_w : (t + w) * 1000 = t * 1000 + w * 1000 := Nat.add_mul t w 1000
          have hlt_ms : now.val < t * 1000 + w * 1000 := by omega
          generalize ((past ++ [now.val]).filter (fun x => decide (t * 1000 ≤ x))).length = k at hbound hp
          generalize (((past ++ [now.val]).map (· / 1000)).filter (fun x => decide (t ≤ x ∧ x < t + w))).length = m at hbound ⊢
          omega
        · rw [List.map_append, List.filter_append, List.length_append]
          have h0 : (([now.val].map (· / 1000)).filter (fun x => decide (t ≤ x ∧ x < t + w))).length = 0 := by
            simp [hin]
          rw [h0, Nat.add_zero]
          exact hrl t w
      exact ⟨⟨by show rem.val ≤ 10000; omega, hle_app, hrl_app, hpot_app⟩, hrl_app⟩
  obtain ⟨⟨allowed, lim'⟩, hok, hrest⟩ := ok_of_spec htake
  exact ⟨allowed, lim', hok, hrest⟩

end IpLayerQueue
