import StackProofs.Top.Glue.PollIpPrepareIdleStages
import StackProofs.Lemmas.Driven.IpMemory

/-! Stage 6 (`Ip.end_slot`, `Ip.expire_loop`, `Ip.expire`) preservation and
fixed-point leaves for native `Ip.prepare` returning `none`:

1. Native ICMP ring bounds (`IpIcmpRingWf`) and IPv6 PMTU floor (`IpPmtu6Floor`),
   each implied by `IpInv`, plus `IpExpireHostFrame`.
2. Preservation of `IpExpireHostFrame`, `IpIcmpRingWf`, and `IpHeadFitsAt`
   across `v4.send`, `v4.timed_out`, `v6.send`, `v6.timed_out`, and `Ip.end_slot`.
3. Unconditional preservation and idempotence of `Ip.expire (ipMem R MB) s eff`
   (`ip_expire_post`, `ip_expire_fixed_of_unexpired`), plus `ReasmSlotsConsistent`
   upgrading to `earliest = U64.MAX ∨ eff < earliest` for `IpPrepareQuietAt`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev StackIpState (R MB : Usize) := StackDriven.IpState R MB
private abbrev StackHostState (R MB : Usize) :=
  Host (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
    (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
    (Array reasm.Slot 4#usize) (Array U8 R)
    (Array icmp.Message 4#usize) (Array U8 MB)
    (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)
private abbrev StackIcmp (R MB : Usize) :=
  icmp.Icmp (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
    (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
    (Array reasm.Slot 4#usize) (Array U8 R)
    (Array icmp.Message 4#usize) (Array U8 MB)
    (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)
private abbrev StackReasm (R MB : Usize) :=
  reasm.Reassembly (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
    (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
    (Array reasm.Slot 4#usize) (Array U8 R)
    (Array icmp.Message 4#usize) (Array U8 MB)
    (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)

section Stage6Leaves

variable {R MB : Usize}

/-- Minimal native ring-buffer bounds on `ipMem R MB`'s ICMP queue (implied by
`IpLayerQueue.Owes` in `IpInv.owed`). -/
structure IpIcmpRingWf (q : StackIcmp R MB) : Prop where
  countPos : 0 < q.count.val
  startLt : q.start.val < q.count.val
  lenLe : q.len.val ≤ q.count.val
  countLe : q.count.val ≤ 4
  bytesRoom : q.count.val * q.size.val ≤ MB.val
  sizeLe : q.size.val ≤ U32.max
  activeLen : ∀ (i : Nat), i < q.len.val →
    ∃ m, q.queue.val[(q.start.val + i) % q.count.val]? = some m ∧ m.len.val ≤ q.size.val

/-- Minimal IPv6 minimum-MTU floor on `ipMem R MB`'s PMTU6 table (implied by
`IpInv.pmax.mtu6_floor` and `IpInv.paths`). -/
structure IpPmtu6Floor (h : StackHostState R MB) : Prop where
  payloadFloor : 1240 ≤ h.payload_max.2.val
  payloadAdd : h.payload_max.2.val + 40 ≤ Usize.max
  pmtu6Entries : h.has_pmtu6 = true →
    h.path_mtu_entries.2.val ≤ 61 ∧
    ∀ (j : Nat), j < h.path_mtu_entries.2.val → ∀ (hlen : j < h.pmtu6.val.length),
      (h.pmtu6.val[j]'hlen).mtu ≠ 0#u32 → 1280 ≤ (h.pmtu6.val[j]'hlen).mtu.val

/-- `IpLayerQueue.Owes` supplies `IpIcmpRingWf`. -/
theorem ipIcmpRingWf_of_owes {q : StackIcmp R MB} {fs}
    (hOwes : IpLayerQueue.Owes (ipMem R MB) q fs) : IpIcmpRingWf q := by
  obtain ⟨ms, bs, hSl⟩ := hOwes.slices
  have hMsEq : ms = q.queue.to_slice := (Library.ok_inj hSl.queue_ref).symm
  have hBsEq : bs = q.bytes.to_slice := (Library.ok_inj hSl.bytes_ref).symm
  refine ⟨hOwes.count_pos, hOwes.start_lt, hOwes.len_le, ?_, ?_, hOwes.size_le, ?_⟩
  · have hRoom := hSl.message_room; rw [hMsEq] at hRoom; simpa [Slice.length, Array.to_slice] using hRoom
  · have hRoom := hSl.byte_room; rw [hBsEq] at hRoom; simpa [Slice.length, Array.to_slice] using hRoom
  · intro i hi
    obtain ⟨m, hm, hml, _⟩ := hSl.slots i (by rw [hOwes.frames_len]; exact hi)
    rw [hMsEq] at hm
    exact ⟨m, by simpa [Array.to_slice] using hm, hml⟩

/-- `IpInv` supplies `IpPmtu6Floor` whenever the link MTU meets the IPv6 minimum (1280). -/
theorem ipPmtu6Floor_of_ipInv
    {c : Config} {e4 : List Cidr4} {e6 : IpLayerHost.Addresses6} {g4 : List U32} {g6 : List U128}
    {s : StackIpState R MB} {q : FictionetSpec.Ip.Host.Whole.State}
    (hInv : IpLayerSend.IpInv (ipMem R MB) c e4 e6 g4 g6 s q)
    (hMtu6 : 1280 ≤ c.mtu.val) :
    IpPmtu6Floor s.host := by
  have hP6 := hInv.pmax.payload6
  have hFloor6 := hInv.pmax.mtu6_floor
  have hAddMax : s.host.payload_max.2.val + 40 ≤ Usize.max := by
    have : s.host.payload_max.2.val ≤ 65535 := by omega
    cases System.Platform.numBits_eq <;> scalar_tac
  refine ⟨by omega, hAddMax, ?_⟩
  intro _
  obtain ⟨entries, hView, hCntEq, _, hTable⟩ := hInv.pmtu
  have hEntEq : entries = s.host.pmtu6.to_slice := (Library.ok_inj hView.read).symm
  refine ⟨by have hF := hView.fits; rw [hEntEq] at hF; simpa [Slice.length, Array.to_slice] using hF, ?_⟩
  intro j hj hlen hNz
  have hMem : s.host.pmtu6.val[j]'hlen ∈ entries.val.take q.pmtu6Slots := by
    rw [hEntEq, hCntEq]
    have hj' : j < (s.host.pmtu6.val.take s.host.path_mtu_entries.2.val).length := by
      rw [List.length_take]; omega
    have hEq : (s.host.pmtu6.val.take s.host.path_mtu_entries.2.val)[j]'hj' = s.host.pmtu6.val[j]'hlen :=
      List.getElem_take
    rw [← hEq]; simpa [Array.to_slice] using List.getElem_mem hj'
  have hNzVal : (s.host.pmtu6.val[j]'hlen).mtu.val ≠ 0 :=
    fun e => hNz (UScalar.eq_of_val_eq e)
  have hBound := (hTable _ hMem hNzVal).1
  omega

/-- Host fields left untouched by `v4.timed_out`, `v6.timed_out`, `Ip.end_slot`,
and `Ip.expire`. -/
structure IpExpireHostFrame (h h' : StackHostState R MB) : Prop where
  config : h'.config = h.config
  last4 : h'.last4 = h.last4
  last6 : h'.last6 = h.last6
  payload_max : h'.payload_max = h.payload_max
  routes4_len : h'.routes4_len = h.routes4_len
  routes6_len : h'.routes6_len = h.routes6_len
  last4_until : h'.last4_until = h.last4_until
  last6_until : h'.last6_until = h.last6_until
  want_wake : h'.want_wake = h.want_wake
  pmtu6 : h'.pmtu6 = h.pmtu6
  path_mtu_entries : h'.path_mtu_entries = h.path_mtu_entries
  has_pmtu4 : h'.has_pmtu4 = h.has_pmtu4
  has_pmtu6 : h'.has_pmtu6 = h.has_pmtu6
  ident4_wake : h'.ident4_wake = h.ident4_wake

theorem IpExpireHostFrame.refl (h : StackHostState R MB) : IpExpireHostFrame h h :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem IpExpireHostFrame.trans {h1 h2 h3 : StackHostState R MB}
    (a : IpExpireHostFrame h1 h2) (b : IpExpireHostFrame h2 h3) : IpExpireHostFrame h1 h3 :=
  ⟨b.config.trans a.config, b.last4.trans a.last4, b.last6.trans a.last6,
   b.payload_max.trans a.payload_max, b.routes4_len.trans a.routes4_len,
   b.routes6_len.trans a.routes6_len, b.last4_until.trans a.last4_until,
   b.last6_until.trans a.last6_until, b.want_wake.trans a.want_wake,
   b.pmtu6.trans a.pmtu6, b.path_mtu_entries.trans a.path_mtu_entries,
   b.has_pmtu4.trans a.has_pmtu4, b.has_pmtu6.trans a.has_pmtu6,
   b.ident4_wake.trans a.ident4_wake⟩

theorem IpExpireHostFrame.pmtu6Floor {h h' : StackHostState R MB}
    (f : IpExpireHostFrame h h') (fl : IpPmtu6Floor h) : IpPmtu6Floor h' :=
  ⟨by rw [f.payload_max]; exact fl.payloadFloor,
   by rw [f.payload_max]; exact fl.payloadAdd,
   fun hp => by
     rw [f.path_mtu_entries, f.pmtu6]
     exact fl.pmtu6Entries (by rw [← f.has_pmtu6]; exact hp)⟩

/-- Extract the PMTU6 slice checked by `Host.settle_owed` together with the
1280-octet entry floor from `IpPmtu6Floor`. -/
theorem pmtu6_slice_of_floor {h : StackHostState R MB} (hFloor : IpPmtu6Floor h) :
    ∃ entries : Slice Pmtu6,
      (do
        let count := if h.has_pmtu6 then h.path_mtu_entries.2 else 0#usize
        let s ← (ipMem R MB).coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst.as_ref h.pmtu6
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Pmtu6) s
          { «end» := count }) = ok entries ∧
      (∀ (j : Nat) (hj : j < entries.val.length),
        (entries.val[j]'hj).mtu ≠ 0#u32 → 1280 ≤ (entries.val[j]'hj).mtu.val) := by
  have hRef : Array.Insts.CoreConvertAsRefSlice.as_ref h.pmtu6 = ok h.pmtu6.to_slice := rfl
  by_cases hP6 : h.has_pmtu6 = true
  · obtain ⟨hLe61, hEnt⟩ := hFloor.pmtu6Entries hP6
    obtain ⟨entries, hIdx, hVal, hLen⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
        { «end» := h.path_mtu_entries.2 } h.pmtu6.to_slice
        (by simp [Slice.length, Array.to_slice]; omega))
    have hValTake : entries.val = h.pmtu6.val.take h.path_mtu_entries.2.val := by
      simpa [List.slice_zero_j, Array.to_slice] using hVal
    refine ⟨entries, ?_, fun j hj hNz => ?_⟩
    · simp only [hP6, ↓reduceIte, Slice.index_SliceIndexRangeToUsizeSliceInst]
      change (do let s ← Array.Insts.CoreConvertAsRefSlice.as_ref h.pmtu6; _) = ok entries
      rw [hRef, bind_ok, hIdx]
    · have hjLt : j < h.path_mtu_entries.2.val := by
        have : entries.val.length = h.path_mtu_entries.2.val := hLen
        omega
      have hElem : entries.val[j]'hj = h.pmtu6.val[j]'(by simp; omega) := by
        simp only [hValTake, List.getElem_take]
      rw [hElem] at hNz ⊢; exact hEnt j hjLt (by simp; omega) hNz
  · obtain ⟨entries, hIdx, _, hLen⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
        { «end» := 0#usize } h.pmtu6.to_slice (by simp [Slice.length, Array.to_slice]))
    refine ⟨entries, ?_, fun j hj => ?_⟩
    · simp only [hP6, Bool.false_eq_true, ↓reduceIte, Slice.index_SliceIndexRangeToUsizeSliceInst]
      change (do let s ← Array.Insts.CoreConvertAsRefSlice.as_ref h.pmtu6; _) = ok entries
      rw [hRef, bind_ok, hIdx]
    · have hZero : entries.val.length = 0 := hLen
      omega

private theorem path_payload6_ge_1240
    {entries : Slice Pmtu6} {link : U32} {dst : U128} {eff expiry : U64}
    (hLink : 1240 ≤ link.val)
    (hEnt : ∀ (j : Nat) (hj : j < entries.val.length),
      (entries.val[j]'hj).mtu ≠ 0#u32 → 1280 ≤ (entries.val[j]'hj).mtu.val) :
    ∃ p : U32, path_payload6 entries link dst eff expiry = ok p ∧
      1240 ≤ p.val ∧ p.val ≤ link.val := by
  obtain ⟨p, hp, hpv⟩ := IpLayerPmtu.path_payload6_spec entries link dst eff expiry
  refine ⟨p, hp, ?_⟩
  by_cases hlive : IpLayerPmtu.holds6Spec (IpLayerPmtu.slot entries.val (dst.val % entries.length)) eff expiry
  · simp only [hlive, ↓reduceIte] at hpv
    by_cases hEmpty : entries.val.length = 0
    · have hNil : entries.val = [] := List.length_eq_zero_iff.mp hEmpty
      simp [hNil, IpLayerPmtu.slot, IpLayerPmtu.none6, IpLayerPmtu.holds6Spec] at hlive
    · have hPos : 0 < entries.val.length := Nat.pos_of_ne_zero hEmpty
      have hModLt : dst.val % entries.length < entries.val.length := Nat.mod_lt _ hPos
      have hSlot : IpLayerPmtu.slot entries.val (dst.val % entries.length) =
          entries.val[dst.val % entries.length]'hModLt := by
        simp only [IpLayerPmtu.slot, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hModLt,
          Option.getD_some]
      rw [hSlot] at hlive hpv
      have hNz : (entries.val[dst.val % entries.length]'hModLt).mtu ≠ 0#u32 := by
        intro hEq; simp [IpLayerPmtu.holds6Spec, hEq] at hlive
      have hMtu := hEnt _ hModLt hNz
      omega
  · simp only [hlive, ↓reduceIte] at hpv
    exact ⟨by omega, by omega⟩

private theorem headFits_of_len_le_1280
    {h : StackHostState R MB} {entries : Slice Pmtu6} {eff : U64}
    (hFloor : IpPmtu6Floor h)
    (hEnt : ∀ (j : Nat) (hj : j < entries.val.length),
      (entries.val[j]'hj).mtu ≠ 0#u32 → 1280 ≤ (entries.val[j]'hj).mtu.val)
    (hWf : IpIcmpRingWf h.icmp) (hPos : 0 < h.icmp.len.val)
    (hHeadLen : ∀ m, h.icmp.queue.val[h.icmp.start.val]? = some m → m.len.val ≤ 1280) :
    IpHeadFitsAt (ipMem R MB) h.icmp entries h.payload_max.2 eff h.config.path_mtu_expiry_ms.2 := by
  right
  have hMod : (h.icmp.start.val + 0) % h.icmp.count.val = h.icmp.start.val := by
    rw [Nat.add_zero]; exact Nat.mod_eq_of_lt hWf.startLt
  obtain ⟨m, hm, hmLe⟩ := hWf.activeLen 0 hPos
  rw [hMod] at hm
  have hm1280 := hHeadLen m hm
  have hStartLt4 : h.icmp.start.val < 4 := Nat.lt_of_lt_of_le hWf.startLt hWf.countLe
  have hQIdx : Slice.index_usize h.icmp.queue.to_slice h.icmp.start = ok m := by
    obtain ⟨m', hOk, hEq⟩ := Library.ok_of_spec
      (Slice.index_usize_spec h.icmp.queue.to_slice h.icmp.start
        (by simpa [Slice.length, Array.to_slice] using hStartLt4))
    have hEq' : m' = h.icmp.queue.val[h.icmp.start.val]'(by simp; omega) := by
      simpa [Array.to_slice] using hEq
    have hSome : some m = some m' := by
      rw [← hm, hEq']; exact List.getElem?_eq_getElem (by simp; omega)
    cases Option.some.inj hSome
    exact hOk
  have hEndMax : h.icmp.start.val * h.icmp.size.val + m.len.val ≤ MB.val := by
    have hStep : (h.icmp.start.val + 1) * h.icmp.size.val ≤ h.icmp.count.val * h.icmp.size.val :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hWf.startLt)
    rw [Nat.add_mul, Nat.one_mul] at hStep; have := hWf.bytesRoom; omega
  obtain ⟨fr, hFr, hFrVal⟩ := Library.ok_of_spec
    (Usize.mul_spec (x := h.icmp.start) (y := h.icmp.size) (by scalar_tac))
  obtain ⟨en, hEn, hEnVal⟩ := Library.ok_of_spec
    (Usize.add_spec (x := fr) (y := m.len) (by scalar_tac))
  obtain ⟨first, hSlice, hFirstVal, hFirstLen⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
      { start := fr, «end» := en } h.icmp.bytes.to_slice (by scalar_tac)
      (by simp [Slice.length, Array.to_slice]; omega))
  have hFirstOk : icmp.Icmp.first_bytes (ipMem R MB) h.icmp = ok first := by
    unfold icmp.Icmp.first_bytes icmp.Icmp.message_bytes
    change (do let s ← ok h.icmp.queue.to_slice; _) = ok first
    rw [bind_ok, hQIdx, bind_ok, hFr, bind_ok]
    change (do let s1 ← ok h.icmp.bytes.to_slice; _) = ok first
    rw [bind_ok, hEn, bind_ok, Slice.index_SliceIndexRangeUsizeSliceInst, hSlice]
  have hFirstLenEq : first.length = m.len.val := by dsimp only at hFirstLen; omega
  obtain ⟨hDLen, _⟩ := IpLayerQueue.length_u32_ok m.len (by have := hWf.sizeLe; omega)
  have hFront : ∃ o, icmp.Icmp.front (ipMem R MB) h.icmp = ok o := by
    have hNz : h.icmp.len ≠ 0#usize := fun e => by rw [e] at hPos; cases hPos
    let hd0 : layer.Header (fictionet_interface_packets.Frame U32) :=
      { len := m.len,
        requested := { next_hop := m.hop, bytes := UScalar.cast .U32 m.len, tos := 0#u8 },
        least := 0#usize }
    refine ⟨some hd0, ?_⟩
    unfold icmp.Icmp.front icmp.Icmp.first
    simp only [hNz, ↓reduceIte]
    rw [show Array.Insts.CoreConvertAsRefSlice.as_ref h.icmp.queue = ok h.icmp.queue.to_slice from rfl,
      bind_ok, hQIdx, bind_ok, hDLen, bind_ok, bind_ok]
  obtain ⟨oFront, hFront⟩ := hFront
  obtain ⟨o6, hFix, _⟩ := Library.ok_of_spec (Ipv6Write.ipv6_fixed_read Ipv6Walk.C first)
  refine ⟨first, oFront, hFirstOk, ?_, hFront⟩
  rw [hFix, bind_ok]
  cases o6 with
  | none => rfl
  | some f =>
    dsimp only
    obtain ⟨p, hP, hPGe, hPLe⟩ := path_payload6_ge_1240 (dst := f.destination)
      (eff := eff) (expiry := h.config.path_mtu_expiry_ms.2) hFloor.payloadFloor hEnt
    rw [hP, bind_ok]; simp only [lift, bind_ok]
    have hCastVal : (UScalar.cast .Usize p).val = p.val := by
      have : p.val ≤ Usize.max := by have := hFloor.payloadAdd; omega
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
    have h40 : (40#usize).val = 40 := rfl
    obtain ⟨i3, hAdd, hAddVal⟩ := Library.ok_of_spec
      (Usize.add_spec (x := UScalar.cast .Usize p) (y := 40#usize)
        (by have := hFloor.payloadAdd; omega))
    rw [hAdd, bind_ok]
    have hLe : Slice.len first ≤ i3 := by show first.length ≤ i3.val; omega
    simp [hLe]

private theorem slice_disjoint_setSlice {l rep : List U8} {a b c : Nat}
    (hab : a ≤ b) (hb : b ≤ l.length) (hrep : c + rep.length ≤ l.length)
    (hdisj : b ≤ c ∨ c + rep.length ≤ a) :
    (l.setSlice! c rep).slice a b = l.slice a b := by
  apply List.ext_getElem
  · rw [List.slice_length, List.slice_length, List.length_setSlice!]
  · intro i hi1 hi2
    have hi : i < b - a := by rw [List.slice_length, List.length_setSlice!] at hi1; omega
    have hSetLen : (l.setSlice! c rep).length = l.length := List.length_setSlice! l c rep
    rw [List.getElem_slice, List.getElem_slice]
    · have hIdx : a + i < c ∨ c + rep.length ≤ a + i := by omega
      have hSetEq : l.setSlice! c rep = l.take c ++ rep ++ l.drop (c + rep.length) := by
        rw [List.setSlice!, Nat.min_eq_left (by omega), List.take_length]
      simp only [hSetEq]
      rcases hIdx with hlt | hge
      · rw [List.getElem_append_left (by rw [List.length_append, List.length_take]; omega),
          List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take]
      · rw [List.getElem_append_right (by rw [List.length_append, List.length_take]; omega),
          List.getElem_drop]
        congr 1; rw [List.length_append, List.length_take]; omega
    · exact ⟨hb, by omega⟩
    · exact ⟨by rw [hSetLen]; exact hb, by omega⟩

theorem icmp_slot_push_keeps_head
    {h : StackHostState R MB} {entries : Slice Pmtu6} {eff : U64}
    {q1 q2 : StackIcmp R MB} {o1 : Option (Slice U8)}
    {back : Option (Slice U8) → StackIcmp R MB}
    (hFloor : IpPmtu6Floor h)
    (hEnt : ∀ (j : Nat) (hj : j < entries.val.length),
      (entries.val[j]'hj).mtu ≠ 0#u32 → 1280 ≤ (entries.val[j]'hj).mtu.val)
    (hWf : IpIcmpRingWf h.icmp)
    (hHead : IpHeadFitsAt (ipMem R MB) h.icmp entries h.payload_max.2 eff h.config.path_mtu_expiry_ms.2)
    (hSlot : icmp.Icmp.slot (ipMem R MB) h.icmp = ok (o1, back))
    (hStep :
      (o1 = none ∧ q2 = back none) ∨
      (∃ sl sl', o1 = some sl ∧ sl'.length = sl.length ∧ q1 = back (some sl') ∧
        (q2 = q1 ∨ ∃ len hop, len.val ≤ sl.length ∧ len.val ≤ 1280 ∧
          icmp.Icmp.push (ipMem R MB) q1 len hop = ok q2))) :
    IpIcmpRingWf q2 ∧
    IpHeadFitsAt (ipMem R MB) q2 entries h.payload_max.2 eff h.config.path_mtu_expiry_ms.2 := by
  unfold icmp.Icmp.slot at hSlot
  obtain ⟨at', hNext, hSlot⟩ := Library.bind_ok_inv hSlot
  by_cases hFull : at' = h.icmp.count
  · simp only [hFull, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hSlot
    obtain ⟨rfl, rfl⟩ := hSlot
    rcases hStep with ⟨_, rfl⟩ | ⟨_, _, hImp, _⟩
    · exact ⟨hWf, hHead⟩
    · cases hImp
  · simp only [hFull, ↓reduceIte] at hSlot
    obtain ⟨fr, hFr, hSlot⟩ := Library.bind_ok_inv hSlot
    obtain ⟨⟨s, asMutBack⟩, hMut, hSlot⟩ := Library.bind_ok_inv hSlot
    obtain ⟨en, hEn, hSlot⟩ := Library.bind_ok_inv hSlot
    obtain ⟨⟨s1, idxBack⟩, hIdx, hSlot⟩ := Library.bind_ok_inv hSlot
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hSlot)
    rcases hStep with ⟨hImp, _⟩ | ⟨sl, sl', hSome, hLenEq, rfl, hTail⟩
    · cases hImp
    · cases Option.some.inj hSome
      have hAt : h.icmp.len.val < h.icmp.count.val ∧
          at'.val = (h.icmp.start.val + h.icmp.len.val) % h.icmp.count.val ∧
          at'.val < h.icmp.count.val := by
        unfold icmp.Icmp.next at hNext
        by_cases hGe : h.icmp.len >= h.icmp.count
        · simp only [hGe, ↓reduceIte, ok.injEq] at hNext; exact (hFull hNext.symm).elim
        · simp only [hGe, ↓reduceIte] at hNext
          have hLt : h.icmp.len.val < h.icmp.count.val := Nat.lt_of_not_ge hGe
          obtain ⟨sum, hSum, hNext⟩ := Library.bind_ok_inv hNext
          have hSumV : sum.val = h.icmp.start.val + h.icmp.len.val := by
            obtain ⟨z, hZ, hVal⟩ := Library.ok_of_spec
              (Usize.add_spec (x := h.icmp.start) (y := h.icmp.len)
                (by have := hWf.startLt; have := hWf.countLe; scalar_tac))
            cases Library.ok_inj (hSum.symm.trans hZ); exact hVal
          by_cases hWrap : sum >= h.icmp.count
          · simp only [hWrap, ↓reduceIte] at hNext
            have hWrapLe : h.icmp.count.val ≤ sum.val := hWrap
            have hSubV : at'.val = sum.val - h.icmp.count.val := by
              obtain ⟨z, hZ, hVal⟩ := Library.ok_of_spec
                (Usize.sub_spec (x := sum) (y := h.icmp.count) (by scalar_tac))
              cases Library.ok_inj (hNext.symm.trans hZ); exact hVal.1
            have hMod : (h.icmp.start.val + h.icmp.len.val) % h.icmp.count.val =
                h.icmp.start.val + h.icmp.len.val - h.icmp.count.val := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by have := hWf.startLt; omega)]
            exact ⟨hLt, by omega, by have := hWf.startLt; omega⟩
          · simp only [hWrap, ↓reduceIte, ok.injEq] at hNext; subst hNext
            have hSumLt : sum.val < h.icmp.count.val := Nat.lt_of_not_ge hWrap
            exact ⟨hLt, by rw [← hSumV, Nat.mod_eq_of_lt hSumLt], hSumLt⟩
      have hFrV : fr.val = at'.val * h.icmp.size.val := by
        obtain ⟨z, hZ, hVal⟩ := Library.ok_of_spec
          (Usize.mul_spec (x := at') (y := h.icmp.size)
            (by have : at'.val * h.icmp.size.val ≤ h.icmp.count.val * h.icmp.size.val :=
                  Nat.mul_le_mul_right _ (Nat.le_of_lt hAt.2.2)
                have := hWf.bytesRoom; scalar_tac))
        cases Library.ok_inj (hFr.symm.trans hZ); exact hVal
      have hEnV : en.val = fr.val + h.icmp.size.val := by
        obtain ⟨z, hZ, hVal⟩ := Library.ok_of_spec
          (Usize.add_spec (x := fr) (y := h.icmp.size)
            (by have : (at'.val + 1) * h.icmp.size.val ≤ h.icmp.count.val * h.icmp.size.val :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, Nat.one_mul] at this; have := hWf.bytesRoom; scalar_tac))
        cases Library.ok_inj (hEn.symm.trans hZ); exact hVal
      obtain ⟨sRef, backRef, hRefEq, hMutEq, hBackRef⟩ :=
        (StackDriven.ipMem_laws (R := R) (MB := MB)).lawB h.icmp.bytes
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (hMut.symm.trans hMutEq))
      have hS : s = h.icmp.bytes.to_slice := (Library.ok_inj hRefEq).symm
      have hEnLeS : en.val ≤ s.length := by
        rw [hS]
        have hStep : (at'.val + 1) * h.icmp.size.val ≤ h.icmp.count.val * h.icmp.size.val :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at hStep
        have := hWf.bytesRoom; simp [Slice.length, Array.to_slice]; omega
      obtain ⟨sl0, idxBack0, hIdxOk, hIdxSpec⟩ := IpLayerWire.slice_range_mut_ok s { start := fr, «end» := en }
        (by change fr.val ≤ en.val; omega) hEnLeS
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (hIdx.symm.trans hIdxOk))
      have hSlLen : s1.length = h.icmp.size.val := by rw [hIdxSpec.length_eq]; dsimp only; omega
      have hBackVal : (idxBack sl').val = s.val.setSlice! fr.val sl'.val := hIdxSpec.back_eq sl'
      have hBackLen : (idxBack sl').length = s.length := by
        rw [Slice.length, hBackVal, List.length_setSlice!]
      have hBytesRef : (ipMem R MB).coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref
          (asMutBack (idxBack sl')) = ok (idxBack sl') := hBackRef (idxBack sl') hBackLen
      have hWf1 : IpIcmpRingWf (R := R) (MB := MB) { h.icmp with bytes := asMutBack (idxBack sl') } :=
        ⟨hWf.countPos, hWf.startLt, hWf.lenLe, hWf.countLe, hWf.bytesRoom, hWf.sizeLe, hWf.activeLen⟩
      have hHeadKeep : ∀ (q' : StackIcmp R MB),
          q'.bytes = asMutBack (idxBack sl') → q'.start = h.icmp.start →
          q'.size = h.icmp.size → q'.count = h.icmp.count →
          0 < h.icmp.len.val → q'.len ≠ 0#usize →
          q'.queue.val[h.icmp.start.val]? = h.icmp.queue.val[h.icmp.start.val]? →
          IpHeadFitsAt (ipMem R MB) q' entries h.payload_max.2 eff h.config.path_mtu_expiry_ms.2 := by
        intro q' hB hSt hSz hCnt hPos hNz' hQ0
        rcases hHead with hZ | ⟨first, oF, hFirst, hCheck, hFront⟩
        · rw [hZ] at hPos; cases hPos
        · right
          have hAtNe : at'.val ≠ h.icmp.start.val := by
            intro hEq; rw [hAt.2.1] at hEq
            have : h.icmp.len.val % h.icmp.count.val = 0 := by
              by_cases hWrap : h.icmp.start.val + h.icmp.len.val < h.icmp.count.val
              · rw [Nat.mod_eq_of_lt hWrap] at hEq; omega
              · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by have := hWf.startLt; omega)] at hEq
                omega
            rw [Nat.mod_eq_of_lt hAt.1] at this; omega
          have hMod0 : (h.icmp.start.val + 0) % h.icmp.count.val = h.icmp.start.val := by
            rw [Nat.add_zero]; exact Nat.mod_eq_of_lt hWf.startLt
          obtain ⟨m, hm, hmLe⟩ := hWf.activeLen 0 hPos
          rw [hMod0] at hm
          have hStartLt4 : h.icmp.start.val < 4 := Nat.lt_of_lt_of_le hWf.startLt hWf.countLe
          have hQIdx : Slice.index_usize h.icmp.queue.to_slice h.icmp.start = ok m := by
            obtain ⟨m', hOk, hEq⟩ := Library.ok_of_spec
              (Slice.index_usize_spec h.icmp.queue.to_slice h.icmp.start
                (by simpa [Slice.length, Array.to_slice] using hStartLt4))
            have hEq' : m' = h.icmp.queue.val[h.icmp.start.val]'(by simp; omega) := by
              simpa [Array.to_slice] using hEq
            have hSome : some m = some m' := by
              rw [← hm, hEq']; exact List.getElem?_eq_getElem (by simp; omega)
            cases Option.some.inj hSome
            exact hOk
          have hQIdx' : Slice.index_usize q'.queue.to_slice q'.start = ok m := by
            rw [hSt]
            obtain ⟨m', hOk, hEq⟩ := Library.ok_of_spec
              (Slice.index_usize_spec q'.queue.to_slice h.icmp.start
                (by simpa [Slice.length, Array.to_slice] using hStartLt4))
            have hm' : q'.queue.val[h.icmp.start.val]? = some m := hQ0.trans hm
            have hEq' : m' = q'.queue.val[h.icmp.start.val]'(by simp; omega) := by
              simpa [Array.to_slice] using hEq
            have hSome : some m = some m' := by
              rw [← hm', hEq']; exact List.getElem?_eq_getElem (by simp; omega)
            cases Option.some.inj hSome
            exact hOk
          unfold icmp.Icmp.first_bytes icmp.Icmp.message_bytes at hFirst
          change (do let sq ← ok h.icmp.queue.to_slice; _) = ok first at hFirst
          rw [bind_ok, hQIdx, bind_ok] at hFirst
          obtain ⟨fr0, hFr0, hFirst⟩ := Library.bind_ok_inv hFirst
          change (do let sb ← ok h.icmp.bytes.to_slice; _) = ok first at hFirst
          rw [bind_ok] at hFirst
          obtain ⟨en0, hEn0, hFirst⟩ := Library.bind_ok_inv hFirst
          have hFr0V : fr0.val = h.icmp.start.val * h.icmp.size.val := by
            obtain ⟨z, hZ, hVal⟩ := Library.ok_of_spec
              (Usize.mul_spec (x := h.icmp.start) (y := h.icmp.size)
                (by have : h.icmp.start.val * h.icmp.size.val ≤ h.icmp.count.val * h.icmp.size.val :=
                      Nat.mul_le_mul_right _ (Nat.le_of_lt hWf.startLt)
                    have := hWf.bytesRoom; scalar_tac))
            cases Library.ok_inj (hFr0.symm.trans hZ); exact hVal
          have hEn0V : en0.val = fr0.val + m.len.val := by
            obtain ⟨z, hZ, hVal⟩ := Library.ok_of_spec
              (Usize.add_spec (x := fr0) (y := m.len)
                (by have : (h.icmp.start.val + 1) * h.icmp.size.val ≤ h.icmp.count.val * h.icmp.size.val :=
                      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hWf.startLt)
                    rw [Nat.add_mul, Nat.one_mul] at this; have := hWf.bytesRoom; scalar_tac))
            cases Library.ok_inj (hEn0.symm.trans hZ); exact hVal
          have hEn0LeS : en0.val ≤ h.icmp.bytes.to_slice.length := by
            have hStep : (h.icmp.start.val + 1) * h.icmp.size.val ≤ h.icmp.count.val * h.icmp.size.val :=
              Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hWf.startLt)
            rw [Nat.add_mul, Nat.one_mul] at hStep; have := hWf.bytesRoom
            simp [Slice.length, Array.to_slice]; omega
          have hFirstVal : first.val = s.val.slice fr0.val en0.val := by
            obtain ⟨f0, hF0, hF0V, _⟩ := Library.ok_of_spec
              (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
                { start := fr0, «end» := en0 } h.icmp.bytes.to_slice
                (by change fr0.val ≤ en0.val; omega) hEn0LeS)
            rw [Slice.index_SliceIndexRangeUsizeSliceInst] at hFirst
            cases Library.ok_inj (hF0.symm.trans hFirst); rw [hS]; exact hF0V
          obtain ⟨first', hF', hF'V, _⟩ := Library.ok_of_spec
            (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
              { start := fr0, «end» := en0 } (idxBack sl') (by change fr0.val ≤ en0.val; omega)
              (by rw [hBackLen, hS]; exact hEn0LeS))
          have hDisj : en0.val ≤ fr.val ∨ fr.val + sl'.val.length ≤ fr0.val := by
            have hSl'L : sl'.val.length = h.icmp.size.val := by simpa [Slice.length] using hLenEq.trans hSlLen
            by_cases hLt : h.icmp.start.val < at'.val
            · left; have : (h.icmp.start.val + 1) * h.icmp.size.val ≤ at'.val * h.icmp.size.val :=
                Nat.mul_le_mul_right _ (by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
            · right; have : (at'.val + 1) * h.icmp.size.val ≤ h.icmp.start.val * h.icmp.size.val :=
                Nat.mul_le_mul_right _ (by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
          have hFirstEq : first' = first := by
            rw [Slice.eq_iff, hF'V, hBackVal, hFirstVal]
            dsimp only
            exact slice_disjoint_setSlice (by omega)
              (by rw [hS]; simpa [Slice.length] using hEn0LeS)
              (by have hSl'L : sl'.val.length = h.icmp.size.val := by
                    simpa [Slice.length] using hLenEq.trans hSlLen
                  have : en.val ≤ s.val.length := hEnLeS; omega) hDisj
          have hFirst' : icmp.Icmp.first_bytes (ipMem R MB) q' = ok first := by
            unfold icmp.Icmp.first_bytes icmp.Icmp.message_bytes
            change (do let sq ← ok q'.queue.to_slice; _) = ok first
            rw [bind_ok, hQIdx', bind_ok, hSt, hSz, hFr0, bind_ok, hB, hBytesRef, bind_ok, hEn0,
              bind_ok, Slice.index_SliceIndexRangeUsizeSliceInst, hF', hFirstEq]
          have hFront' : icmp.Icmp.front (ipMem R MB) q' = ok oF := by
            have hNz : h.icmp.len ≠ 0#usize := fun e => by rw [e] at hPos; cases hPos
            unfold icmp.Icmp.front icmp.Icmp.first at hFront ⊢
            simp only [hNz, ↓reduceIte] at hFront; simp only [hNz', ↓reduceIte]
            rw [show Array.Insts.CoreConvertAsRefSlice.as_ref h.icmp.queue = ok h.icmp.queue.to_slice from rfl,
              bind_ok, hQIdx, bind_ok] at hFront
            rw [show Array.Insts.CoreConvertAsRefSlice.as_ref q'.queue = ok q'.queue.to_slice from rfl,
              bind_ok, hQIdx', bind_ok]
            exact hFront
          exact ⟨first, oF, hFirst', hCheck, hFront'⟩
      rcases hTail with rfl | ⟨len, hop, hLenSl, hLen1280, hPush⟩
      · refine ⟨hWf1, ?_⟩
        by_cases hPos : 0 < h.icmp.len.val
        · exact hHeadKeep _ rfl rfl rfl rfl hPos (fun e => by rw [e] at hPos; cases hPos) rfl
        · exact Or.inl (UScalar.eq_of_val_eq (by change h.icmp.len.val = 0; omega))
      · unfold icmp.Icmp.push at hPush
        change (do let a ← icmp.Icmp.next (ipMem R MB) h.icmp; _) = ok q2 at hPush
        rw [hNext, bind_ok, ite_eq_right hFull] at hPush
        obtain ⟨⟨sq, qBack⟩, hQMut, hPush⟩ := Library.bind_ok_inv hPush
        obtain ⟨sq1, hUpd, hPush⟩ := Library.bind_ok_inv hPush
        obtain ⟨newLen, hAddLen, hPush⟩ := Library.bind_ok_inv hPush
        cases Library.ok_inj hPush
        obtain ⟨sqRef, qBackRef, hQRefEq, hQMutEq, hQBackRef⟩ :=
          (StackDriven.ipMem_laws (R := R) (MB := MB)).lawM h.icmp.queue
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (hQMut.symm.trans hQMutEq))
        have hSq : sq = h.icmp.queue.to_slice := (Library.ok_inj hQRefEq).symm
        obtain ⟨sq1', hUpdOk, hUpdVal⟩ := Library.ok_of_spec
          (Slice.update_spec sq at' ⟨len, hop⟩
            (by rw [hSq]; have := hWf.countLe; simp [Slice.length, Array.to_slice]; omega))
        cases Library.ok_inj (hUpd.symm.trans hUpdOk)
        have hSq1Len : sq1.length = sq.length := by
          rw [hUpdVal]; simp [Slice.length, Slice.set]
        have hNewQVal : (qBack sq1).val = h.icmp.queue.val.set at'.val ⟨len, hop⟩ := by
          have hEq : (qBack sq1).to_slice = sq1 := Library.ok_inj (hQBackRef sq1 hSq1Len)
          have hValEq := congrArg Slice.val hEq
          simpa [Array.to_slice, hUpdVal, Slice.set, Slice.setAtNat, Slice.from_val, hSq] using hValEq
        have hNewLenV : newLen.val = h.icmp.len.val + 1 := by
          obtain ⟨z, hZ, hVal⟩ := Library.ok_of_spec
            (Usize.add_spec (x := h.icmp.len) (y := 1#usize) (by have := hWf.countLe; scalar_tac))
          cases Library.ok_inj (hAddLen.symm.trans hZ); exact hVal
        have hWf2 : IpIcmpRingWf (R := R) (MB := MB)
            { h.icmp with queue := qBack sq1, bytes := asMutBack (idxBack sl'), len := newLen } := by
          refine ⟨hWf.countPos, hWf.startLt, by change newLen.val ≤ h.icmp.count.val; omega,
            hWf.countLe, hWf.bytesRoom, hWf.sizeLe, ?_⟩
          intro i hi; dsimp only at hi ⊢; rw [hNewQVal]
          by_cases hiOld : i < h.icmp.len.val
          · have hNe : (h.icmp.start.val + i) % h.icmp.count.val ≠ at'.val := by
              intro hEq; rw [hAt.2.1] at hEq
              by_cases h1 : h.icmp.start.val + i < h.icmp.count.val <;>
                by_cases h2 : h.icmp.start.val + h.icmp.len.val < h.icmp.count.val
              · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hEq; omega
              · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega),
                  Nat.mod_eq_of_lt (by have := hWf.startLt; omega)] at hEq; omega
              · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by have := hWf.startLt; omega),
                  Nat.mod_eq_of_lt h2] at hEq; omega
              · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by have := hWf.startLt; omega),
                  Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by have := hWf.startLt; omega)] at hEq; omega
            rw [List.getElem?_set_ne hNe.symm]; exact hWf.activeLen i hiOld
          · have hiEq : i = h.icmp.len.val := by omega
            subst hiEq; rw [← hAt.2.1, List.getElem?_set_self (by have := hWf.countLe; simp; omega)]
            exact ⟨⟨len, hop⟩, rfl, by change len.val ≤ h.icmp.size.val; omega⟩
        refine ⟨hWf2, ?_⟩
        by_cases hPos : 0 < h.icmp.len.val
        · have hAtNe : h.icmp.start.val ≠ at'.val := by
            intro hEq; rw [hAt.2.1] at hEq
            by_cases hW : h.icmp.start.val + h.icmp.len.val < h.icmp.count.val
            · rw [Nat.mod_eq_of_lt hW] at hEq; omega
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by have := hWf.startLt; omega)] at hEq; omega
          exact hHeadKeep _ rfl rfl rfl rfl hPos
            (fun e => by
              have h0 : newLen.val = 0 := by simpa using congrArg UScalar.val e
              omega)
            (by dsimp only; rw [hNewQVal, List.getElem?_set_ne hAtNe.symm])
        · have hAtSt : at'.val = h.icmp.start.val := by
            rw [hAt.2.1, show h.icmp.len.val = 0 by omega, Nat.add_zero, Nat.mod_eq_of_lt hWf.startLt]
          exact headFits_of_len_le_1280
            (h := { h with icmp := { h.icmp with queue := qBack sq1, bytes := asMutBack (idxBack sl'), len := newLen } })
            ⟨hFloor.payloadFloor, hFloor.payloadAdd, hFloor.pmtu6Entries⟩ hEnt hWf2
            (by change 0 < newLen.val; omega) (fun m hm => by
              change (qBack sq1).val[h.icmp.start.val]? = some m at hm
              rw [hNewQVal, ← hAtSt, List.getElem?_set_self (by have := hWf.countLe; simp; omega)] at hm
              cases Option.some.inj hm; exact hLen1280)

theorem range_to_back_len {place out : Slice U8} {len : Usize}
    {back : Slice U8 → Slice U8}
    (hLen : len.val ≤ place.length)
    (hIdx : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      place { «end» := len } = ok (out, back)) :
    ∀ x : Slice U8, (back x).length = place.length := by
  obtain ⟨_, _, hOk, hSpec⟩ := IpLayerWire.slice_to_mut_ok place { «end» := len } hLen
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (hOk.symm.trans hIdx))
  intro x
  simpa [Slice.length, List.length_setSlice!] using congrArg List.length (hSpec.back_eq x)


end Stage6Leaves

#print axioms ipIcmpRingWf_of_owes
#print axioms ipPmtu6Floor_of_ipInv
#print axioms IpExpireHostFrame.refl
#print axioms IpExpireHostFrame.trans
#print axioms IpExpireHostFrame.pmtu6Floor
#print axioms pmtu6_slice_of_floor
#print axioms icmp_slot_push_keeps_head
#print axioms range_to_back_len

end StackGlue.Poll
