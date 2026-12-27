import UdpLayer.Effect.SocketBind
import UdpLayer.Effect.SameFamily
import UdpLayer.Lemmas.Sim.Readings
import UdpLayer.Lemmas.Rfc.OtherAddr
import UdpLayer.Record.Build.BindRequest
import UdpLayer.Record.Build.ReceivePort
import UdpLayer.Effect.EphemeralDraw
import UdpLayer.Record.Clause.Host
import UdpLayer.Effect.Own
import UdpLayer.Effect.MatchesRemote
import UdpLayer.Effect.SocketReceivePort

/-! # Bind: what the step reads

A free row and a clashing port (`Free`, `Clash`), `own_spec` (the host's own
addresses), the socket slot count across a row written back
(`udpSlotCount_*`), and the loops of `Udp::bind` that find a free row, a port
overlap and an ephemeral port (RFC 6056 Algorithm 1, `select_ephemeral_spec`). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue UdpEffect
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)
  (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P))

/-- A free socket: one bound to no port. -/
def Free (t : R) (j : Usize) :
    Prop :=
  ∃ s, rowsI.row t j = ok (some s) ∧ s.port = 0#u16

/-- A bound socket whose receive port overlaps the one `req` asks for. -/
def Clash (t : R)
    (req : fictionet_interface_datagrams_with_ports.BindRequest) (j : Usize) : Prop :=
  ∃ s, rowsI.row t j = ok (some s) ∧ s.port ≠ 0#u16 ∧
    (portOfSock s).Overlaps (bindOf req).receivePort

theorem max_val : core.num.Usize.MAX.val = Usize.max := UScalar.ofNatCore_val_eq _

theorem usize_succ (at' count : Usize) (h : at'.val < count.val) :
    ∃ at1 : Usize, at' + 1#usize = ok at1 ∧ at1.val = at'.val + 1 := by
  have := Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac)
  obtain ⟨v, hv, hvv⟩ := ok_of_spec this
  exact ⟨v, hv, by simpa using hvv⟩

theorem to_from_u32 (a : Std.Array U8 4#usize) :
    core.num.U32.to_be_bytes (core.num.U32.from_be_bytes a) = a := by
  apply Std.Array.ext
  rw [CodecMeaning.u32_to_be_bytes, CodecMeaning.u32_from_be_bytes]
  have h := Wire.beBytes_beNat a.val
  rw [a.property] at h
  exact h

theorem to_from_u128 (a : Std.Array U8 16#usize) :
    core.num.U128.to_be_bytes (core.num.U128.from_be_bytes a) = a := by
  apply Std.Array.ext
  rw [CodecMeaning.u128_to_be_bytes, CodecMeaning.u128_from_be_bytes]
  have h := Wire.beBytes_beNat a.val
  rw [a.property] at h
  exact h

theorem matches_remote_spec (rem : Option (fictionet_core.addresses.Address × U16))
    (dst : fictionet_core.addresses.Address) (dp : U16) :
    ∃ b, matches_remote rem dst dp = ok b ∧
      (b = true ↔ match remoteOf rem with
        | none => True
        | some (ra, rp) => ra.octets = addrOcts dst ∧ rp = dp.val) := by
  cases rem with
  | none => exact ⟨true, matches_remote_of_run .unconnected, by simp [remoteOf]⟩
  | some p =>
    rcases p with ⟨a, port⟩
    obtain ⟨b, hb, hbv⟩ := bound_to_some a dst
    refine ⟨(port = dp) && b, matches_remote_of_run (.connected hb), ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, hbv, remoteOf, Option.map_some,
      toAddress_octets', u16_val_inj]
    exact ⟨fun ⟨hp, ha⟩ => ⟨by rw [ha], hp⟩, fun ⟨ha, hp⟩ => ⟨hp, addrOcts_inj ha⟩⟩

/-- An IPv4 address is one `c` names: the interface's, or a nonzero one among
the host's other addresses. -/
theorem mem_listedAddressesOf_v4 (c : Cfg) (o : Std.Array U8 4#usize) :
    toAddress (.V4 o) ∈ listedAddressesOf c ↔
      (c.s4 ≠ 0#u32 ∧ core.num.U32.from_be_bytes o = c.s4) ∨
      (core.num.U32.from_be_bytes o ≠ 0#u32 ∧ core.num.U32.from_be_bytes o ∈ c.addrs.v4.val) := by
  unfold listedAddressesOf
  constructor
  · intro h
    simp only [List.mem_append, List.mem_map, List.mem_filter, bne_iff_ne, ne_eq] at h
    rcases h with (((h4 | h6) | ⟨x, ⟨hx, hx0⟩, he⟩) | ⟨x, -, he⟩)
    · left
      by_cases hc4 : c.s4 = 0#u32
      · simp [hc4] at h4
      · simp only [hc4, ↓reduceIte, List.mem_singleton, toAddress_inj_iff,
          fictionet_core.addresses.Address.V4.injEq] at h4
        exact ⟨hc4, by rw [h4, from_to_u32]⟩
    · exfalso
      by_cases hc6 : c.s6 = 0#u128
      · simp [hc6] at h6
      · simp [hc6] at h6
    · right
      simp only [toAddress_inj_iff, fictionet_core.addresses.Address.V4.injEq] at he
      subst he
      rw [from_to_u32]; exact ⟨hx0, hx⟩
    · simp at he
  · rintro (⟨hc4, he⟩ | ⟨h0, hm⟩)
    · refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))
      simp only [hc4, ↓reduceIte, List.mem_singleton]
      rw [← he, to_from_u32]
    · refine List.mem_append_left _ (List.mem_append_right _ ?_)
      exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hm, by simpa using h0⟩, by rw [to_from_u32]⟩

/-- The same for IPv6. -/
theorem mem_listedAddressesOf_v6 (c : Cfg) (o : Std.Array U8 16#usize) :
    toAddress (.V6 o) ∈ listedAddressesOf c ↔
      (c.s6 ≠ 0#u128 ∧ core.num.U128.from_be_bytes o = c.s6) ∨
      (core.num.U128.from_be_bytes o ≠ 0#u128 ∧ core.num.U128.from_be_bytes o ∈ c.addrs.v6.val) := by
  unfold listedAddressesOf
  constructor
  · intro h
    simp only [List.mem_append, List.mem_map, List.mem_filter, bne_iff_ne, ne_eq] at h
    rcases h with (((h4 | h6) | ⟨x, -, he⟩) | ⟨x, ⟨hx, hx0⟩, he⟩)
    · exfalso
      by_cases hc4 : c.s4 = 0#u32
      · simp [hc4] at h4
      · simp [hc4] at h4
    · left
      by_cases hc6 : c.s6 = 0#u128
      · simp [hc6] at h6
      · simp only [hc6, ↓reduceIte, List.mem_singleton, toAddress_inj_iff,
          fictionet_core.addresses.Address.V6.injEq] at h6
        exact ⟨hc6, by rw [h6, from_to_u128]⟩
    · simp at he
    · right
      simp only [toAddress_inj_iff, fictionet_core.addresses.Address.V6.injEq] at he
      subst he
      rw [from_to_u128]; exact ⟨hx0, hx⟩
  · rintro (⟨hc6, he⟩ | ⟨h0, hm⟩)
    · refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
      simp only [hc6, ↓reduceIte, List.mem_singleton]
      rw [← he, to_from_u128]
    · refine List.mem_append_right _ ?_
      exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hm, by simpa using h0⟩, by rw [to_from_u128]⟩

/-- `everyUnicast` holds exactly the addresses that are not zero and not a
group address. -/
theorem mem_everyUnicast (a : fictionet_core.addresses.Address) : a ∈ everyUnicast () ↔ Unicast a := by
  unfold everyUnicast
  cases a with
  | V4 o =>
    simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_ofFn, Bool.and_eq_true, bne_iff_ne,
      ne_eq, Bool.not_eq_true', fictionet_core.addresses.Address.V4.injEq, reduceCtorEq, and_false,
      exists_false, or_false, Unicast]
    constructor
    · rintro ⟨x, ⟨-, h0, hg⟩, rfl⟩
      rw [from_to_u32]; exact ⟨h0, hg⟩
    · rintro ⟨h0, hg⟩
      exact ⟨_, ⟨⟨(core.num.U32.from_be_bytes o).bv.toFin, rfl⟩, h0, hg⟩, to_from_u32 o⟩
  | V6 o =>
    simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_ofFn, Bool.and_eq_true, bne_iff_ne,
      ne_eq, Bool.not_eq_true', fictionet_core.addresses.Address.V6.injEq, reduceCtorEq, and_false,
      exists_false, false_or, Unicast]
    constructor
    · rintro ⟨x, ⟨-, h0, hg⟩, rfl⟩
      rw [from_to_u128]; exact ⟨h0, hg⟩
    · rintro ⟨h0, hg⟩
      exact ⟨_, ⟨⟨(core.num.U128.from_be_bytes o).bv.toFin, rfl⟩, h0, hg⟩, to_from_u128 o⟩

/-- The host's addresses are the ones `c` names, and with `any_ip` on in UDP's
own copy every address that is not zero and not a group address. -/
theorem mem_hostAddressesOf (c : Cfg) (a : fictionet_core.addresses.Address) :
    toAddress a ∈ hostAddressesOf c ↔
      toAddress a ∈ listedAddressesOf c ∨ c.addrs.any_ip = true ∧ Unicast a := by
  cases h : c.addrs.any_ip
  · simp [hostAddressesOf, h]
  · simp [hostAddressesOf, h, toAddress_inj_iff, mem_everyUnicast]

/-- An IPv4 address is one of the host's: the interface's, or a nonzero one
that is among its other addresses or, with `any_ip` on, not a group address. -/
theorem mem_hostAddressesOf_v4 (c : Cfg) (o : Std.Array U8 4#usize) :
    toAddress (.V4 o) ∈ hostAddressesOf c ↔
      (c.s4 ≠ 0#u32 ∧ core.num.U32.from_be_bytes o = c.s4) ∨
      (core.num.U32.from_be_bytes o ≠ 0#u32 ∧ (core.num.U32.from_be_bytes o ∈ c.addrs.v4.val ∨
        c.addrs.any_ip = true ∧ UdpEffect.isGroup4 (core.num.U32.from_be_bytes o) = false)) := by
  rw [mem_hostAddressesOf, mem_listedAddressesOf_v4, Unicast]
  tauto

/-- The same for IPv6. -/
theorem mem_hostAddressesOf_v6 (c : Cfg) (o : Std.Array U8 16#usize) :
    toAddress (.V6 o) ∈ hostAddressesOf c ↔
      (c.s6 ≠ 0#u128 ∧ core.num.U128.from_be_bytes o = c.s6) ∨
      (core.num.U128.from_be_bytes o ≠ 0#u128 ∧ (core.num.U128.from_be_bytes o ∈ c.addrs.v6.val ∨
        c.addrs.any_ip = true ∧ UdpEffect.isGroup6 (core.num.U128.from_be_bytes o) = false)) := by
  rw [mem_hostAddressesOf, mem_listedAddressesOf_v6, Unicast]
  tauto

/-- In a valid configuration none of them is a group address, `any_ip` on or
off. -/
theorem mem_hostAddressesOf_v4_unicast {c : Cfg} (hcfg : CfgOk c) (o : Std.Array U8 4#usize) :
    toAddress (.V4 o) ∈ hostAddressesOf c ↔
      (c.s4 ≠ 0#u32 ∧ core.num.U32.from_be_bytes o = c.s4) ∨
      (core.num.U32.from_be_bytes o ≠ 0#u32 ∧ UdpEffect.isGroup4 (core.num.U32.from_be_bytes o) = false ∧
        (core.num.U32.from_be_bytes o ∈ c.addrs.v4.val ∨ c.addrs.any_ip = true)) := by
  have listed : core.num.U32.from_be_bytes o ∈ c.addrs.v4.val →
      UdpEffect.isGroup4 (core.num.U32.from_be_bytes o) = false := fun h => by
    have := (hcfg.addrs4 _ h).1
    rw [UdpEffect.group4_eq] at this; exact Library.ok_inj this
  rw [mem_hostAddressesOf_v4]
  tauto

/-- The same for IPv6. -/
theorem mem_hostAddressesOf_v6_unicast {c : Cfg} (hcfg : CfgOk c) (o : Std.Array U8 16#usize) :
    toAddress (.V6 o) ∈ hostAddressesOf c ↔
      (c.s6 ≠ 0#u128 ∧ core.num.U128.from_be_bytes o = c.s6) ∨
      (core.num.U128.from_be_bytes o ≠ 0#u128 ∧ UdpEffect.isGroup6 (core.num.U128.from_be_bytes o) = false ∧
        (core.num.U128.from_be_bytes o ∈ c.addrs.v6.val ∨ c.addrs.any_ip = true)) := by
  have listed : core.num.U128.from_be_bytes o ∈ c.addrs.v6.val →
      UdpEffect.isGroup6 (core.num.U128.from_be_bytes o) = false := fun h => by
    have := hcfg.addrs6_not_group _ h
    rw [UdpEffect.group6_eq] at this; exact Library.ok_inj this
  rw [mem_hostAddressesOf_v6]
  tauto

/-- What `holds` answers is membership in the host's addresses, with `any_ip` on
or off. -/
theorem holdsOf_iff_mem_hostAddressesOf {c : Cfg} (hcfg : CfgOk c) (a : fictionet_core.addresses.Address) :
    UdpEffect.holdsOf c.s4 c.s6 c.addrs a = true ↔ toAddress a ∈ hostAddressesOf c := by
  cases a with
  | V4 o =>
    have hg : c.s4 ≠ 0#u32 → UdpEffect.isGroup4 c.s4 = false := fun h => by
      have := hcfg.s4_not_group h
      rw [UdpEffect.group4_eq] at this; exact Library.ok_inj this
    rw [mem_hostAddressesOf_v4_unicast hcfg]
    simp only [UdpEffect.holdsOf, Bool.or_eq_true, UdpEffect.any_heldTest4_iff, Bool.and_eq_true,
      bne_iff_ne, ne_eq, decide_eq_true_eq, Bool.not_eq_true]
    tauto
  | V6 o =>
    have hg : c.s6 ≠ 0#u128 → UdpEffect.isGroup6 c.s6 = false := fun h => by
      have := hcfg.s6_not_group h
      rw [UdpEffect.group6_eq] at this; exact Library.ok_inj this
    rw [mem_hostAddressesOf_v6_unicast hcfg]
    simp only [UdpEffect.holdsOf, Bool.or_eq_true, UdpEffect.any_heldTest6_iff, Bool.and_eq_true,
      bne_iff_ne, ne_eq, decide_eq_true_eq, Bool.not_eq_true]
    tauto

/-- `own` answers whether the address is one of the host's, as UDP's own copy
of the addresses has them, with `any_ip` on in that copy or off. -/
theorem own_spec
    {c : Cfg} (hcfg : CfgOk c) {s : Udp X M P R AD}
    (hs4 : s.source4 = c.s4) (hs6 : s.source6 = c.s6) (hA : UdpEffect.ReadsAs mem.AddressListInst s.addresses c.addrs)
    (a : fictionet_core.addresses.Address) :
    ∃ b, Udp.own mem s a = ok b ∧
      (b = true ↔ toAddress a ∈ hostAddressesOf c) := by
  refine ⟨UdpEffect.holdsOf c.s4 c.s6 c.addrs a,
    by rw [← hs4, ← hs6]; exact UdpEffect.own_eq mem s hA a, holdsOf_iff_mem_hostAddressesOf hcfg a⟩

theorem overlaps_refl (p : Udp.Host.ReceivePort) : p.Overlaps p :=
  UdpClause.overlaps_iff.2
    { port := rfl, address := Or.inr (Or.inr rfl), remote := Or.inr (Or.inr rfl),
      family := Or.inr (Or.inr rfl) }

/-- `a = none ∨ b = none ∨ a = b` holds the other way round. -/
theorem none_or_eq_symm {α : Type} {a b : Option α} (h : a = none ∨ b = none ∨ a = b) :
    b = none ∨ a = none ∨ b = a := by
  rcases h with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr h.symm)

theorem overlaps_symm {p q : Udp.Host.ReceivePort} (h : p.Overlaps q) : q.Overlaps p := by
  have ho := UdpClause.overlaps_iff.1 h
  exact UdpClause.overlaps_iff.2
    { port := ho.port.symm, address := none_or_eq_symm ho.address,
      remote := none_or_eq_symm ho.remote, family := none_or_eq_symm ho.family }

variable {refM} {refP} in
/-- `View` determines its entry list and slices uniquely. -/
theorem view_det
    {q : Queue M P}
    {es1 es2 : List Meta} {met1 met2 : Slice Meta} {pay1 pay2 : Slice U8}
    (v1 : View refM refP q es1 met1 pay1) (v2 : View refM refP q es2 met2 pay2) :
    es1 = es2 ∧ met1 = met2 ∧ pay1 = pay2 := by
  have hm : met1 = met2 := by
    have := v1.hmeta.symm.trans v2.hmeta; rwa [Result.ok.injEq] at this
  have hp : pay1 = pay2 := by
    have := v1.hpay.symm.trans v2.hpay; rwa [Result.ok.injEq] at this
  subst hm hp
  refine ⟨List.ext_getElem (by have := v1.len; have := v2.len; omega) fun k hk1 hk2 => ?_, rfl, rfl⟩
  have s1 := v1.slots k hk1
  have s2 := v2.slots k hk2
  rw [s1, Option.some.injEq] at s2
  exact s2

/-- `udpSlotCount` when `rowsI.count rows = ok n`. -/
theorem udpSlotCount_eq {R T : Type} (rowsI : fictionet_core.layer.Rows R T) (rows : R) (n : Usize)
    (hc : rowsI.count rows = ok n) :
    Udp.Host.udpSlotCount rowsI rows =
      ((List.range n.val).filter fun i =>
        @decide (∃ (hi : i < 2 ^ UScalarTy.Usize.numBits) (s : T),
          rowsI.row rows (UScalar.ofNatCore i hi) = ok (some s)) (Classical.propDecidable _)).length := by
  unfold Udp.Host.udpSlotCount
  have hex : ∃ m, rowsI.count rows = ok m := ⟨n, hc⟩
  have hch : Classical.choose hex = n := by
    have := (Classical.choose_spec hex).symm.trans hc
    rwa [Result.ok.injEq] at this
  simp only [hex, ↓reduceDIte, hch]
  congr 1
  apply List.filter_congr
  intro i _
  simp only [decide_eq_decide]

/-- Replacing a populated row with another `some` socket preserves `udpSlotCount`. -/
theorem udpSlotCount_replace
    {t t' : R} {n : Usize}
    (hc : rowsI.count t = ok n) (hc' : rowsI.count t' = ok n)
    (hsame : ∀ i : Usize, i.val < n.val →
      ((∃ s, rowsI.row t' i = ok (some s)) ↔ (∃ s, rowsI.row t i = ok (some s)))) :
    Udp.Host.udpSlotCount rowsI t' = Udp.Host.udpSlotCount rowsI t := by
  rw [udpSlotCount_eq rowsI t' n hc', udpSlotCount_eq rowsI t n hc]
  congr 1
  apply List.filter_congr
  intro i hi
  rw [List.mem_range] at hi
  have hlt : i < 2 ^ UScalarTy.Usize.numBits := by have := n.hBounds; omega
  have hval : (UScalar.ofNatCore i hlt : Usize).val = i := UScalar.ofNatCore_val_eq hlt
  have hiff : (∃ (h : i < 2 ^ UScalarTy.Usize.numBits) (s : Socket M P),
        rowsI.row t' (UScalar.ofNatCore i h) = ok (some s)) ↔
      (∃ (h : i < 2 ^ UScalarTy.Usize.numBits) (s : Socket M P),
        rowsI.row t (UScalar.ofNatCore i h) = ok (some s)) := by
    constructor
    · rintro ⟨_, s, hs⟩
      obtain ⟨s0, hs0⟩ := (hsame (UScalar.ofNatCore i hlt) (by omega)).1 ⟨s, hs⟩
      exact ⟨hlt, s0, hs0⟩
    · rintro ⟨_, s, hs⟩
      obtain ⟨s0, hs0⟩ := (hsame (UScalar.ofNatCore i hlt) (by omega)).2 ⟨s, hs⟩
      exact ⟨hlt, s0, hs0⟩
  by_cases hp : ∃ (h : i < 2 ^ UScalarTy.Usize.numBits) (s : Socket M P),
      rowsI.row t (UScalar.ofNatCore i h) = ok (some s)
  · rw [@decide_eq_true _ (Classical.propDecidable _) (hiff.2 hp),
        @decide_eq_true _ (Classical.propDecidable _) hp]
  · rw [@decide_eq_false _ (Classical.propDecidable _) (fun h => hp (hiff.1 h)),
        @decide_eq_false _ (Classical.propDecidable _) hp]

/-- If a `row_mut` writes back `some s1` where there was `some s0`, `udpSlotCount` is unchanged. -/
theorem udpSlotCount_row_mut
    (hRows : RowsOk rowsI) {t : R} {n idx : Usize} {s0 s1 : Socket M P}
    {back : Option (Socket M P) → R}
    (hc : rowsI.count t = ok n)
    (hro : rowsI.row t idx = ok (some s0))
    (hrm : rowsI.row_mut t idx = ok (some s0, back)) :
    Udp.Host.udpSlotCount rowsI (back (some s1)) = Udp.Host.udpSlotCount rowsI t := by
  have hwrit := hRows.law.write t idx s0 back hrm s1
  have hcnt := hwrit.count
  have hrow' := hwrit.rows
  refine udpSlotCount_replace rowsI hc (by rw [hcnt, hc]) fun i _ => ?_
  rw [hrow']
  by_cases e : i = idx
  · subst e
    simp only [↓reduceIte]
    exact ⟨fun _ => ⟨s0, hro⟩, fun _ => ⟨s1, rfl⟩⟩
  · simp [e]

variable {mem} in
/-- Pigeonhole: if every populated socket row is bound (`s.port ≠ 0`), then
`c.slotCount ≤ q.host.ports.length`. -/
theorem no_free_row_slotCount_le
    {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (hs : Sim mem c s q ups n)
    (hnofree : ∀ j : Usize, j.val < n.val → ¬ Free mem.fictionet_corelayerRowsSelf_RowsSocketInst s.rows j) :
    c.slotCount ≤ q.host.ports.length := by
  classical
  rw [← hs.slots, udpSlotCount_eq mem.fictionet_corelayerRowsSelf_RowsSocketInst s.rows n hs.count]
  let idxList : List Nat :=
    (List.range n.val).filter fun i =>
      @decide (∃ (hi : i < 2 ^ UScalarTy.Usize.numBits) (sk : Socket M P),
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows (UScalar.ofNatCore i hi) = ok (some sk)) (Classical.propDecidable _)
  let portOfIdx : Nat → Udp.Host.ReceivePort := fun i =>
    if h : ∃ (hi : i < 2 ^ UScalarTy.Usize.numBits) (sk : Socket M P),
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows (UScalar.ofNatCore i hi) = ok (some sk) then
      portOfSock (Classical.choose (Classical.choose_spec h))
    else nullPort
  have hnodup_idx : idxList.Nodup := (List.nodup_range).filter _
  have hnodup_map : (idxList.map portOfIdx).Nodup := by
    rw [List.nodup_map_iff_inj_on hnodup_idx]
    intro i hi j hj heq
    rw [List.mem_filter] at hi hj
    have hi_lt : i < n.val := List.mem_range.1 hi.1
    have hj_lt : j < n.val := List.mem_range.1 hj.1
    have hpi : ∃ (h : i < 2 ^ UScalarTy.Usize.numBits) (sk : Socket M P),
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows (UScalar.ofNatCore i h) = ok (some sk) :=
      @of_decide_eq_true _ (Classical.propDecidable _) hi.2
    have hpj : ∃ (h : j < 2 ^ UScalarTy.Usize.numBits) (sk : Socket M P),
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows (UScalar.ofNatCore j h) = ok (some sk) :=
      @of_decide_eq_true _ (Classical.propDecidable _) hj.2
    simp only [portOfIdx, hpi, hpj, ↓reduceDIte] at heq
    let ui : Usize := UScalar.ofNatCore i (Classical.choose hpi)
    let uj : Usize := UScalar.ofNatCore j (Classical.choose hpj)
    let si := Classical.choose (Classical.choose_spec hpi)
    let sj := Classical.choose (Classical.choose_spec hpj)
    have hsi : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows ui = ok (some si) := Classical.choose_spec (Classical.choose_spec hpi)
    have hsj : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows uj = ok (some sj) := Classical.choose_spec (Classical.choose_spec hpj)
    have huiv : ui.val = i := UScalar.ofNatCore_val_eq _
    have hujv : uj.val = j := UScalar.ofNatCore_val_eq _
    have hne_i : si.port ≠ 0#u16 := fun h0 => hnofree ui (by omega) ⟨si, hsi, h0⟩
    have hne_j : sj.port ≠ 0#u16 := fun h0 => hnofree uj (by omega) ⟨sj, hsj, h0⟩
    by_contra hij
    have huij : ui ≠ uj := fun h => hij (by rw [← huiv, ← hujv, h])
    exact hs.apart ui uj si sj (by omega) (by omega) hsi hsj hne_i hne_j huij
      (by rw [heq]; exact overlaps_refl _)
  have hsub : ∀ p ∈ idxList.map portOfIdx, p ∈ q.host.ports := by
    intro p hp
    rw [List.mem_map] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    rw [List.mem_filter] at hi
    have hi_lt : i < n.val := List.mem_range.1 hi.1
    have hpi : ∃ (h : i < 2 ^ UScalarTy.Usize.numBits) (sk : Socket M P),
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows (UScalar.ofNatCore i h) = ok (some sk) :=
      @of_decide_eq_true _ (Classical.propDecidable _) hi.2
    simp only [portOfIdx, hpi, ↓reduceDIte]
    let ui : Usize := UScalar.ofNatCore i (Classical.choose hpi)
    let si := Classical.choose (Classical.choose_spec hpi)
    have hsi : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows ui = ok (some si) := Classical.choose_spec (Classical.choose_spec hpi)
    have huiv : ui.val = i := UScalar.ofNatCore_val_eq _
    have hne_i : si.port ≠ 0#u16 := fun h0 => hnofree ui (by omega) ⟨si, hsi, h0⟩
    exact (hs.ports _).2 ⟨ui, si, { lt := by omega, row := hsi, bound := hne_i }, rfl⟩
  have hle := hnodup_map.length_le_of_subset hsub
  simpa [idxList] using hle

theorem ephemeralDrawOf_eq (key : Std.Array U8 32#usize) (k : Nat) (ports : List Udp.Host.ReceivePort)
    (req : Udp.Host.BindRequest) (step : U64) (r : U32)
    (hstep : step.val = k % 2 ^ 64) (hr : ephemeral_draw key step = ok r) :
    ephemeralDrawOf key k ports req = { rand := r.val } := by
  unfold ephemeralDrawOf
  have hst : UScalar.ofNatCore (k % 2 ^ 64) (Nat.mod_lt k (by decide)) = step :=
    UScalar.eq_of_val_eq (by rw [UScalar.ofNatCore_val_eq, hstep])
  have hr' : ephemeral_draw key (UScalar.ofNatCore (k % 2 ^ 64) (Nat.mod_lt k (by decide))) = ok r := by
    rw [hst]; exact hr
  have hex : ∃ r', ephemeral_draw key (UScalar.ofNatCore (k % 2 ^ 64) (Nat.mod_lt k (by decide))) = ok r' :=
    ⟨r, hr'⟩
  have hch : Classical.choose hex = r := by
    have := (Classical.choose_spec hex).symm.trans hr'
    rwa [Result.ok.injEq] at this
  simp only [hex, ↓reduceDIte, hch]

theorem find_free_row_loop_spec
    (t : R) (n : Usize) (hR : ∀ i, ∃ o, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i = ok o) :
    ∀ (k : Nat) (at' : Usize), n.val - at'.val = k → at'.val ≤ n.val →
      ∃ r, Udp.find_free_row_loop mem
          t n at' = ok r ∧
        match r with
        | some j => at'.val ≤ j.val ∧ j.val < n.val ∧ Free mem.fictionet_corelayerRowsSelf_RowsSocketInst t j
        | none => ∀ j : Usize, at'.val ≤ j.val → j.val < n.val → ¬ Free mem.fictionet_corelayerRowsSelf_RowsSocketInst t j := by
  intro k
  induction k with
  | zero =>
    intro at' hk hle
    have hlt : ¬ at' < n := by scalar_tac
    refine ⟨none, by rw [Udp.find_free_row_loop]; simp [hlt], fun j h1 h2 => by omega⟩
  | succ k ih =>
    intro at' hk hle
    have hlt : at' < n := by scalar_tac
    have hltv : at'.val < n.val := by scalar_tac
    obtain ⟨at1, hat1, hat1v⟩ := usize_succ at' n hltv
    obtain ⟨o, hro⟩ := hR at'
    rcases o with _ | s
    · obtain ⟨r, hr, hm⟩ := ih at1 (by omega) (by omega)
      refine ⟨r, by rw [Udp.find_free_row_loop]; simp [hlt, hro, hat1, hr], ?_⟩
      rcases r with _ | j
      · intro j hj1 hj2 hfr
        by_cases e : j = at'
        · subst e; obtain ⟨s', hs', -⟩ := hfr; rw [hro] at hs'; simp at hs'
        · exact hm j (by have : j.val ≠ at'.val := fun h => e (UScalar.eq_of_val_eq h); omega) hj2 hfr
      · exact ⟨by omega, hm.2.1, hm.2.2⟩
    · by_cases hp0 : s.port = 0#u16
      · have hfree : Free mem.fictionet_corelayerRowsSelf_RowsSocketInst t at' := ⟨s, hro, hp0⟩
        refine ⟨some at', by rw [Udp.find_free_row_loop]; simp [hlt, hro, hp0], ?_⟩
        exact ⟨le_refl _, hltv, hfree⟩
      · obtain ⟨r, hr, hm⟩ := ih at1 (by omega) (by omega)
        refine ⟨r, by rw [Udp.find_free_row_loop]; simp [hlt, hro, hp0, hat1, hr], ?_⟩
        rcases r with _ | j
        · intro j hj1 hj2 hfr
          by_cases e : j = at'
          · subst e; obtain ⟨s', hs', hp'⟩ := hfr
            rw [hro, Result.ok.injEq, Option.some.injEq] at hs'; subst hs'; exact hp0 hp'
          · exact hm j (by have : j.val ≠ at'.val := fun h => e (UScalar.eq_of_val_eq h); omega) hj2 hfr
        · exact ⟨by omega, hm.2.1, hm.2.2⟩

theorem port_overlaps_loop_spec
    (t : R) (req : fictionet_interface_datagrams_with_ports.BindRequest) (n : Usize)
    (hR : ∀ i, ∃ o, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i = ok o) :
    ∀ (k : Nat) (at' : Usize), n.val - at'.val = k → at'.val ≤ n.val →
      ∃ b, Udp.port_overlaps_loop mem
          t req n at' = ok b ∧
        (b = true ↔ ∃ j : Usize, at'.val ≤ j.val ∧ j.val < n.val ∧ Clash mem.fictionet_corelayerRowsSelf_RowsSocketInst t req j) := by
  intro k
  induction k with
  | zero =>
    intro at' hk hle
    have hlt : ¬ at' < n := by scalar_tac
    refine ⟨false, by rw [Udp.port_overlaps_loop]; simp [hlt], by simp; intro j h1 h2; omega⟩
  | succ k ih =>
    intro at' hk hle
    have hlt : at' < n := by scalar_tac
    have hltv : at'.val < n.val := by scalar_tac
    obtain ⟨at1, hat1, hat1v⟩ := usize_succ at' n hltv
    obtain ⟨o, hro⟩ := hR at'
    rcases o with _ | s
    · obtain ⟨b, hb, hbv⟩ := ih at1 (by omega) (by omega)
      refine ⟨b, by rw [Udp.port_overlaps_loop]; simp [hlt, hro, hat1, hb], ?_⟩
      rw [hbv]
      constructor
      · rintro ⟨j, hj1, hj2, hc⟩; exact ⟨j, by omega, hj2, hc⟩
      · rintro ⟨j, hj1, hj2, hc⟩
        by_cases e : j = at'
        · subst e; obtain ⟨s', hs', -⟩ := hc; rw [hro] at hs'; simp at hs'
        · exact ⟨j, by have : j.val ≠ at'.val := fun h => e (UScalar.eq_of_val_eq h); omega, hj2, hc⟩
    · by_cases hp0 : s.port = 0#u16
      · obtain ⟨b, hb, hbv⟩ := ih at1 (by omega) (by omega)
        refine ⟨b, by rw [Udp.port_overlaps_loop]; simp [hlt, hro, hp0, hat1, hb], ?_⟩
        rw [hbv]
        constructor
        · rintro ⟨j, hj1, hj2, hc⟩; exact ⟨j, by omega, hj2, hc⟩
        · rintro ⟨j, hj1, hj2, hc⟩
          by_cases e : j = at'
          · subst e; obtain ⟨s', hs', hp', -⟩ := hc
            rw [hro, Result.ok.injEq, Option.some.injEq] at hs'; subst hs'; exact absurd hp0 hp'
          · exact ⟨j, by have : j.val ≠ at'.val := fun h => e (UScalar.eq_of_val_eq h); omega, hj2, hc⟩
      · obtain ⟨ov, hov, hovv⟩ := overlaps_spec (UdpBuild.receivePort s.port (address := s.address) (remote := s.remote)) req
        have hrp : Socket.receive_port mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst s = ok (UdpBuild.receivePort s.port (address := s.address) (remote := s.remote)) :=
          UdpEffect.socket_receive_port_eq _ _ _ _ s
        have hne0 : (s.port != 0#u16) = true := by simp [hp0]
        cases ov
        · obtain ⟨b, hb, hbv⟩ := ih at1 (by omega) (by omega)
          refine ⟨b, by rw [Udp.port_overlaps_loop]; simp [hlt, hro, hne0, hrp, hov, hat1, hb], ?_⟩
          rw [hbv]
          constructor
          · rintro ⟨j, hj1, hj2, hc⟩; exact ⟨j, by omega, hj2, hc⟩
          · rintro ⟨j, hj1, hj2, hc⟩
            by_cases e : j = at'
            · subst e; obtain ⟨s', hs', _, ho⟩ := hc
              rw [hro, Result.ok.injEq, Option.some.injEq] at hs'; subst hs'
              have := hovv.2 ho; cases this
            · exact ⟨j, by have : j.val ≠ at'.val := fun h => e (UScalar.eq_of_val_eq h); omega, hj2, hc⟩
        · refine ⟨true, by
              rw [Udp.port_overlaps_loop]
              simp only [hlt, ↓reduceIte, hro, bind_ok, hne0, hrp, hov], ?_⟩
          simp only [true_iff]
          have hclash : Clash mem.fictionet_corelayerRowsSelf_RowsSocketInst t req at' := ⟨s, hro, hp0, hovv.1 rfl⟩
          exact ⟨at', le_refl _, hltv, hclash⟩

/-- `port_overlaps` tells whether a bound socket's receive port overlaps the
one asked for. -/
theorem port_overlaps_spec (s : Udp X M P R AD)
    (req : fictionet_interface_datagrams_with_ports.BindRequest) (n : Usize)
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n)
    (hR : ∀ i, ∃ o, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok o) :
    ∃ b, Udp.port_overlaps mem s req = ok b ∧
      (b = true ↔ ∃ j : Usize, j.val < n.val ∧
        Clash mem.fictionet_corelayerRowsSelf_RowsSocketInst s.rows req j) := by
  obtain ⟨b, loop, clash⟩ := port_overlaps_loop_spec (X := X) mem s.rows req n hR n.val 0#usize
    (by simp) (by simp)
  refine ⟨b, ?_, by simpa using clash⟩
  unfold Udp.port_overlaps
  simp only [count, bind_ok, loop]

theorem select_ephemeral_loop_spec
    {s : Udp X M P R AD} {q : Udp.Host.Run} {n : Usize}
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n)
    (ports : ∀ p, p ∈ q.host.ports ↔ ∃ i s', BoundAt mem s.rows n i s' ∧ p = portOfSock s')
    (hR : ∀ i, ∃ o, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok o)
    (addr : Option fictionet_core.addresses.Address)
    (rem : Option (fictionet_core.addresses.Address × U16))
    (start : Nat) :
    let check : Nat → Bool := fun port =>
      @decide (Udp.Host.ReceivePort.Unique q.host.ports
        ({ address := addr.map toAddress, port := 0, remote := remoteOf rem : Udp.Host.BindRequest }.withPort port))
        (Classical.propDecidable _)
    ∀ (k : Nat) (port : U16) (remaining : U32),
      remaining.val = k → k ≤ 64512 →
      port.val = 1024 + (start + (64512 - k)) % 64512 →
      ∃ r : Option U16,
        Udp.select_ephemeral_loop mem
          s addr rem port remaining = ok r ∧
        r.map (·.val) = ((List.range k).map fun j =>
          1024 + (start + (64512 - k + j)) % 64512).find? check ∧
        (∀ p, r = some p → 1024 ≤ p.val ∧
          ∀ j : Usize, j.val < n.val → ¬ Clash mem.fictionet_corelayerRowsSelf_RowsSocketInst s.rows (UdpBuild.bindRequest p (address := addr) (remote := rem)) j) := by
  classical
  dsimp only
  intro k
  induction k with
  | zero =>
    intro port remaining hrem hk hport
    have hgt : ¬ remaining > 0#u32 := by
      show ¬ (0#u32).val < remaining.val; rw [hrem]; simp
    refine ⟨none, by rw [Udp.select_ephemeral_loop]; simp [hgt], by simp, fun _ h => by cases h⟩
  | succ k ih =>
    intro port remaining hrem hk hport
    have hgt : remaining > 0#u32 := by
      show (0#u32).val < remaining.val; rw [hrem]; simp
    obtain ⟨b, hpov, hbv⟩ := port_overlaps_spec mem s
      (UdpBuild.bindRequest port (address := addr) (remote := rem)) n count hR
    have hclash_iff : (b = true) ↔ ¬ Udp.Host.ReceivePort.Unique q.host.ports
        ({ address := addr.map toAddress, port := 0, remote := remoteOf rem : Udp.Host.BindRequest }.withPort port.val) := by
      rw [hbv]
      simp only [Udp.Host.ReceivePort.Unique, not_forall, not_not]
      constructor
      · rintro ⟨j, hj, hcl⟩
        obtain ⟨sj, hsj, hpj, hov⟩ := hcl
        exact ⟨portOfSock sj, (ports _).2 ⟨j, sj, { lt := hj, row := hsj, bound := hpj }, rfl⟩, hov⟩
      · rintro ⟨p, hpm, hov⟩
        obtain ⟨j, sj, hb_j, rfl⟩ := (ports p).1 hpm
        have hj := hb_j.lt
        have hsj := hb_j.row
        have hpj := hb_j.bound
        refine ⟨j, hj, ?_⟩
        exact ⟨sj, hsj, hpj, hov⟩
    have hrange_succ : ((List.range (k + 1)).map fun j =>
        1024 + (start + (64512 - (k + 1) + j)) % 64512) =
        port.val :: ((List.range k).map fun j => 1024 + (start + (64512 - k + j)) % 64512) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, hport]
      refine congrArg₂ List.cons (by simp) ?_
      apply List.map_congr_left
      intro j _
      show 1024 + (start + (64512 - (k + 1) + (j + 1))) % 64512 =
        1024 + (start + (64512 - k + j)) % 64512
      have hidx : 64512 - (k + 1) + (j + 1) = 64512 - k + j := by clear * - hk; omega
      rw [hidx]
    rw [hrange_succ, List.find?_cons]
    cases b
    · have huniq : Udp.Host.ReceivePort.Unique q.host.ports
          ({ address := addr.map toAddress, port := 0, remote := remoteOf rem : Udp.Host.BindRequest }.withPort port.val) := by
        by_contra hnot
        have := hclash_iff.2 hnot; cases this
      have hchk : @decide (Udp.Host.ReceivePort.Unique q.host.ports
          ({ address := addr.map toAddress, port := 0, remote := remoteOf rem : Udp.Host.BindRequest }.withPort port.val))
          (Classical.propDecidable _) = true := decide_eq_true huniq
      refine ⟨some port, by rw [Udp.select_ephemeral_loop]; simp [hgt, hpov], by simp [hchk], ?_⟩
      intro p hp
      rw [Option.some.injEq] at hp; subst hp
      refine ⟨by omega, fun j hj hcl => ?_⟩
      have := hbv.2 ⟨j, hj, hcl⟩; cases this
    · have hnuniq : ¬ Udp.Host.ReceivePort.Unique q.host.ports
          ({ address := addr.map toAddress, port := 0, remote := remoteOf rem : Udp.Host.BindRequest }.withPort port.val) :=
        hclash_iff.1 rfl
      have hchk : @decide (Udp.Host.ReceivePort.Unique q.host.ports
          ({ address := addr.map toAddress, port := 0, remote := remoteOf rem : Udp.Host.BindRequest }.withPort port.val))
          (Classical.propDecidable _) = false := decide_eq_false hnuniq
      obtain ⟨rem1, hrem1, hrem1v, -⟩ := ok_of_spec (U32.sub_spec (x := remaining) (y := 1#u32) (by
        rw [hrem]; show 1 ≤ k + 1; omega))
      have hrem1' : rem1.val = k := by rw [hrem1v, hrem]; show k + 1 - 1 = k; omega
      have hport_lt : port.val ≤ 65535 := by have := port.hBounds; scalar_tac
      have hstep_port : ∃ port1 : U16,
          (if port = EPHEMERAL_MAX then ok EPHEMERAL_MIN else port + 1#u16) = ok port1 ∧
          port1.val = 1024 + (start + (64512 - k)) % 64512 := by
        have hminv : EPHEMERAL_MIN.val = 1024 := by unfold EPHEMERAL_MIN; rfl
        have hmaxv : EPHEMERAL_MAX.val = 65535 := by unfold EPHEMERAL_MAX; rfl
        by_cases hmx : port = EPHEMERAL_MAX
        · refine ⟨EPHEMERAL_MIN, by simp [hmx], ?_⟩
          have hp65535 : port.val = 65535 := by rw [hmx]; exact hmaxv
          have hmod : (start + (64512 - (k + 1))) % 64512 = 64511 := by omega
          have hmod' : (start + (64512 - k)) % 64512 = 0 := by
            have h1 : start + (64512 - k) = (start + (64512 - (k + 1))) + 1 := by clear * - hk; omega
            rw [h1, Nat.add_mod, hmod]
          rw [hminv, hmod']
        · have hlt65535 : port.val < 65535 := by
            have : port.val ≠ 65535 := fun h => hmx (UScalar.eq_of_val_eq (by rw [hmaxv]; exact h))
            omega
          obtain ⟨p1, hp1, hp1v⟩ := ok_of_spec (U16.add_spec (x := port) (y := 1#u16) (by
            show port.val + 1 ≤ U16.max; scalar_tac))
          refine ⟨p1, by simp [hmx, hp1], ?_⟩
          have hmodlt : (start + (64512 - (k + 1))) % 64512 < 64511 := by omega
          have hmod' : (start + (64512 - k)) % 64512 = (start + (64512 - (k + 1))) % 64512 + 1 := by
            have h1 : start + (64512 - k) = (start + (64512 - (k + 1))) + 1 := by clear * - hk; omega
            rw [h1, Nat.add_mod]
            have hlt' : (start + (64512 - (k + 1))) % 64512 + 1 % 64512 < 64512 := by omega
            rw [Nat.mod_eq_of_lt hlt']
          rw [hp1v, hport, hmod']
          show 1024 + (start + (64512 - (k + 1))) % 64512 + 1 = _
          omega
      obtain ⟨port1, hport1, hport1v⟩ := hstep_port
      obtain ⟨r, hr, hfind, hres⟩ := ih port1 rem1 hrem1' (by omega) hport1v
      refine ⟨r, ?_, by simp [hchk, hfind], hres⟩
      rw [Udp.select_ephemeral_loop]
      simp only [hgt, ↓reduceIte, hpov, bind_ok, hport1, hrem1, hr]

/-- The search is `select_ephemeral_loop` from the port drawn: it answers the first port of the range, in the
drawn order, that overlaps no receive port. -/
private theorem select_ephemeral_finds
    {s : Udp X M P R AD} {q : Udp.Host.Run} {n : Usize}
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n)
    (ports : ∀ p, p ∈ q.host.ports ↔ ∃ i s', BoundAt mem s.rows n i s' ∧ p = portOfSock s')
    (hR : ∀ i, ∃ o, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok o)
    (req : fictionet_interface_datagrams_with_ports.BindRequest) (rand : U32) :
    ∃ r : Option U16,
      Udp.select_ephemeral mem s req.address req.remote rand = ok r ∧
      r.map (·.val) = ((List.range 64512).map fun j =>
        1024 + (rand.val % 64512 + (64512 - 64512 + j)) % 64512).find? (fun port =>
          @decide (Udp.Host.ReceivePort.Unique q.host.ports ({ (bindOf req) with port := 0 }.withPort port))
            (Classical.propDecidable _)) ∧
      (∀ p, r = some p → 1024 ≤ p.val ∧
        ∀ j : Usize, j.val < n.val → ¬ Clash mem.fictionet_corelayerRowsSelf_RowsSocketInst s.rows { req with port := p } j) := by
  have hcntv : EPHEMERAL_COUNT.val = 64512 := by unfold EPHEMERAL_COUNT; rfl
  have hminv : EPHEMERAL_MIN.val = 1024 := by unfold EPHEMERAL_MIN; rfl
  obtain ⟨rem, hrem, hremv⟩ := ok_of_spec (U32.rem_spec (x := rand) (y := EPHEMERAL_COUNT) (by rw [hcntv]; decide))
  have hremv' : rem.val = rand.val % 64512 := by rw [hremv, hcntv]
  have hcastv : (UScalar.cast .U16 rem).val = rand.val % 64512 := by
    rw [UScalar.cast_val_eq, hremv']
    exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
  obtain ⟨port0, hport0, hport0v⟩ := ok_of_spec (U16.add_spec (x := EPHEMERAL_MIN)
    (y := UScalar.cast .U16 rem) (by
      rw [hminv, hcastv]
      have : rand.val % 64512 < 64512 := Nat.mod_lt _ (by decide)
      show 1024 + rand.val % 64512 ≤ U16.max; scalar_tac))
  have hport0' : port0.val = 1024 + (rand.val % 64512 + (64512 - 64512)) % 64512 := by
    rw [hport0v, hminv, hcastv, Nat.sub_self, Nat.add_zero, Nat.mod_mod]
  obtain ⟨r, hr, hfind, hres⟩ := select_ephemeral_loop_spec (X := X) mem count ports hR
    req.address req.remote (rand.val % 64512) 64512 port0 EPHEMERAL_COUNT hcntv (le_refl _) hport0'
  refine ⟨r, ?_, hfind, hres⟩
  unfold Udp.select_ephemeral
  simp only [hrem, lift, bind_ok, hport0, hr]

/-- The search answers no port only when each of the range overlaps a bound socket's. -/
theorem select_ephemeral_none
    {s : Udp X M P R AD} {q : Udp.Host.Run} {n : Usize}
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n)
    (ports : ∀ p, p ∈ q.host.ports ↔ ∃ i s', BoundAt mem s.rows n i s' ∧ p = portOfSock s')
    (hR : ∀ i, ∃ o, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok o)
    {req : fictionet_interface_datagrams_with_ports.BindRequest} {rand : U32}
    (none_ : Udp.select_ephemeral mem s req.address req.remote rand = ok none) (port : U16) (range : 1024 ≤ port.val) :
    ∃ j, Clash mem.fictionet_corelayerRowsSelf_RowsSocketInst s.rows { req with port := port } j := by
  obtain ⟨r, ran, find, -⟩ := select_ephemeral_finds mem count ports hR req rand
  obtain rfl : r = none := Library.ok_inj (ran.symm.trans none_)
  have all := List.find?_eq_none.mp find.symm port.val (List.mem_map.mpr
    ⟨(port.val - 1024 + 64512 - rand.val % 64512) % 64512, List.mem_range.mpr (Nat.mod_lt _ (by decide)), by
      have : port.val ≤ 65535 := by scalar_tac
      omega⟩)
  have shared : ¬ Udp.Host.ReceivePort.Unique q.host.ports ({ (bindOf req) with port := 0 }.withPort port.val) :=
    fun unique => all (@decide_eq_true _ (Classical.propDecidable _) unique)
  simp only [Udp.Host.ReceivePort.Unique, not_forall, not_not] at shared
  obtain ⟨_, held, overlap⟩ := shared
  obtain ⟨j, sock, bound, rfl⟩ := (ports _).1 held
  exact ⟨j, sock, bound.row, bound.bound, overlap⟩

theorem select_ephemeral_spec
    {s : Udp X M P R AD} {q : Udp.Host.Run} {n : Usize}
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n)
    (ports : ∀ p, p ∈ q.host.ports ↔ ∃ i s', BoundAt mem s.rows n i s' ∧ p = portOfSock s')
    (hR : ∀ i, ∃ o, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok o)
    (req : fictionet_interface_datagrams_with_ports.BindRequest) (rand : U32) :
    ∃ r : Option U16,
      Udp.select_ephemeral mem
        s req.address req.remote rand = ok r ∧
      Udp.Host.EphemeralSelects ephemeralFacts { rand := rand.val } q.host.ports
        { (bindOf req) with port := 0 } (r.map (·.val)) ∧
      (∀ p, r = some p → 1024 ≤ p.val ∧ p ≠ 0#u16 ∧
        ∀ j : Usize, j.val < n.val → ¬ Clash mem.fictionet_corelayerRowsSelf_RowsSocketInst s.rows { req with port := p } j) := by
  classical
  obtain ⟨r, hr, hfind, hres⟩ := select_ephemeral_finds mem count ports hR req rand
  refine ⟨r, hr, ?_, fun p hp => ?_⟩
  · refine ⟨fun _ => ⟨by decide, by decide⟩, ?_, ?_, ?_⟩
    · intro h _
      rcases h with h | h
      · cases h
      · exact absurd (h 1024 ⟨by decide, by decide⟩) (by simp [ephemeralFacts])
    · show rand.val < 2 ^ 32; exact rand.bv.isLt
    · refine ⟨fun port => @decide (Udp.Host.ReceivePort.Unique q.host.ports
          ({ (bindOf req) with port := 0 }.withPort port)) (Classical.propDecidable _),
        ⟨fun _ h => of_decide_eq_true h, fun _ h => Or.inl (of_decide_eq_false h)⟩, ?_⟩
      rw [hfind]
      have hlist : ((List.range 64512).map fun j =>
          1024 + (rand.val % 64512 + (64512 - 64512 + j)) % 64512) =
          Udp.Ephemeral.candidatesFor ephemeralFacts { rand := rand.val } := by
        change ((List.range 64512).map fun j =>
            1024 + (rand.val % 64512 + (64512 - 64512 + j)) % 64512) =
          (List.range 64512).map fun j => 1024 + (rand.val % 64512 + j) % 64512
        apply List.map_congr_left
        intro j _
        simp
      rw [hlist]
  · obtain ⟨hge, hnc⟩ := hres p hp
    exact ⟨hge, fun h0 => by subst h0; simp at hge, hnc⟩

end UdpLayerSim
