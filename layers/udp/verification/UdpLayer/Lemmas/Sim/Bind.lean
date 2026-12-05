import UdpLayer.Lemmas.Sim.Readings
import UdpLayer.Lemmas.Rfc.OtherAddr

/-! # Bind: what the step reads

A free row and a clashing port (`Free`, `Clash`), `own_spec` (the host's own
addresses), the socket slot count across a row written back
(`udpSlotCount_*`), and the loops of `Udp::bind` that find a free row, a port
overlap and an ephemeral port (RFC 6056 Algorithm 1, `select_ephemeral_spec`). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UdpLayerSim

/-- A free socket: one bound to no port. -/
def Free {M P R : Type} (rowsI : fictionet_core.layer.Rows R (Socket M P)) (t : R) (j : Usize) :
    Prop :=
  ∃ s, rowsI.row t j = ok (some s) ∧ s.port = 0#u16

/-- A bound socket whose receive port overlaps the one `req` asks for. -/
def Clash {M P R : Type} (rowsI : fictionet_core.layer.Rows R (Socket M P)) (t : R)
    (req : fictionet_interface_datagrams_with_ports.BindRequest) (j : Usize) : Prop :=
  ∃ s, rowsI.row t j = ok (some s) ∧ s.port ≠ 0#u16 ∧
    (portOfSock s).Overlaps (bindOf req).receivePort

theorem max_val : core.num.Usize.MAX.val = Usize.max := UScalar.ofNatCore_val_eq _

theorem socket_bind_ok {M P : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (s : Socket M P)
    (req : fictionet_interface_datagrams_with_ports.BindRequest) :
    ∃ o s', Socket.bind refM mutM refP mutP s req = ok (o, s') := by
  unfold Socket.bind
  split <;> simp [Socket.receive_port]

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

theorem same_family_spec (a b : fictionet_core.addresses.Address) :
    same_family a b = ok ((toAddress a).sameFamily (toAddress b)) := by
  cases a <;> cases b <;> rfl

theorem matches_remote_spec (rem : Option (fictionet_core.addresses.Address × U16))
    (dst : fictionet_core.addresses.Address) (dp : U16) :
    ∃ b, matches_remote rem dst dp = ok b ∧
      (b = true ↔ match remoteOf rem with
        | none => True
        | some (ra, rp) => ra.octets = addrOcts dst ∧ rp = dp.val) := by
  cases rem with
  | none => exact ⟨true, rfl, by simp [remoteOf]⟩
  | some p =>
    rcases p with ⟨a, port⟩
    obtain ⟨b, hb, hbv⟩ := bound_to_some a dst
    refine ⟨(port = dp) && b, by simp [matches_remote, hb], ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, hbv, remoteOf, Option.map_some,
      toAddress_octets', u16_val_inj]
    exact ⟨fun ⟨hp, ha⟩ => ⟨by rw [ha], hp⟩, fun ⟨ha, hp⟩ => ⟨hp, addrOcts_inj ha⟩⟩

theorem own_spec {X M P R AD : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (refA : core.convert.AsRef AD memory.Addresses) (BOOT : Result Bootstrap)
    {c : Cfg} (hcfg : CfgOk c) {s : Udp X M P R AD}
    (hs4 : s.source4 = c.s4) (hs6 : s.source6 = c.s6) (hA : refA.as_ref s.addresses = ok c.addrs)
    (a : fictionet_core.addresses.Address) :
    ∃ b, Udp.own (⟨BOOT, refM, mutM, refP, mutP, rowsI, refA⟩ : memory.Memory X M P R AD) s a = ok b ∧
      (b = true ↔ toAddress a ∈ hostAddressesOf c) := by
  cases a with
  | V4 o =>
    obtain ⟨g, hg, -⟩ := group4_spec c.s4
    obtain ⟨hb, hh, hhv⟩ := held4_spec c.addrs.v4 (core.num.U32.from_be_bytes o)
    obtain ⟨g', hg', -⟩ := group4_spec (core.num.U32.from_be_bytes o)
    refine ⟨(((c.s4 != 0#u32) && !g) && (core.num.U32.from_be_bytes o = c.s4)) || hb,
      by unfold Udp.own holds; simp [hs4, hs6, hg, hg', lift, hA, hh, hcfg.2.2.2.2.2], ?_⟩
    have hv4 : toAddress (.V4 o) ∈ (c.addrs.v4.val.filter (· != 0#u32)).map
          (fun x => toAddress (.V4 (core.num.U32.to_be_bytes x))) ↔
        core.num.U32.from_be_bytes o ≠ 0#u32 ∧ core.num.U32.from_be_bytes o ∈ c.addrs.v4.val := by
      simp only [List.mem_map, List.mem_filter, bne_iff_ne, ne_eq, toAddress_inj_iff,
        fictionet_core.addresses.Address.V4.injEq]
      constructor
      · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
        rw [from_to_u32]; exact ⟨hx0, hx⟩
      · rintro ⟨h0, hm⟩
        exact ⟨_, ⟨hm, h0⟩, to_from_u32 o⟩
    have hv6 : toAddress (.V4 o) ∉ (c.addrs.v6.val.filter (· != 0#u128)).map
        (fun x => toAddress (.V6 (core.num.U128.to_be_bytes x))) := by
      simp [toAddress_inj_iff]
    unfold hostAddressesOf
    simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true',
      decide_eq_true_eq, List.mem_append, hhv, hv4]
    constructor
    · rintro (⟨⟨hne, -⟩, heq⟩ | hoth)
      · left; left; left
        simp only [hne, ↓reduceIte, List.mem_singleton]
        rw [← heq, to_from_u32]
      · left; right; exact hoth
    · rintro (((h4 | h6) | hoth) | h6')
      · left
        by_cases h40 : c.s4 = 0#u32
        · simp [h40] at h4
        · simp only [h40, ↓reduceIte, List.mem_singleton] at h4
          have hgf := hcfg.2.1 h40
          rw [hg, Result.ok.injEq] at hgf
          have ho : o = core.num.U32.to_be_bytes c.s4 := by
            have := toAddress_inj h4; cases this; rfl
          exact ⟨⟨h40, hgf⟩, by rw [ho, from_to_u32]⟩
      · exfalso
        by_cases h60 : c.s6 = 0#u128
        · simp [h60] at h6
        · simp only [h60, ↓reduceIte, List.mem_singleton] at h6
          have := toAddress_inj h6; cases this
      · right; exact hoth
      · exact absurd h6' hv6
  | V6 o =>
    obtain ⟨g, hg, -⟩ := group6_spec c.s6
    obtain ⟨hb, hh, hhv⟩ := held6_spec c.addrs.v6 (core.num.U128.from_be_bytes o)
    obtain ⟨g', hg', -⟩ := group6_spec (core.num.U128.from_be_bytes o)
    refine ⟨(((c.s6 != 0#u128) && !g) && (core.num.U128.from_be_bytes o = c.s6)) || hb,
      by unfold Udp.own holds; simp [hs4, hs6, hg, hg', lift, hA, hh, hcfg.2.2.2.2.2], ?_⟩
    have hv6 : toAddress (.V6 o) ∈ (c.addrs.v6.val.filter (· != 0#u128)).map
          (fun x => toAddress (.V6 (core.num.U128.to_be_bytes x))) ↔
        core.num.U128.from_be_bytes o ≠ 0#u128 ∧ core.num.U128.from_be_bytes o ∈ c.addrs.v6.val := by
      simp only [List.mem_map, List.mem_filter, bne_iff_ne, ne_eq, toAddress_inj_iff,
        fictionet_core.addresses.Address.V6.injEq]
      constructor
      · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
        rw [from_to_u128]; exact ⟨hx0, hx⟩
      · rintro ⟨h0, hm⟩
        exact ⟨_, ⟨hm, h0⟩, to_from_u128 o⟩
    have hv4 : toAddress (.V6 o) ∉ (c.addrs.v4.val.filter (· != 0#u32)).map
        (fun x => toAddress (.V4 (core.num.U32.to_be_bytes x))) := by
      simp [toAddress_inj_iff]
    unfold hostAddressesOf
    simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true',
      decide_eq_true_eq, List.mem_append, hhv, hv6]
    constructor
    · rintro (⟨⟨hne, -⟩, heq⟩ | hoth)
      · left; left; right
        simp only [hne, ↓reduceIte, List.mem_singleton]
        rw [← heq, to_from_u128]
      · right; exact hoth
    · rintro (((h4 | h6) | h4') | hoth)
      · exfalso
        by_cases h40 : c.s4 = 0#u32
        · simp [h40] at h4
        · simp only [h40, ↓reduceIte, List.mem_singleton] at h4
          have := toAddress_inj h4; cases this
      · left
        by_cases h60 : c.s6 = 0#u128
        · simp [h60] at h6
        · simp only [h60, ↓reduceIte, List.mem_singleton] at h6
          have hgf := hcfg.2.2.1 h60
          rw [hg, Result.ok.injEq] at hgf
          have ho : o = core.num.U128.to_be_bytes c.s6 := by
            have := toAddress_inj h6; cases this; rfl
          exact ⟨⟨h60, hgf⟩, by rw [ho, from_to_u128]⟩
      · exact absurd h4' hv4
      · right; exact hoth

/-- An IPv4 address is one of the host's: the interface's, or a nonzero one
among its other addresses. -/
theorem mem_hostAddressesOf_v4 (c : Cfg) (o : Std.Array U8 4#usize) :
    toAddress (.V4 o) ∈ hostAddressesOf c ↔
      (c.s4 ≠ 0#u32 ∧ core.num.U32.from_be_bytes o = c.s4) ∨
      (core.num.U32.from_be_bytes o ≠ 0#u32 ∧ core.num.U32.from_be_bytes o ∈ c.addrs.v4.val) := by
  unfold hostAddressesOf
  simp only [List.mem_append, List.mem_map, List.mem_filter, bne_iff_ne, ne_eq]
  constructor
  · rintro (((h4 | h6) | ⟨x, ⟨hx, hx0⟩, he⟩) | ⟨x, -, he⟩)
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
    · left; left; left
      simp only [hc4, ↓reduceIte, List.mem_singleton]
      rw [← he, to_from_u32]
    · left; right
      exact ⟨_, ⟨hm, h0⟩, by rw [to_from_u32]⟩

/-- The same for IPv6. -/
theorem mem_hostAddressesOf_v6 (c : Cfg) (o : Std.Array U8 16#usize) :
    toAddress (.V6 o) ∈ hostAddressesOf c ↔
      (c.s6 ≠ 0#u128 ∧ core.num.U128.from_be_bytes o = c.s6) ∨
      (core.num.U128.from_be_bytes o ≠ 0#u128 ∧ core.num.U128.from_be_bytes o ∈ c.addrs.v6.val) := by
  unfold hostAddressesOf
  simp only [List.mem_append, List.mem_map, List.mem_filter, bne_iff_ne, ne_eq]
  constructor
  · rintro (((h4 | h6) | ⟨x, -, he⟩) | ⟨x, ⟨hx, hx0⟩, he⟩)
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
    · left; left; right
      simp only [hc6, ↓reduceIte, List.mem_singleton]
      rw [← he, to_from_u128]
    · right
      exact ⟨_, ⟨hm, h0⟩, by rw [to_from_u128]⟩

theorem overlaps_refl (p : Udp.Host.ReceivePort) : p.Overlaps p :=
  ⟨rfl, Or.inr (Or.inr rfl), Or.inr (Or.inr rfl), Or.inr (Or.inr rfl)⟩

theorem overlaps_symm {p q : Udp.Host.ReceivePort} (h : p.Overlaps q) : q.Overlaps p := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1.symm, ?_, ?_, ?_⟩
  · rcases h2 with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h.symm)
  · rcases h3 with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h.symm)
  · rcases h4 with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h.symm)

/-- `View` determines its entry list and slices uniquely. -/
theorem view_det {M P : Type} {refM : core.convert.AsRef M (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)} {q : Queue M P}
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
theorem udpSlotCount_replace {M P R : Type} (rowsI : fictionet_core.layer.Rows R (Socket M P))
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
theorem udpSlotCount_row_mut {M P R : Type} (rowsI : fictionet_core.layer.Rows R (Socket M P))
    (hRows : RowsOk rowsI) {t : R} {n idx : Usize} {s0 s1 : Socket M P}
    {back : Option (Socket M P) → R}
    (hc : rowsI.count t = ok n)
    (hro : rowsI.row t idx = ok (some s0))
    (hrm : rowsI.row_mut t idx = ok (some s0, back)) :
    Udp.Host.udpSlotCount rowsI (back (some s1)) = Udp.Host.udpSlotCount rowsI t := by
  obtain ⟨hcnt, hrow'⟩ := hRows.1.2 t idx s0 back hrm s1
  refine udpSlotCount_replace rowsI hc (by rw [hcnt, hc]) fun i _ => ?_
  rw [hrow']
  by_cases e : i = idx
  · subst e
    simp only [↓reduceIte]
    exact ⟨fun _ => ⟨s0, hro⟩, fun _ => ⟨s1, rfl⟩⟩
  · simp [e]

/-- Pigeonhole: if every populated socket row is bound (`s.port ≠ 0`), then
`c.slotCount ≤ q.host.ports.length`. -/
theorem no_free_row_slotCount_le {X M P R AD : Type} {refM : core.convert.AsRef M (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)} {rowsI : fictionet_core.layer.Rows R (Socket M P)} {refA : core.convert.AsRef AD memory.Addresses} {BOOT : Result Bootstrap}
    {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (hs : Sim refM refP rowsI refA BOOT c s q ups n)
    (hnofree : ∀ j : Usize, j.val < n.val → ¬ Free rowsI s.rows j) :
    c.slotCount ≤ q.host.ports.length := by
  classical
  rw [← hs.slots, udpSlotCount_eq rowsI s.rows n hs.count]
  let idxList : List Nat :=
    (List.range n.val).filter fun i =>
      @decide (∃ (hi : i < 2 ^ UScalarTy.Usize.numBits) (sk : Socket M P),
        rowsI.row s.rows (UScalar.ofNatCore i hi) = ok (some sk)) (Classical.propDecidable _)
  let portOfIdx : Nat → Udp.Host.ReceivePort := fun i =>
    if h : ∃ (hi : i < 2 ^ UScalarTy.Usize.numBits) (sk : Socket M P),
        rowsI.row s.rows (UScalar.ofNatCore i hi) = ok (some sk) then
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
        rowsI.row s.rows (UScalar.ofNatCore i h) = ok (some sk) :=
      @of_decide_eq_true _ (Classical.propDecidable _) hi.2
    have hpj : ∃ (h : j < 2 ^ UScalarTy.Usize.numBits) (sk : Socket M P),
        rowsI.row s.rows (UScalar.ofNatCore j h) = ok (some sk) :=
      @of_decide_eq_true _ (Classical.propDecidable _) hj.2
    simp only [portOfIdx, hpi, hpj, ↓reduceDIte] at heq
    let ui : Usize := UScalar.ofNatCore i (Classical.choose hpi)
    let uj : Usize := UScalar.ofNatCore j (Classical.choose hpj)
    let si := Classical.choose (Classical.choose_spec hpi)
    let sj := Classical.choose (Classical.choose_spec hpj)
    have hsi : rowsI.row s.rows ui = ok (some si) := Classical.choose_spec (Classical.choose_spec hpi)
    have hsj : rowsI.row s.rows uj = ok (some sj) := Classical.choose_spec (Classical.choose_spec hpj)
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
        rowsI.row s.rows (UScalar.ofNatCore i h) = ok (some sk) :=
      @of_decide_eq_true _ (Classical.propDecidable _) hi.2
    simp only [portOfIdx, hpi, ↓reduceDIte]
    let ui : Usize := UScalar.ofNatCore i (Classical.choose hpi)
    let si := Classical.choose (Classical.choose_spec hpi)
    have hsi : rowsI.row s.rows ui = ok (some si) := Classical.choose_spec (Classical.choose_spec hpi)
    have huiv : ui.val = i := UScalar.ofNatCore_val_eq _
    have hne_i : si.port ≠ 0#u16 := fun h0 => hnofree ui (by omega) ⟨si, hsi, h0⟩
    exact (hs.ports _).2 ⟨ui, si, by omega, hsi, hne_i, rfl⟩
  have hle := hnodup_map.length_le_of_subset hsub
  simpa [idxList] using hle

/-- `ephemeral_draw` always succeeds with a 32-bit unsigned integer. -/
theorem ephemeral_draw_total (seed step : U32) :
    ∃ r : U32, ephemeral_draw seed step = ok r := by
  unfold ephemeral_draw
  have hs16 : ∀ x : U32, ∃ y, x >>> 16#i32 = ok y := fun x => by
    obtain ⟨y, hy, -⟩ := ok_of_spec (U32.ShiftRight_IScalar_spec x 16#i32 (by decide) (by decide))
    exact ⟨y, hy⟩
  have hs13 : ∀ x : U32, ∃ y, x >>> 13#i32 = ok y := fun x => by
    obtain ⟨y, hy, -⟩ := ok_of_spec (U32.ShiftRight_IScalar_spec x 13#i32 (by decide) (by decide))
    exact ⟨y, hy⟩
  let x0 := core.num.U32.wrapping_add seed (core.num.U32.wrapping_mul step 2654435769#u32)
  obtain ⟨y1, hy1⟩ := hs16 x0
  let x1 := core.num.U32.wrapping_mul (x0 ^^^ y1) 2246822507#u32
  obtain ⟨y2, hy2⟩ := hs13 x1
  let x2 := core.num.U32.wrapping_mul (x1 ^^^ y2) 3266489909#u32
  obtain ⟨y3, hy3⟩ := hs16 x2
  exact ⟨x2 ^^^ y3, by simp only [lift, bind_ok, x0, x1, x2, hy1, hy2, hy3]⟩

theorem ephemeralDrawOf_eq (seed : U32) (k : Nat) (ports : List Udp.Host.ReceivePort)
    (req : Udp.Host.BindRequest) (step r : U32)
    (hstep : step.val = k % 2 ^ 32) (hr : ephemeral_draw seed step = ok r) :
    ephemeralDrawOf seed k ports req = { rand := r.val } := by
  unfold ephemeralDrawOf
  have hst : UScalar.ofNatCore (k % 2 ^ 32) (Nat.mod_lt k (by decide)) = step :=
    UScalar.eq_of_val_eq (by rw [UScalar.ofNatCore_val_eq, hstep])
  have hr' : ephemeral_draw seed (UScalar.ofNatCore (k % 2 ^ 32) (Nat.mod_lt k (by decide))) = ok r := by
    rw [hst]; exact hr
  have hex : ∃ r', ephemeral_draw seed (UScalar.ofNatCore (k % 2 ^ 32) (Nat.mod_lt k (by decide))) = ok r' :=
    ⟨r, hr'⟩
  have hch : Classical.choose hex = r := by
    have := (Classical.choose_spec hex).symm.trans hr'
    rwa [Result.ok.injEq] at this
  simp only [hex, ↓reduceDIte, hch]

theorem find_free_row_loop_spec {X M P R AD : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (refA : core.convert.AsRef AD memory.Addresses) (BOOT : Result Bootstrap)
    (t : R) (n : Usize) (hR : ∀ i, ∃ o, rowsI.row t i = ok o) :
    ∀ (k : Nat) (at' : Usize), n.val - at'.val = k → at'.val ≤ n.val →
      ∃ r, Udp.find_free_row_loop (⟨BOOT, refM, mutM, refP, mutP, rowsI, refA⟩ : memory.Memory X M P R AD)
          t n at' = ok r ∧
        match r with
        | some j => at'.val ≤ j.val ∧ j.val < n.val ∧ Free rowsI t j
        | none => ∀ j : Usize, at'.val ≤ j.val → j.val < n.val → ¬ Free rowsI t j := by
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
      · refine ⟨some at', by rw [Udp.find_free_row_loop]; simp [hlt, hro, hp0],
          le_refl _, hltv, ⟨s, hro, hp0⟩⟩
      · obtain ⟨r, hr, hm⟩ := ih at1 (by omega) (by omega)
        refine ⟨r, by rw [Udp.find_free_row_loop]; simp [hlt, hro, hp0, hat1, hr], ?_⟩
        rcases r with _ | j
        · intro j hj1 hj2 hfr
          by_cases e : j = at'
          · subst e; obtain ⟨s', hs', hp'⟩ := hfr
            rw [hro, Result.ok.injEq, Option.some.injEq] at hs'; subst hs'; exact hp0 hp'
          · exact hm j (by have : j.val ≠ at'.val := fun h => e (UScalar.eq_of_val_eq h); omega) hj2 hfr
        · exact ⟨by omega, hm.2.1, hm.2.2⟩

theorem port_overlaps_loop_spec {X M P R AD : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (refA : core.convert.AsRef AD memory.Addresses) (BOOT : Result Bootstrap)
    (t : R) (req : fictionet_interface_datagrams_with_ports.BindRequest) (n : Usize)
    (hR : ∀ i, ∃ o, rowsI.row t i = ok o) :
    ∀ (k : Nat) (at' : Usize), n.val - at'.val = k → at'.val ≤ n.val →
      ∃ b, Udp.port_overlaps_loop (⟨BOOT, refM, mutM, refP, mutP, rowsI, refA⟩ : memory.Memory X M P R AD)
          t req n at' = ok b ∧
        (b = true ↔ ∃ j : Usize, at'.val ≤ j.val ∧ j.val < n.val ∧ Clash rowsI t req j) := by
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
      · obtain ⟨ov, hov, hovv⟩ := overlaps_spec ⟨s.address, s.port, s.remote⟩ req
        have hrp : Socket.receive_port refM mutM refP mutP s = ok ⟨s.address, s.port, s.remote⟩ := rfl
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
          exact ⟨at', le_refl _, hltv, ⟨s, hro, hp0, hovv.1 rfl⟩⟩

theorem select_ephemeral_loop_spec {X M P R AD : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (refA : core.convert.AsRef AD memory.Addresses) (BOOT : Result Bootstrap)
    {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (hs : Sim refM refP rowsI refA BOOT c s q ups n)
    (hR : ∀ i, ∃ o, rowsI.row s.rows i = ok o)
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
        Udp.select_ephemeral_loop (⟨BOOT, refM, mutM, refP, mutP, rowsI, refA⟩ : memory.Memory X M P R AD)
          s addr rem port remaining = ok r ∧
        r.map (·.val) = ((List.range k).map fun j =>
          1024 + (start + (64512 - k + j)) % 64512).find? check ∧
        (∀ p, r = some p → 1024 ≤ p.val ∧
          ∀ j : Usize, j.val < n.val → ¬ Clash rowsI s.rows ⟨addr, p, rem⟩ j) := by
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
    obtain ⟨b, hb, hbv⟩ := port_overlaps_loop_spec (X := X) refM mutM refP mutP rowsI refA BOOT s.rows
      ⟨addr, port, rem⟩ n hR n.val 0#usize (by simp) (by simp)
    have hpov : Udp.port_overlaps (⟨BOOT, refM, mutM, refP, mutP, rowsI, refA⟩ : memory.Memory X M P R AD)
        s ⟨addr, port, rem⟩ = ok b := by
      unfold Udp.port_overlaps; simp [hs.count, hb]
    have hclash_iff : (b = true) ↔ ¬ Udp.Host.ReceivePort.Unique q.host.ports
        ({ address := addr.map toAddress, port := 0, remote := remoteOf rem : Udp.Host.BindRequest }.withPort port.val) := by
      rw [hbv]
      simp only [Udp.Host.ReceivePort.Unique, not_forall, not_not]
      constructor
      · rintro ⟨j, -, hj, sj, hsj, hpj, hov⟩
        exact ⟨portOfSock sj, (hs.ports _).2 ⟨j, sj, hj, hsj, hpj, rfl⟩, hov⟩
      · rintro ⟨p, hpm, hov⟩
        obtain ⟨j, sj, hj, hsj, hpj, rfl⟩ := (hs.ports p).1 hpm
        exact ⟨j, by simp, hj, sj, hsj, hpj, hov⟩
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
      have := hbv.2 ⟨j, by simp, hj, hcl⟩; cases this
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

theorem select_ephemeral_spec {X M P R AD : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (refA : core.convert.AsRef AD memory.Addresses) (BOOT : Result Bootstrap)
    {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (hs : Sim refM refP rowsI refA BOOT c s q ups n)
    (hR : ∀ i, ∃ o, rowsI.row s.rows i = ok o)
    (req : fictionet_interface_datagrams_with_ports.BindRequest) (rand : U32) :
    ∃ r : Option U16,
      Udp.select_ephemeral (⟨BOOT, refM, mutM, refP, mutP, rowsI, refA⟩ : memory.Memory X M P R AD)
        s req.address req.remote rand = ok r ∧
      Udp.Host.EphemeralSelects ephemeralFacts { rand := rand.val } q.host.ports
        { (bindOf req) with port := 0 } (r.map (·.val)) ∧
      (∀ p, r = some p → 1024 ≤ p.val ∧ p ≠ 0#u16 ∧
        ∀ j : Usize, j.val < n.val → ¬ Clash rowsI s.rows { req with port := p } j) := by
  classical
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
  obtain ⟨r, hr, hfind, hres⟩ := select_ephemeral_loop_spec (X := X) refM mutM refP mutP rowsI refA BOOT hs hR
    req.address req.remote (rand.val % 64512) 64512 port0 EPHEMERAL_COUNT hcntv (le_refl _) hport0'
  refine ⟨r, ?_, ?_, fun p hp => ?_⟩
  · unfold Udp.select_ephemeral
    simp only [hrem, lift, bind_ok, hport0, hr]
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
      rfl
  · obtain ⟨hge, hnc⟩ := hres p hp
    exact ⟨hge, fun h0 => by subst h0; simp at hge, hnc⟩

end UdpLayerSim
