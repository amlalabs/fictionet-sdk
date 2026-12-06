import FictionetProtoUdp
import CoreProofs.Lemmas.Loop.Steps
import Library
import UdpDatagram
import ProtoUdp.Effect.EqV4
import ProtoUdp.Effect.EqV6
import ProtoUdp.Effect.IsV4Addr
import ProtoUdp.Effect.IsV4Eq
import ProtoUdp.Effect.IsV6Eq
import ProtoUdp.Effect.TunnelEnabled
import ProtoUdp.Effect.ContainsV4
import ProtoUdp.Effect.ContainsV6
import ProtoUdp.Effect.HasAnyV4
import ProtoUdp.Effect.ZeroChecksumPermitted
import ProtoUdp.Effect.ZeroChecksumAddressesValid
import ProtoUdp.Effect.IsZeroChecksumError
import ProtoUdp.Effect.SpecificDestinationValid

/-! # Search, address, and zero-checksum helpers for `UdpContext`

Proves the byte-comparison, slice-search, zero-checksum, and specific-destination
lemmas through `ProtoUdpEffect.*`. -/

open Aeneas Aeneas.Std Result fictionet_proto_udp

namespace UdpContext

set_option quotPrecheck false in
/-- The spec's octets for translated octets: the same bits. -/
local notation:max "octs " l:max => List.map (fun b : U8 => (⟨b.bv⟩ : UInt8)) l

set_option quotPrecheck false in
/-- Map a translated `SpecificDestination` to the spec's `Option Udp.Bytes`. -/
local notation:max "specSd " sd:max =>
  match sd with
  | datagram.SpecificDestination.None => (none : Option Udp.Bytes)
  | datagram.SpecificDestination.V4 x => some (octs x.val)
  | datagram.SpecificDestination.V6 x => some (octs x.val)

/-! ## Basic byte and list helpers -/

theorem oct_inj {a b : U8} (h : (⟨a.bv⟩ : UInt8) = ⟨b.bv⟩) : a = b := by
  cases a; cases b
  cases h
  rfl

theorem octs_inj : ∀ {l1 l2 : List U8}, octs l1 = octs l2 → l1 = l2
  | [], [], _ => rfl
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | a :: t1, b :: t2, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [oct_inj h.1, octs_inj h.2]

theorem octs_eq_iff (l1 l2 : List U8) : octs l1 = octs l2 ↔ l1 = l2 :=
  ⟨octs_inj, fun h => by rw [h]⟩

theorem be16_oct (x y : U8) :
    Udp.be16 ⟨x.bv⟩ ⟨y.bv⟩ = x.val * 256 + y.val := by
  show Wire.beNat (Udp.toWire (octs [x, y])) = _
  rw [UdpDatagram.toWire_octs]
  simp [Wire.beNat]

theorem u16_from_be_eq (x y : U8) :
    (core.num.U16.from_be_bytes (Std.Array.make 2#usize [x, y])).val =
      Udp.be16 ⟨x.bv⟩ ⟨y.bv⟩ := by
  rw [Pz.be16_val, be16_oct]

theorem parseHeader_of_len_lt {b : Udp.Bytes} (h : b.length < 8) :
    Udp.parseHeader b = none := by
  match b, h with
  | [], _ | [_], _ | [_, _], _ | [_, _, _], _ | [_, _, _, _], _
  | [_, _, _, _, _], _ | [_, _, _, _, _, _], _ | [_, _, _, _, _, _, _], _ => rfl

theorem forall2_exists_mem {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    (h : List.Forall₂ R l1 l2) {P : α → Prop} {Q : β → Prop}
    (hiff : ∀ a b, R a b → (P a ↔ Q b)) :
    (∃ a ∈ l1, P a) ↔ (∃ b ∈ l2, Q b) := by
  induction h with
  | nil => simp
  | @cons a b l1' l2' hab hrest ih =>
    constructor
    · rintro ⟨a', ha', hpa⟩
      rcases List.mem_cons.1 ha' with rfl | hmem
      · exact ⟨b, List.mem_cons_self, (hiff a' b hab).1 hpa⟩
      · obtain ⟨b', hb', hqb⟩ := ih.1 ⟨a', hmem, hpa⟩
        exact ⟨b', List.mem_cons_of_mem _ hb', hqb⟩
    · rintro ⟨b', hb', hqb⟩
      rcases List.mem_cons.1 hb' with rfl | hmem
      · exact ⟨a, List.mem_cons_self, (hiff a b' hab).2 hqb⟩
      · obtain ⟨a', ha', hpa⟩ := ih.2 ⟨b', hmem, hqb⟩
        exact ⟨a', List.mem_cons_of_mem _ ha', hpa⟩

theorem slice_idx_some {α : Type} (s : Slice α) (i : Usize) (h : i.val < s.length) :
    ∃ x, Slice.index_usize s i = ok x ∧ s.val[i.val]? = some x := by
  have hl : i.val < s.val.length := h
  obtain ⟨x, hxok, hx⟩ := Library.ok_of_spec
    (by step as ⟨x, hx⟩; exact hx : Slice.index_usize s i ⦃ x => x = s.val[i.val]'hl ⦄)
  exact ⟨x, hxok, by rw [List.getElem?_eq_getElem hl, hx]⟩

theorem slice_idx_get {α : Type} {s : Slice α} {i : Usize} {x : α}
    (h : i.val < s.length) (hok : Slice.index_usize s i = ok x) :
    s.val[i.val]? = some x := by
  obtain ⟨y, hyok, hy⟩ := slice_idx_some s i h
  rw [hyok] at hok
  cases Library.ok_inj hok
  exact hy

private def usizeOfLt {n : Usize} (j : Nat) (h : j < n.val) : { u : Usize // u.val = j } :=
  ⟨UScalar.ofNatCore j (Nat.lt_trans h n.hBounds), UScalar.ofNatCore_val_eq _⟩

/-! ## Address comparisons and slice searches -/

theorem eq_v4_value_iff (a b : Std.Array U8 4#usize) :
    ProtoUdpEffect.eqV4Value a b = true ↔ octs a.val = octs b.val := by
  unfold ProtoUdpEffect.eqV4Value
  simp only [decide_eq_true_iff, octs_eq_iff]
  constructor
  · intro heq
    have hv : (core.num.U32.from_be_bytes a).val = (core.num.U32.from_be_bytes b).val := by
      rw [heq]
    rw [CodecMeaning.u32_from_be_bytes, CodecMeaning.u32_from_be_bytes] at hv
    have ha := Wire.beBytes_beNat a.val
    have hb := Wire.beBytes_beNat b.val
    have hla : a.val.length = 4 := by simp
    have hlb : b.val.length = 4 := by simp
    rw [hla] at ha; rw [hlb] at hb
    rw [← ha, ← hb, hv]
  · intro h
    have hab : a = b := Std.Array.ext _ _ h
    rw [hab]

theorem eq_v4_spec (a b : Std.Array U8 4#usize) :
    datagram.eq_v4 a b ⦃ r => r = true ↔ octs a.val = octs b.val ⦄ := by
  rw [ProtoUdpEffect.eq_v4_eq, WP.spec_ok]
  exact eq_v4_value_iff a b

theorem eq_v6_run_spec (a b : Std.Array U8 16#usize) :
    ∃ r w, ProtoUdpEffect.EqV6Run a b r w ∧ (r = true ↔ octs a.val = octs b.val) := by
  have hstep : ∀ i : Usize, i.val < (16#usize : Usize).val →
      (∃ r w, ProtoUdpEffect.EqV6Hit a b i r w) ∨ (∃ w, ProtoUdpEffect.EqV6Skip a b i w) := by
    intro i hi
    obtain ⟨x, hx⟩ := Loop.loopIndex_ok a i hi
    obtain ⟨y, hy⟩ := Loop.loopIndex_ok b i hi
    cases hne : (x != y) with
    | true => exact Or.inl ⟨false, 0, .mk hx hy hne⟩
    | false => exact Or.inr ⟨0, .mk hx hy hne⟩
  obtain ⟨r, wl, hloop⟩ := Loop.LoopSearchSteps.total (n := 16#usize)
    (Skip := ProtoUdpEffect.EqV6Skip a b) (Hit := ProtoUdpEffect.EqV6Hit a b)
    (dflt := true) (start := 0#usize) (fun i _ hi => hstep i hi)
  refine ⟨r, 1 + wl, .mk hloop, ?_⟩
  have hf := hloop.toFirst
  rw [octs_eq_iff]
  match hf with
  | .hit (i := i) (below := hb) (at_i := ha) .. =>
    obtain ⟨_, hhit⟩ := ha
    match hhit with
    | .mk (x := x) (y := y) (at_a := hxa) (at_b := hyb) (differ := hne) =>
      simp only [Bool.false_eq_true, false_iff]
      intro hab
      have hga := Loop.loopIndex_get hxa
      have hgb := Loop.loopIndex_get hyb
      have hx_ne : x ≠ y := by simpa [bne_iff_ne] using hne
      apply hx_ne
      rw [hga.2, hgb.2]
      simp [hab]
  | .none (all := hall) =>
    simp only [true_iff]
    apply List.ext_getElem?
    intro j
    by_cases hj : j < 16
    · obtain ⟨iu, hiuv⟩ := usizeOfLt (n := 16#usize) j (by simpa using hj)
      obtain ⟨_, hskip⟩ := hall iu (by simp [hiuv]) (by simp [hiuv]; omega)
      match hskip with
      | .mk (x := x) (y := y) (at_a := hxa) (at_b := hyb) (same := hsame) =>
        have heq : x = y := by simpa [bne_iff_ne] using hsame
        have hga := Loop.loopIndex_get hxa
        have hgb := Loop.loopIndex_get hyb
        have hla : j < a.val.length := by simp; omega
        have hlb : j < b.val.length := by simp; omega
        rw [List.getElem?_eq_getElem hla, List.getElem?_eq_getElem hlb]
        congr 1
        have ha' := hga.2; have hb' := hgb.2
        simp only [hiuv] at ha' hb'
        rw [← ha', ← hb', heq]
    · have hla : a.val.length ≤ j := by simp; omega
      have hlb : b.val.length ≤ j := by simp; omega
      rw [List.getElem?_eq_none hla, List.getElem?_eq_none hlb]

theorem eq_v6_spec (a b : Std.Array U8 16#usize) :
    datagram.eq_v6 a b ⦃ r => r = true ↔ octs a.val = octs b.val ⦄ := by
  obtain ⟨r, _, hrun, hiff⟩ := eq_v6_run_spec a b
  rw [ProtoUdpEffect.eq_v6_of_run hrun, WP.spec_ok]
  exact hiff

theorem tunnel_enabled_core (entries : Slice datagram.TunnelRange)
    (ports : Udp.TunnelPorts) (port : Std.U16)
    (hr : List.Forall₂ (fun r e => r.low.val = e.low ∧ r.high.val = e.high)
      entries.val ports.entries) :
    ∃ b, datagram.tunnel_enabled entries port = ok b ∧
      (b = true ↔ Udp.TunnelEnabled ports port.val) := by
  have hstep : ∀ i : Usize, i.val < (Slice.len entries).val →
      (∃ r w, ProtoUdpEffect.TunnelEnabledHit entries port i r w) ∨
        (∃ w, ProtoUdpEffect.TunnelEnabledSkip entries port i w) := by
    intro i hi
    obtain ⟨entry, hentry, _⟩ := slice_idx_some entries i hi
    cases hc : ((entry.low <= port) && (port <= entry.high)) with
    | true => exact Or.inl ⟨true, 0, .mk hentry hc⟩
    | false => exact Or.inr ⟨0, .mk hentry hc⟩
  obtain ⟨b, wl, hloop⟩ := Loop.LoopSearchSteps.total (n := Slice.len entries)
    (Skip := ProtoUdpEffect.TunnelEnabledSkip entries port)
    (Hit := ProtoUdpEffect.TunnelEnabledHit entries port)
    (dflt := false) (start := 0#usize) (fun i _ hi => hstep i hi)
  refine ⟨b, ProtoUdpEffect.tunnel_enabled_of_run (.mk hloop), ?_⟩
  have hf := hloop.toFirst
  have hmem_iff : (∃ r ∈ entries.val, r.low.val ≤ port.val ∧ port.val ≤ r.high.val) ↔
      Udp.TunnelEnabled ports port.val := by
    rw [forall2_exists_mem hr (Q := fun e => e.low ≤ port.val ∧ port.val ≤ e.high)
      (fun r e ⟨h1, h2⟩ => by rw [h1, h2])]
    simp only [Udp.TunnelEnabled, Udp.TunnelPorts.modeAt, Option.isSome_map, List.find?_isSome,
      decide_eq_true_eq]
  rw [← hmem_iff]
  match hf with
  | .hit (i := i) (below := hb) (at_i := ha) .. =>
    obtain ⟨_, hhit⟩ := ha
    match hhit with
    | .mk (entry := entry) (at_i := hentry) (in_range := hcond) =>
      simp only [true_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact ⟨entry, List.mem_of_getElem? (slice_idx_get hb hentry), hcond.1, hcond.2⟩
  | .none (all := hall) =>
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨r, hrmem, hlo, hhi⟩
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hrmem
    obtain ⟨iu, hiuv⟩ := usizeOfLt (n := Slice.len entries) j hj
    obtain ⟨_, hskip⟩ := hall iu (by simp [hiuv]) (by simp [hiuv]; exact hj)
    match hskip with
    | .mk (entry := entry) (at_i := hentry) (out_of_range := hcond) =>
      have hgi := slice_idx_get (by simp [hiuv]; exact hj) hentry
      rw [hiuv, List.getElem?_eq_getElem hj, hget, Option.some.injEq] at hgi
      subst hgi
      have htr : ((r.low <= port) && (port <= r.high)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hlo, hhi⟩
      rw [hcond] at htr
      cases htr

theorem contains_v4_run_spec (addrs : Slice datagram.IpAddress) (target : Std.Array U8 4#usize) :
    ∃ b w, ProtoUdpEffect.ContainsV4Run addrs target b w ∧
      (b = true ↔ octs target.val ∈
        addrs.val.map (fun x => match x with | .V4 a => octs a.val | .V6 a => octs a.val)) := by
  have hstep : ∀ i : Usize, i.val < (Slice.len addrs).val →
      (∃ r w, ProtoUdpEffect.ContainsV4Hit addrs target i r w) ∨
        (∃ w, ProtoUdpEffect.ContainsV4Skip addrs target i w) := by
    intro i hi
    obtain ⟨ia, hia, _⟩ := slice_idx_some addrs i hi
    cases hm : ProtoUdpEffect.isV4EqValue ia target with
    | true => exact Or.inl ⟨true, 1, .mk hia hm⟩
    | false => exact Or.inr ⟨1, .mk hia hm⟩
  obtain ⟨b, wl, hloop⟩ := Loop.LoopSearchSteps.total (n := Slice.len addrs)
    (Skip := ProtoUdpEffect.ContainsV4Skip addrs target)
    (Hit := ProtoUdpEffect.ContainsV4Hit addrs target)
    (dflt := false) (start := 0#usize) (fun i _ hi => hstep i hi)
  refine ⟨b, 1 + wl, .mk hloop, ?_⟩
  have hf := hloop.toFirst
  rw [List.mem_map]
  match hf with
  | .hit (i := i) (below := hb) (at_i := ha) .. =>
    obtain ⟨_, hhit⟩ := ha
    match hhit with
    | .mk (ia := ia) (at_i := hia) (matched := hm) =>
      simp only [true_iff]
      cases ia with
      | V4 a =>
        simp only [ProtoUdpEffect.isV4EqValue] at hm
        exact ⟨.V4 a, List.mem_of_getElem? (slice_idx_get hb hia), (eq_v4_value_iff a target).1 hm⟩
      | V6 _ => simp [ProtoUdpEffect.isV4EqValue] at hm
  | .none (all := hall) =>
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨x, hx, heq⟩
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hx
    cases x with
    | V6 a =>
      have hl := congrArg List.length heq
      simp at hl
    | V4 a =>
      obtain ⟨iu, hiuv⟩ := usizeOfLt (n := Slice.len addrs) j hj
      obtain ⟨_, hskip⟩ := hall iu (by simp [hiuv]) (by simp [hiuv]; exact hj)
      match hskip with
      | .mk (ia := ia) (at_i := hia) (missed := hm) =>
        have hgi := slice_idx_get (by simp [hiuv]; exact hj) hia
        rw [hiuv, List.getElem?_eq_getElem hj, hget, Option.some.injEq] at hgi
        subst hgi
        simp only [ProtoUdpEffect.isV4EqValue] at hm
        exact Bool.false_ne_true (hm ▸ (eq_v4_value_iff a target).2 heq)

theorem contains_v6_run_spec (addrs : Slice datagram.IpAddress) (target : Std.Array U8 16#usize) :
    ∃ b w, ProtoUdpEffect.ContainsV6Run addrs target b w ∧
      (b = true ↔ octs target.val ∈
        addrs.val.map (fun x => match x with | .V4 a => octs a.val | .V6 a => octs a.val)) := by
  have hstep : ∀ i : Usize, i.val < (Slice.len addrs).val →
      (∃ r w, ProtoUdpEffect.ContainsV6Hit addrs target i r w) ∨
        (∃ w, ProtoUdpEffect.ContainsV6Skip addrs target i w) := by
    intro i hi
    obtain ⟨ia, hia, _⟩ := slice_idx_some addrs i hi
    cases ia with
    | V4 a => exact Or.inr ⟨1, .mk hia .v4⟩
    | V6 a =>
      obtain ⟨r, we, hrun, _⟩ := eq_v6_run_spec a target
      cases r with
      | true => exact Or.inl ⟨true, 1 + we, .mk hia (.v6 hrun)⟩
      | false => exact Or.inr ⟨1 + we, .mk hia (.v6 hrun)⟩
  obtain ⟨b, wl, hloop⟩ := Loop.LoopSearchSteps.total (n := Slice.len addrs)
    (Skip := ProtoUdpEffect.ContainsV6Skip addrs target)
    (Hit := ProtoUdpEffect.ContainsV6Hit addrs target)
    (dflt := false) (start := 0#usize) (fun i _ hi => hstep i hi)
  refine ⟨b, 1 + wl, .mk hloop, ?_⟩
  have hf := hloop.toFirst
  rw [List.mem_map]
  match hf with
  | .hit (i := i) (below := hb) (at_i := ha) .. =>
    obtain ⟨_, hhit⟩ := ha
    match hhit with
    | .mk (ia := ia) (at_i := hia) (matched := hm) =>
      simp only [true_iff]
      match hm with
      | .v6 (addr := a) (eq_run := heq_run) =>
        obtain ⟨r0, _, hrun0, hiff0⟩ := eq_v6_run_spec a target
        have hdet := (ProtoUdpEffect.EqV6Run.det heq_run hrun0).1
        subst hdet
        exact ⟨.V6 a, List.mem_of_getElem? (slice_idx_get hb hia), hiff0.1 rfl⟩
  | .none (all := hall) =>
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨x, hx, heq⟩
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hx
    cases x with
    | V4 a =>
      have hl := congrArg List.length heq
      simp at hl
    | V6 a =>
      obtain ⟨iu, hiuv⟩ := usizeOfLt (n := Slice.len addrs) j hj
      obtain ⟨_, hskip⟩ := hall iu (by simp [hiuv]) (by simp [hiuv]; exact hj)
      match hskip with
      | .mk (ia := ia) (at_i := hia) (missed := hm) =>
        have hgi := slice_idx_get (by simp [hiuv]; exact hj) hia
        rw [hiuv, List.getElem?_eq_getElem hj, hget, Option.some.injEq] at hgi
        subst hgi
        match hm with
        | .v6 (eq_run := heq_run) =>
          obtain ⟨r0, _, hrun0, hiff0⟩ := eq_v6_run_spec a target
          have hdet := (ProtoUdpEffect.EqV6Run.det heq_run hrun0).1
          subst hdet
          exact Bool.false_ne_true (hiff0.2 heq)

theorem has_any_v4_run_spec (addrs : Slice datagram.IpAddress) :
    ∃ b w, ProtoUdpEffect.HasAnyV4Run addrs b w ∧
      (b = false ↔ ∀ a ∈ addrs.val.map
        (fun x => match x with | .V4 v => octs v.val | .V6 v => octs v.val), a.length ≠ 4) := by
  have hstep : ∀ i : Usize, i.val < (Slice.len addrs).val →
      (∃ r w, ProtoUdpEffect.HasAnyV4Hit addrs i r w) ∨
        (∃ w, ProtoUdpEffect.HasAnyV4Skip addrs i w) := by
    intro i hi
    obtain ⟨ia, hia, _⟩ := slice_idx_some addrs i hi
    cases hv : ProtoUdpEffect.isV4AddrValue ia with
    | true => exact Or.inl ⟨true, 1, .mk hia hv⟩
    | false => exact Or.inr ⟨1, .mk hia hv⟩
  obtain ⟨b, wl, hloop⟩ := Loop.LoopSearchSteps.total (n := Slice.len addrs)
    (Skip := ProtoUdpEffect.HasAnyV4Skip addrs)
    (Hit := ProtoUdpEffect.HasAnyV4Hit addrs)
    (dflt := false) (start := 0#usize) (fun i _ hi => hstep i hi)
  refine ⟨b, 1 + wl, .mk hloop, ?_⟩
  have hf := hloop.toFirst
  match hf with
  | .hit (i := i) (below := hb) (at_i := ha) .. =>
    obtain ⟨_, hhit⟩ := ha
    match hhit with
    | .mk (ia := ia) (at_i := hia) (is_v4 := hv) =>
      simp only [Bool.true_eq_false, false_iff, not_forall]
      cases ia with
      | V4 v =>
        refine ⟨octs v.val, List.mem_map.2 ⟨.V4 v, List.mem_of_getElem? (slice_idx_get hb hia), rfl⟩,
          by simp⟩
      | V6 _ => simp [ProtoUdpEffect.isV4AddrValue] at hv
  | .none (all := hall) =>
    simp only [true_iff]
    intro a ha
    rw [List.mem_map] at ha
    obtain ⟨x, hx, rfl⟩ := ha
    cases x with
    | V6 v => simp
    | V4 v =>
      obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hx
      obtain ⟨iu, hiuv⟩ := usizeOfLt (n := Slice.len addrs) j hj
      obtain ⟨_, hskip⟩ := hall iu (by simp [hiuv]) (by simp [hiuv]; exact hj)
      match hskip with
      | .mk (ia := ia) (at_i := hia) (not_v4 := hnv) =>
        have hgi := slice_idx_get (by simp [hiuv]; exact hj) hia
        rw [hiuv, List.getElem?_eq_getElem hj, hget, Option.some.injEq] at hgi
        subst hgi
        simp [ProtoUdpEffect.isV4AddrValue] at hnv

/-! ## Zero-checksum error check -/

theorem zero_checksum_error_core (T : Type) (inst : datagram.ReceiveTunnels T) (t : T)
    (s : Slice U8) (a : datagram.Addresses) (ctx : Udp.RecvCtx)
    (ha : match a, ctx.addrs with
      | datagram.Addresses.V4 s d, Udp.IpAddrs.v4 s' d' _ _ => octs s.val = s' ∧ octs d.val = d'
      | datagram.Addresses.V6 s d, Udp.IpAddrs.v6 s' d' _ _ => octs s.val = s' ∧ octs d.val = d'
      | _, _ => False)
    (he : ∀ p : Std.U16, inst.port_enabled t p = ok (ctx.tunnelPorts.modeAt p.val).isSome) :
    ∃ b, datagram.is_zero_checksum_error inst s a t = ok b ∧
      (b = true ↔ Udp.ZeroChecksumError ctx (octs s.val)) := by
  unfold Udp.ZeroChecksumError Udp.TunnelEnabled
  cases a <;> cases hca : ctx.addrs <;> rw [hca] at ha
  · exact ⟨false, ProtoUdpEffect.is_zero_checksum_error_of_run .v4, by simp [Udp.IpAddrs.isV6]⟩
  · cases ha
  · cases ha
  · rename_i _ _ s' d' hs' hd'
    by_cases hlt : Slice.len s < udp.HEADER_LEN
    · have hs8 : (octs s.val).length < 8 := by
        rw [ProtoUdpEffect.header_len_eq] at hlt
        rw [List.length_map]; show s.length < 8; scalar_tac
      exact ⟨false, ProtoUdpEffect.is_zero_checksum_error_of_run (.short hlt),
        by simp [parseHeader_of_len_lt hs8]⟩
    · have h8 : 8 ≤ s.val.length := by
        rw [ProtoUdpEffect.header_len_eq] at hlt
        show 8 ≤ s.length; scalar_tac
      obtain ⟨fe, hl⟩ := UdpDatagram.firstEight s.val h8
      have hp : Udp.parseHeader (octs s.val) =
          some ⟨Udp.be16 ⟨fe.b0.bv⟩ ⟨fe.b1.bv⟩, Udp.be16 ⟨fe.b2.bv⟩ ⟨fe.b3.bv⟩,
                Udp.be16 ⟨fe.b4.bv⟩ ⟨fe.b5.bv⟩, Udp.be16 ⟨fe.b6.bv⟩ ⟨fe.b7.bv⟩⟩ := by
        rw [hl]; rfl
      have hx6 : Slice.index_usize s 6#usize = ok fe.b6 :=
        UdpDatagram.slice_idx_eq s 6#usize fe.b6 (by scalar_tac) (by simp [hl])
      have hx7 : Slice.index_usize s 7#usize = ok fe.b7 :=
        UdpDatagram.slice_idx_eq s 7#usize fe.b7 (by scalar_tac) (by simp [hl])
      set csum := core.num.U16.from_be_bytes (Std.Array.make 2#usize [fe.b6, fe.b7])
      cases hck : (csum != 0#u16) with
      | true =>
        refine ⟨false, ProtoUdpEffect.is_zero_checksum_error_of_run
          (.nonzero hlt (.mk hx6 hx7) hck), ?_⟩
        simp only [Bool.false_eq_true, false_iff]
        rintro ⟨h, hph, hcz, -⟩
        rw [hp, Option.some.injEq] at hph; subst hph
        have hnz : csum ≠ 0#u16 := by simpa [bne_iff_ne] using hck
        apply hnz
        apply UScalar.eq_of_val_eq
        rw [u16_from_be_eq]; exact hcz
      | false =>
        have hcs0 : csum = 0#u16 := by simpa [bne_iff_ne] using hck
        have hck0 : Udp.be16 ⟨fe.b6.bv⟩ ⟨fe.b7.bv⟩ = 0 := by
          rw [← u16_from_be_eq]
          exact congrArg UScalar.val hcs0
        have hx2 : Slice.index_usize s 2#usize = ok fe.b2 :=
          UdpDatagram.slice_idx_eq s 2#usize fe.b2 (by scalar_tac) (by simp [hl])
        have hx3 : Slice.index_usize s 3#usize = ok fe.b3 :=
          UdpDatagram.slice_idx_eq s 3#usize fe.b3 (by scalar_tac) (by simp [hl])
        set dp := core.num.U16.from_be_bytes (Std.Array.make 2#usize [fe.b2, fe.b3])
        refine ⟨!(ctx.tunnelPorts.modeAt dp.val).isSome,
          ProtoUdpEffect.is_zero_checksum_error_of_run
            (.zero_v6 hlt (.mk hx6 hx7) hck (.mk (.mk hx2 hx3) (he dp))), ?_⟩
        rw [u16_from_be_eq]
        simp only [hp, Option.some.injEq, Udp.noChecksum, Udp.IpAddrs.isV6, exists_eq_left',
          hck0, true_and, Bool.not_eq_true', Bool.eq_false_iff]

/-! ## Specific-destination delivery -/

private theorem sd_none_left {ifaces : List Udp.Bytes}
    (h : ∃ sd', (none : Option Udp.Bytes) = some sd' ∧ sd'.length = 4 ∧ sd' ∈ ifaces) : False := by
  obtain ⟨_, hn, -⟩ := h
  cases hn

private theorem sd_some_mem {x : Udp.Bytes} {ifaces : List Udp.Bytes}
    (h : ∃ sd', some x = some sd' ∧ sd'.length = 4 ∧ sd' ∈ ifaces) : x ∈ ifaces := by
  obtain ⟨sd', hs, -, hm⟩ := h
  cases hs
  exact hm

private theorem sd_some_v6_false {v : Std.Array U8 16#usize} {ifaces : List Udp.Bytes}
    (h : ∃ sd', some (octs v.val) = some sd' ∧ sd'.length = 4 ∧ sd' ∈ ifaces) : False := by
  obtain ⟨sd', hs, hlen, -⟩ := h
  cases hs
  simp at hlen

theorem specific_destination_valid_core (a : datagram.Addresses) (bk : datagram.BroadcastKind)
    (sd : datagram.SpecificDestination) (iface : Slice datagram.IpAddress)
    (ctx : Udp.RecvCtx)
    (ha : match a, ctx.addrs with
      | datagram.Addresses.V4 s d, Udp.IpAddrs.v4 s' d' _ _ => octs s.val = s' ∧ octs d.val = d'
      | datagram.Addresses.V6 s d, Udp.IpAddrs.v6 s' d' _ _ => octs s.val = s' ∧ octs d.val = d'
      | _, _ => False)
    (hbk : (match bk with | .Other => false | .DirectedBroadcast => true) =
      ctx.destinationIsBroadcast)
    (hsd : specSd sd = ctx.specificDestination)
    (hif : ctx.interfaceAddresses =
      iface.val.map fun x => match x with | .V4 b => octs b.val | .V6 b => octs b.val) :
    ∃ b, datagram.specific_destination_valid a bk sd iface = ok b ∧
      (b = true ↔ Udp.SpecificDestinationValid ctx) ∧
      (b = true ↔ Udp.IpDelivery ctx) := by
  have hcore : ∃ b, datagram.specific_destination_valid a bk sd iface = ok b ∧
      (b = true ↔ Udp.SpecificDestinationValid ctx) := by
    unfold Udp.SpecificDestinationValid
    cases a <;> cases hca : ctx.addrs <;> rw [hca] at ha
    · rename_i src dst s' d' hs' hd'
      obtain ⟨rfl, rfl⟩ := ha
      obtain ⟨first, hfirst_ok⟩ := Loop.loopIndex_ok dst 0#usize (by decide)
      have hfirst_get := (Loop.loopIndex_get hfirst_ok).2
      have hhead : ((octs dst.val).headD 0).toNat = first.val := by
        have hl4 : dst.val.length = 4 := by simp
        match hdl : dst.val, hl4 with
        | [x0, x1, x2, x3], _ =>
          simp only [hdl] at hfirst_get
          subst hfirst_get
          rfl
      have hlim_iff : ProtoUdpEffect.eqV4Value dst (Std.Array.repeat 4#usize 255#u8) = true ↔
          octs dst.val = [255, 255, 255, 255] := by
        rw [eq_v4_value_iff]
        have h255 : octs (Std.Array.repeat 4#usize 255#u8).val = [255, 255, 255, 255] := by decide
        rw [h255]
      have hgrp_iff : ProtoUdpEffect.v4IsGroupDest bk dst first = true ↔
          (ctx.destinationIsBroadcast = true ∨ octs dst.val = [255, 255, 255, 255] ∨
            (224 ≤ ((octs dst.val).headD 0).toNat ∧ ((octs dst.val).headD 0).toNat < 240)) := by
        unfold ProtoUdpEffect.v4IsGroupDest
        have hle : (224#u8 ≤ first) ↔ 224 ≤ first.val := Iff.rfl
        have hlt' : (first < 240#u8) ↔ first.val < 240 := Iff.rfl
        cases bk <;> rw [← hbk] <;>
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hlim_iff, hhead, hle, hlt'] <;>
          tauto
      cases hgrp : ProtoUdpEffect.v4IsGroupDest bk dst first with
      | true =>
        have hg := hgrp_iff.1 hgrp
        simp only [hg, ↓reduceIte]
        cases sd with
        | None =>
          obtain ⟨has4, _, hrun, hhas4⟩ := has_any_v4_run_spec iface
          refine ⟨!has4, ProtoUdpEffect.specific_destination_valid_of_run
            (.v4_group hfirst_ok hgrp (.none hrun)), ?_⟩
          rw [← hif] at hhas4
          rw [← hsd]
          simp only [Bool.not_eq_true', hhas4]
          constructor
          · intro hall; exact Or.inr ⟨trivial, hall⟩
          · intro h
            cases h with
            | inl h1 => exact (sd_none_left h1).elim
            | inr h2 => exact h2.2
        | V4 v =>
          obtain ⟨b, _, hrun, hb⟩ := contains_v4_run_spec iface v
          refine ⟨b, ProtoUdpEffect.specific_destination_valid_of_run
            (.v4_group hfirst_ok hgrp (.v4 hrun)), ?_⟩
          rw [hb, ← hif, ← hsd]
          constructor
          · intro hmem
            have hfound : ∃ sd', some (octs v.val) = some sd' ∧ sd'.length = 4 ∧
                sd' ∈ ctx.interfaceAddresses := ⟨octs v.val, rfl, by simp, hmem⟩
            exact Or.inl hfound
          · intro h
            cases h with
            | inl h1 => exact sd_some_mem h1
            | inr h2 => cases h2.1
        | V6 v =>
          refine ⟨false, ProtoUdpEffect.specific_destination_valid_of_run
            (.v4_group hfirst_ok hgrp .v6), ?_⟩
          simp only [Bool.false_eq_true, false_iff, ← hsd]
          intro h
          cases h with
          | inl h1 => exact sd_some_v6_false h1
          | inr h2 => cases h2.1
      | false =>
        have hng : ¬ (ctx.destinationIsBroadcast = true ∨ octs dst.val = [255, 255, 255, 255] ∨
            (224 ≤ ((octs dst.val).headD 0).toNat ∧ ((octs dst.val).headD 0).toNat < 240)) := by
          intro h; have := hgrp_iff.2 h; rw [hgrp] at this; cases this
        simp only [hng, ↓reduceIte]
        cases sd with
        | None =>
          exact ⟨false, ProtoUdpEffect.specific_destination_valid_of_run
            (.v4_unicast hfirst_ok hgrp .none), by simp [← hsd]⟩
        | V4 v =>
          refine ⟨ProtoUdpEffect.eqV4Value v dst, ProtoUdpEffect.specific_destination_valid_of_run
            (.v4_unicast hfirst_ok hgrp .v4), ?_⟩
          rw [eq_v4_value_iff, ← hsd]; simp
        | V6 v =>
          refine ⟨false, ProtoUdpEffect.specific_destination_valid_of_run
            (.v4_unicast hfirst_ok hgrp .v6), ?_⟩
          rw [← hsd]
          simp only [Bool.false_eq_true, false_iff, Option.some.injEq]
          intro heq
          have hl := congrArg List.length heq
          simp at hl
    · cases ha
    · cases ha
    · rename_i src dst s' d' hs' hd'
      obtain ⟨rfl, rfl⟩ := ha
      cases sd with
      | None =>
        exact ⟨false, ProtoUdpEffect.specific_destination_valid_of_run (.v6 .none), by simp [← hsd]⟩
      | V4 v =>
        refine ⟨false, ProtoUdpEffect.specific_destination_valid_of_run (.v6 .v4), ?_⟩
        simp only [Bool.false_eq_true, false_iff, ← hsd, Option.some.injEq]
        intro heq
        have hl := congrArg List.length heq
        simp at hl
      | V6 v =>
        obtain ⟨b, _, hrun, hb⟩ := eq_v6_run_spec v dst
        refine ⟨b, ProtoUdpEffect.specific_destination_valid_of_run (.v6 (.v6 hrun)), ?_⟩
        rw [hb, ← hsd]; simp
  obtain ⟨b, hb, hiff⟩ := hcore
  exact ⟨b, hb, hiff, hiff⟩

end UdpContext
