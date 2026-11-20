import IpRustOptions

/-! # What the engine charges is the spec's storage

Every item the engine keeps is charged by a function of its own
(`output_storage`, `frame_storage`, `outgoing_storage`, ...). On a range
inside its buffer (`HeldIn`) and a buffer type meeting `BufferLaws`, each
charge is the spec's storage of the item's view, whenever that storage fits
64 bits (it always does for an item the engine holds: it is part of
`Machine.storage`, which is the engine's `u64` count). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

section Charge

variable {B : Type} (bytes : B → List U8)

theorem held_length (h : types.Held B) (hin : HeldIn bytes h) :
    (held bytes h).length = h.span.end.val - h.span.start.val := by
  unfold held octets
  simp only [List.length_map, List.length_take, List.length_drop]
  have := hin.2
  omega

theorem held_len (inst : core.convert.AsRef B (Slice U8)) (h : types.Held B)
    (hin : HeldIn bytes h) :
    ∃ n, types.Held.len inst h = ok n ∧ n.val = (held bytes h).length := by
  unfold types.Held.len
  have le : h.span.start ≤ h.span.end := (UScalar.le_equiv _ _).mpr hin.1
  simp only [le, ↓reduceIte]
  obtain ⟨d, hd, hdv⟩ := ok_of_spec (Usize.sub_spec (x := h.span.end) (y := h.span.start)
    (by have := hin.1; scalar_tac))
  simp only [hd, bind_ok]
  refine ⟨_, rfl, ?_⟩
  have small : d.val < 2 ^ UScalarTy.U64.numBits := by
    have hb := d.hBounds
    have nb : UScalarTy.Usize.numBits ≤ 64 := by
      simp only [UScalarTy.numBits]; cases System.Platform.numBits_eq <;> simp_all
    have : 2 ^ UScalarTy.Usize.numBits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) nb
    simp only [UScalarTy.U64_numBits_eq]
    omega
  rw [held_length bytes h hin, UScalar.cast_val_eq, Nat.mod_eq_of_lt small, hdv.1]

/-- The octets of a range, through the buffer's `AsRef`. -/
theorem held_bytes {Draft : Type} {draft : Draft → List U8} {inst : buffer.Buffer B Draft}
    (laws : BufferLaws bytes inst draft) (h : types.Held B) (hin : HeldIn bytes h) :
    ∃ sl, types.Held.bytes inst.coreconvertAsRefSelfSliceU8Inst h = ok sl ∧
      octets sl.val = held bytes h := by
  obtain ⟨all, hall, hv⟩ := laws.read h.buf
  unfold types.Held.bytes
  have le : h.span.start ≤ h.span.end := (UScalar.le_equiv _ _).mpr hin.1
  have inside : h.span.end ≤ Slice.len all :=
    (UScalar.le_equiv _ _).mpr (by simp [Slice.len, hv, hin.2])
  simp only [hall, bind_ok, le, inside, ↓reduceIte]
  obtain ⟨sl, hsl, hslv⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
      { start := h.span.start, «end» := h.span.end } all hin.1
      (by simp [Slice.length, hv, hin.2]))
  refine ⟨sl, ?_, ?_⟩
  · exact hsl
  · rw [hslv.1]
    simp [held, List.slice, hv]

theorem octets_addr (a : fictionet_core.net.header.Address) :
    ∃ n, fictionet_core.endpoints.Address.octets a = ok n ∧ n.val = (addr a).length := by
  cases a <;> simp [fictionet_core.endpoints.Address.octets, addr, length_a4, length_a16]

theorem spec_storage_addr (a : Option fictionet_core.net.header.Address) :
    ∃ n, engine.spec_storage a = ok n ∧ n.val = IpSpec.storageAddress (optAddr a) := by
  cases a with
  | none => simp [engine.spec_storage, optAddr, IpSpec.storageAddress]
  | some a =>
    obtain ⟨n, hn, hv⟩ := octets_addr a
    exact ⟨n, by simp [engine.spec_storage, hn], by simp [hv, optAddr, IpSpec.storageAddress]⟩

theorem delivery_storage_eq (d : engine.Delivery B) :
    (delivery bytes d).storage = (addr d.source).length + (addr d.destination).length +
      (held bytes d.header).length + IpSpec.storageAddress (optAddr d.spec_dest) +
      (held bytes d.payload).length + (held bytes d.invoking).length := rfl

theorem control_storage_eq (c : engine.Control B) :
    (control bytes c).storage = (addr c.source).length + (addr c.destination).length +
      (held bytes c.header).length + IpSpec.storageAddress (optAddr c.spec_dest) +
      (held bytes c.bytes).length := rfl

theorem transport_storage_eq (e : engine.TransportError B) :
    (output bytes (.TransportError e)).storage = (control bytes e.control).storage +
      (held bytes e.original_header).length + (held bytes e.quoted).length +
      (message (isV6 e.control.source) (held bytes e.control.bytes)).storage := rfl

theorem refused_storage_eq (r : engine.Send B) :
    (output bytes (.Refused r)).storage = (addr r.source).length + (addr r.destination).length +
      (held bytes r.options).length + (held bytes r.payload).length := rfl

theorem add_ok (a b : U64) (h : a.val + b.val < 2 ^ 64) :
    ∃ c, a + b = ok c ∧ c.val = a.val + b.val :=
  ok_of_spec (UScalar.add_spec (x := a) (y := b) (by scalar_tac))

theorem delivery_charge (inst : core.convert.AsRef B (Slice U8)) (d : engine.Delivery B)
    (hin : DeliveryIn bytes d) (small : (delivery bytes d).storage < 2 ^ 64) :
    ∃ n, engine.delivery_storage inst d = ok n ∧ n.val = (delivery bytes d).storage := by
  obtain ⟨hh, hp, hi⟩ := hin
  obtain ⟨a, ha, hav⟩ := octets_addr d.source
  obtain ⟨b, hb, hbv⟩ := octets_addr d.destination
  obtain ⟨c, hc, hcv⟩ := held_len bytes inst d.header hh
  obtain ⟨e, he, hev⟩ := spec_storage_addr d.spec_dest
  obtain ⟨f, hf, hfv⟩ := held_len bytes inst d.payload hp
  obtain ⟨g, hg, hgv⟩ := held_len bytes inst d.invoking hi
  rw [delivery_storage_eq] at small ⊢
  unfold engine.delivery_storage
  simp only [ha, hb, hc, he, hf, hg, bind_ok]
  obtain ⟨s1, h1, v1⟩ := add_ok a b (by omega)
  obtain ⟨s2, h2, v2⟩ := add_ok s1 c (by omega)
  obtain ⟨s3, h3, v3⟩ := add_ok s2 e (by omega)
  obtain ⟨s4, h4, v4⟩ := add_ok s3 f (by omega)
  obtain ⟨s5, h5, v5⟩ := add_ok s4 g (by omega)
  simp only [h1, h2, h3, h4, h5, bind_ok]
  exact ⟨s5, rfl, by omega⟩

theorem control_charge (inst : core.convert.AsRef B (Slice U8)) (c : engine.Control B)
    (hin : ControlIn bytes c) (small : (control bytes c).storage < 2 ^ 64) :
    ∃ n, engine.control_storage inst c = ok n ∧ n.val = (control bytes c).storage := by
  obtain ⟨hh, hb⟩ := hin
  obtain ⟨a, ha, hav⟩ := octets_addr c.source
  obtain ⟨b, hb', hbv⟩ := octets_addr c.destination
  obtain ⟨x, hx, hxv⟩ := held_len bytes inst c.header hh
  obtain ⟨e, he, hev⟩ := spec_storage_addr c.spec_dest
  obtain ⟨f, hf, hfv⟩ := held_len bytes inst c.bytes hb
  rw [control_storage_eq] at small ⊢
  unfold engine.control_storage
  simp only [ha, hb', hx, he, hf, bind_ok]
  obtain ⟨s1, h1, v1⟩ := add_ok a b (by omega)
  obtain ⟨s2, h2, v2⟩ := add_ok s1 x (by omega)
  obtain ⟨s3, h3, v3⟩ := add_ok s2 e (by omega)
  obtain ⟨s4, h4, v4⟩ := add_ok s3 f (by omega)
  simp only [h1, h2, h3, h4, bind_ok]
  exact ⟨s4, rfl, by omega⟩

open FictionetSpec.Ip (byteAt) in
/-- The data octets of a received ICMP message's value, by its type. -/
theorem message_storage (ipv6 : Bool) (b : List UInt8) :
    (message ipv6 b).storage =
      if ipv6 then
        (if byteAt b 0 = 1 ∨ byteAt b 0 = 2 ∨ byteAt b 0 = 3 ∨ byteAt b 0 = 4 ∨
            byteAt b 0 = 128 ∨ byteAt b 0 = 129 then b.length - 8 else b.length - 4)
      else if byteAt b 0 = 0 ∨ byteAt b 0 = 3 ∨ byteAt b 0 = 4 ∨ byteAt b 0 = 5 ∨
          byteAt b 0 = 8 ∨ byteAt b 0 = 11 ∨ byteAt b 0 = 12 then b.length - 8
      else if byteAt b 0 = 13 ∨ byteAt b 0 = 14 ∨ byteAt b 0 = 15 ∨ byteAt b 0 = 16 then 0
      else b.length - 4 := by
  cases ipv6
  · simp only [message, Bool.false_eq_true, ↓reduceIte, IpSpec.icmp4Message]
    split <;> simp_all [IpSpec.IcmpMessage.storage]
  · simp only [message, ↓reduceIte, IpSpec.icmp6Message]
    split
    all_goals (try split)
    all_goals simp_all [IpSpec.IcmpMessage.storage]

theorem message_charge {Draft : Type} {draft : Draft → List U8} {inst : buffer.Buffer B Draft}
    (laws : BufferLaws bytes inst draft) (ipv6 : Bool) (c : engine.Control B)
    (hin : HeldIn bytes c.bytes) :
    ∃ n, engine.control_message_storage inst.coreconvertAsRefSelfSliceU8Inst ipv6 c = ok n ∧
      n.val = (message ipv6 (held bytes c.bytes)).storage := by
  obtain ⟨sl, hsl, hslv⟩ := held_bytes bytes laws c.bytes hin
  obtain ⟨k, hk, hkv⟩ := byte_at_spec sl 0#usize
  obtain ⟨len, hlen, hlenv⟩ := held_len bytes inst.coreconvertAsRefSelfSliceU8Inst c.bytes hin
  rw [hslv] at hkv
  unfold engine.control_message_storage
  simp only [hsl, hk, hlen, bind_ok]
  rw [message_storage]
  have e8 : ∃ x, (if len > 8#u64 then len - 8#u64 else ok 0#u64) = ok x ∧
      x.val = (held bytes c.bytes).length - 8 := by
    split
    · rename_i h
      have := (UScalar.lt_equiv _ _).mp h
      obtain ⟨x, hx, hxv⟩ := ok_of_spec (UScalar.sub_spec (x := len) (y := 8#u64)
        (by simp at this ⊢; omega))
      exact ⟨x, hx, by simp at hxv this ⊢; omega⟩
    · rename_i h
      have : ¬ 8 < len.val := fun h' => h ((UScalar.lt_equiv _ _).mpr (by simpa using h'))
      exact ⟨0#u64, rfl, by simp; omega⟩
  have e4 : ∃ x, (if len > 4#u64 then len - 4#u64 else ok 0#u64) = ok x ∧
      x.val = (held bytes c.bytes).length - 4 := by
    split
    · rename_i h
      have := (UScalar.lt_equiv _ _).mp h
      obtain ⟨x, hx, hxv⟩ := ok_of_spec (UScalar.sub_spec (x := len) (y := 4#u64)
        (by simp at this ⊢; omega))
      exact ⟨x, hx, by simp at hxv this ⊢; omega⟩
    · rename_i h
      have : ¬ 4 < len.val := fun h' => h ((UScalar.lt_equiv _ _).mpr (by simpa using h'))
      exact ⟨0#u64, rfl, by simp; omega⟩
  obtain ⟨x8, h8, v8⟩ := e8
  obtain ⟨x4, h4, v4⟩ := e4
  simp only [h8, h4, bind_ok]
  cases ipv6
  all_goals simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq,
    UScalar.eq_equiv, hkv]
  all_goals split_ifs <;> simp_all

theorem address_pair (a b : fictionet_core.net.header.Address) (small : (addr a).length + (addr b).length < 2 ^ 64) :
    ∃ n, (do let i ← fictionet_core.endpoints.Address.octets a; let i1 ← fictionet_core.endpoints.Address.octets b; i + i1) = ok n ∧
      n.val = (addr a).length + (addr b).length := by
  obtain ⟨x, hx, hxv⟩ := octets_addr a
  obtain ⟨y, hy, hyv⟩ := octets_addr b
  obtain ⟨z, hz, hzv⟩ := add_ok x y (by omega)
  simp only [hx, hy, bind_ok, hz]
  exact ⟨z, rfl, by omega⟩

theorem output_charge {Draft : Type} {draft : Draft → List U8} {inst : buffer.Buffer B Draft}
    (laws : BufferLaws bytes inst draft) (o : engine.Output B) (hin : OutputIn bytes o)
    (small : (output bytes o).storage < 2 ^ 64) :
    ∃ n, engine.output_storage inst.coreconvertAsRefSelfSliceU8Inst o = ok n ∧
      n.val = (output bytes o).storage := by
  cases o with
  | Ipsec d =>
    simp only [output, IpSpec.Output.storage] at small ⊢
    exact delivery_charge bytes _ d hin small
  | Deliver d h =>
    simp only [output, IpSpec.Output.storage] at small ⊢
    exact delivery_charge bytes _ d hin small
  | Icmp c =>
    simp only [output, IpSpec.Output.storage] at small ⊢
    exact control_charge bytes _ c hin small
  | Neighbor c =>
    simp only [output, IpSpec.Output.storage] at small ⊢
    exact control_charge bytes _ c hin small
  | IcmpUser c =>
    simp only [output, IpSpec.Output.storage] at small ⊢
    obtain ⟨x, hx, hxv⟩ := control_charge bytes inst.coreconvertAsRefSelfSliceU8Inst c hin
      (by omega)
    obtain ⟨y, hy, hyv⟩ := message_charge bytes laws (isV6 c.source) c hin.2
    obtain ⟨z, hz, hzv⟩ := add_ok x y (by omega)
    unfold engine.output_storage
    have v6 : fictionet_core.endpoints.Address.is_v6 c.source = ok (isV6 c.source) := by
      cases c.source <;> rfl
    simp only [hx, v6, hy, bind_ok, hz]
    exact ⟨z, rfl, by omega⟩
  | TransportError e =>
    obtain ⟨hc, ho, hq⟩ := hin
    rw [transport_storage_eq] at small ⊢
    obtain ⟨x, hx, hxv⟩ := control_charge bytes inst.coreconvertAsRefSelfSliceU8Inst e.control hc
      (by omega)
    obtain ⟨a, ha, hav⟩ := held_len bytes inst.coreconvertAsRefSelfSliceU8Inst e.original_header ho
    obtain ⟨b, hb, hbv⟩ := held_len bytes inst.coreconvertAsRefSelfSliceU8Inst e.quoted hq
    obtain ⟨y, hy, hyv⟩ := message_charge bytes laws (isV6 e.control.source) e.control hc.2
    obtain ⟨s1, h1, v1⟩ := add_ok x a (by omega)
    obtain ⟨s2, h2, v2⟩ := add_ok s1 b (by omega)
    obtain ⟨s3, h3, v3⟩ := add_ok s2 y (by omega)
    unfold engine.output_storage
    have v6 : fictionet_core.endpoints.Address.is_v6 e.control.source = ok (isV6 e.control.source) := by
      cases e.control.source <;> rfl
    simp only [hx, ha, h1, hb, h2, v6, hy, h3, bind_ok]
    exact ⟨s3, rfl, by omega⟩
  | PathMtuChanged n =>
    simp only [output, IpSpec.Output.storage] at small ⊢
    exact address_pair n.source n.destination small
  | PathMtuProbeDue n =>
    simp only [output, IpSpec.Output.storage] at small ⊢
    exact address_pair n.source n.destination small
  | RouteChanged d t g =>
    simp only [output, IpSpec.Output.storage] at small ⊢
    exact address_pair d g small
  | Refused r =>
    obtain ⟨ho, hp⟩ := hin
    rw [refused_storage_eq] at small ⊢
    obtain ⟨p, hp1, hpv⟩ := octets_addr r.source
    obtain ⟨q, hq1, hqv⟩ := octets_addr r.destination
    obtain ⟨a, ha, hav⟩ := held_len bytes inst.coreconvertAsRefSelfSliceU8Inst r.options ho
    obtain ⟨b, hb, hbv⟩ := held_len bytes inst.coreconvertAsRefSelfSliceU8Inst r.payload hp
    obtain ⟨s0, h0, v0⟩ := add_ok p q (by omega)
    obtain ⟨s1, h1, v1⟩ := add_ok s0 a (by omega)
    obtain ⟨s2, h2, v2⟩ := add_ok s1 b (by omega)
    unfold engine.output_storage
    simp only [hp1, hq1, h0, ha, h1, hb, h2, bind_ok]
    exact ⟨s2, rfl, by omega⟩
  | RefusedSetting v => exact ⟨0#u64, rfl, by simp [output, IpSpec.Output.storage]⟩
  | Sizes r s => exact ⟨0#u64, rfl, by simp [output, IpSpec.Output.storage]⟩
  | Source a =>
    simp only [output, IpSpec.Output.storage]
    exact spec_storage_addr a

theorem frame_charge (inst : core.convert.AsRef B (Slice U8)) (f : engine.Frame B)
    (hin : FrameIn bytes f) (small : (frame bytes f).nextHop.length + (frame bytes f).bytes.length < 2 ^ 64) :
    ∃ n, engine.frame_storage inst f = ok n ∧
      n.val = (frame bytes f).nextHop.length + (frame bytes f).bytes.length := by
  obtain ⟨hl, hb⟩ := hin
  obtain ⟨a, ha, hav⟩ := octets_addr f.next_hop
  obtain ⟨c, hc, hcv⟩ := ok_of_spec (UScalar.cast_inBounds_spec .U64 f.head_len (by scalar_tac))
  obtain ⟨x, hx, hxv⟩ := held_len bytes inst f.body hb
  have blen : (frame bytes f).bytes.length = f.head_len.val + (held bytes f.body).length := by
    rw [show (frame bytes f).bytes = frameBytes bytes f from rfl]
    simp only [frameBytes, octets, List.length_append, List.length_take, List.length_map]
    have : f.head.val.length = 72 := f.head.property
    omega
  rw [blen] at small ⊢
  rw [show (frame bytes f).nextHop = addr f.next_hop from rfl] at small ⊢
  obtain ⟨s1, h1, v1⟩ := add_ok a c (by omega)
  obtain ⟨s2, h2, v2⟩ := add_ok s1 x (by omega)
  unfold engine.frame_storage
  simp only [ha, hc, h1, hx, h2, bind_ok]
  exact ⟨s2, rfl, by omega⟩


/-- A bind that returns normally ran its first computation to a value. -/
theorem ok_of_bind_ok {α β : Type} (x : Result α) (f : α → Result β) (y : β)
    (h : (x >>= f) = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

/-- `fits_after added freed` on a state within its budget, freeing at most
what it holds: the state less `freed`, plus `added`, is within the budget. -/
theorem fits_after_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (added freed : U64) (le : freed.val ≤ s.storage.val)
    (room : s.storage.val ≤ s.config.state_budget.val) :
    reassembly.Ip.fits_after inst s added freed =
      ok (decide (s.storage.val - freed.val + added.val ≤ s.config.state_budget.val)) := by
  unfold reassembly.Ip.fits_after
  have ge : s.storage ≥ freed := (UScalar.le_equiv _ _).mpr le
  simp only [ge, ↓reduceIte]
  obtain ⟨after, ha, hav⟩ := ok_of_spec (UScalar.sub_spec (x := s.storage) (y := freed) le)
  simp only [ha, bind_ok]
  have hav' : after.val = s.storage.val - freed.val := hav.1
  have under : ¬ after > s.config.state_budget := by
    intro h
    have := (UScalar.lt_equiv _ _).mp h
    omega
  simp only [under, ↓reduceIte]
  obtain ⟨left, hl, hlv⟩ := ok_of_spec
    (UScalar.sub_spec (x := s.config.state_budget) (y := after) (by omega))
  simp only [hl, bind_ok]
  congr 1
  have hlv' : left.val = s.config.state_budget.val - after.val := hlv.1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    have := (UScalar.le_equiv _ _).mp h
    omega
  · intro h
    exact (UScalar.le_equiv _ _).mpr (by omega)


/-- A cloned range is the same range of a buffer holding the same octets. -/
theorem held_clone_spec {Draft : Type} {draft : Draft → List U8} {inst : buffer.Buffer B Draft}
    (laws : BufferLaws bytes inst draft) (h : types.Held B) :
    ∃ h', types.Held.Insts.CoreCloneClone.clone inst.corecloneCloneInst h = ok h' ∧
      h'.span = h.span ∧ bytes h'.buf = bytes h.buf := by
  obtain ⟨b, hb, hbv⟩ := laws.clone h.buf
  refine ⟨{ buf := b, span := h.span }, ?_, rfl, hbv⟩
  unfold types.Held.Insts.CoreCloneClone.clone
  simp [hb, fictionet_codec.parse.Span.Insts.CoreCloneClone.clone]

/-- A cloned delivery reads as the delivery and its ranges lie in their
buffers when the delivery's do. -/
theorem delivery_clone_spec {Draft : Type} {draft : Draft → List U8}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft) (d : engine.Delivery B)
    (inside : DeliveryIn bytes d) :
    ∃ d', engine.Delivery.Insts.CoreCloneClone.clone inst.corecloneCloneInst d = ok d' ∧
      delivery bytes d' = delivery bytes d ∧ DeliveryIn bytes d' := by
  obtain ⟨h1, e1, s1, b1⟩ := held_clone_spec bytes laws d.header
  obtain ⟨h2, e2, s2, b2⟩ := held_clone_spec bytes laws d.payload
  obtain ⟨h3, e3, s3, b3⟩ := held_clone_spec bytes laws d.invoking
  refine ⟨{ d with header := h1, payload := h2, invoking := h3 }, ?_, ?_, ?_⟩
  · unfold engine.Delivery.Insts.CoreCloneClone.clone
    simp [e1, e2, e3]
  · simp only [delivery, held, s1, s2, s3, b1, b2, b3]
  · obtain ⟨i1, i2, i3⟩ := inside
    refine ⟨?_, ?_, ?_⟩
    · unfold HeldIn at i1 ⊢; rw [s1, b1]; exact i1
    · unfold HeldIn at i2 ⊢; rw [s2, b2]; exact i2
    · unfold HeldIn at i3 ⊢; rw [s3, b3]; exact i3

end Charge

end IpRust

#print axioms IpRust.fits_after_spec
#print axioms IpRust.ok_of_bind_ok
#print axioms IpRust.held_clone_spec
#print axioms IpRust.delivery_clone_spec
