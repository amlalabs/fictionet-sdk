import UdpLayer.Inv.Sim
import UdpLayer.Lemmas.Rfc.IpRecord
import UdpLayer.Record.Build.IcmpMessage

/-! # ICMP error reports: reading the quoted datagram

The calls of `Errored<&[u8]>` (`interfaces/datagrams`) that `report` reads
never fail (`errored_*_total`); `erroredOf` and `icmpOf` read the report as
`rfc/udp`'s ICMP error. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UdpLayerSim

theorem four_total (p : Slice U8) (k : Usize) (hk : k.val + 4 ≤ Usize.max) :
    ∃ a, fictionet_interface_datagrams.four p k = ok a ∧
      a.val = if k.val + 4 ≤ p.length then (p.val.drop k.val).take 4 else List.replicate 4 0#u8 := by
  by_cases hle : k.val + 4 ≤ p.length
  · obtain ⟨a, ha, hav⟩ := four_spec p k hle
    exact ⟨a, ha, by simp [hle, hav]⟩
  · obtain ⟨i, hi, hiv⟩ := add_ok k 4#usize hk
    have hgt : p.val.length < i.val := by
      simp only [Slice.length] at hle; simp at hiv; omega
    refine ⟨Std.Array.repeat 4#usize 0#u8, ?_, by simp [hle, Std.Array.repeat]⟩
    unfold fictionet_interface_datagrams.four
    simp [hi, hgt]

theorem sixteen_loop_spec (p : Slice U8) (at' : Usize) (h16 : at'.val + 16 ≤ p.length) :
    ∀ (k : Nat) (i : Usize) (out : Std.Array U8 16#usize), 16 - i.val = k → i.val ≤ 16 →
      (∀ j, j < i.val → out.val[j]? = p.val[at'.val + j]?) →
      ∃ a, fictionet_interface_datagrams.sixteen_loop p at' out i = ok a ∧
        a.val = (p.val.drop at'.val).take 16 := by
  intro k
  induction k with
  | zero =>
    intro i out hk hle hprev
    have hi16 : i.val = 16 := by omega
    have hlt : ¬ i < 16#usize := by scalar_tac
    refine ⟨out, by rw [fictionet_interface_datagrams.sixteen_loop]; simp [hlt], ?_⟩
    apply List.ext_getElem
    · simp; simp only [Slice.length] at h16; omega
    · intro j hj1 hj2
      have hj : j < 16 := by simp at hj1; exact hj1
      have hp := hprev j (by omega)
      have hlen : at'.val + j < p.val.length := by simp only [Slice.length] at h16; omega
      rw [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hlen, Option.some.injEq] at hp
      simpa [List.getElem_take, List.getElem_drop] using hp
  | succ k ih =>
    intro i out hk hle hprev
    have hilt : i.val < 16 := by omega
    have hlt : i < 16#usize := by scalar_tac
    have hpmx := p.property
    obtain ⟨i1, hi1, hi1v⟩ := add_ok at' i (by simp only [Slice.length] at h16; scalar_tac)
    have hi1lt : i1.val < p.length := by omega
    have hidx := index_ok p i1 hi1lt
    obtain ⟨a1, ha1, ha1v⟩ := ok_of_spec (Std.Array.update_spec out i (p.val[i1.val]'hi1lt)
      (by show i.val < out.val.length; simp; omega))
    obtain ⟨i3, hi3, hi3v⟩ := add_ok i 1#usize (by scalar_tac)
    have hi3v' : i3.val = i.val + 1 := by simpa using hi3v
    obtain ⟨a', hloop, ha'v⟩ := ih i3 a1 (by omega) (by omega) (fun j hj => by
      rw [ha1v, Std.Array.set_val_eq]
      by_cases e : j = i.val
      · subst e
        have hlen1 : i.val < out.val.length := by simp; omega
        have hlen2 : at'.val + i.val < p.val.length := by simp only [Slice.length] at h16; omega
        rw [List.getElem?_set_self (by omega), List.getElem?_eq_getElem hlen2]
        congr 1; simp only [hi1v]
      · rw [List.getElem?_set_ne (by omega)]
        exact hprev j (by omega))
    refine ⟨a', ?_, ha'v⟩
    rw [fictionet_interface_datagrams.sixteen_loop]
    simp only [hlt, ↓reduceIte, hi1, bind_ok, hidx, ha1, hi3]
    exact hloop

theorem sixteen_total (p : Slice U8) (k : Usize) (hk : k.val + 16 ≤ Usize.max) :
    ∃ a, fictionet_interface_datagrams.sixteen p k = ok a ∧
      a.val = if k.val + 16 ≤ p.length then (p.val.drop k.val).take 16 else List.replicate 16 0#u8 := by
  obtain ⟨i, hi, hiv⟩ := add_ok k 16#usize hk
  by_cases hle : k.val + 16 ≤ p.length
  · have hng : ¬ p.val.length < i.val := by
      simp only [Slice.length] at hle; simp at hiv; omega
    obtain ⟨a, ha, hav⟩ := sixteen_loop_spec p k hle 16 0#usize (Std.Array.repeat 16#usize 0#u8)
      rfl (by simp) (fun j hj => by simp at hj)
    refine ⟨a, ?_, by simp [hle, hav]⟩
    unfold fictionet_interface_datagrams.sixteen
    simp [hi, hng, ha]
  · have hgt : p.val.length < i.val := by
      simp only [Slice.length] at hle; simp at hiv; omega
    refine ⟨Std.Array.repeat 16#usize 0#u8, ?_, by simp [hle, Std.Array.repeat]⟩
    unfold fictionet_interface_datagrams.sixteen
    simp [hi, hgt]

theorem datagram_octet_total (p : Slice U8) (k : Usize) :
    fictionet_interface_datagrams.octet p k = ok (p.val.getD k.val 0#u8) := by
  unfold fictionet_interface_datagrams.octet
  by_cases hk : k.val < p.length
  · have hlt : k < Slice.len p := by have := slice_len_val p; scalar_tac
    simp only [hlt, ↓reduceIte, index_ok p k hk, Result.ok.injEq]
    have hkv : k.val < p.val.length := hk
    simp [List.getD, List.getElem?_eq_getElem hkv]
  · have hlt : ¬ k < Slice.len p := by have := slice_len_val p; scalar_tac
    simp only [hlt, ↓reduceIte, Result.ok.injEq]
    have hkv : p.val.length ≤ k.val := by show p.length ≤ k.val; omega
    simp [List.getD, List.getElem?_eq_none hkv]

theorem datagram_octet_sat_total (p : Slice U8) (s : U32) (k : Usize) :
    fictionet_interface_datagrams.octet p
      (core.num.Usize.saturating_add (UScalar.cast .Usize s) k) =
    ok (p.val.getD (s.val + k.val) 0#u8) := by
  rw [datagram_octet_total]
  congr 1
  have hcast : (UScalar.cast .Usize s).val = s.val := U32.cast_Usize_val_eq s
  have hsat : (core.num.Usize.saturating_add (UScalar.cast .Usize s) k).val =
      min (UScalar.max .Usize) (s.val + k.val) := by
    rw [core.num.Usize.saturating_add_val_eq, hcast]
  rw [hsat]
  have hp : p.val.length ≤ UScalar.max .Usize := by have := p.property; scalar_tac
  by_cases hlt : s.val + k.val < p.val.length
  · rw [Nat.min_eq_right (by omega)]
  · have hge1 : p.val.length ≤ s.val + k.val := by omega
    have hge2 : p.val.length ≤ min (UScalar.max .Usize) (s.val + k.val) := by omega
    simp [List.getD, List.getElem?_eq_none hge1, List.getElem?_eq_none hge2]

theorem within_total (p : Slice U8) (s e : Usize) :
    ∃ r, fictionet_interface_datagrams.within p s e = ok r ∧
      r.val = if s.val ≤ e.val ∧ e.val ≤ p.length then p.val.slice s.val e.val else [] := by
  unfold fictionet_interface_datagrams.within
  by_cases h : s.val ≤ e.val ∧ e.val ≤ p.length
  · have hn1 : ¬ (s > e) := by
      intro hc; have : e.val < s.val := hc; omega
    have hn2 : ¬ (e > Slice.len p) := by
      intro hc; have : (Slice.len p).val < e.val := hc; rw [slice_len_val] at this; omega
    obtain ⟨t, ht, htv, -⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
        ({ start := s, «end» := e } : core.ops.range.Range Usize) p h.1 h.2)
    refine ⟨t, ?_, by rw [htv]; simp [h]⟩
    simp only [hn1, hn2, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
      Slice.index_SliceIndexRangeUsizeSliceInst, ht]
  · have hor : ((s > e) || (e > Slice.len p)) = true := by
      have := slice_len_val p
      by_cases h1 : s.val ≤ e.val
      · have h2 : p.length < e.val := by omega
        have : e > Slice.len p := by scalar_tac
        simp [this]
      · have : s > e := by scalar_tac
        simp [this]
    obtain ⟨t, ht, htv, -⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
        ({ «end» := 0#usize } : core.ops.range.RangeTo Usize) p (by simp))
    refine ⟨t, ?_, by simp [h, htv, List.slice]⟩
    simp only [hor, ↓reduceIte, Slice.index_SliceIndexRangeToUsizeSliceInst, ht]

theorem errored_header_total (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    ∃ r, fictionet_interface_datagrams.ErroredSharedASliceU8.header e = ok r ∧
      r.val = if e.start.val ≤ e.packet.length then e.packet.val.slice 0 e.start.val else [] := by
  unfold fictionet_interface_datagrams.ErroredSharedASliceU8.header
  simp only [lift, bind_ok]
  obtain ⟨r, hr, hrv⟩ := within_total e.packet 0#usize (UScalar.cast .Usize e.start)
  refine ⟨r, hr, ?_⟩
  rw [hrv, U32.cast_Usize_val_eq]
  simp

theorem errored_bytes_total (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    ∃ r, fictionet_interface_datagrams.ErroredSharedASliceU8.bytes e = ok r ∧
      r.val = if e.start.val ≤ e.end.val ∧ e.end.val ≤ e.packet.length then
        e.packet.val.slice e.start.val e.end.val else [] := by
  unfold fictionet_interface_datagrams.ErroredSharedASliceU8.bytes
  simp only [lift, bind_ok]
  obtain ⟨r, hr, hrv⟩ := within_total e.packet (UScalar.cast .Usize e.start) (UScalar.cast .Usize e.end)
  refine ⟨r, hr, ?_⟩
  rw [hrv, U32.cast_Usize_val_eq, U32.cast_Usize_val_eq]

theorem errored_original_header_total (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    ∃ r, fictionet_interface_datagrams.ErroredSharedASliceU8.original_header e = ok r ∧
      r.val = if e.start.val + 8 ≤ e.upper.val ∧ e.upper.val ≤ e.packet.length then
        e.packet.val.slice (e.start.val + 8) e.upper.val else [] := by
  unfold fictionet_interface_datagrams.ErroredSharedASliceU8.original_header
  simp only [lift, bind_ok]
  obtain ⟨r, hr, hrv⟩ := within_total e.packet
    (core.num.Usize.saturating_add (UScalar.cast .Usize e.start) 8#usize)
    (UScalar.cast .Usize e.upper)
  refine ⟨r, hr, ?_⟩
  rw [hrv]
  have hs : (UScalar.cast .Usize e.start).val = e.start.val := U32.cast_Usize_val_eq _
  have hu : (UScalar.cast .Usize e.upper).val = e.upper.val := U32.cast_Usize_val_eq _
  have h8 : (8#usize).val = 8 := rfl
  have hsat : (core.num.Usize.saturating_add (UScalar.cast .Usize e.start) 8#usize).val =
      min (UScalar.max .Usize) (e.start.val + 8) := by
    rw [core.num.Usize.saturating_add_val_eq, hs, h8]
  rw [hsat, hu]
  have hu_le : e.upper.val ≤ UScalar.max .Usize := by
    have := e.upper.hBounds
    have hmx : 4294967295 ≤ UScalar.max .Usize := by scalar_tac
    simp only [UScalarTy.numBits] at this
    omega
  by_cases hle : e.start.val + 8 ≤ UScalar.max .Usize
  · rw [Nat.min_eq_right hle]
  · rw [Nat.min_eq_left (by omega)]
    have hnot : ¬ (e.start.val + 8 ≤ e.upper.val ∧ e.upper.val ≤ e.packet.length) := by omega
    rw [ite_eq_right hnot]
    split
    · rename_i hcond
      have heq : UScalar.max .Usize = e.upper.val := by omega
      rw [heq]
      simp [List.slice]
    · rfl

theorem errored_quoted_total (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    ∃ r, fictionet_interface_datagrams.ErroredSharedASliceU8.quoted e = ok r ∧
      r.val = if e.upper.val ≤ e.end.val ∧ e.end.val ≤ e.packet.length then
        e.packet.val.slice e.upper.val e.end.val else [] := by
  unfold fictionet_interface_datagrams.ErroredSharedASliceU8.quoted
  simp only [lift, bind_ok]
  obtain ⟨r, hr, hrv⟩ := within_total e.packet (UScalar.cast .Usize e.upper) (UScalar.cast .Usize e.end)
  refine ⟨r, hr, ?_⟩
  rw [hrv, U32.cast_Usize_val_eq, U32.cast_Usize_val_eq]

theorem errored_ipv6_total (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    fictionet_interface_datagrams.ErroredSharedASliceU8.ipv6 e =
      ok (decide ((e.packet.val.getD (if e.start = 0#u32 then 8 else 0) 0#u8).val / 16 = 6)) := by
  unfold fictionet_interface_datagrams.ErroredSharedASliceU8.ipv6
    fictionet_interface_datagrams.ErroredSharedASliceU8.header_at
  have hsh : ∀ b : U8, ∃ sh, b >>> 4#i32 = ok sh ∧
      (decide (sh = 6#u8) = decide (b.val / 16 = 6)) := by
    intro b
    obtain ⟨sh, hsh, hshv, -⟩ := ok_of_spec (U8.ShiftRight_IScalar_spec b 4#i32
      (by decide) (by decide))
    refine ⟨sh, hsh, ?_⟩
    have hiff : sh = 6#u8 ↔ b.val / 16 = 6 := by
      constructor
      · intro eq; rw [eq] at hshv; rw [show (4#i32).toNat = 4 from rfl, Nat.shiftRight_eq_div_pow] at hshv
        simpa using hshv.symm
      · intro eq; apply UScalar.eq_of_val_eq
        rw [hshv, show (4#i32).toNat = 4 from rfl, Nat.shiftRight_eq_div_pow]; exact eq
    by_cases h : b.val / 16 = 6
    · rw [decide_eq_true (hiff.2 h), decide_eq_true h]
    · rw [decide_eq_false (fun h' => h (hiff.1 h')), decide_eq_false h]
  by_cases h0 : e.start = 0#u32
  · simp only [h0, ↓reduceIte, bind_ok, datagram_octet_total]
    obtain ⟨sh, hsh, hsheq⟩ := hsh (e.packet.val.getD 8 0#u8)
    rw [show (8#usize).val = 8 from rfl, hsh, bind_ok, hsheq]
  · simp only [h0, ↓reduceIte, bind_ok, datagram_octet_total]
    obtain ⟨sh, hsh, hsheq⟩ := hsh (e.packet.val.getD 0 0#u8)
    rw [show (0#usize).val = 0 from rfl, hsh, bind_ok, hsheq]

theorem errored_source_total (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    let hdrAt : Nat := if e.start = 0#u32 then 8 else 0
    let v6 : Bool := decide ((e.packet.val.getD hdrAt 0#u8).val / 16 = 6)
    ∃ a, fictionet_interface_datagrams.ErroredSharedASliceU8.source e = ok a ∧
      (match a with | .V4 _ => false | .V6 _ => true) = v6 ∧
      addrOcts a = if v6 then
        if hdrAt + 24 ≤ e.packet.length then octs ((e.packet.val.drop (hdrAt + 8)).take 16)
        else List.replicate 16 0
      else
        if hdrAt + 16 ≤ e.packet.length then octs ((e.packet.val.drop (hdrAt + 12)).take 4)
        else List.replicate 4 0 := by
  dsimp only
  set hdrAt : Nat := if e.start = 0#u32 then 8 else 0 with hhdrAt
  set v6 : Bool := decide ((e.packet.val.getD hdrAt 0#u8).val / 16 = 6) with hv6def
  have hipv6 : fictionet_interface_datagrams.ErroredSharedASliceU8.ipv6 e = ok v6 :=
    errored_ipv6_total e
  by_cases h0 : e.start = 0#u32
  · have hha : hdrAt = 8 := by simp [hhdrAt, h0]
    cases hv6 : v6
    · obtain ⟨i12, hi12, hi12v⟩ := add_ok 8#usize 12#usize (by scalar_tac)
      have hi12eq : i12 = 20#usize := UScalar.eq_of_val_eq (by simpa using hi12v)
      subst hi12eq
      obtain ⟨a, ha, hav⟩ := four_total e.packet 20#usize (by scalar_tac)
      refine ⟨.V4 a, ?_, rfl, ?_⟩
      · unfold fictionet_interface_datagrams.ErroredSharedASliceU8.source
          fictionet_interface_datagrams.ErroredSharedASliceU8.header_at
        simp [h0, hipv6, hv6, hi12, ha]
      · simp only [addrOcts, hav, hha, Bool.false_eq_true, ↓reduceIte]
        by_cases h : 24 ≤ e.packet.length <;> simp [h]
    · obtain ⟨i8, hi8, hi8v⟩ := add_ok 8#usize 8#usize (by scalar_tac)
      have hi8eq : i8 = 16#usize := UScalar.eq_of_val_eq (by simpa using hi8v)
      subst hi8eq
      obtain ⟨a, ha, hav⟩ := sixteen_total e.packet 16#usize (by scalar_tac)
      refine ⟨.V6 a, ?_, rfl, ?_⟩
      · unfold fictionet_interface_datagrams.ErroredSharedASliceU8.source
          fictionet_interface_datagrams.ErroredSharedASliceU8.header_at
        simp [h0, hipv6, hv6, hi8, ha]
      · simp only [addrOcts, hav, hha, ↓reduceIte]
        by_cases h : 32 ≤ e.packet.length <;> simp [h]
  · have hha : hdrAt = 0 := by simp [hhdrAt, h0]
    cases hv6 : v6
    · obtain ⟨i12, hi12, hi12v⟩ := add_ok 0#usize 12#usize (by scalar_tac)
      have hi12eq : i12 = 12#usize := UScalar.eq_of_val_eq (by simpa using hi12v)
      subst hi12eq
      obtain ⟨a, ha, hav⟩ := four_total e.packet 12#usize (by scalar_tac)
      refine ⟨.V4 a, ?_, rfl, ?_⟩
      · unfold fictionet_interface_datagrams.ErroredSharedASliceU8.source
          fictionet_interface_datagrams.ErroredSharedASliceU8.header_at
        simp [h0, hipv6, hv6, hi12, ha]
      · simp only [addrOcts, hav, hha, Bool.false_eq_true, ↓reduceIte]
        by_cases h : 16 ≤ e.packet.length <;> simp [h]
    · obtain ⟨i8, hi8, hi8v⟩ := add_ok 0#usize 8#usize (by scalar_tac)
      have hi8eq : i8 = 8#usize := UScalar.eq_of_val_eq (by simpa using hi8v)
      subst hi8eq
      obtain ⟨a, ha, hav⟩ := sixteen_total e.packet 8#usize (by scalar_tac)
      refine ⟨.V6 a, ?_, rfl, ?_⟩
      · unfold fictionet_interface_datagrams.ErroredSharedASliceU8.source
          fictionet_interface_datagrams.ErroredSharedASliceU8.header_at
        simp [h0, hipv6, hv6, hi8, ha]
      · simp only [addrOcts, hav, hha, ↓reduceIte]
        by_cases h : 24 ≤ e.packet.length <;> simp [h]

theorem errored_destination_total (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    let hdrAt : Nat := if e.start = 0#u32 then 8 else 0
    let v6 : Bool := decide ((e.packet.val.getD hdrAt 0#u8).val / 16 = 6)
    let src : Udp.Bytes :=
      if v6 then
        if hdrAt + 24 ≤ e.packet.length then octs ((e.packet.val.drop (hdrAt + 8)).take 16)
        else List.replicate 16 0
      else
        if hdrAt + 16 ≤ e.packet.length then octs ((e.packet.val.drop (hdrAt + 12)).take 4)
        else List.replicate 4 0
    ∃ a, fictionet_interface_datagrams.ErroredSharedASliceU8.destination e = ok a ∧
      addrOcts a = if e.start = 0#u32 then src
        else if v6 then
          if 40 ≤ e.packet.length then octs ((e.packet.val.drop 24).take 16) else List.replicate 16 0
        else
          if 20 ≤ e.packet.length then octs ((e.packet.val.drop 16).take 4) else List.replicate 4 0 := by
  dsimp only
  set hdrAt : Nat := if e.start = 0#u32 then 8 else 0 with hhdrAt
  set v6 : Bool := decide ((e.packet.val.getD hdrAt 0#u8).val / 16 = 6) with hv6def
  have hipv6 : fictionet_interface_datagrams.ErroredSharedASliceU8.ipv6 e = ok v6 :=
    errored_ipv6_total e
  by_cases h0 : e.start = 0#u32
  · obtain ⟨a, ha, -, haoct⟩ := errored_source_total e
    refine ⟨a, ?_, by simp only [h0, ↓reduceIte]; exact haoct⟩
    unfold fictionet_interface_datagrams.ErroredSharedASliceU8.destination
    simp [h0, ha]
  · cases hv6 : v6
    · obtain ⟨a, ha, hav⟩ := four_total e.packet 16#usize (by scalar_tac)
      refine ⟨.V4 a, ?_, ?_⟩
      · unfold fictionet_interface_datagrams.ErroredSharedASliceU8.destination
        simp [h0, hipv6, hv6, ha]
      · simp only [addrOcts, hav, h0, ↓reduceIte, Bool.false_eq_true]
        by_cases h : 20 ≤ e.packet.length <;> simp [h]
    · obtain ⟨a, ha, hav⟩ := sixteen_total e.packet 24#usize (by scalar_tac)
      refine ⟨.V6 a, ?_, ?_⟩
      · unfold fictionet_interface_datagrams.ErroredSharedASliceU8.destination
        simp [h0, hipv6, hv6, ha]
      · simp only [addrOcts, hav, h0, ↓reduceIte]
        by_cases h : 40 ≤ e.packet.length <;> simp [h]

theorem errored_specific_destination_total (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    let hdrAt : Nat := if e.start = 0#u32 then 8 else 0
    let v6 : Bool := decide ((e.packet.val.getD hdrAt 0#u8).val / 16 = 6)
    let src : Udp.Bytes :=
      if v6 then
        if hdrAt + 24 ≤ e.packet.length then octs ((e.packet.val.drop (hdrAt + 8)).take 16)
        else List.replicate 16 0
      else
        if hdrAt + 16 ≤ e.packet.length then octs ((e.packet.val.drop (hdrAt + 12)).take 4)
        else List.replicate 4 0
    let dst : Udp.Bytes :=
      if e.start = 0#u32 then src
      else if v6 then
        if 40 ≤ e.packet.length then octs ((e.packet.val.drop 24).take 16) else List.replicate 16 0
      else
        if 20 ≤ e.packet.length then octs ((e.packet.val.drop 16).take 4) else List.replicate 4 0
    ∃ o, fictionet_interface_datagrams.ErroredSharedASliceU8.specific_destination e = ok o ∧
      o.map addrOcts = match e.specific with
        | .Destination => some dst
        | .Own4 a => some (octs a.val)
        | .Unknown => none
        | .Acquiring => none := by
  dsimp only
  unfold fictionet_interface_datagrams.ErroredSharedASliceU8.specific_destination
  cases hsp : e.specific with
  | Destination =>
    obtain ⟨a, ha, haoct⟩ := errored_destination_total e
    refine ⟨some a, by simp [ha], by simp [haoct]⟩
  | Own4 a => exact ⟨some (.V4 a), rfl, rfl⟩
  | Unknown => exact ⟨none, rfl, rfl⟩
  | Acquiring => exact ⟨none, rfl, rfl⟩

theorem errored_message_total (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    fictionet_interface_datagrams.ErroredSharedASliceU8.message e =
      ok (UdpBuild.icmpMessage (e.packet.val.getD e.start.val 0#u8) (e.packet.val.getD (e.start.val + 1) 0#u8) (Std.Array.make 4#usize [
             e.packet.val.getD (e.start.val + 4) 0#u8,
             e.packet.val.getD (e.start.val + 5) 0#u8,
             e.packet.val.getD (e.start.val + 6) 0#u8,
             e.packet.val.getD (e.start.val + 7) 0#u8 ])) := by
  unfold fictionet_interface_datagrams.ErroredSharedASliceU8.message
  simp only [lift, bind_ok]
  simp only [datagram_octet_sat_total]
  simp only [datagram_octet_total, U32.cast_Usize_val_eq, bind_ok]
  rfl

/-- An ICMP error IP hands up (`Errored`), read as `rfc/udp`'s `IcmpError`. -/
def erroredOf (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    Udp.Host.IcmpError Msg :=
  let hdrAt : Nat := if e.start = 0#u32 then 8 else 0
  let v6 : Bool := decide ((e.packet.val.getD hdrAt 0#u8).val / 16 = 6)
  let src : Udp.Bytes :=
    if v6 then
      if hdrAt + 24 ≤ e.packet.length then octs ((e.packet.val.drop (hdrAt + 8)).take 16)
      else List.replicate 16 0
    else
      if hdrAt + 16 ≤ e.packet.length then octs ((e.packet.val.drop (hdrAt + 12)).take 4)
      else List.replicate 4 0
  let dst : Udp.Bytes :=
    if e.start = 0#u32 then src
    else if v6 then
      if 40 ≤ e.packet.length then octs ((e.packet.val.drop 24).take 16) else List.replicate 16 0
    else
      if 20 ≤ e.packet.length then octs ((e.packet.val.drop 16).take 4) else List.replicate 4 0
  let sd : Option Udp.Bytes :=
    match e.specific with
    | .Destination => some dst
    | .Own4 a => some (octs a.val)
    | .Unknown | .Acquiring => none
  let hdr : Udp.Bytes :=
    if e.start.val ≤ e.packet.length then octs (e.packet.val.slice 0 e.start.val) else []
  let bytes : Udp.Bytes :=
    if e.start.val ≤ e.end.val ∧ e.end.val ≤ e.packet.length then
      octs (e.packet.val.slice e.start.val e.end.val)
    else []
  let orig : Udp.Bytes :=
    if e.start.val + 8 ≤ e.upper.val ∧ e.upper.val ≤ e.packet.length then
      octs (e.packet.val.slice (e.start.val + 8) e.upper.val)
    else []
  let quoted : Udp.Bytes :=
    if e.upper.val ≤ e.end.val ∧ e.end.val ≤ e.packet.length then
      octs (e.packet.val.slice e.upper.val e.end.val)
    else []
  let msg : Msg :=
    (UdpBuild.icmpMessage (e.packet.val.getD e.start.val 0#u8) (e.packet.val.getD (e.start.val + 1) 0#u8) (Std.Array.make 4#usize [
        e.packet.val.getD (e.start.val + 4) 0#u8,
        e.packet.val.getD (e.start.val + 5) 0#u8,
        e.packet.val.getD (e.start.val + 6) 0#u8,
        e.packet.val.getD (e.start.val + 7) 0#u8 ]))
  { control :=
      { ipv6 := v6
        source := src
        destination := dst
        hopLimit := e.hop_limit.val
        fragmentHeader := e.fragment_header
        header := hdr
        specDest := sd
        bytes := bytes }
    protocol := e.protocol.val
    originalHeader := orig
    quoted := quoted
    message := msg }

/-- An ICMP error UDP hands up (`TransportError`), read as `rfc/udp`'s `IcmpError`. -/
def icmpOf (e : fictionet_interface_datagrams.TransportError (Slice U8) Msg) :
    Udp.Host.IcmpError Msg where
  control :=
    { ipv6 := match e.control.source with | .V4 _ => false | .V6 _ => true
      source := addrOcts e.control.source
      destination := addrOcts e.control.destination
      hopLimit := e.control.hop_limit.val
      fragmentHeader := e.control.fragment_header
      header := octs e.control.header.val
      specDest := e.control.spec_dest.map addrOcts
      bytes := octs e.control.bytes.val }
  protocol := e.protocol.val
  originalHeader := octs e.original_header.val
  quoted := octs e.quoted.val
  message := e.message

end UdpLayerSim
