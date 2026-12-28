import RouterProofs.Top.GluePlacesDisc

/-! # Router `Places` `Link::{client,arrive_short,arrive}` totality and invariant

Discharges `Link::arrive` totality, `PlacesLinkInv`, and clock bounds on
router `Places` arenas. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link

open RouterProofs.Effect.Places (PLink)

open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Top

/-! ## 3. `Link::{client,arrive_short,arrive}` totality, invariant, and clock -/

theorem places_client_ok_inv_now (s : PLink) (from_ : Std.Array U8 6#usize) (kind : U16)
    (cast : fictionet_interface_packets.LinkCast) (data : Slice U8)
    (hinv : PlacesLinkInv s) (hhint : s.neighbour_hint.at.val < 8) :
    ∃ a s', Link.client Effect.Places.placesMem s from_ kind cast data = ok (a, s') ∧
      PlacesLinkInv s' ∧ s'.now = s.now := by
  have hsh : ∃ b, Link.sent_here Effect.Places.placesMem s from_ kind cast = ok b := by
    unfold Link.sent_here
    cases cast <;> simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
    · exact ⟨false, rfl⟩
    · split
      · exact ⟨_, LinkStationSend.array_eq from_ s.address⟩
      · exact ⟨false, rfl⟩
    · exact ⟨false, rfl⟩
  unfold Link.client
  obtain ⟨bsh, hbsh⟩ := hsh
  rw [hbsh, Std.bind_ok]
  cases bsh with
  | true => exact ⟨.Done, s, rfl, hinv, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨io, io_post⟩ := LinkLayerEthArrive.input_of_spec kind cast data
    rw [io_post.run, Std.bind_ok]
    cases io with
    | none =>
      by_cases harp : kind = ARP
      · obtain ⟨s1, ha, h1inv, h1now⟩ := places_arp_frame_ok_inv_now s data hinv hhint
        exact ⟨.Done, s1, by simp [harp, ha], h1inv, h1now⟩
      · exact ⟨.Done, s, by simp [harp], hinv, rfl⟩
    | some inp =>
      by_cases h6 : kind = IPV6
      · simp only [h6, ↓reduceIte]
        have hdis : ∃ b, Link.ipv6_disabled Effect.Places.placesMem s = ok b := by unfold Link.ipv6_disabled; exact ⟨_, rfl⟩
        obtain ⟨dis, hdis⟩ := hdis
        rw [hdis, Std.bind_ok]
        cases dis with
        | true => exact ⟨.Done, s, rfl, hinv, rfl⟩
        | false =>
          obtain ⟨b2, s1, hd, h1inv, h1now⟩ := places_discovery_ok_inv_now s s.now from_ data hinv
          simp only [Bool.false_eq_true, ↓reduceIte, hd, Std.bind_ok, Std.uncurry_apply_pair]
          cases b2 <;> exact ⟨_, s1, rfl, h1inv, h1now⟩
      · exact ⟨.Up (.Packet inp), s, by simp [h6], hinv, rfl⟩

private theorem places_complete_short_ok (b : Slice U8) :
    ∃ acc, complete_short b = ok acc ∧
      (acc = true → 14 ≤ b.val.length ∧
        ∀ b12 b13 hi0, Slice.index_usize b 12#usize = ok b12 →
          Slice.index_usize b 13#usize = ok b13 →
          ((core.convert.num.FromU16U8.from b12 : U16) <<< 8#i32) = ok hi0 →
          (hi0 ||| core.convert.num.FromU16U8.from b13) = 33024#u16 → 18 ≤ b.val.length) := by
  have h14 : (HEADER : Usize).val = 14 := by simp [LinkEffect.header_eq]
  have hshift : ∀ x : U8, ∃ y : U16, (UScalar.cast .U16 x) <<< 8#i32 = ok y := by
    intro x
    have h : ((UScalar.cast .U16 x : U16) <<< 8#i32) ⦃ fun _ => True ⦄ := by step
    obtain ⟨y, hy, _⟩ := LinkStationSend.ok_of_spec h; exact ⟨y, hy⟩
  have byteSize : ∀ x : U8, (UScalar.cast .Usize x).val < 256 := fun x => by scalar_tac
  have wordSize : ∀ x : U16, (UScalar.cast .Usize x).val < 65536 := fun x => by scalar_tac
  by_cases hfit : ((Slice.len b < HEADER) || (Slice.len b >= MIN_FRAME)) = true
  · exact ⟨false, by simp only [complete_short, hfit, ↓reduceIte], by simp⟩
  have hroom : 14 ≤ b.val.length := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hfit; scalar_tac
  have hroomL : 14 ≤ b.length := hroom
  obtain ⟨b12, hb12, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec b 12#usize (by scalar_tac))
  obtain ⟨b13, hb13, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec b 13#usize (by scalar_tac))
  obtain ⟨hi0, hhi0⟩ := hshift b12
  have hpayload : ∀ (start : Usize) (kind : U16), start.val ≤ 18 →
      ∃ acc,
        (if kind = ARP then do
           let i10 ← start + 8#usize
           if Slice.len b < i10 then ok false else do
             let i11 ← start + 4#usize; let i12 ← Slice.index_usize b i11
             let hlen ← lift (UScalar.cast .Usize i12)
             let i13 ← start + 5#usize; let i14 ← Slice.index_usize b i13
             let plen ← lift (UScalar.cast .Usize i14)
             let i15 ← 2#usize * hlen; let i16 ← i10 + i15
             let i17 ← 2#usize * plen; let i18 ← i16 + i17
             ok (((hlen > 0#usize) && (plen > 0#usize)) && (Slice.len b >= i18))
         else if kind = IPV4 then do
           let i10 ← start + 20#usize
           if Slice.len b < i10 then ok false else do
             let i11 ← start + 2#usize; let i12 ← Slice.index_usize b i11
             let i13 ← lift (UScalar.cast .U16 i12); let i14 ← i13 <<< 8#i32
             let i15 ← start + 3#usize; let i16 ← Slice.index_usize b i15
             let i17 ← lift (UScalar.cast .U16 i16); let i18 ← lift (i14 ||| i17)
             let total ← lift (UScalar.cast .Usize i18); let i19 ← start + total
             ok ((total >= 20#usize) && (Slice.len b >= i19))
         else if kind = IPV6 then do
           let i10 ← start + 40#usize
           if Slice.len b < i10 then ok false else do
             let i11 ← start + 4#usize; let i12 ← Slice.index_usize b i11
             let i13 ← lift (UScalar.cast .U16 i12); let i14 ← i13 <<< 8#i32
             let i15 ← start + 5#usize; let i16 ← Slice.index_usize b i15
             let i17 ← lift (UScalar.cast .U16 i16); let i18 ← lift (i14 ||| i17)
             let payload ← lift (UScalar.cast .Usize i18)
             let i19 ← start + 6#usize; let i20 ← Slice.index_usize b i19
             let i21 ← i10 + payload
             ok (((payload > 0#usize) || (i20 != 0#u8)) && (Slice.len b >= i21))
         else ok false) = ok acc := by
    intro start kind hst
    by_cases ha : kind = ARP
    · obtain ⟨i10, hi10, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := start) (y := 8#usize) (by scalar_tac))
      simp only [ha, ↓reduceIte, hi10, Std.bind_ok]
      by_cases hs : Slice.len b < i10
      · exact ⟨false, by simp only [hs, ↓reduceIte]⟩
      · have hbl : start.val + 8 ≤ b.length := by have := Slice.len_val b; scalar_tac
        obtain ⟨i11, hi11, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := start) (y := 4#usize) (by scalar_tac))
        obtain ⟨i12, hi12, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec b i11 (by scalar_tac))
        obtain ⟨i13, hi13, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := start) (y := 5#usize) (by scalar_tac))
        obtain ⟨i14, hi14, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec b i13 (by scalar_tac))
        have hhB := byteSize i12
        have hpB := byteSize i14
        obtain ⟨i15, hi15, _⟩ := LinkStationSend.ok_of_spec (Usize.mul_spec (x := 2#usize) (y := UScalar.cast .Usize i12) (by scalar_tac))
        obtain ⟨i16, hi16, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := i10) (y := i15) (by scalar_tac))
        obtain ⟨i17, hi17, _⟩ := LinkStationSend.ok_of_spec (Usize.mul_spec (x := 2#usize) (y := UScalar.cast .Usize i14) (by scalar_tac))
        obtain ⟨i18, hi18, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := i16) (y := i17) (by scalar_tac))
        exact ⟨_, by simp only [hs, ↓reduceIte, hi11, hi12, hi13, hi14, lift, hi15, hi16, hi17, hi18, Std.bind_ok]; rfl⟩
    · simp only [ha, ↓reduceIte]
      by_cases h4 : kind = IPV4
      · obtain ⟨i10, hi10, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := start) (y := 20#usize) (by scalar_tac))
        simp only [h4, ↓reduceIte, hi10, Std.bind_ok]
        by_cases hs : Slice.len b < i10
        · exact ⟨false, by simp only [hs, ↓reduceIte]⟩
        · have hbl : start.val + 20 ≤ b.length := by have := Slice.len_val b; scalar_tac
          obtain ⟨i11, hi11, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := start) (y := 2#usize) (by scalar_tac))
          obtain ⟨i12, hi12, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec b i11 (by scalar_tac))
          obtain ⟨i14, hi14⟩ := hshift i12
          obtain ⟨i15, hi15, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := start) (y := 3#usize) (by scalar_tac))
          obtain ⟨i16, hi16, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec b i15 (by scalar_tac))
          have hwB := wordSize (i14 ||| UScalar.cast .U16 i16)
          obtain ⟨i19, hi19, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := start)
            (y := UScalar.cast .Usize (i14 ||| UScalar.cast .U16 i16)) (by scalar_tac))
          exact ⟨_, by simp only [hs, ↓reduceIte, hi11, hi12, lift, hi14, hi15, hi16, hi19, Std.bind_ok]; rfl⟩
      · simp only [h4, ↓reduceIte]
        by_cases h6 : kind = IPV6
        · obtain ⟨i10, hi10, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := start) (y := 40#usize) (by scalar_tac))
          simp only [h6, ↓reduceIte, hi10, Std.bind_ok]
          by_cases hs : Slice.len b < i10
          · exact ⟨false, by simp only [hs, ↓reduceIte]⟩
          · have hbl : start.val + 40 ≤ b.length := by have := Slice.len_val b; scalar_tac
            obtain ⟨i11, hi11, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := start) (y := 4#usize) (by scalar_tac))
            obtain ⟨i12, hi12, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec b i11 (by scalar_tac))
            obtain ⟨i14, hi14⟩ := hshift i12
            obtain ⟨i15, hi15, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := start) (y := 5#usize) (by scalar_tac))
            obtain ⟨i16, hi16, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec b i15 (by scalar_tac))
            obtain ⟨i19, hi19, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := start) (y := 6#usize) (by scalar_tac))
            obtain ⟨i20, hi20, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec b i19 (by scalar_tac))
            have hwB := wordSize (i14 ||| UScalar.cast .U16 i16)
            obtain ⟨i21, hi21, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := i10)
              (y := UScalar.cast .Usize (i14 ||| UScalar.cast .U16 i16)) (by scalar_tac))
            exact ⟨_, by simp only [hs, ↓reduceIte, hi11, hi12, lift, hi14, hi15, hi16, hi19, hi20, hi21, Std.bind_ok]; rfl⟩
        · exact ⟨false, by simp only [h6, ↓reduceIte]⟩
  unfold complete_short
  simp only [hfit, Bool.false_eq_true, ↓reduceIte, hb12, hb13, lift, hhi0, Std.bind_ok]
  set kind := hi0 ||| UScalar.cast .U16 b13
  by_cases htag : kind = 33024#u16
  · simp only [htag, ↓reduceIte]
    by_cases h18 : Slice.len b < 18#usize
    · exact ⟨false, by simp only [h18, ↓reduceIte], by simp⟩
    · have hr18 : 18 ≤ b.length := by have := Slice.len_val b; scalar_tac
      obtain ⟨b16, hb16, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec b 16#usize (by scalar_tac))
      obtain ⟨b17, hb17, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec b 17#usize (by scalar_tac))
      obtain ⟨hi1, hhi1⟩ := hshift b16
      obtain ⟨acc, hacc⟩ := hpayload 18#usize (hi1 ||| UScalar.cast .U16 b17) (by decide)
      simp only [lift, Std.bind_ok] at hacc
      exact ⟨acc, by simp only [h18, ↓reduceIte, hb16, hb17, hhi1, Std.bind_ok]; exact hacc,
        fun _ => ⟨hroom, fun _ _ _ _ _ _ _ => hr18⟩⟩
  · obtain ⟨acc, hacc⟩ := hpayload HEADER kind (by omega)
    simp only [lift, Std.bind_ok] at hacc
    exact ⟨acc, by simp only [htag, ↓reduceIte]; exact hacc, fun _ => ⟨hroom,
      fun b12' b13' hi0' hb12' hb13' hhi0' h33024 => by
        obtain rfl := Library.ok_inj hb12'
        obtain rfl := Library.ok_inj hb13'
        obtain rfl := Library.ok_inj (hhi0.symm.trans hhi0')
        exact absurd h33024 htag⟩⟩

private theorem places_decode_up_to_ok (sl : Slice U8) (longest : Usize) :
    ∃ r, fictionet_proto_link.ethernet.decode_up_to sl longest = ok r :=
  let ⟨r, hr, _⟩ := LinkEthDecode.decode_up_to_refines sl longest; ⟨r, hr⟩

/-- Complete `arrive_ok` field of `PollPlacesContract` on router `Places` given `neighbour_hint.at < 8`. -/
theorem places_arrive_ok (l : PLink) (ms : U64) (bytes : Slice U8)
    (hinv : PlacesLinkInv l) (hhint : l.neighbour_hint.at.val < 8) :
    ∃ a l',
      Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
        Effect.Places.placesMem l ms { bytes } = ok (a, l') ∧
      PlacesLinkInv l' ∧ l'.now.val ≤ max l.now.val ms.val := by
  have h14 : (HEADER : Usize).val = 14 := by simp [LinkEffect.header_eq]
  have h60 : (MIN_FRAME : Usize).val = 60 := by simp [LinkEffect.min_frame_eq]
  have htime : fictionet_core.layer.call_time ms = ok (Machines.callNow ms) := Machines.call_time_eq ms
  cases hmed : l.medium with
  | Ip =>
    by_cases hover : Slice.len bytes > l.receive_limit
    · exact ⟨.Done, { l with medium := .Ip },
        (LinkEffect.arrive_effect Effect.Places.placesMem l ms { bytes } _).mpr (.overLimitIp htime hmed hover),
        placesLinkInv_copy hinv, Nat.le_max_left _ _⟩
    · exact ⟨_, { l with medium := .Ip },
        (LinkEffect.arrive_effect Effect.Places.placesMem l ms { bytes } _).mpr
          (.ip htime hmed hover (LinkEffect.arrive_ip_answer bytes (decide (l.device_mtu < nd.MIN_LINK_MTU)))),
        placesLinkInv_copy hinv, Nat.le_max_left _ _⟩
  | Ethernet =>
    let s1 := LinkEffect.advancedLink { l with medium := .Ethernet } (Machines.callNow ms)
    have hadv : Link.advance Effect.Places.placesMem { l with medium := .Ethernet } (Machines.callNow ms) = ok s1 :=
      LinkEffect.advance_eq Effect.Places.placesMem { l with medium := .Ethernet } (Machines.callNow ms)
    have hs1inv : PlacesLinkInv s1 := placesLinkInv_copy hinv
    have hs1now : s1.now.val ≤ max l.now.val ms.val := by
      have h1 := places_advancedNow_le l.now (Machines.callNow ms)
      have h2 : (Machines.callNow ms).val ≤ ms.val := by unfold Machines.callNow; split <;> scalar_tac
      change (LinkEffect.advancedNow l.now (Machines.callNow ms)).val ≤ _; omega
    by_cases hover : Slice.len bytes > l.receive_limit
    · exact ⟨.Done, s1,
        (LinkEffect.arrive_effect Effect.Places.placesMem l ms { bytes } _).mpr (.overLimitEth htime hmed hadv hover),
        hs1inv, hs1now⟩
    · have hfast : ∃ b, Link.unicast4_here Effect.Places.placesMem s1 bytes = ok b ∧
          (b = true → 60 ≤ bytes.val.length) := by
        unfold Link.unicast4_here
        by_cases hge : Slice.len bytes >= MIN_FRAME
        · simp only [hge, ↓reduceIte]
          by_cases hle : Slice.len bytes <= ENVELOPE
          · have h60b : 60 ≤ bytes.val.length := by scalar_tac
            have h60bl : 60 ≤ bytes.length := h60b
            obtain ⟨b12, hb12, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec bytes 12#usize (by scalar_tac))
            obtain ⟨b13, hb13, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec bytes 13#usize (by scalar_tac))
            obtain ⟨b0, hb0, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec bytes 0#usize (by scalar_tac))
            obtain ⟨b1, hb1, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec bytes 1#usize (by scalar_tac))
            obtain ⟨b2, hb2, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec bytes 2#usize (by scalar_tac))
            obtain ⟨b3, hb3, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec bytes 3#usize (by scalar_tac))
            obtain ⟨b4, hb4, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec bytes 4#usize (by scalar_tac))
            obtain ⟨b5, hb5, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec bytes 5#usize (by scalar_tac))
            obtain ⟨a0, ha0, _⟩ := LinkStationSend.ok_of_spec (Array.index_usize_spec s1.address 0#usize (by scalar_tac))
            obtain ⟨a1, ha1, _⟩ := LinkStationSend.ok_of_spec (Array.index_usize_spec s1.address 1#usize (by scalar_tac))
            obtain ⟨a2, ha2, _⟩ := LinkStationSend.ok_of_spec (Array.index_usize_spec s1.address 2#usize (by scalar_tac))
            obtain ⟨a3, ha3, _⟩ := LinkStationSend.ok_of_spec (Array.index_usize_spec s1.address 3#usize (by scalar_tac))
            obtain ⟨a4, ha4, _⟩ := LinkStationSend.ok_of_spec (Array.index_usize_spec s1.address 4#usize (by scalar_tac))
            obtain ⟨a5, ha5, _⟩ := LinkStationSend.ok_of_spec (Array.index_usize_spec s1.address 5#usize (by scalar_tac))
            exact ⟨_, by simp only [hle, ↓reduceIte, hb12, hb13, hb0, lift, ha0, hb1, ha1, hb2, ha2,
              hb3, ha3, hb4, ha4, hb5, ha5, Std.bind_ok]; rfl, fun _ => h60b⟩
          · exact ⟨false, by simp [hle], by simp⟩
        · exact ⟨false, by simp [hge], by simp⟩
      obtain ⟨bf, hbf, hbf60⟩ := hfast
      cases bf with
      | true =>
        have h60l : 60 ≤ bytes.length := hbf60 rfl
        have h14le : 14 ≤ bytes.length := by omega
        have hdata : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
            bytes { start := HEADER } = ok (bytes.drop HEADER) := by
          simp [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index,
            show HEADER ≤ bytes.length by omega]
        exact ⟨_, s1,
          (LinkEffect.arrive_effect Effect.Places.placesMem l ms { bytes } _).mpr
            (.fast4 htime hmed hadv hover hbf hdata), hs1inv, hs1now⟩
      | false =>
        by_cases hshort : Slice.len bytes < MIN_FRAME
        · obtain ⟨a, s2, hsh_ok, h2inv, h2now⟩ : ∃ a s2,
              Link.arrive_short Effect.Places.placesMem s1 bytes = ok (a, s2) ∧
              PlacesLinkInv s2 ∧ s2.now = s1.now := by
            unfold Link.arrive_short
            obtain ⟨acc, hacc, hacc14⟩ := places_complete_short_ok bytes
            rw [hacc, Std.bind_ok]
            cases acc with
            | false => exact ⟨.Done, s1, rfl, hs1inv, rfl⟩
            | true =>
              obtain ⟨h14bl, h18bl⟩ := hacc14 rfl
              obtain ⟨b12, hb12, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec bytes 12#usize (by scalar_tac))
              obtain ⟨b13, hb13, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec bytes 13#usize (by scalar_tac))
              have hsh1 : ((core.convert.num.FromU16U8.from b12 : U16) <<< 8#i32) ⦃ fun _ => True ⦄ := by step
              obtain ⟨hi, hhi, _⟩ := LinkStationSend.ok_of_spec hsh1
              simp only [↓reduceIte, hb12, hb13, lift, hhi, Std.bind_ok]
              have hdispatch : ∀ (kind : U16) (start : Usize), start.val ≤ bytes.length →
                  ∃ a s2,
                    (do
                      let i5 ← Slice.index_usize bytes 0#usize
                      let i6 ← Slice.index_usize bytes 1#usize
                      let i7 ← Slice.index_usize bytes 2#usize
                      let i8 ← Slice.index_usize bytes 3#usize
                      let i9 ← Slice.index_usize bytes 4#usize
                      let i10 ← Slice.index_usize bytes 5#usize
                      let i11 ← Slice.index_usize bytes 6#usize
                      let i12 ← Slice.index_usize bytes 7#usize
                      let i13 ← Slice.index_usize bytes 8#usize
                      let i14 ← Slice.index_usize bytes 9#usize
                      let i15 ← Slice.index_usize bytes 10#usize
                      let i16 ← Slice.index_usize bytes 11#usize
                      let cast ← cast_of (Array.make 6#usize [ i5, i6, i7, i8, i9, i10 ])
                      let b1 ←
                        match cast with
                        | fictionet_interface_packets.LinkCast.Unicast => ok true
                        | fictionet_interface_packets.LinkCast.Multicast => ok false
                        | fictionet_interface_packets.LinkCast.Broadcast => ok false
                      let b2 ←
                        core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
                          (Array.make 6#usize [ i5, i6, i7, i8, i9, i10 ]) s1.address
                      if b1 && b2
                      then ok (fictionet_core.layer.Arrival.Done, s1)
                      else
                        let s ←
                          core.slice.index.Slice.index
                            (core.slice.index.SliceIndexRangeFromUsizeSlice U8) bytes { start }
                        Link.client Effect.Places.placesMem s1
                          (Array.make 6#usize [ i11, i12, i13, i14, i15, i16 ]) kind cast s) =
                      ok (a, s2) ∧ PlacesLinkInv s2 ∧ s2.now = s1.now := by
                intro kind start hstart
                obtain ⟨b0, hb0, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec bytes 0#usize (by scalar_tac))
                obtain ⟨b1, hb1, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec bytes 1#usize (by scalar_tac))
                obtain ⟨b2, hb2, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec bytes 2#usize (by scalar_tac))
                obtain ⟨b3, hb3, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec bytes 3#usize (by scalar_tac))
                obtain ⟨b4, hb4, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec bytes 4#usize (by scalar_tac))
                obtain ⟨b5, hb5, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec bytes 5#usize (by scalar_tac))
                obtain ⟨b6, hb6, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec bytes 6#usize (by scalar_tac))
                obtain ⟨b7, hb7, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec bytes 7#usize (by scalar_tac))
                obtain ⟨b8, hb8, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec bytes 8#usize (by scalar_tac))
                obtain ⟨b9, hb9, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec bytes 9#usize (by scalar_tac))
                obtain ⟨b10, hb10, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec bytes 10#usize (by scalar_tac))
                obtain ⟨b11, hb11, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec bytes 11#usize (by scalar_tac))
                obtain ⟨cast, cast_post⟩ := LinkLayerEthArrive.cast_of_spec (Array.make 6#usize [b0, b1, b2, b3, b4, b5])
                have hne := LinkStationSend.array_ne (Array.make 6#usize [b0, b1, b2, b3, b4, b5]) s1.address
                simp only [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11,
                  cast_post.run, hne, Std.bind_ok]
                have hsub : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
                    bytes { start } = ok (bytes.drop start) := by
                  simp [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index,
                    hstart]
                cases cast with
                | Unicast =>
                  simp only [Std.bind_ok, Bool.true_and]
                  split
                  · exact ⟨.Done, s1, rfl, hs1inv, rfl⟩
                  · rw [hsub, Std.bind_ok]
                    exact places_client_ok_inv_now s1 _ _ _ _ hs1inv hhint
                | Multicast | Broadcast =>
                  simp only [Std.bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hsub]
                  exact places_client_ok_inv_now s1 _ _ _ _ hs1inv hhint
              by_cases htag : (hi ||| core.convert.num.FromU16U8.from b13) = 33024#u16
              · have h18b : 18 ≤ bytes.length := h18bl b12 b13 hi hb12 hb13 hhi htag
                obtain ⟨b14, hb14, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec bytes 14#usize (by scalar_tac))
                obtain ⟨b15, hb15, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec bytes 15#usize (by scalar_tac))
                have hshC : ((core.convert.num.FromU16U8.from b14 : U16) <<< 8#i32) ⦃ fun _ => True ⦄ := by step
                obtain ⟨hiC, hhiC, _⟩ := LinkStationSend.ok_of_spec hshC
                simp only [htag, ↓reduceIte, hb14, hb15, hhiC, Std.bind_ok, LinkEffect.on_a_vlan_run]
                cases hvlan : LinkEthDecode.onVlan (some (hiC ||| core.convert.num.FromU16U8.from b15)) with
                | true => exact ⟨.Done, s1, rfl, hs1inv, rfl⟩
                | false =>
                  obtain ⟨b16, hb16, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec bytes 16#usize (by scalar_tac))
                  obtain ⟨b17, hb17, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec bytes 17#usize (by scalar_tac))
                  have hshT : ((core.convert.num.FromU16U8.from b16 : U16) <<< 8#i32) ⦃ fun _ => True ⦄ := by step
                  obtain ⟨hiT, hhiT, _⟩ := LinkStationSend.ok_of_spec hshT
                  simp only [Bool.false_eq_true, ↓reduceIte, hb16, hb17, hhiT, Std.bind_ok]
                  exact hdispatch (hiT ||| core.convert.num.FromU16U8.from b17) 18#usize h18b
              · simp only [htag, ↓reduceIte]
                exact hdispatch (hi ||| core.convert.num.FromU16U8.from b13) HEADER
                  (by have : 14 ≤ bytes.length := h14bl; omega)
          exact ⟨a, s2,
            (LinkEffect.arrive_effect Effect.Places.placesMem l ms { bytes } _).mpr
              (.short htime hmed hadv hover hbf hshort hsh_ok), h2inv, by rw [h2now]; exact hs1now⟩
        · obtain ⟨longest, hlong⟩ := LinkEffect.longestAt_ok Effect.Places.placesMem s1 bytes
            (by have := hs1inv.device_mtu_max; scalar_tac)
          obtain ⟨dr, hdr⟩ := places_decode_up_to_ok bytes longest
          have hdecAt : LinkEffect.decodeAt Effect.Places.placesMem s1 bytes = ok dr := by
            unfold LinkEffect.decodeAt; rw [hlong, Std.bind_ok, hdr]
          cases dr with
          | Err err =>
            exact ⟨.Done, s1,
              (LinkEffect.arrive_effect Effect.Places.placesMem l ms { bytes } _).mpr
                (.eth htime hmed hadv hover (.decodeErr hdecAt) hbf hshort), hs1inv, hs1now⟩
          | Ok frame =>
            cases htag : LinkEthDecode.onVlan frame.tag with
            | true =>
              exact ⟨.Done, s1,
                (LinkEffect.arrive_effect Effect.Places.placesMem l ms { bytes } _).mpr
                  (.eth htime hmed hadv hover (.tagged hdecAt htag) hbf hshort), hs1inv, hs1now⟩
            | false =>
              obtain ⟨cast, cast_post⟩ := LinkLayerEthArrive.cast_of_spec frame.destination
              have hne := LinkStationSend.array_ne frame.destination s1.address
              by_cases hother : (LinkEffect.isUnicastBool cast && decide (frame.destination.val ≠ s1.address.val)) = true
              · have huc : cast = .Unicast := by cases cast <;> simp [LinkEffect.isUnicastBool] at hother ⊢
                have hnet : decide (frame.destination.val ≠ s1.address.val) = true := by
                  simp only [Bool.and_eq_true] at hother; exact hother.2
                exact ⟨.Done, s1,
                  (LinkEffect.arrive_effect Effect.Places.placesMem l ms { bytes } _).mpr
                    (.eth htime hmed hadv hover (.otherUnicast hdecAt htag (huc ▸ cast_post.run) (hnet ▸ hne))
                      hbf hshort), hs1inv, hs1now⟩
              · have hrec : (LinkEffect.isUnicastBool cast && decide (frame.destination.val ≠ s1.address.val)) = false := by
                  revert hother; cases (LinkEffect.isUnicastBool cast && decide (frame.destination.val ≠ s1.address.val)) <;> simp
                cases hpay : frame.payload with
                | Llc sp =>
                  exact ⟨.Done, s1,
                    (LinkEffect.arrive_effect Effect.Places.placesMem l ms { bytes } _).mpr
                      (.eth htime hmed hadv hover (.llc hdecAt htag cast_post.run hne hrec hpay)
                        hbf hshort), hs1inv, hs1now⟩
                | Typed kind span =>
                  have ⟨hsle, hele⟩ := LinkLayerEthArrive.eth_decode_up_to_typed_bounds bytes longest hdr hpay
                  obtain ⟨sub, hsub, _⟩ := LinkLayerEthArrive.eth_slice_range_spec bytes span.start span.end hsle hele
                  obtain ⟨a, s2, hcl, h2inv, h2now⟩ :=
                    places_client_ok_inv_now s1 frame.source kind cast sub hs1inv hhint
                  exact ⟨a, s2,
                    (LinkEffect.arrive_effect Effect.Places.placesMem l ms { bytes } _).mpr
                      (.eth htime hmed hadv hover (.client hdecAt htag cast_post.run hne hrec hpay hsub hcl)
                        hbf hshort), h2inv, by rw [h2now]; exact hs1now⟩

end RouterProofs.Top
