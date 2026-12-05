import LinkLayer.Inv.State.Memory
import LinkLayer.Lemmas.Receive.Octets
import LinkLayer.Lemmas.StationSend

/-! # Link layer receive: Ethernet framing, `ndwire.envelope`, and `ndwire.read`

This file: `envelope_loop_spec`, `envelope_spec`, `own_place_in_loop_spec`, `dest_place_in_loop_spec`, `first_hop_in_spec`, `router_in_loop_spec`, and more. -/

open Aeneas Aeneas.Std Result fictionet_layer_link LinkLayerState
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerReceive

local notation "wire " p => List.map _root_.Link.ofWire (Slice.val p)

/-- What `envelope_loop_spec` gives about `n`, `a`. -/
structure EnvelopeLoopSpecPost (p : Slice U8) (end' : Usize) (next : U8) (at' : Usize) (n : Aeneas.Std.U8) (a : Aeneas.Std.Usize) : Prop where
  run : ndwire.envelope_loop p next end' at' = ok (n, a)
  at_le : at'.val ≤ a.val
  end_le : a.val ≤ end'.val
  fwd : (n = 58#u8 → ∀ pkt,
      _root_.Link.Nd.ExtensionChain {} pkt (wireSlice p a.val end'.val) false
        (decide (at'.val = 40)) next.val (wireSlice p at'.val end'.val)
        (wireSlice p at'.val a.val) 0 none)
  bwd : (∀ pkt icmp hdrs extra route,
      _root_.Link.Nd.ExtensionChain {} pkt icmp false (decide (at'.val = 40)) next.val
        (wireSlice p at'.val end'.val) hdrs extra route →
      n = 58#u8 ∧ a.val = at'.val + hdrs.length ∧ extra = 0 ∧ route = none ∧
      hdrs = wireSlice p at'.val a.val ∧ icmp = wireSlice p a.val end'.val)

theorem envelope_loop_spec (p : Slice U8) (end' : Usize) (hend : end'.val ≤ p.val.length) :
    ∀ (m : Nat) (next : U8) (at' : Usize),
      end'.val - at'.val = m → at'.val ≤ end'.val → 40 ≤ at'.val →
      ∃ n a, EnvelopeLoopSpecPost p end' next at' n a := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro next at' hm hle h40
  by_cases hpass : next = 0#u8 ∨ next = 60#u8 ∨ next = 43#u8
  · have hb : ((next == 0#u8) || (next == 60#u8) || (next == 43#u8)) = true := by
      rcases hpass with rfl | rfl | rfl <;> rfl
    obtain ⟨n1, a1, hskip, hcase⟩ := skip_spec p end' next at' hpass hle hend h40
    rcases hcase with ⟨hn1, ha1, hno⟩ | ⟨hstep, ha1_le, ha1_eq, -, -, -, hiff⟩
    · refine ⟨59#u8, at',
          { run := ?_, at_le := le_refl _, end_le := hle,
            fwd := fun h => absurd h (by decide),
            bwd := fun pkt icmp hdrs extra route hc => absurd hc (hno pkt icmp hdrs extra route) }⟩
      rw [ndwire.envelope_loop, passed_spec, Std.bind_ok]
      simp only [hb, ↓reduceIte]
      rw [hskip, Std.bind_ok]
      simp [hn1, ha1]
      rw [ndwire.envelope_loop, passed_spec]
      simp
    · obtain ⟨n, a, ih_post⟩ :=
        ih (end'.val - a1.val) (by omega) n1 a1 rfl ha1_le (by omega)
      have ha_ge := ih_post.at_le
      have ha_le := ih_post.end_le
      have hfwd := ih_post.fwd
      have hbwd := ih_post.bwd
      have ha1_ne : decide (a1.val = 40) = false := by
        simp [show a1.val ≠ 40 by omega]
      refine ⟨n, a, { run := ?_, at_le := by omega, end_le := ha_le, fwd := ?_, bwd := ?_ }⟩
      · rw [ndwire.envelope_loop, passed_spec, Std.bind_ok]
        simp only [hb, ↓reduceIte]
        rw [hskip, Std.bind_ok]
        exact ih_post.run
      · intro hn pkt
        have htail := hfwd hn pkt
        rw [ha1_ne] at htail
        rw [wireSlice_split p at'.val a1.val a.val (by omega) ha_ge]
        exact (hiff pkt (wireSlice p a.val end'.val) (wireSlice p a1.val a.val)).mpr htail
      · intro pkt icmp hdrs extra route hc
        obtain ⟨he, hr, h | ⟨h0, rest, hdrs', hwire, hhdr, _, _, hsize, _, _, htail⟩⟩ :=
          extChain_empty_inv hc
        · rcases hpass with rfl | rfl | rfl <;> simp at h
        · subst he; subst hr
          have h1eq : _root_.Link.byteAt h0 1 = (p.val.getD (at'.val + 1) 0#u8).val := by
            have hh0_gt : 1 < h0.length := by omega
            have hba : _root_.Link.byteAt (wireSlice p at'.val end'.val) 1 = _root_.Link.byteAt h0 1 := by
              rw [hwire]
              simp [_root_.Link.byteAt, List.getD_eq_getElem?_getD, List.getElem?_append_left hh0_gt]
            rw [← hba, wireSlice_byteAt p at'.val end'.val 1 (by omega) hend]
          have hlen_eq : h0.length = (wireSlice p at'.val a1.val).length := by
            rw [wireSlice_length p at'.val a1.val (by omega) (by omega), hsize, h1eq]; omega
          rw [wireSlice_split p at'.val a1.val end'.val (by omega) ha1_le] at hwire
          have hpair := List.append_inj hwire hlen_eq.symm
          have h0eq : h0 = wireSlice p at'.val a1.val := hpair.1.symm
          have hreq : rest = wireSlice p a1.val end'.val := hpair.2.symm
          subst h0eq; subst hreq; subst hhdr
          have htail' := (hiff pkt icmp hdrs').mp hc
          have htail'' : _root_.Link.Nd.ExtensionChain {} pkt icmp false (decide (a1.val = 40)) n1.val
              (wireSlice p a1.val end'.val) hdrs' 0 none := by rwa [ha1_ne]
          obtain ⟨hn, ha, -, -, hhdrs', hicmp⟩ := hbwd pkt icmp hdrs' 0 none htail''
          refine ⟨hn, ?_, rfl, rfl, ?_, hicmp⟩
          · rw [List.length_append, wireSlice_length p at'.val a1.val (by omega) (by omega)]; omega
          · rw [hhdrs', ← wireSlice_split p at'.val a1.val a.val (by omega) ha_ge]
  · have hb : ((next == 0#u8) || (next == 60#u8) || (next == 43#u8)) = false := by
      cases h : ((next == 0#u8) || (next == 60#u8) || (next == 43#u8))
      · rfl
      · simp at h
        rcases h with (rfl | rfl) | rfl <;> exact absurd (by simp) hpass
    refine ⟨next, at', { run := ?_, at_le := le_refl _, end_le := hle, fwd := ?_, bwd := ?_ }⟩
    · rw [ndwire.envelope_loop, passed_spec, Std.bind_ok]
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
    · intro hn pkt
      subst hn
      have hws : wireSlice p at'.val at'.val = [] := by simp [wireSlice]
      rw [hws]
      exact _root_.Link.Nd.ExtensionChain.upper _
    · intro pkt icmp hdrs extra route hc
      obtain ⟨he, hr, h | ⟨_, _, _, _, _, hkn, _⟩⟩ := extChain_empty_inv hc
      · obtain ⟨hn58, rfl, rfl⟩ := h
        have hws : wireSlice p at'.val at'.val = [] := by simp [wireSlice]
        exact ⟨UScalar.eq_of_val_eq hn58, by simp, he, hr, hws.symm, rfl⟩
      · exfalso; apply hpass
        rcases hkn with h1 | h1 | h1
        · exact Or.inl (UScalar.eq_of_val_eq h1)
        · exact Or.inr (Or.inl (UScalar.eq_of_val_eq h1))
        · exact Or.inr (Or.inr (UScalar.eq_of_val_eq h1))

theorem envelope_spec (p : Slice U8) :
    ∃ res, ndwire.envelope p = ok res ∧
      match res with
      | some env =>
        40 ≤ env.start.val ∧ env.start.val < env.end.val ∧ env.end.val ≤ p.val.length ∧
        env.end.val = 40 + _root_.Link.be16At (wire p) 4 ∧
        env.end.val - env.start.val ≤ 65535 ∧
        let ip : _root_.Link.Nd.IpFields :=
          { src := ip6Of env.source, dst := ip6Of env.destination,
            hopLimit := env.hop_limit.val,
            extensionHeaders := wireSlice p 40 env.start.val,
            securityOverhead := 0, checksumDestination := none }
        let icmp := wireSlice p env.start.val env.end.val
        _root_.Link.Nd.Ipv6PacketMatches {} false ip icmp
          ((wire p).take (40 + _root_.Link.be16At (wire p) 4)) ∧
        (_root_.Link.Nd.kindOf (_root_.Link.byteAt icmp 0)).isSome = true
      | none =>
        ∀ ip icmp,
          ¬ (_root_.Link.Nd.Ipv6PacketMatches {} false ip icmp
              ((wire p).take (40 + _root_.Link.be16At (wire p) 4)) ∧
             (_root_.Link.Nd.kindOf (_root_.Link.byteAt icmp 0)).isSome = true) := by
  have hno_short : p.val.length < 40 →
      ∀ ip icmp, ¬ (_root_.Link.Nd.Ipv6PacketMatches {} false ip icmp
        ((wire p).take (40 + _root_.Link.be16At (wire p) 4)) ∧
        (_root_.Link.Nd.kindOf (_root_.Link.byteAt icmp 0)).isSome = true) := by
    intro hlt ip icmp ⟨⟨h, payload, route, hpkt, hhlen, _⟩, _⟩
    have hl := congrArg List.length hpkt
    simp [List.length_take, List.length_append, hhlen] at hl
    omega
  unfold ndwire.envelope
  simp only [ndwire.IPV6_HEADER, ndwire.ICMP6, ndwire.HOP_BY_HOP, ndwire.DESTINATION, ndwire.ROUTING]
  by_cases h40 : Slice.len p < 40#usize
  · simp only [h40, ↓reduceIte]
    exact ⟨none, rfl, hno_short (by scalar_tac)⟩
  · simp only [h40, ↓reduceIte]
    have hp40 : 40 ≤ p.val.length := by scalar_tac
    have hidx : ∀ (k : Usize) (n : Nat), k.val = n → n < 40 → Slice.index_usize p k = ok (p.val.getD n 0#u8) := by
      intro k n hkn hk
      simp only [Slice.index_usize]
      have hlt : n < p.val.length := by omega
      rw [LinkStationSend.getD_eq _ _ _ hlt]
      simp [Slice.getElem?_Usize_eq, hkn, hlt]
    rw [hidx 6#usize 6 rfl (by decide), Std.bind_ok]
    let next := p.val.getD 6 0#u8
    by_cases hnext : next ≠ 58#u8 ∧ next ≠ 0#u8 ∧ next ≠ 60#u8 ∧ next ≠ 43#u8
    · have hcond : (((next != 58#u8) && (next != 0#u8) && (next != 60#u8) && (next != 43#u8)) : Bool) = true := by
        simp [hnext.1, hnext.2.1, hnext.2.2.1, hnext.2.2.2]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
      refine ⟨none, rfl, fun ip icmp ⟨⟨h, payload, route, hpkt, hhlen, _, _, _, _, _, hchain, _⟩, _⟩ => ?_⟩
      have hb6 : _root_.Link.byteAt h 6 = next.val := by
        have h1 : _root_.Link.byteAt ((wire p).take (40 + _root_.Link.be16At (wire p) 4)) 6 =
            _root_.Link.byteAt h 6 := by
          rw [hpkt]
          simp [_root_.Link.byteAt, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (show 6 < h.length by omega)]
        rw [← h1]
        have h2 : _root_.Link.byteAt ((wire p).take (40 + _root_.Link.be16At (wire p) 4)) 6 =
            _root_.Link.byteAt (wire p) 6 := by
          simp [_root_.Link.byteAt, List.getD_eq_getElem?_getD,
            List.getElem?_take_of_lt (show 6 < 40 + _root_.Link.be16At (wire p) 4 by omega)]
        rw [h2, byteAt_map]
      obtain ⟨-, -, h1 | ⟨_, _, _, _, _, hkn, _⟩⟩ := extChain_empty_inv hchain
      · rw [hb6] at h1; exact hnext.1 (UScalar.eq_of_val_eq h1.1)
      · rw [hb6] at hkn
        rcases hkn with h2 | h2 | h2
        · exact hnext.2.1 (UScalar.eq_of_val_eq h2)
        · exact hnext.2.2.1 (UScalar.eq_of_val_eq h2)
        · exact hnext.2.2.2 (UScalar.eq_of_val_eq h2)
    · have hcond : (((next != 58#u8) && (next != 0#u8) && (next != 60#u8) && (next != 43#u8)) : Bool) = false := by
        by_cases h1 : next = 58#u8; · simp [h1]
        by_cases h2 : next = 0#u8; · simp [h2]
        by_cases h3 : next = 60#u8; · simp [h3]
        by_cases h4 : next = 43#u8; · simp [h4]
        exact absurd ⟨h1, h2, h3, h4⟩ hnext
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hcond]; decide))]
      rw [hidx 0#usize 0 rfl (by decide), Std.bind_ok]
      let b0 := p.val.getD 0 0#u8
      obtain ⟨i2, hi2, hi2v, _⟩ := LinkStationSend.ok_of_spec
        (UScalar.ShiftRight_IScalar_spec (x := b0) (y := 4#i32) (by decide) (by decide))
      rw [hi2, Std.bind_ok]
      have hi2_div : i2.val = b0.val / 16 := by
        rw [hi2v]; have : (4#i32).toNat = 4 := by decide
        rw [this, Nat.shiftRight_eq_div_pow]
      by_cases hver : i2 ≠ 6#u8
      · have hcv : (i2 != 6#u8) = true := by simp [hver]
        simp only [hcv, ↓reduceIte]
        refine ⟨none, rfl, fun ip icmp ⟨⟨h, payload, route, hpkt, hhlen, h6, _⟩, _⟩ => ?_⟩
        have hb0 : _root_.Link.byteAt h 0 = b0.val := by
          have h1 : _root_.Link.byteAt ((wire p).take (40 + _root_.Link.be16At (wire p) 4)) 0 =
              _root_.Link.byteAt h 0 := by
            rw [hpkt]
            simp [_root_.Link.byteAt, List.getD_eq_getElem?_getD,
              List.getElem?_append_left (show 0 < h.length by omega)]
          rw [← h1]
          have h2 : _root_.Link.byteAt ((wire p).take (40 + _root_.Link.be16At (wire p) 4)) 0 =
              _root_.Link.byteAt (wire p) 0 := by
            simp [_root_.Link.byteAt, List.getD_eq_getElem?_getD,
              List.getElem?_take_of_lt (show 0 < 40 + _root_.Link.be16At (wire p) 4 by omega)]
          rw [h2, byteAt_map]
        rw [hb0] at h6
        exact hver (UScalar.eq_of_val_eq (by rw [hi2_div, h6]; rfl))
      · have hi2eq : i2 = 6#u8 := by by_contra h; exact hver h
        have hcv : (i2 != 6#u8) = false := by simp [hi2eq]
        simp only [hcv, Bool.false_eq_true, ↓reduceIte]
        rw [hidx 4#usize 4 rfl (by decide), Std.bind_ok]
        dsimp only [lift]; rw [Std.bind_ok]
        let b4 := p.val.getD 4 0#u8
        let b5 := p.val.getD 5 0#u8
        have hb4_cast : (UScalar.cast .Usize b4).val = b4.val := by
          rw [UScalar.cast_val_eq]
          have := b4.hBounds
          cases System.Platform.numBits_eq <;> simp [Usize.size, UScalar.size, UScalarTy.numBits, *] at * <;> omega
        have hb5_cast : (UScalar.cast .Usize b5).val = b5.val := by
          rw [UScalar.cast_val_eq]
          have := b5.hBounds
          cases System.Platform.numBits_eq <;> simp [Usize.size, UScalar.size, UScalarTy.numBits, *] at * <;> omega
        obtain ⟨i5, hi5, hi5v, _⟩ := LinkStationSend.ok_of_spec
          (Usize.ShiftLeft_IScalar_spec (x := UScalar.cast .Usize b4) (y := 8#i32)
            (by decide) (by cases System.Platform.numBits_eq <;> simp [Usize.numBits, UScalarTy.numBits, *]))
        rw [hi5, Std.bind_ok, hidx 5#usize 5 rfl (by decide), Std.bind_ok]
        simp only [lift, Std.bind_ok]
        have hi5_nat : i5.val = b4.val * 256 := by
          rw [hi5v, hb4_cast]
          have : (8#i32).toNat = 8 := by decide
          rw [this, Nat.shiftLeft_eq]
          have hb4b := b4.hBounds
          simp [UScalarTy.numBits] at hb4b
          rw [Nat.mod_eq_of_lt]
          cases System.Platform.numBits_eq <;> simp [Usize.size, UScalar.size, Usize.numBits, UScalarTy.numBits, *] <;> omega
        let size : Usize := i5 ||| UScalar.cast .Usize b5
        have hsize_nat : size.val = _root_.Link.be16At (wire p) 4 := by
          rw [be16At_map]
          have h3 : size.bv.toNat = (i5.bv ||| (UScalar.cast .Usize b5).bv).toNat := rfl
          change size.bv.toNat = _
          rw [h3, BitVec.toNat_or]
          have h1 : i5.bv.toNat = b4.val * 256 := hi5_nat
          have h2 : (UScalar.cast .Usize b5).bv.toNat = b5.val := hb5_cast
          rw [h1, h2]
          have hb5_lt : b5.val < 256 := by
            have := b5.hBounds; simp [U8.numBits, UScalarTy.numBits] at this; omega
          have hlor : (b4.val * 256) ||| b5.val = b4.val * 256 + b5.val := by
            rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.shiftLeft_eq]
            apply Nat.eq_of_testBit_eq
            intro j
            rw [Nat.testBit_or, Nat.testBit_shiftLeft]
            by_cases hj : j < 8
            · have hge : ¬ (8 ≤ j) := by omega
              simp only [hge, decide_false, Bool.false_and, Bool.false_or]
              rw [Nat.shiftLeft_eq, Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
              have hpow : 2 ^ 8 = 2 ^ j * 2 ^ (8 - j) := by rw [← Nat.pow_add]; congr 1; omega
              have hdiv : (b4.val * 2 ^ 8 + b5.val) / 2 ^ j = b4.val * 2 ^ (8 - j) + b5.val / 2 ^ j := by
                rw [hpow, ← Nat.mul_assoc, Nat.mul_comm b4.val (2 ^ j), Nat.mul_assoc,
                  Nat.mul_add_div (Nat.pow_pos (by omega))]
              rw [hdiv]
              have heven : 2 ∣ 2 ^ (8 - j) := by
                rw [show 8 - j = (7 - j) + 1 by omega, Nat.pow_succ]
                exact Nat.dvd_mul_left 2 _
              obtain ⟨q, hq⟩ := heven
              rw [hq, ← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc, Nat.add_comm,
                Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod,
                Nat.add_mul_mod_self_left]
            · have hge : 8 ≤ j := by omega
              have hb5j : b5.val.testBit j = false := by
                apply Nat.testBit_eq_false_of_lt
                have : 2 ^ 8 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hge
                omega
              simp only [hge, decide_true, Bool.true_and, hb5j, Bool.or_false]
              rw [Nat.shiftLeft_eq, Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
              have hpow : 2 ^ j = 2 ^ 8 * 2 ^ (j - 8) := by rw [← Nat.pow_add]; congr 1; omega
              rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_comm,
                Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hb5_lt, Nat.zero_add]
          exact hlor
        have hsize_le65535 : size.val ≤ 65535 := by
          have h1 : _root_.Link.byteAt (wire p) 4 < 256 := by unfold _root_.Link.byteAt; exact UInt8.toNat_lt _
          have h2 : _root_.Link.byteAt (wire p) (4 + 1) < 256 := by unfold _root_.Link.byteAt; exact UInt8.toNat_lt _
          rw [hsize_nat]; unfold _root_.Link.be16At; omega
        obtain ⟨i9, hi9, hi9v⟩ := LinkStationSend.ok_of_spec
          (Usize.sub_spec (x := Slice.len p) (y := 40#usize) (by scalar_tac))
        rw [hi9, Std.bind_ok]
        have hi9_nat : i9.val = p.val.length - 40 := by simpa using hi9v.1
        by_cases htrunc : i9 < size
        · rw [ite_eq_left_of_eq_true _ _ (eq_true htrunc)]
          refine ⟨none, rfl, fun ip icmp ⟨⟨h, payload, route, hpkt, hhlen, _, hplen, _⟩, _⟩ => ?_⟩
          have hl := congrArg List.length hpkt
          simp only [List.length_take, List.length_map, List.length_append, hhlen] at hl
          have h40p : p.val.length < 40 + _root_.Link.be16At (wire p) 4 := by
            have : i9.val < size.val := by scalar_tac
            omega
          have hbe : _root_.Link.be16At h 4 = _root_.Link.be16At (wire p) 4 := by
            set L := 40 + _root_.Link.be16At (wire p) 4
            have h1 : _root_.Link.be16At ((wire p).take L) 4 = _root_.Link.be16At h 4 := by
              rw [hpkt]
              simp [_root_.Link.be16At, _root_.Link.byteAt, List.getD_eq_getElem?_getD,
                List.getElem?_append_left (show 4 < h.length by omega),
                List.getElem?_append_left (show 5 < h.length by omega)]
            rw [← h1]
            have h4lt : 4 < L := by omega
            have h5lt : 5 < L := by omega
            simp only [_root_.Link.be16At, _root_.Link.byteAt, List.getD_eq_getElem?_getD,
              List.getElem?_take_of_lt h4lt, List.getElem?_take_of_lt h5lt]
          rw [hbe] at hplen
          omega
        · rw [ite_eq_right_of_eq_false _ _ (eq_false htrunc)]
          have hfit : 40 + size.val ≤ p.val.length := by
            have : ¬ (i9.val < size.val) := fun hc => htrunc (by scalar_tac)
            omega
          obtain ⟨end', hend_ok, hendv⟩ := LinkStationSend.ok_of_spec
            (Usize.add_spec (x := 40#usize) (y := size) (by have := p.property; scalar_tac))
          rw [hend_ok, Std.bind_ok]
          have hend_nat : end'.val = 40 + _root_.Link.be16At (wire p) 4 := by
            rw [← hsize_nat]; scalar_tac
          have hend_le : end'.val ≤ p.val.length := by omega
          obtain ⟨next1, at', envelope_loop_post⟩ :=
            envelope_loop_spec p end' hend_le (end'.val - 40) next 40#usize rfl (by omega) (by decide)
          have hloop := envelope_loop_post.run
          have hat_ge := envelope_loop_post.at_le
          have hat_le := envelope_loop_post.end_le
          have hfwd := envelope_loop_post.fwd
          have hbwd := envelope_loop_post.bwd
          rw [hloop, Std.bind_ok]
          change ∃ res, (if ((next1 != 58#u8) || decide (at' ≥ end')) = true then _ else _) = ok res ∧ _
          by_cases hbad : next1 ≠ 58#u8 ∨ at'.val ≥ end'.val
          · have hcb : ((next1 != 58#u8) || decide (at' ≥ end')) = true := by
              rcases hbad with h1 | h1
              · simp [h1]
              · have : at' ≥ end' := by scalar_tac
                simp [this]
            rw [hcb]
            simp only [↓reduceIte]
            refine ⟨none, rfl, fun ip icmp ⟨⟨h, payload, route, hpkt, hhlen, _, hplen, _, _, _, hchain, _⟩, hkind⟩ => ?_⟩
            have hpay : payload = wireSlice p 40 end'.val := by
              have hlen_p : ((wire p).take end'.val).length = end'.val := by
                simp; omega
              have hsp : (wire p).take end'.val = (wire p).take 40 ++ wireSlice p 40 end'.val := by
                unfold wireSlice
                have : end'.val = 40 + (end'.val - 40) := by omega
                conv_lhs => rw [this, List.take_add]
              rw [← hend_nat, hsp] at hpkt
              have hpair := List.append_inj hpkt (by simp [hhlen]; omega)
              exact hpair.2.symm
            have hb6 : _root_.Link.byteAt h 6 = next.val := by
              have h1 : _root_.Link.byteAt ((wire p).take end'.val) 6 = _root_.Link.byteAt h 6 := by
                rw [hend_nat, hpkt]
                simp [_root_.Link.byteAt, List.getD_eq_getElem?_getD,
                  List.getElem?_append_left (show 6 < h.length by omega)]
              rw [← h1]
              simp [_root_.Link.byteAt, List.getD_eq_getElem?_getD,
                List.getElem?_take_of_lt (show 6 < end'.val by omega), List.getElem?_map,
                List.getElem?_eq_getElem (show 6 < p.val.length by omega), next]
            rw [hpay, hb6] at hchain
            obtain ⟨hn58, ha, -, -, -, hicmp⟩ := hbwd _ icmp ip.extensionHeaders ip.securityOverhead route hchain
            rcases hbad with hne | hge
            · exact hne hn58
            · have hemp : icmp = [] := by
                rw [hicmp]; unfold wireSlice; simp [show end'.val - at'.val = 0 by omega]
              rw [hemp] at hkind; simp [_root_.Link.byteAt, _root_.Link.Nd.kindOf] at hkind
          · have hn58 : next1 = 58#u8 := by by_contra h; exact hbad (Or.inl h)
            have hat_lt : at'.val < end'.val := by by_contra h; exact hbad (Or.inr (by omega))
            have hcb : ((next1 != 58#u8) || decide (at' ≥ end')) = false := by
              have : ¬ (at' ≥ end') := by scalar_tac
              simp [hn58, this]
            rw [hcb]
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hidx_at : Slice.index_usize p at' = ok (p.val.getD at'.val 0#u8) := by
              simp only [Slice.index_usize]
              have hlt : at'.val < p.val.length := by omega
              rw [LinkStationSend.getD_eq _ _ _ hlt]
              simp [Slice.getElem?_Usize_eq, hlt]
            rw [hidx_at, Std.bind_ok]
            let kind := p.val.getD at'.val 0#u8
            have hk_range : (kind < fictionet_proto_link.ndp.kind.ROUTER_SOLICITATION ||
                kind > fictionet_proto_link.ndp.kind.REDIRECT) =
                !(_root_.Link.Nd.kindOf kind.val).isSome := by
              have h133 : fictionet_proto_link.ndp.kind.ROUTER_SOLICITATION = 133#u8 := by
                simp [fictionet_proto_link.ndp.kind.ROUTER_SOLICITATION]
              have h137 : fictionet_proto_link.ndp.kind.REDIRECT = 137#u8 := by
                simp [fictionet_proto_link.ndp.kind.REDIRECT]
              rw [h133, h137]
              unfold _root_.Link.Nd.kindOf
              by_cases h1 : kind.val < 133
              · have hlt : kind < 133#u8 := by scalar_tac
                simp [hlt]; split <;> [omega; omega; omega; omega; omega; rfl]
              · by_cases h2 : kind.val > 137
                · have hgt : kind > 137#u8 := by scalar_tac
                  simp [hgt]; split <;> [omega; omega; omega; omega; omega; rfl]
                · have hge : ¬ kind < 133#u8 := by scalar_tac
                  have hle : ¬ kind > 137#u8 := by scalar_tac
                  simp [hge, hle]
                  have : kind.val = 133 ∨ kind.val = 134 ∨ kind.val = 135 ∨ kind.val = 136 ∨ kind.val = 137 := by omega
                  rcases this with h | h | h | h | h <;> simp [h]
            rw [hk_range]
            by_cases hks : (_root_.Link.Nd.kindOf kind.val).isSome = true
            · simp only [hks, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              obtain ⟨src, hsrc, hsrc_ip⟩ := be128_spec p 8#usize (by change 8 + 16 ≤ p.val.length; omega)
              obtain ⟨dst, hdst, hdst_ip⟩ := be128_spec p 24#usize (by change 24 + 16 ≤ p.val.length; omega)
              have hat_ge40 : 40 ≤ at'.val := hat_ge
              rw [hsrc, Std.bind_ok, hdst, Std.bind_ok, hidx 7#usize 7 rfl (by decide), Std.bind_ok]
              refine ⟨some ⟨src, dst, p.val.getD 7 0#u8, at', end'⟩, rfl,
                hat_ge40, hat_lt, hend_le, hend_nat, by dsimp only; omega, ?_, ?_⟩
              · refine ⟨(wire p).take 40, wireSlice p 40 end'.val, none, ?_, by simp; omega,
                  ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
                · rw [← hend_nat]
                  unfold wireSlice
                  have : end'.val = 40 + (end'.val - 40) := by omega
                  conv_lhs => rw [this, List.take_add]
                · have : _root_.Link.byteAt ((wire p).take 40) 0 = b0.val := by
                    simp [_root_.Link.byteAt, List.getD_eq_getElem?_getD,
                      List.getElem?_take_of_lt (show 0 < 40 by decide), List.getElem?_map,
                      List.getElem?_eq_getElem (show 0 < p.val.length by omega), b0]
                  rw [this, ← hi2_div, hi2eq]; rfl
                · have : _root_.Link.be16At ((wire p).take 40) 4 = _root_.Link.be16At (wire p) 4 := by
                    simp [_root_.Link.be16At, _root_.Link.byteAt, List.getD_eq_getElem?_getD,
                      List.getElem?_take_of_lt (show 4 < 40 by decide),
                      List.getElem?_take_of_lt (show 5 < 40 by decide)]
                  rw [this, wireSlice_length p 40 end'.val (by omega) hend_le]; omega
                · simp [_root_.Link.byteAt, List.getD_eq_getElem?_getD,
                    List.getElem?_take_of_lt (show 7 < 40 by decide), List.getElem?_map,
                    List.getElem?_eq_getElem (show 7 < p.val.length by omega)]
                · rw [hsrc_ip]
                  apply Vector.ext; intro j hj
                  simp [_root_.Link.Nd.ip6At, List.getD_eq_getElem?_getD,
                    List.getElem?_take_of_lt (show 8 + j < 40 by omega)]
                · rw [hdst_ip]
                  apply Vector.ext; intro j hj
                  simp [_root_.Link.Nd.ip6At, List.getD_eq_getElem?_getD,
                    List.getElem?_take_of_lt (show 24 + j < 40 by omega)]
                · have hb6 : _root_.Link.byteAt ((wire p).take 40) 6 = next.val := by
                    simp [_root_.Link.byteAt, List.getD_eq_getElem?_getD,
                      List.getElem?_take_of_lt (show 6 < 40 by decide), List.getElem?_map,
                      List.getElem?_eq_getElem (show 6 < p.val.length by omega), next]
                  rw [hb6]
                  exact hfwd hn58 _
                · simp only [wireSlice_length p 40 end'.val (by omega) hend_le,
                    wireSlice_length p 40 at'.val hat_ge40 (by omega),
                    wireSlice_length p at'.val end'.val (by omega) hend_le]
                  omega
              · have hb0 : _root_.Link.byteAt (wireSlice p at'.val end'.val) 0 = kind.val := by
                  simpa [kind, List.getD_eq_getElem?_getD] using
                    wireSlice_byteAt p at'.val end'.val 0 (by omega) hend_le
                rwa [hb0]
            · have hkf : (_root_.Link.Nd.kindOf kind.val).isSome = false := by
                cases h : (_root_.Link.Nd.kindOf kind.val).isSome with
                | false => rfl
                | true => exact absurd h hks
              simp only [hkf, Bool.not_false, ↓reduceIte]
              refine ⟨none, rfl, fun ip icmp ⟨⟨h, payload, route, hpkt, hhlen, _, _, _, _, _, hchain, _⟩, hkind⟩ => ?_⟩
              have hpay : payload = wireSlice p 40 end'.val := by
                have hsp : (wire p).take end'.val = (wire p).take 40 ++ wireSlice p 40 end'.val := by
                  unfold wireSlice
                  have : end'.val = 40 + (end'.val - 40) := by omega
                  conv_lhs => rw [this, List.take_add]
                rw [← hend_nat, hsp] at hpkt
                exact (List.append_inj hpkt (by simp [hhlen]; omega)).2.symm
              have hb6 : _root_.Link.byteAt h 6 = next.val := by
                have h1 : _root_.Link.byteAt ((wire p).take end'.val) 6 = _root_.Link.byteAt h 6 := by
                  rw [hend_nat, hpkt]
                  simp [_root_.Link.byteAt, List.getD_eq_getElem?_getD,
                    List.getElem?_append_left (show 6 < h.length by omega)]
                rw [← h1]
                simp [_root_.Link.byteAt, List.getD_eq_getElem?_getD,
                  List.getElem?_take_of_lt (show 6 < end'.val by omega), List.getElem?_map,
                  List.getElem?_eq_getElem (show 6 < p.val.length by omega), next]
              rw [hpay, hb6] at hchain
              obtain ⟨-, -, -, -, -, hicmp⟩ := hbwd _ icmp ip.extensionHeaders ip.securityOverhead route hchain
              rw [hicmp] at hkind
              have hb0 : _root_.Link.byteAt (wireSlice p at'.val end'.val) 0 = kind.val := by
                simpa [kind, List.getD_eq_getElem?_getD] using
                  wireSlice_byteAt p at'.val end'.val 0 (by omega) hend_le
              rw [hb0, hkf] at hkind; cases hkind

/-! ## Part 3: `ndwire.View`, `ndwire.read`, and `Link.Nd.Receives` -/

/-- What `own_place_in_loop_spec` gives about `idx`. -/
structure OwnPlaceInLoopSpecPost (own : Slice nd.Own) (address : U128) (at' : Usize) (idx : Aeneas.Std.Usize) : Prop where
  run : nd.own_place_in_loop own address at' = ok idx
  ge : at'.val ≤ idx.val
  le : idx.val ≤ own.val.length
  before : (∀ j, at'.val ≤ j → j < idx.val → (own.val.getD j nd.NO_OWN).address ≠ address)
  found : (idx.val < own.val.length → (own.val.getD idx.val nd.NO_OWN).address = address)

theorem own_place_in_loop_spec (own : Slice nd.Own) (address : U128) :
    ∀ (k : Nat) (at' : Usize), own.val.length - at'.val = k → at'.val ≤ own.val.length →
      ∃ idx, OwnPlaceInLoopSpecPost own address at' idx := by
  intro k
  induction k with
  | zero =>
    intro at' hk hle
    have heq : at' = Slice.len own := UScalar.eq_of_val_eq (by scalar_tac)
    subst heq
    refine ⟨Slice.len own,
        { run := ?_, ge := le_refl _, le := le_refl _,
          before := fun _ h1 h2 => by omega, found := fun h => by scalar_tac }⟩
    rw [nd.own_place_in_loop]
    simp only [lt_irrefl, ↓reduceIte]
  | succ k ih =>
    intro at' hk hle
    have hlt : at' < Slice.len own := by scalar_tac
    have hlt_n : at'.val < own.val.length := by omega
    have hidx : Slice.index_usize own at' = ok (own.val.getD at'.val nd.NO_OWN) := by
      simp only [Slice.index_usize]
      rw [LinkStationSend.getD_eq _ _ _ hlt_n]
      simp [Slice.getElem?_Usize_eq, hlt_n]
    by_cases he : (own.val.getD at'.val nd.NO_OWN).address = address
    · refine ⟨at',
          { run := ?_, ge := le_refl _, le := by omega,
            before := fun _ h1 h2 => by omega, found := fun _ => he }⟩
      rw [nd.own_place_in_loop]
      simp only [hlt, ↓reduceIte, hidx, Std.bind_ok, he]
    · obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at') (y := 1#usize) (by have := own.property; scalar_tac))
      have hat1v' : at1.val = at'.val + 1 := by simpa using hat1v
      obtain ⟨idx, ih_post⟩ := ih at1 (by omega) (by omega)
      have h1 := ih_post.ge
      have h3 := ih_post.before
      refine ⟨idx,
          { run := ?_, ge := by omega, le := ih_post.le, before := fun j hj1 hj2 => ?_,
            found := ih_post.found }⟩
      · rw [nd.own_place_in_loop]
        simp only [hlt, ↓reduceIte, hidx, Std.bind_ok, he]
        rw [hat1, Std.bind_ok]
        exact ih_post.run
      · by_cases hje : j = at'.val
        · subst hje; exact he
        · exact h3 j (by omega) hj2

/-- What `dest_place_in_loop_spec` gives about `idx`. -/
structure DestPlaceInLoopSpecPost (dests : Slice nd.Dest6) (destination : U128) (at' : Usize) (idx : Aeneas.Std.Usize) : Prop where
  run : nd.dest_place_in_loop dests destination at' = ok idx
  ge : at'.val ≤ idx.val
  le : idx.val ≤ dests.val.length
  before : (∀ j, at'.val ≤ j → j < idx.val → (dests.val.getD j nd.NO_DEST6).destination ≠ destination)
  found : (idx.val < dests.val.length → (dests.val.getD idx.val nd.NO_DEST6).destination = destination)

theorem dest_place_in_loop_spec (dests : Slice nd.Dest6) (destination : U128) :
    ∀ (k : Nat) (at' : Usize), dests.val.length - at'.val = k → at'.val ≤ dests.val.length →
      ∃ idx, DestPlaceInLoopSpecPost dests destination at' idx := by
  intro k
  induction k with
  | zero =>
    intro at' hk hle
    have heq : at' = Slice.len dests := UScalar.eq_of_val_eq (by scalar_tac)
    subst heq
    refine ⟨Slice.len dests,
        { run := ?_, ge := le_refl _, le := le_refl _,
          before := fun _ h1 h2 => by omega, found := fun h => by scalar_tac }⟩
    rw [nd.dest_place_in_loop]
    simp only [lt_irrefl, ↓reduceIte]
  | succ k ih =>
    intro at' hk hle
    have hlt : at' < Slice.len dests := by scalar_tac
    have hlt_n : at'.val < dests.val.length := by omega
    have hidx : Slice.index_usize dests at' = ok (dests.val.getD at'.val nd.NO_DEST6) := by
      simp only [Slice.index_usize]
      rw [LinkStationSend.getD_eq _ _ _ hlt_n]
      simp [Slice.getElem?_Usize_eq, hlt_n]
    by_cases he : (dests.val.getD at'.val nd.NO_DEST6).destination = destination
    · refine ⟨at',
          { run := ?_, ge := le_refl _, le := by omega,
            before := fun _ h1 h2 => by omega, found := fun _ => he }⟩
      rw [nd.dest_place_in_loop]
      simp only [hlt, ↓reduceIte, hidx, Std.bind_ok, he]
    · obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at') (y := 1#usize) (by have := dests.property; scalar_tac))
      have hat1v' : at1.val = at'.val + 1 := by simpa using hat1v
      obtain ⟨idx, ih_post⟩ := ih at1 (by omega) (by omega)
      have h1 := ih_post.ge
      have h3 := ih_post.before
      refine ⟨idx,
          { run := ?_, ge := by omega, le := ih_post.le, before := fun j hj1 hj2 => ?_,
            found := ih_post.found }⟩
      · rw [nd.dest_place_in_loop]
        simp only [hlt, ↓reduceIte, hidx, Std.bind_ok, he]
        rw [hat1, Std.bind_ok]
        exact ih_post.run
      · by_cases hje : j = at'.val
        · subst hje; exact he
        · exact h3 j (by omega) hj2

theorem first_hop_in_spec (dests : Slice nd.Dest6) (destination : U128) :
    ∃ hop, nd.first_hop_in dests destination = ok hop ∧
      hop = (if destination = 0#u128 then none
             else (dests.val.find? fun d => d.destination == destination).map (·.hop)) := by
  unfold nd.first_hop_in nd.dest_place_in
  by_cases hz : destination = 0#u128
  · simp [hz]
  · simp only [hz, ↓reduceIte]
    obtain ⟨idx, dest_place_in_loop_post⟩ :=
      dest_place_in_loop_spec dests destination dests.val.length 0#usize rfl (Nat.zero_le _)
    have hidx := dest_place_in_loop_post.run
    have hle := dest_place_in_loop_post.le
    have hpre := dest_place_in_loop_post.before
    have hhit := dest_place_in_loop_post.found
    rw [hidx, Std.bind_ok]
    by_cases he : idx = Slice.len dests
    · simp only [he, ↓reduceIte]
      refine ⟨none, rfl, ?_⟩
      have hfn : (dests.val.find? fun d => d.destination == destination) = none := by
        rw [List.find?_eq_none]
        intro d hd
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
        have hne := hpre j (Nat.zero_le _) (by rw [he]; scalar_tac)
        rw [LinkStationSend.getD_eq _ _ _ hj] at hne
        simp [hne]
      rw [hfn]; rfl
    · simp only [he, ↓reduceIte]
      have hlt : idx.val < dests.val.length := by
        have : idx.val ≠ dests.val.length := fun e => he (UScalar.eq_of_val_eq e)
        omega
      have hget : Slice.index_usize dests idx = ok dests.val[idx.val] := by
        simp [Slice.index_usize, Slice.getElem?_Usize_eq, hlt]
      rw [hget, Std.bind_ok]
      have haddr : dests.val[idx.val].destination = destination := by
        have := hhit hlt
        rwa [LinkStationSend.getD_eq _ _ _ hlt] at this
      have hfind : (dests.val.find? fun d => d.destination == destination) = some dests.val[idx.val] := by
        rw [List.find?_eq_some_iff_getElem]
        refine ⟨by simp [haddr], idx.val, hlt, rfl, fun j hj => ?_⟩
        have hne := hpre j (Nat.zero_le _) hj
        rw [LinkStationSend.getD_eq _ _ _ (by omega)] at hne
        simp [hne]
      rw [hfind]; exact ⟨some dests.val[idx.val].hop, rfl, rfl⟩

theorem router_in_loop_spec (routers : Slice nd.Router6) (address : U128)
    (k : Nat) (at' : Usize) (hk : routers.val.length - at'.val = k) (hle : at'.val ≤ routers.val.length) :
    nd.router_in_loop routers address at' =
      ok ((routers.val.drop at'.val).any fun r => r.address == address) := by
  induction k generalizing at' with
  | zero =>
    have heq : at'.val = routers.val.length := by omega
    rw [nd.router_in_loop]
    have hlt : ¬ at' < Slice.len routers := by intro h; scalar_tac
    simp only [hlt, ↓reduceIte, heq, List.drop_length, List.any_nil]
  | succ k ih =>
    have hlt : at'.val < routers.val.length := by omega
    have hlt_u : at' < Slice.len routers := by scalar_tac
    rw [nd.router_in_loop]
    simp only [hlt_u, ↓reduceIte]
    have hget : Slice.index_usize routers at' = ok routers.val[at'.val] := by
      simp only [Slice.index_usize, Slice.getElem?_Usize_eq, hlt, getElem?_pos]; rfl
    rw [hget, Std.bind_ok]
    rw [List.drop_eq_getElem_cons hlt, List.any_cons]
    by_cases he : routers.val[at'.val].address = address
    · rw [ite_eq_left_of_eq_true _ _ (eq_true he)]
      change ok true = ok ((routers.val[at'.val].address == address) || _)
      congr 1; simp [he]
    · have hbeq : (routers.val[at'.val].address == address) = false := beq_false_of_ne he
      rw [ite_eq_right_of_eq_false _ _ (eq_false he)]
      change _ = ok ((routers.val[at'.val].address == address) || _)
      rw [hbeq, Bool.false_or]
      obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
      have hat1v' : at1.val = at'.val + 1 := by simpa using hat1v
      rw [hat1, Std.bind_ok]
      have := ih at1 (by omega) (by omega)
      simpa [hat1v'] using this

theorem router_in_spec (routers : Slice nd.Router6) (address : U128) :
    nd.router_in routers address =
      ok (address != 0#u128 && routers.val.any fun r => r.address == address) := by
  unfold nd.router_in
  by_cases hz : address = 0#u128
  · simp [hz]
  · have hnz : (address != 0#u128) = true := by simp [hz]
    simp only [hz, ↓reduceIte, hnz, Bool.true_and]
    simpa using router_in_loop_spec routers address routers.val.length 0#usize rfl (Nat.zero_le _)

end LinkLayerReceive
