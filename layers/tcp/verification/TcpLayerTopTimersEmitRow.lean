import TcpLayerTopTimersRtoSpecs
import TcpLayerTopTimersPlan
import TcpLayerIsn
import TcpLayerSegmentOut
import TcpLayerSegmentFin
import Entropy

/-! # Phase 4 row-level emission helpers (`TcpLayerTopTimersEmitRow`)

Exact specifications and invariant/RFC bridges for row-level transmission setup
and hold/persist management:
* `isn_hash_total`: totality of `fictionet_core.endpoints.isn_hash` over `ChaCha20`
  for ALL IPv4 and IPv6 addresses (using `Entropy.chacha20_block_spec`).
* `isn_eq_tcpIsnOffset` & `ts_offset_eq_tcpTsOffset`: exact match with
  `RfcFormTcpReading.tcpIsnOffset` and `tcpTsOffset` (RFC 6528 §3 / RFC 7323 §7.1).
* `seat_syn_iss_spec`: totality, field equations, `IsnKeyedOk` match (fresh),
  and `ReopenIsnOk` match (TIME-WAIT reopen).
* `arm_persist_spec` & `hold_spec`: totality, `NotBeforeInv.persist_floor`, and
  `timers_wake_eq` preservation.
-/

open Aeneas Aeneas.Std Result ControlFlow
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)
open TcpLayerTopTimersTickRow
open TcpLayerTopTimersTickRto

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersEmitRow

/-! ## 1. Totality of `fictionet_core.endpoints.isn_hash` for all IPv4 and IPv6 addresses -/

private theorem put_address_v4_total (out : Array U8 40#usize) (pos : Usize) (a : Array U8 4#usize)
    (hpos : pos.val + 5 ≤ 40) :
    ∃ pos' out', fictionet_core.endpoints.put_address out pos (.V4 a) = ok (pos', out') ∧
      pos'.val = pos.val + 5 := by
  have hloop : ∀ k (o : Array U8 40#usize) (i : Usize), 4 - i.val ≤ k →
      ∃ o', fictionet_core.endpoints.put_address_loop0 o pos a i = ok o' := by
    intro k; induction k with
    | zero =>
      intro o i hk
      unfold fictionet_core.endpoints.put_address_loop0; rw [loop]
      unfold fictionet_core.endpoints.put_address_loop0.body
      have hnot : ¬ (i < 4#usize) := by intro h; have : i.val < 4 := h; omega
      simp [hnot]
    | succ k ih =>
      intro o i hk
      unfold fictionet_core.endpoints.put_address_loop0; rw [loop]
      unfold fictionet_core.endpoints.put_address_loop0.body
      by_cases hlt : i < 4#usize
      · have hlt_v : i.val < 4 := hlt
        have hb : (do
            let i1 ← Array.index_usize a i
            let i2 ← pos + 1#usize
            let i3 ← i2 + i
            let a1 ← Array.update o i3 i1
            let i4 ← i + 1#usize
            (ok (ControlFlow.cont (a1, i4)) :
              Result (ControlFlow ((Array U8 40#usize) × Usize) (Array U8 40#usize))))
            ⦃ r => ∃ o' i', r = ControlFlow.cont (o', i') ∧ i'.val = i.val + 1 ⦄ := by
          step*
        obtain ⟨r, hr, o', i', hr_eq, hi'⟩ := ok_of_spec hb
        simp only [hlt, ↓reduceIte, hr, hr_eq, bind_ok]
        exact ih o' i' (by omega)
      · simp [hlt]
  unfold fictionet_core.endpoints.put_address
  dsimp only
  obtain ⟨a1, ha1, -⟩ := ok_of_spec (Array.update_spec out pos 4#u8 (by simp; omega))
  obtain ⟨o1, ho1⟩ := hloop 4 a1 0#usize (by decide)
  obtain ⟨p1, hp1, hp1v⟩ := ok_of_spec (UScalar.add_spec (x := pos) (y := 5#usize) (by scalar_tac))
  rw [ha1, bind_ok, ho1, bind_ok, hp1, bind_ok]
  exact ⟨p1, o1, rfl, by simpa using hp1v⟩

private theorem put_address_v6_total (out : Array U8 40#usize) (pos : Usize) (a : Array U8 16#usize)
    (hpos : pos.val + 17 ≤ 40) :
    ∃ pos' out', fictionet_core.endpoints.put_address out pos (.V6 a) = ok (pos', out') ∧
      pos'.val = pos.val + 17 := by
  have hloop : ∀ k (o : Array U8 40#usize) (i : Usize), 16 - i.val ≤ k →
      ∃ o', fictionet_core.endpoints.put_address_loop1 o pos a i = ok o' := by
    intro k; induction k with
    | zero =>
      intro o i hk
      unfold fictionet_core.endpoints.put_address_loop1; rw [loop]
      unfold fictionet_core.endpoints.put_address_loop1.body
      have hnot : ¬ (i < 16#usize) := by intro h; have : i.val < 16 := h; omega
      simp [hnot]
    | succ k ih =>
      intro o i hk
      unfold fictionet_core.endpoints.put_address_loop1; rw [loop]
      unfold fictionet_core.endpoints.put_address_loop1.body
      by_cases hlt : i < 16#usize
      · have hlt_v : i.val < 16 := hlt
        have hb : (do
            let i1 ← Array.index_usize a i
            let i2 ← pos + 1#usize
            let i3 ← i2 + i
            let a1 ← Array.update o i3 i1
            let i4 ← i + 1#usize
            (ok (ControlFlow.cont (a1, i4)) :
              Result (ControlFlow ((Array U8 40#usize) × Usize) (Array U8 40#usize))))
            ⦃ r => ∃ o' i', r = ControlFlow.cont (o', i') ∧ i'.val = i.val + 1 ⦄ := by
          step*
        obtain ⟨r, hr, o', i', hr_eq, hi'⟩ := ok_of_spec hb
        simp only [hlt, ↓reduceIte, hr, hr_eq, bind_ok]
        exact ih o' i' (by omega)
      · simp [hlt]
  unfold fictionet_core.endpoints.put_address
  dsimp only
  obtain ⟨a1, ha1, -⟩ := ok_of_spec (Array.update_spec out pos 16#u8 (by simp; omega))
  obtain ⟨o1, ho1⟩ := hloop 16 a1 0#usize (by decide)
  obtain ⟨p1, hp1, hp1v⟩ := ok_of_spec (UScalar.add_spec (x := pos) (y := 17#usize) (by scalar_tac))
  rw [ha1, bind_ok, ho1, bind_ok, hp1, bind_ok]
  exact ⟨p1, o1, rfl, by simpa using hp1v⟩

private theorem put_port_total (out : Array U8 40#usize) (pos : Usize) (port : U16)
    (hpos : pos.val + 2 ≤ 40) :
    ∃ pos' out', fictionet_core.endpoints.put_port out pos port = ok (pos', out') ∧
      pos'.val = pos.val + 2 := by
  unfold fictionet_core.endpoints.put_port
  have hb : (do
      let i ← lift (UScalar.cast .U8 port)
      let out1 ← Array.update out pos i
      let i1 ← port >>> 8#i32
      let i2 ← pos + 1#usize
      let i3 ← lift (UScalar.cast .U8 i1)
      let out2 ← Array.update out1 i2 i3
      let i4 ← pos + 2#usize
      ok (i4, out2)) ⦃ r => r.1.val = pos.val + 2 ⦄ := by
    step*
  obtain ⟨⟨p1, out2⟩, hr, hp1⟩ := ok_of_spec hb
  exact ⟨p1, out2, hr, hp1⟩

private theorem prf_total (key : Array U8 32#usize) (msg : Slice U8) (hlen : msg.length < 40) :
    ∃ a, fictionet_core.endpoints.prf
      fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator () key msg = ok a := by
  set mlen : Usize := Slice.len msg
  have hmlen_v : mlen.val = msg.length := by simp [mlen]
  have hmlen_lt : mlen.val < 40 := by omega
  have hl0 : ∀ k (pad : Array U8 48#usize) (o : Usize), 8 - o.val ≤ k →
      ∃ p', fictionet_core.endpoints.prf_loop0 mlen pad o = ok p' := by
    intro k; induction k with
    | zero =>
      intro pad o hk
      unfold fictionet_core.endpoints.prf_loop0; rw [loop]
      unfold fictionet_core.endpoints.prf_loop0.body
      have hnot : ¬ (o < 8#usize) := by intro h; have : o.val < 8 := h; omega
      simp [hnot]
    | succ k ih =>
      intro pad o hk
      unfold fictionet_core.endpoints.prf_loop0; rw [loop]
      unfold fictionet_core.endpoints.prf_loop0.body
      by_cases hlt : o < 8#usize
      · have hlt_v : o.val < 8 := hlt
        have hb : (do
            let i ← lift (UScalar.cast .U64 mlen)
            let i1 ← 8#usize * o
            let i2 ← i >>> i1
            let i3 ← lift (UScalar.cast .U8 i2)
            let a ← Array.update pad o i3
            let octet1 ← o + 1#usize
            (ok (ControlFlow.cont (a, octet1)) :
              Result (ControlFlow ((Array U8 48#usize) × Usize) (Array U8 48#usize))))
            ⦃ r => ∃ p' o', r = ControlFlow.cont (p', o') ∧ o'.val = o.val + 1 ⦄ := by
          step*
        obtain ⟨r, hr, p', o', hr_eq, ho'⟩ := ok_of_spec hb
        simp only [hlt, ↓reduceIte, hr, hr_eq, bind_ok]
        exact ih p' o' (by omega)
      · simp [hlt]
  have hl1 : ∀ k (pad : Array U8 48#usize) (pos : Usize), mlen.val - pos.val ≤ k →
      ∃ p', fictionet_core.endpoints.prf_loop1 msg mlen pad pos = ok p' := by
    intro k; induction k with
    | zero =>
      intro pad pos hk
      unfold fictionet_core.endpoints.prf_loop1; rw [loop]
      unfold fictionet_core.endpoints.prf_loop1.body
      have hnot : ¬ (pos < mlen) := by intro h; have : pos.val < mlen.val := h; omega
      simp [hnot]
    | succ k ih =>
      intro pad pos hk
      unfold fictionet_core.endpoints.prf_loop1; rw [loop]
      unfold fictionet_core.endpoints.prf_loop1.body
      by_cases hlt : pos < mlen
      · have hlt_v : pos.val < mlen.val := hlt
        have hb : (do
            let i ← Slice.index_usize msg pos
            let i1 ← 8#usize + pos
            let a ← Array.update pad i1 i
            let at1 ← pos + 1#usize
            (ok (ControlFlow.cont (a, at1)) :
              Result (ControlFlow ((Array U8 48#usize) × Usize) (Array U8 48#usize))))
            ⦃ r => ∃ p' pos', r = ControlFlow.cont (p', pos') ∧ pos'.val = pos.val + 1 ⦄ := by
          step*
        obtain ⟨r, hr, p', pos', hr_eq, hpos'⟩ := ok_of_spec hb
        simp only [hlt, ↓reduceIte, hr, hr_eq, bind_ok]
        exact ih p' pos' (by omega)
      · simp [hlt]
  have hl20 : ∀ (pad : Array U8 48#usize) (done1 : Usize), done1.val < 6 →
      ∀ k (word : U64) (shift : Usize), 8 - shift.val ≤ k →
        ∃ w', fictionet_core.endpoints.prf_loop2_loop0 pad done1 word shift = ok w' := by
    intro pad done1 hdone k; induction k with
    | zero =>
      intro word shift hk
      unfold fictionet_core.endpoints.prf_loop2_loop0; rw [loop]
      unfold fictionet_core.endpoints.prf_loop2_loop0.body
      have hnot : ¬ (shift < 8#usize) := by intro h; have : shift.val < 8 := h; omega
      simp [hnot]
    | succ k ih =>
      intro word shift hk
      unfold fictionet_core.endpoints.prf_loop2_loop0; rw [loop]
      unfold fictionet_core.endpoints.prf_loop2_loop0.body
      by_cases hlt : shift < 8#usize
      · have hlt_v : shift.val < 8 := hlt
        have hb : (do
            let i ← 8#usize * done1
            let i1 ← i + shift
            let i2 ← Array.index_usize pad i1
            let i3 ← lift (core.convert.num.FromU64U8.from i2)
            let i4 ← 8#usize * shift
            let i5 ← i3 <<< i4
            let word1 ← lift (word ||| i5)
            let shift1 ← shift + 1#usize
            (ok (ControlFlow.cont (word1, shift1)) :
              Result (ControlFlow (U64 × Usize) U64)))
            ⦃ r => ∃ w' s', r = ControlFlow.cont (w', s') ∧ s'.val = shift.val + 1 ⦄ := by
          simp only [lift, bind_ok]
          step*
        obtain ⟨r, hr, w', s', hr_eq, hs'⟩ := ok_of_spec hb
        simp only [hlt, ↓reduceIte, hr, hr_eq, bind_ok]
        exact ih w' s' (by omega)
      · simp [hlt]
  have hl21 : ∀ (blk : Array U8 64#usize) k (st : Array U8 32#usize) (c : Usize), 32 - c.val ≤ k →
      ∃ st', fictionet_core.endpoints.prf_loop2_loop1 st blk c = ok st' := by
    intro blk k; induction k with
    | zero =>
      intro st c hk
      unfold fictionet_core.endpoints.prf_loop2_loop1; rw [loop]
      unfold fictionet_core.endpoints.prf_loop2_loop1.body
      have hnot : ¬ (c < 32#usize) := by intro h; have : c.val < 32 := h; omega
      simp [hnot]
    | succ k ih =>
      intro st c hk
      unfold fictionet_core.endpoints.prf_loop2_loop1; rw [loop]
      unfold fictionet_core.endpoints.prf_loop2_loop1.body
      by_cases hlt : c < 32#usize
      · have hlt_v : c.val < 32 := hlt
        have hb : (do
            let i ← Array.index_usize blk c
            let a ← Array.update st c i
            let copied1 ← c + 1#usize
            (ok (ControlFlow.cont (a, copied1)) :
              Result (ControlFlow ((Array U8 32#usize) × Usize) (Array U8 32#usize))))
            ⦃ r => ∃ s' c', r = ControlFlow.cont (s', c') ∧ c'.val = c.val + 1 ⦄ := by
          step*
        obtain ⟨r, hr, s', c', hr_eq, hc'⟩ := ok_of_spec hb
        simp only [hlt, ↓reduceIte, hr, hr_eq, bind_ok]
        exact ih s' c' (by omega)
      · simp [hlt]
  have hl2 : ∀ (pad : Array U8 48#usize) (words : Usize), words.val ≤ 6 →
      ∀ k (st : Array U8 32#usize) (d : Usize), words.val - d.val ≤ k →
      ∃ st', fictionet_core.endpoints.prf_loop2
        fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator () pad words st d = ok st' := by
    intro pad words hw_le k; induction k with
    | zero =>
      intro st d hk
      unfold fictionet_core.endpoints.prf_loop2; rw [loop]
      unfold fictionet_core.endpoints.prf_loop2.body
      have hnot : ¬ (d < words) := by intro h; have : d.val < words.val := h; omega
      simp [hnot]
    | succ k ih =>
      intro st d hk
      unfold fictionet_core.endpoints.prf_loop2; rw [loop]
      unfold fictionet_core.endpoints.prf_loop2.body
      by_cases hlt : d < words
      · have hlt_v : d.val < words.val := hlt
        obtain ⟨w, hw⟩ := hl20 pad d (by omega) 8 0#u64 0#usize (by decide)
        obtain ⟨blk, hblk, -⟩ := EntropyProofs.chacha20_block_spec st w
        obtain ⟨st1, hst1⟩ := hl21 blk 32 st 0#usize (by decide)
        obtain ⟨d2, hd2, hd2v⟩ := ok_of_spec
          (UScalar.add_spec (x := d) (y := 1#usize) (by scalar_tac))
        simp only [hlt, ↓reduceIte, hw, bind_ok]
        rw [show fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block () st w = ok blk from hblk,
          bind_ok, hst1, bind_ok, hd2, bind_ok]
        simp only [bind_ok]
        have h1 : (1#usize).val = 1 := rfl
        rw [h1] at hd2v
        exact ih st1 d2 (by omega)
      · simp [hlt]
  unfold fictionet_core.endpoints.prf fictionet_core.endpoints.PRF_MESSAGE
  dsimp only
  have hlt40 : mlen < 40#usize := by simpa [UScalar.lt_equiv] using hmlen_lt
  rw [ite_eq_left hlt40, bind_ok]
  obtain ⟨p1, hp1⟩ := hl0 8 (Array.repeat 48#usize 0#u8) 0#usize (by decide)
  rw [hp1, bind_ok]
  obtain ⟨p2, hp2⟩ := hl1 mlen.val p1 0#usize (by omega)
  rw [hp2, bind_ok]
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.add_spec (x := 8#usize) (y := mlen) (by scalar_tac))
  rw [hi1, bind_ok]
  obtain ⟨w, hw, hwv⟩ := ok_of_spec (UScalar.div_ceil.spec i1 8#usize (by decide))
  have hdiv : core.num.Usize.div_ceil i1 8#usize = ok w := by rw [core.num.Usize.div_ceil]; exact hw
  rw [hdiv, bind_ok]
  have h8 : (8#usize).val = 8 := rfl
  rw [h8] at hi1v hwv
  have hw_le6 : w.val ≤ 6 := by
    have : i1.val ≤ 47 := by omega
    rw [hwv, RttProofs.ceilDiv_eq]; omega
  exact hl2 p2 w hw_le6 w.val key 0#usize (by omega)

/-- `fictionet_core.endpoints.isn_hash` over `ChaCha20` is total for every IPv4 or IPv6
4-tuple (matching the same-version endpoints produced by `addresses_of`). -/
theorem isn_hash_total (key : Array U8 32#usize)
    (l r : fictionet_core.addresses.Address) (lp rp : U16) :
    ∃ v : U32, fictionet_core.endpoints.isn_hash
      fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator ()
      key l lp r rp = ok v := by
  unfold fictionet_core.endpoints.isn_hash
  dsimp only
  have hput : ∀ (out : Array U8 40#usize) (pos : Usize) (a : fictionet_core.addresses.Address),
      pos.val + 17 ≤ 40 →
      ∃ pos' out', fictionet_core.endpoints.put_address out pos a = ok (pos', out') ∧
        pos'.val ≤ pos.val + 17 := by
    intro out pos a hpos
    cases a with
    | V4 b =>
      obtain ⟨p', o', hp', hpv⟩ := put_address_v4_total out pos b (by omega)
      exact ⟨p', o', hp', by omega⟩
    | V6 b =>
      obtain ⟨p', o', hp', hpv⟩ := put_address_v6_total out pos b (by omega)
      exact ⟨p', o', hp', by omega⟩
  have h0 : (0#usize).val = 0 := rfl
  obtain ⟨p1, m1, hm1, hp1⟩ := hput (Array.repeat 40#usize 0#u8) 0#usize l (by rw [h0]; omega)
  rw [h0] at hp1
  rw [hm1, bind_ok, uncurry_apply_pair]
  obtain ⟨p2, m2, hm2, hp2⟩ := put_port_total m1 p1 lp (by omega)
  rw [hm2, bind_ok, uncurry_apply_pair]
  obtain ⟨p3, m3, hm3, hp3⟩ := hput m2 p2 r (by omega)
  rw [hm3, bind_ok, uncurry_apply_pair]
  obtain ⟨p4, m4, hm4, hp4⟩ := put_port_total m3 p3 rp (by omega)
  rw [hm4, bind_ok, uncurry_apply_pair]
  have hp4_lt : p4.val < 40 := by omega
  have hs_spec : core.array.Array.index
      (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8))
      m4 { «end» := p4 } ⦃ s => s.length = p4.val ⦄ := by
    step*
  obtain ⟨s, hs, hslen⟩ := ok_of_spec hs_spec
  rw [hs, bind_ok]
  obtain ⟨a, ha⟩ := prf_total key s (by omega)
  rw [ha, bind_ok]
  have hfw : fictionet_core.endpoints.first_word a ⦃ _ => True ⦄ := by
    unfold fictionet_core.endpoints.first_word
    simp only [lift, bind_ok]
    step*
  obtain ⟨off, hoff, -⟩ := ok_of_spec hfw
  rw [hoff]
  exact ⟨off, rfl⟩

/-! ## 2. `addresses_of`, `isn`, `ts_offset`, and `seat_syn_iss` -/

theorem addresses_of_spec (net : fictionet_proto_tcp.segment.Network) :
    let netSpec : Network := match net with
      | .V4 s d => .ipv4 s.bv d.bv
      | .V6 s d => .ipv6 s.bv d.bv
    let pairAddr := match netSpec with
      | .ipv4 l r => (tcpCoreAddrOf (.v4 l), tcpCoreAddrOf (.v4 r))
      | .ipv6 l r => (tcpCoreAddrOf (.v6 l), tcpCoreAddrOf (.v6 r))
    addresses_of net = ok pairAddr := by
  cases net with
  | V4 s d =>
    unfold addresses_of fictionet_core.addresses.Address.v4 tcpCoreAddrOf
    simp [lift]
  | V6 s d =>
    unfold addresses_of fictionet_core.addresses.Address.v6 tcpCoreAddrOf
    simp [lift]

theorem isn_spec (key : Array U8 32#usize) (ends : conn.Ends) (now : U64) :
    let netSpec : Network := match ends.network with
      | .V4 s d => .ipv4 s.bv d.bv
      | .V6 s d => .ipv6 s.bv d.bv
    ∃ v : U32, isn key ends now = ok v ∧
      v.val = (tcpIsnOffset key netSpec (UInt16.ofNat ends.local_port.val)
                (UInt16.ofNat ends.remote_port.val) + 250 * now.val) % 2 ^ 32 := by
  rcases ends with ⟨net, lp, rp⟩
  dsimp only
  set netSpec : Network := match net with
    | .V4 s d => .ipv4 s.bv d.bv
    | .V6 s d => .ipv6 s.bv d.bv
  set laddr := (match netSpec with
    | .ipv4 l _ => tcpCoreAddrOf (.v4 l)
    | .ipv6 l _ => tcpCoreAddrOf (.v6 l))
  set raddr := (match netSpec with
    | .ipv4 _ r => tcpCoreAddrOf (.v4 r)
    | .ipv6 _ r => tcpCoreAddrOf (.v6 r))
  have haddr : addresses_of net = ok (laddr, raddr) := by
    have ha := addresses_of_spec net
    cases net <;> simpa [netSpec, laddr, raddr] using ha
  obtain ⟨off, hoff⟩ := isn_hash_total key laddr raddr lp rp
  have hoff_eq : tcpIsnOffset key netSpec (UInt16.ofNat lp.val)
      (UInt16.ofNat rp.val) = off.val := by
    have hlp : (UScalar.mk (UInt16.ofNat lp.val).toBitVec : U16) = lp := by
      apply UScalar.eq_of_val_eq
      change (UInt16.ofNat lp.val).toNat = lp.val
      have hlt : lp.val < 2 ^ 16 := lp.hBounds
      simp [UInt16.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    have hrp : (UScalar.mk (UInt16.ofNat rp.val).toBitVec : U16) = rp := by
      apply UScalar.eq_of_val_eq
      change (UInt16.ofNat rp.val).toNat = rp.val
      have hlt : rp.val < 2 ^ 16 := rp.hBounds
      simp [UInt16.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    unfold tcpIsnOffset
    cases net with
    | V4 s d =>
      dsimp only [netSpec, laddr, raddr] at hoff ⊢
      rw [hlp, hrp]
      have hex : ∃ v, fictionet_core.endpoints.isn_hash
          fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator
          () key (tcpCoreAddrOf (.v4 s.bv)) lp (tcpCoreAddrOf (.v4 d.bv)) rp = ok v := ⟨off, hoff⟩
      rw [dite_eq_left hex]
      exact congrArg UScalar.val (ok_inj ((Classical.choose_spec hex).symm.trans hoff))
    | V6 s d =>
      dsimp only [netSpec, laddr, raddr] at hoff ⊢
      rw [hlp, hrp]
      have hex : ∃ v, fictionet_core.endpoints.isn_hash
          fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator
          () key (tcpCoreAddrOf (.v6 s.bv)) lp (tcpCoreAddrOf (.v6 d.bv)) rp = ok v := ⟨off, hoff⟩
      rw [dite_eq_left hex]
      exact congrArg UScalar.val (ok_inj ((Classical.choose_spec hex).symm.trans hoff))
  obtain ⟨v, hv, hvv⟩ := TcpLayerIsn.isn_val key ⟨net, lp, rp⟩ now laddr raddr off haddr hoff
  exact ⟨v, hv, by rwa [hoff_eq]⟩

theorem ts_offset_spec (key : Array U8 32#usize) (ends : conn.Ends) :
    let netSpec : Network := match ends.network with
      | .V4 s d => .ipv4 s.bv d.bv
      | .V6 s d => .ipv6 s.bv d.bv
    ∃ v : U32, ts_offset key ends = ok v ∧
      v.val = tcpTsOffset key netSpec (UInt16.ofNat ends.local_port.val)
                (UInt16.ofNat ends.remote_port.val) := by
  rcases ends with ⟨net, lp, rp⟩
  dsimp only
  unfold ts_offset
  have hkey_len : key.length = 32 := key.property
  have h0_lt : (0#usize).val < key.length := by rw [hkey_len]; decide
  obtain ⟨b0, hb0, -⟩ := ok_of_spec (Array.index_usize_spec key 0#usize h0_lt)
  obtain ⟨k1, hk1, -⟩ := ok_of_spec (Array.update_spec key 0#usize (b0 ^^^ 84#u8) h0_lt)
  have hk1_len : k1.length = 32 := k1.property
  have h1_lt : (1#usize).val < k1.length := by rw [hk1_len]; decide
  obtain ⟨b1, hb1, -⟩ := ok_of_spec (Array.index_usize_spec k1 1#usize h1_lt)
  obtain ⟨k2, hk2, -⟩ := ok_of_spec (Array.update_spec k1 1#usize (b1 ^^^ 83#u8) h1_lt)
  have hk2_eq : tcpTsKey key = k2 := by
    unfold tcpTsKey
    have h0 : ∃ b, key.index_usize 0#usize = ok b := ⟨b0, hb0⟩
    rw [dite_eq_left h0]
    have hb0' : Classical.choose h0 = b0 := ok_inj ((Classical.choose_spec h0).symm.trans hb0)
    rw [hb0']
    have h1 : ∃ k, key.update 0#usize (b0 ^^^ 84#u8) = ok k := ⟨k1, hk1⟩
    rw [dite_eq_left h1]
    have hk1' : Classical.choose h1 = k1 := ok_inj ((Classical.choose_spec h1).symm.trans hk1)
    rw [hk1']
    have h2 : ∃ b, k1.index_usize 1#usize = ok b := ⟨b1, hb1⟩
    rw [dite_eq_left h2]
    have hb1' : Classical.choose h2 = b1 := ok_inj ((Classical.choose_spec h2).symm.trans hb1)
    rw [hb1']
    have h3 : ∃ k, k1.update 1#usize (b1 ^^^ 83#u8) = ok k := ⟨k2, hk2⟩
    rw [dite_eq_left h3]
    exact ok_inj ((Classical.choose_spec h3).symm.trans hk2)
  rw [hb0, bind_ok]
  simp only [lift, bind_ok]
  rw [hk1, bind_ok, hb1, bind_ok]
  rw [hk2, bind_ok]
  set netSpec : Network := match net with
    | .V4 s d => .ipv4 s.bv d.bv
    | .V6 s d => .ipv6 s.bv d.bv
  set laddr := (match netSpec with
    | .ipv4 l _ => tcpCoreAddrOf (.v4 l)
    | .ipv6 l _ => tcpCoreAddrOf (.v6 l))
  set raddr := (match netSpec with
    | .ipv4 _ r => tcpCoreAddrOf (.v4 r)
    | .ipv6 _ r => tcpCoreAddrOf (.v6 r))
  have haddr : addresses_of net = ok (laddr, raddr) := by
    have ha := addresses_of_spec net
    cases net <;> simpa [netSpec, laddr, raddr] using ha
  rw [haddr, bind_ok, uncurry_apply_pair]
  obtain ⟨v, hv⟩ := isn_hash_total k2 laddr raddr lp rp
  refine ⟨v, hv, ?_⟩
  unfold tcpTsOffset tcpIsnOffset
  rw [hk2_eq]
  have hlp : (UScalar.mk (UInt16.ofNat lp.val).toBitVec : U16) = lp := by
    apply UScalar.eq_of_val_eq
    change (UInt16.ofNat lp.val).toNat = lp.val
    have hlt : lp.val < 2 ^ 16 := lp.hBounds
    simp [UInt16.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hrp : (UScalar.mk (UInt16.ofNat rp.val).toBitVec : U16) = rp := by
    apply UScalar.eq_of_val_eq
    change (UInt16.ofNat rp.val).toNat = rp.val
    have hlt : rp.val < 2 ^ 16 := rp.hBounds
    simp [UInt16.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  cases net with
  | V4 s d =>
    dsimp only [netSpec, laddr, raddr] at hv ⊢
    rw [hlp, hrp]
    have hex : ∃ w, fictionet_core.endpoints.isn_hash
        fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator
        () k2 (tcpCoreAddrOf (.v4 s.bv)) lp (tcpCoreAddrOf (.v4 d.bv)) rp = ok w := ⟨v, hv⟩
    rw [dite_eq_left hex]
    exact (congrArg UScalar.val (ok_inj ((Classical.choose_spec hex).symm.trans hv))).symm
  | V6 s d =>
    dsimp only [netSpec, laddr, raddr] at hv ⊢
    rw [hlp, hrp]
    have hex : ∃ w, fictionet_core.endpoints.isn_hash
        fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator
        () k2 (tcpCoreAddrOf (.v6 s.bv)) lp (tcpCoreAddrOf (.v6 d.bv)) rp = ok w := ⟨v, hv⟩
    rw [dite_eq_left hex]
    exact (congrArg UScalar.val (ok_inj ((Classical.choose_spec hex).symm.trans hv))).symm

open Classical in
theorem syn_unsent_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) :
    user.Conn.syn_unsent bR bM eR eM row =
      ok (decide (row.isn = conn.Isn.Due ∧
        (row.state = conn.State.SynSent ∨ row.state = conn.State.SynReceived) ∧
        row.send.max = row.send.iss)) := by
  unfold user.Conn.syn_unsent
  cases hi : row.isn with
  | Seated => simp [hi]
  | Due =>
    simp only [bind_ok, ↓reduceIte]
    cases hs : row.state <;> simp [hi, hs]

theorem seat_iss_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (iss : U32) :
    ∃ start : U64,
      start.val = seq.CYCLE.val + iss.val ∧
      seq.CYCLE.val ≤ start.val ∧ start.val < seq.LIMIT.val - 1 ∧
      ∃ row',
        user.Conn.seat_iss bR bM eR eM row iss = ok row' ∧
        row' = { row with
          send := { row.send with
            iss := start, una := start, next := start, max := start, wl2 := start },
          isn := conn.Isn.Seated,
          send_cold :=
            if row.send_cold.urgent_active then
              { row.send_cold with
                urgent := core.num.U64.saturating_add
                  (core.num.U64.saturating_add start 1#u64)
                  (core.num.U64.saturating_sub row.send_cold.urgent
                    (core.num.U64.saturating_add row.send.iss 1#u64)) }
            else row.send_cold } := by
  unfold user.Conn.seat_iss
  simp only [lift, bind_ok]
  have hfrom : (core.convert.num.FromU64U32.from iss).val = iss.val := rfl
  have hcy_v : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
  have hlim_v : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  have hb : iss.val < 2 ^ 32 := iss.hBounds
  have hlt : seq.CYCLE.val + (core.convert.num.FromU64U32.from iss).val ≤ UScalar.max UScalarTy.U64 := by
    rw [hfrom, hcy_v]; simp only [UScalar.max, UScalarTy.numBits]; omega
  obtain ⟨start, hstart, hstartv⟩ := ok_of_spec (UScalar.add_spec (x := seq.CYCLE) (y := core.convert.num.FromU64U32.from iss) hlt)
  rw [hstart, bind_ok]
  have hsv : start.val = seq.CYCLE.val + iss.val := by rw [hstartv, hfrom]
  have hlim : start.val < seq.LIMIT.val - 1 := by omega
  refine ⟨start, hsv, by omega, hlim, ?_⟩
  cases hua : row.send_cold.urgent_active with
  | true =>
    simp only [↓reduceIte, lift, seq.sub0, bind_ok]
    exact ⟨_, rfl, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl, rfl⟩

theorem seat_syn_iss_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (key : Array U8 32#usize) (now : U64) :
    let netSpec : Network := match row.ends.network with
      | .V4 s d => .ipv4 s.bv d.bv
      | .V6 s d => .ipv6 s.bv d.bv
    ∃ (iss1 tsOff : U32) (start : U64) (row' : conn.Conn B E),
      seat_syn_iss bR bM eR eM row key now = ok row' ∧
      start.val = seq.CYCLE.val + iss1.val ∧
      seq.CYCLE.val ≤ start.val ∧ start.val < seq.LIMIT.val - 1 ∧
      tsOff.val = tcpTsOffset key netSpec (UInt16.ofNat row.ends.local_port.val)
                    (UInt16.ofNat row.ends.remote_port.val) ∧
      (row.reopen.from_tw = false →
        UInt32.ofNat start.val =
          UInt32.ofNat (250 * now.val +
            tcpIsnOffset key netSpec (UInt16.ofNat row.ends.local_port.val)
              (UInt16.ofNat row.ends.remote_port.val))) ∧
      (row.reopen.from_tw = true →
        lt32 (UInt32.ofNat ((row.reopen.prev_max.val - 1) % 4294967296))
          (UInt32.ofNat start.val) = true) ∧
      row' = { row with
        send := { row.send with
          iss := start, una := start, next := start, max := start, wl2 := start },
        isn := conn.Isn.Seated,
        send_cold :=
          { (if row.send_cold.urgent_active then
              { row.send_cold with
                urgent := core.num.U64.saturating_add
                  (core.num.U64.saturating_add start 1#u64)
                  (core.num.U64.saturating_sub row.send_cold.urgent
                    (core.num.U64.saturating_add row.send.iss 1#u64)) }
            else row.send_cold) with ts_offset := tsOff } } := by
  dsimp only
  unfold seat_syn_iss
  obtain ⟨iss, hiss, hissv⟩ := isn_spec key row.ends now
  rw [hiss, bind_ok]
  have hiss1_step : ∃ iss1 : U32,
      (if row.reopen.from_tw = true then do
          let i ← seq.sub0 row.reopen.prev_max 1#u64
          let prev_last ← seq.wire i
          let b ← seq.lt32 prev_last iss
          if b = true then ok iss
          else do
            let i1 ← seq.wire row.reopen.prev_max
            ok (core.num.U32.wrapping_add i1 1#u32)
       else ok iss) = ok iss1 ∧
      (row.reopen.from_tw = false → iss1 = iss) ∧
      (row.reopen.from_tw = true →
        lt32 (UInt32.ofNat ((row.reopen.prev_max.val - 1) % 4294967296))
          (UInt32.ofNat iss1.val) = true) := by
    cases hftw : row.reopen.from_tw with
    | false =>
      exact ⟨iss, by simp, fun _ => rfl, fun h => by cases h⟩
    | true =>
      simp only [↓reduceIte]
      obtain ⟨pm1, hpm1, hpm1v⟩ := seq_sub0_spec row.reopen.prev_max 1#u64
      rw [hpm1, bind_ok]
      have hwire : ∀ x : U64, seq.wire x = ok (UScalar.cast .U32 x) := fun x => by
        unfold seq.wire
        simp only [lift, bind_ok]
        congr 1
        apply UScalar.eq_of_val_eq
        rw [UScalar.cast_val_eq, UScalar.cast_val_eq]
        have hand : (x &&& 4294967295#u64).val = x.val &&& (4294967295#u64).val := rfl
        have hm : (4294967295#u64).val = 2 ^ 32 - 1 := by decide
        simp only [UScalarTy.numBits]
        rw [hand, hm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
      rw [hwire pm1, bind_ok]
      set prev_last : U32 := UScalar.cast .U32 pm1
      have hpl_v : prev_last.val = (row.reopen.prev_max.val - 1) % 4294967296 := by
        dsimp only [prev_last]
        rw [UScalar.cast_val_eq, hpm1v]
        rfl
      have hlt32 : ∀ a b : U32, seq.lt32 a b = ok (lt32 (UInt32.ofNat a.val) (UInt32.ofNat b.val)) := by
        intro s t
        unfold seq.lt32
        simp only [lift, bind_ok]
        congr 1
        rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
        have hs := s.hBounds
        have ht := t.hBounds
        have hsv : (UInt32.ofNat s.val).toNat = s.val := UInt32.toNat_ofNat_of_lt' (by simpa using hs)
        have htv : (UInt32.ofNat t.val).toNat = t.val := UInt32.toNat_ofNat_of_lt' (by simpa using ht)
        have hd := UInt32.toNat_sub (UInt32.ofNat t.val) (UInt32.ofNat s.val)
        rw [hsv, htv] at hd
        have hdv : (core.num.U32.wrapping_sub t s).val = (2 ^ 32 - s.val + t.val) % 2 ^ 32 := by
          change (t.bv - s.bv).toNat = _
          rw [BitVec.toNat_sub]
          rfl
        simp only [TcpProtoSpec.Before.lt32, hd, ← hdv]
        have h1 : (core.num.U32.wrapping_sub t s > 0#u32) ↔
            0 < (core.num.U32.wrapping_sub t s).val := by
          constructor <;> intro h <;> scalar_tac
        have h2 : (core.num.U32.wrapping_sub t s < 2147483648#u32) ↔
            (core.num.U32.wrapping_sub t s).val < 2 ^ 31 := by
          constructor <;> intro h <;> scalar_tac
        by_cases hc1 : 0 < (core.num.U32.wrapping_sub t s).val <;>
          by_cases hc2 : (core.num.U32.wrapping_sub t s).val < 2 ^ 31 <;>
          simp [h1, h2, hc1, hc2]
      rw [hlt32 prev_last iss, bind_ok]
      cases hlt : lt32 (UInt32.ofNat prev_last.val) (UInt32.ofNat iss.val) with
      | true =>
        simp only [↓reduceIte]
        exact ⟨iss, rfl, (fun h => by cases h), (fun _ => by rwa [← hpl_v])⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hwire, bind_ok]
        set next_iss : U32 := core.num.U32.wrapping_add (UScalar.cast .U32 row.reopen.prev_max) 1#u32
        refine ⟨next_iss, rfl, (fun h => by cases h), (fun _ => ?_)⟩
        have hpm_v : (UScalar.cast .U32 row.reopen.prev_max).val = row.reopen.prev_max.val % 4294967296 := by
          rw [UScalar.cast_val_eq]; rfl
        have hni_v : next_iss.val = (row.reopen.prev_max.val + 1) % 4294967296 := by
          change ((UScalar.cast .U32 row.reopen.prev_max).bv + (1#u32).bv).toNat = _
          rw [BitVec.toNat_add]
          change ((UScalar.cast .U32 row.reopen.prev_max).val + 1) % 2 ^ 32 = _
          rw [hpm_v]
          have : 2 ^ 32 = 4294967296 := by decide
          rw [this, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
        unfold TcpProtoSpec.Before.lt32
        rw [UInt32.toNat_sub]
        simp only [UInt32.toNat_ofNat', UInt32.size, hni_v]
        have hpow : (2 : Nat) ^ 32 = 4294967296 := by decide
        have hhalf : (2 : Nat) ^ 31 = 2147483648 := by decide
        rw [hpow, hhalf]
        by_cases hpos : 0 < row.reopen.prev_max.val
        · have hdiff2 : (4294967296 - (row.reopen.prev_max.val - 1) % 4294967296 % 4294967296 +
              (row.reopen.prev_max.val + 1) % 4294967296 % 4294967296) % 4294967296 = 2 := by omega
          rw [hdiff2]; decide
        · have hzero : row.reopen.prev_max.val = 0 := by omega
          simp [hzero]
  obtain ⟨iss1, hiss1_eq, hiss1_f, hiss1_t⟩ := hiss1_step
  rw [hiss1_eq, bind_ok]
  obtain ⟨start, hstartv, hcy, hlim, row1, hseat, hrow1_eq⟩ := seat_iss_spec bR bM eR eM row iss1
  rw [hseat, bind_ok]
  have hends1 : row1.ends = row.ends := by rw [hrow1_eq]
  obtain ⟨tsOff, hts, htsv⟩ := ts_offset_spec key row.ends
  rw [hends1, hts, bind_ok]
  have hcy_v : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
  have hu32_start : UInt32.ofNat start.val = UInt32.ofNat iss1.val := by
    apply UInt32.ext
    simp only [UInt32.toNat_ofNat', UInt32.size, hstartv, hcy_v]
    omega
  refine ⟨iss1, tsOff, start, _, rfl, hstartv, hcy, hlim, htsv, ?_, ?_, ?_⟩
  · intro hftw
    rw [hu32_start, hiss1_f hftw]
    apply UInt32.ext
    simp only [UInt32.toNat_ofNat', UInt32.size, hissv]
    omega
  · intro hftw
    rw [hu32_start]
    exact hiss1_t hftw
  · rw [hrow1_eq]

/-! ## 3. `output.Conn.arm_persist` and `output.Conn.hold` -/

/-- A zero window waits for the RTO. A positive window also has a bounded
sender silly window avoidance override. -/
def persistDelay {B E : Type} (row : conn.Conn B E) : Nat :=
  min row.rtt.rto.val
    (if row.send.window = 0#u64 then seq.FAR.val else output.SWS_OVERRIDE_MS.val)

theorem persist_ms_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) :
    ∃ delay, output.Conn.persist_ms bR bM eR eM row = ok delay ∧ delay.val = persistDelay row := by
  obtain ⟨rto, read, value⟩ := conn_rto_ms_spec bR bM eR eM row
  have ceiling : output.SWS_OVERRIDE_MS.val ≤ seq.FAR.val := u64_val_le_far _
  unfold output.Conn.persist_ms
  rw [read, bind_ok]
  by_cases zero : row.send.window = 0#u64
  · exact ⟨rto, by simp [zero], by simpa only [persistDelay, zero, ↓reduceIte] using value⟩
  · by_cases override : rto > output.SWS_OVERRIDE_MS
    · have higher : output.SWS_OVERRIDE_MS.val < rto.val := override
      refine ⟨output.SWS_OVERRIDE_MS, by simp [zero, override], ?_⟩
      simp only [persistDelay, zero, ↓reduceIte]
      omega
    · have lower : rto.val ≤ output.SWS_OVERRIDE_MS.val := Nat.le_of_not_gt override
      refine ⟨rto, by simp [zero, override], ?_⟩
      simp only [persistDelay, zero, ↓reduceIte]
      omega

#print axioms persist_ms_spec

theorem arm_persist_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64) :
    ∃ p' : U64,
      output.Conn.arm_persist bR bM eR eM row now =
        ok { row with timers := { row.timers with persist := p' } } ∧
      (row.send.next ≠ row.send.una ∨
        row.send.buffer.len.val - (row.send.next.val - row.send.una.val) = 0 →
        p' = seq.FAR) ∧
      (row.send.next = row.send.una ∧
        0 < row.send.buffer.len.val - (row.send.next.val - row.send.una.val) →
        (row.timers.persist = seq.FAR ∨ row.timers.persist.val ≤ now.val →
          p'.val = min (now.val + persistDelay row) seq.FAR.val) ∧
        (row.timers.persist ≠ seq.FAR ∧ now.val < row.timers.persist.val → p' = row.timers.persist)) := by
  unfold output.Conn.arm_persist
  by_cases hne : row.send.next ≠ row.send.una
  · have hb : (row.send.next != row.send.una) = true := by simp [hne]
    exact ⟨seq.FAR, by simp [hb], fun _ => rfl, fun h => absurd h.1 hne⟩
  · have heq : row.send.next = row.send.una := Classical.not_not.mp hne
    have hb : (row.send.next != row.send.una) = false := by simp [heq]
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨u, hu, huv⟩ := conn_unsent_spec bR bM eR eM row
    rw [hu, bind_ok]
    by_cases hu0 : row.send.buffer.len.val - (row.send.next.val - row.send.una.val) = 0
    · have hu_eq : u = 0#u64 := UScalar.eq_of_val_eq (by simpa [huv] using hu0)
      exact ⟨seq.FAR, by simp [hu_eq], fun _ => rfl, fun h => by omega⟩
    · have hu_ne : u ≠ 0#u64 := fun h => hu0 (by rw [← huv, h]; rfl)
      simp only [hu_ne, ↓reduceIte]
      rw [seq_reached_eq, bind_ok]
      by_cases hpf : row.timers.persist = seq.FAR ∨ row.timers.persist.val ≤ now.val
      · have hcond_b : (decide (row.timers.persist = seq.FAR) ||
            decide (row.timers.persist.val ≤ now.val ∧ row.timers.persist.val < seq.FAR.val)) = true := by
          rcases hpf with hfar | hle
          · simp [hfar]
          · by_cases hf : row.timers.persist = seq.FAR
            · simp [hf]
            · have hlt_f : row.timers.persist.val < seq.FAR.val := by
                have hb := u64_val_le_far row.timers.persist
                have hne_v : row.timers.persist.val ≠ seq.FAR.val := fun hv => hf (UScalar.eq_of_val_eq hv)
                omega
              simp [hle, hlt_f]
        rw [ite_eq_left hcond_b]
        obtain ⟨r, hr, hrv⟩ := persist_ms_spec bR bM eR eM row
        rw [hr, bind_ok]
        simp only [lift, bind_ok]
        exact ⟨core.num.U64.saturating_add now r, rfl,
          fun h => by rcases h with h1 | h2; exact absurd heq h1; exact absurd h2 hu0,
          fun _ => ⟨fun _ => by rw [u64_sat_add_val, hrv], fun ⟨hnf, hlt⟩ => by
            rcases hpf with hfar | hle
            · exact absurd hfar hnf
            · omega⟩⟩
      · push Not at hpf
        have hcond_f : ¬ ((decide (row.timers.persist = seq.FAR) ||
            decide (row.timers.persist.val ≤ now.val ∧ row.timers.persist.val < seq.FAR.val)) = true) := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]
          rintro (h1 | ⟨h2, _⟩)
          · exact hpf.1 h1
          · omega
        rw [ite_eq_right hcond_f]
        exact ⟨row.timers.persist, rfl,
          fun h => by rcases h with h1 | h2; exact absurd heq h1; exact absurd h2 hu0,
          fun _ => ⟨fun h => by rcases h with h1 | h2; exact absurd h1 hpf.1; omega, fun _ => rfl⟩⟩


theorem hold_spec_with_timestamp_wake {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64)
    (hprev_pers : row.timers.persist ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ now.val ∧ min (t_arm + 1) seq.FAR.val ≤ row.timers.persist.val)
    (hrto_lo : 1 ≤ row.rtt.rto.val) :
    ∃ p' w' : U64,
      output.Conn.hold bR bM eR eM row now =
        ok { row with timers := { row.timers with persist := p', wake := w' } } ∧
      w'.val = min row.timers.retransmit.val
        (min row.timers.ack.val (min row.timers.time_wait.val (min p'.val row.timers.idle.val))) ∧
      (p' ≠ seq.FAR → ∃ t_arm, t_arm ≤ now.val ∧ min (t_arm + 1) seq.FAR.val ≤ p'.val) ∧
      (row.send.next = row.send.una ∧
        0 < row.send.buffer.len.val - (row.send.next.val - row.send.una.val) →
        p' ≠ seq.FAR ∨ seq.FAR.val ≤ now.val + max 1000 row.rtt.rto.val) ∧
      (p' ≠ seq.FAR → row.send.next ≠ row.send.una →
        row.agreed.stamps = .On ∧ p' = core.num.U64.saturating_add now 1#u64 ∧
        ∃ room, output.Conn.ts_byte_room bR bM eR eM row = ok room ∧
          (room = 0#u64 ∨ room < row.agreed.send_mss)) := by
  unfold output.Conn.hold
  obtain ⟨p1, hp1, hp1_off, hp1_on⟩ := arm_persist_spec bR bM eR eM row now
  rw [hp1, bind_ok]
  have delayPositive : 1 ≤ persistDelay row := by
    unfold persistDelay
    apply Nat.le_min.mpr
    refine ⟨hrto_lo, ?_⟩
    split
    · rw [seq_FAR_nat]; decide
    · unfold output.SWS_OVERRIDE_MS; decide
  have delayBound : persistDelay row ≤ max 1000 row.rtt.rto.val := by
    unfold persistDelay
    exact (Nat.min_le_left _ _).trans (Nat.le_max_right _ _)
  set row1 : conn.Conn B E := { row with timers := { row.timers with persist := p1 } }
  set stOn : Bool := match row.agreed.stamps with | .On => true | .Off => false
  have hrow1_st : { row1 with agreed := { row1.agreed with stamps := row.agreed.stamps } } = row1 := rfl
  obtain ⟨room, hroom⟩ := TcpLayerTopTimersPlan.ts_byte_room_total bR bM eR eM row1
  set next_ms : U64 := core.num.U64.saturating_add now 1#u64
  have hnm_v : next_ms.val = min (now.val + 1) seq.FAR.val := by
    simpa [next_ms] using u64_sat_add_val now 1#u64
  have hp1_floor : p1 ≠ seq.FAR → ∃ t_arm, t_arm ≤ now.val ∧ min (t_arm + 1) seq.FAR.val ≤ p1.val := by
    intro hne
    by_cases hcond : row.send.next = row.send.una ∧
        0 < row.send.buffer.len.val - (row.send.next.val - row.send.una.val)
    · by_cases hpf : row.timers.persist = seq.FAR ∨ row.timers.persist.val ≤ now.val
      · have hv := (hp1_on hcond).1 hpf
        refine ⟨now.val, le_refl _, ?_⟩
        have hfar_pos : 1 ≤ seq.FAR.val := by rw [seq_FAR_nat]; decide
        omega
      · push Not at hpf
        rw [(hp1_on hcond).2 ⟨hpf.1, hpf.2⟩]; exact hprev_pers hpf.1
    · have hdisj : row.send.next ≠ row.send.una ∨
          row.send.buffer.len.val - (row.send.next.val - row.send.una.val) = 0 := by
        by_cases h1 : row.send.next = row.send.una
        · right; by_contra h2; exact hcond ⟨h1, by omega⟩
        · exact Or.inl h1
      exact absurd (hp1_off hdisj) hne
  set p2 : U64 := if (stOn && (decide (room = 0#u64) || decide (room < row1.agreed.send_mss))) = true
    then (if next_ms < p1 then next_ms else p1) else p1
  obtain ⟨w', hw', hw'v⟩ := timers_settle_spec { row.timers with persist := p2 }
  refine ⟨p2, w', ?_, hw'v, ?_, ?_, ?_⟩
  · refine Eq.trans (by
      have hm : ∀ {γ} (m : Result (conn.Stamps × Bool)) (f : conn.Stamps × Bool → Result γ),
          m = ok (row.agreed.stamps, stOn) → (do let x ← m; f x) = f (row.agreed.stamps, stOn) :=
        fun _ _ h => by rw [h, bind_ok]
      exact hm _ _ (by dsimp only [stOn, row1]; cases row.agreed.stamps <;> rfl)) ?_
    simp only [uncurry_apply_pair, hrow1_st, hroom, bind_ok]
    have ht_eq :
        (if (stOn && (decide (room = 0#u64) || decide (room < row1.agreed.send_mss))) = true
         then do
           let nm ← lift (core.num.U64.saturating_add now 1#u64)
           let i1 ← if nm < row1.timers.persist then ok nm else ok row1.timers.persist
           ok { row1.timers with persist := i1 }
         else ok row1.timers) = ok { row.timers with persist := p2 } := by
      by_cases hts : (stOn && (decide (room = 0#u64) || decide (room < row1.agreed.send_mss))) = true
      · rw [ite_eq_left hts]
        simp only [lift, bind_ok]
        by_cases hlt : next_ms < p1
        · have hp2_v : p2 = next_ms := by dsimp only [p2]; rw [ite_eq_left hts, ite_eq_left hlt]
          rw [hp2_v, ite_eq_left hlt, bind_ok]
        · have hp2_v : p2 = p1 := by dsimp only [p2]; rw [ite_eq_left hts, ite_eq_right hlt]
          rw [hp2_v, ite_eq_right hlt, bind_ok]
      · rw [ite_eq_right hts]
        have hp2_v : p2 = p1 := by dsimp only [p2]; rw [ite_eq_right hts]
        rw [hp2_v]
    rw [ht_eq, bind_ok, hw', bind_ok]
  · intro hne
    by_cases hts : (stOn && (decide (room = 0#u64) || decide (room < row1.agreed.send_mss))) = true
    · by_cases hlt : next_ms < p1
      · have hp2_v : p2 = next_ms := by dsimp only [p2]; rw [ite_eq_left hts, ite_eq_left hlt]
        rw [hp2_v]; exact ⟨now.val, le_refl _, by rw [hnm_v]⟩
      · have hp2_v : p2 = p1 := by dsimp only [p2]; rw [ite_eq_left hts, ite_eq_right hlt]
        rw [hp2_v] at hne ⊢; exact hp1_floor hne
    · have hp2_v : p2 = p1 := by dsimp only [p2]; rw [ite_eq_right hts]
      rw [hp2_v] at hne ⊢; exact hp1_floor hne
  · intro hcond
    by_cases hts : (stOn && (decide (room = 0#u64) || decide (room < row1.agreed.send_mss))) = true
    · by_cases hlt : next_ms < p1
      · have hp2_v : p2 = next_ms := by dsimp only [p2]; rw [ite_eq_left hts, ite_eq_left hlt]
        have hltv : next_ms.val < p1.val := by simpa [UScalar.lt_equiv] using hlt
        left; rw [hp2_v]; intro hf; rw [hf] at hltv
        have := u64_val_le_far p1; omega
      · have hp2_v : p2 = p1 := by dsimp only [p2]; rw [ite_eq_left hts, ite_eq_right hlt]
        rw [hp2_v]
        by_cases hpf : row.timers.persist = seq.FAR ∨ row.timers.persist.val ≤ now.val
        · have hv := (hp1_on hcond).1 hpf
          by_cases hsat : seq.FAR.val ≤ now.val + max 1000 row.rtt.rto.val
          · exact Or.inr hsat
          · left; intro hf; rw [hf] at hv; omega
        · push Not at hpf
          left; rw [(hp1_on hcond).2 ⟨hpf.1, hpf.2⟩]; exact hpf.1
    · have hp2_v : p2 = p1 := by dsimp only [p2]; rw [ite_eq_right hts]
      rw [hp2_v]
      by_cases hpf : row.timers.persist = seq.FAR ∨ row.timers.persist.val ≤ now.val
      · have hv := (hp1_on hcond).1 hpf
        by_cases hsat : seq.FAR.val ≤ now.val + max 1000 row.rtt.rto.val
        · exact Or.inr hsat
        · left; intro hf; rw [hf] at hv; omega
      · push Not at hpf
        left; rw [(hp1_on hcond).2 ⟨hpf.1, hpf.2⟩]; exact hpf.1
  · intro finite ahead
    have noPersist : p1 = seq.FAR := hp1_off (Or.inl ahead)
    by_cases capped : (stOn && (decide (room = 0#u64) || decide (room < row1.agreed.send_mss))) = true
    · by_cases earlier : next_ms < p1
      · have retry : p2 = next_ms := by dsimp only [p2]; rw [ite_eq_left capped, ite_eq_left earlier]
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at capped
        have stamps : row.agreed.stamps = .On := by
          cases h : row.agreed.stamps <;> simp [stOn, h] at capped ⊢
        refine ⟨stamps, retry, room, ?_, capped.2⟩
        exact hroom
      · have same : p2 = p1 := by dsimp only [p2]; rw [ite_eq_left capped, ite_eq_right earlier]
        exact (finite (same.trans noPersist)).elim
    · have same : p2 = p1 := by dsimp only [p2]; rw [ite_eq_right capped]
      exact (finite (same.trans noPersist)).elim

theorem hold_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64)
    (hprev_pers : row.timers.persist ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ now.val ∧ min (t_arm + 1) seq.FAR.val ≤ row.timers.persist.val)
    (hrto_lo : 1 ≤ row.rtt.rto.val) :
    ∃ p' w' : U64,
      output.Conn.hold bR bM eR eM row now =
        ok { row with timers := { row.timers with persist := p', wake := w' } } ∧
      w'.val = min row.timers.retransmit.val
        (min row.timers.ack.val (min row.timers.time_wait.val (min p'.val row.timers.idle.val))) ∧
      (p' ≠ seq.FAR → ∃ t_arm, t_arm ≤ now.val ∧ min (t_arm + 1) seq.FAR.val ≤ p'.val) ∧
      (row.send.next = row.send.una ∧
        0 < row.send.buffer.len.val - (row.send.next.val - row.send.una.val) →
        p' ≠ seq.FAR ∨ seq.FAR.val ≤ now.val + max 1000 row.rtt.rto.val) := by
  obtain ⟨persist, wake, result, settled, floor, armed, _⟩ :=
    hold_spec_with_timestamp_wake bR bM eR eM row now hprev_pers hrto_lo
  exact ⟨persist, wake, result, settled, floor, armed⟩

/-- A finite hold wake with the cursor still past UNA is the timestamp
byte-cap retry at the next clock millisecond. -/
theorem hold_timestamp_wake {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64)
    (hprev_pers : row.timers.persist ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ now.val ∧ min (t_arm + 1) seq.FAR.val ≤ row.timers.persist.val)
    (hrto_lo : 1 ≤ row.rtt.rto.val) :
    ∃ p' w' : U64,
      output.Conn.hold bR bM eR eM row now =
        ok { row with timers := { row.timers with persist := p', wake := w' } } ∧
      (p' ≠ seq.FAR → row.send.next ≠ row.send.una →
        row.agreed.stamps = .On ∧ p' = core.num.U64.saturating_add now 1#u64 ∧
        ∃ room, output.Conn.ts_byte_room bR bM eR eM row = ok room ∧
          (room = 0#u64 ∨ room < row.agreed.send_mss)) := by
  obtain ⟨persist, wake, result, _, _, _, timestamp⟩ :=
    hold_spec_with_timestamp_wake bR bM eR eM row now hprev_pers hrto_lo
  exact ⟨persist, wake, result, timestamp⟩


/-- A denied retransmission falls back to the actual pure acknowledgment planner.
The no-acknowledgment case clears the owed flag; a selected acknowledgment uses
the same clock update and builder as normal output. -/
theorem plan_row_denied_shape {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (initial row checked : conn.Conn B E) (key : Array U8 32#usize)
    (built : output.Built) (now : U64) (seats : Bool) (plan : output.Plan)
    (syn : user.Conn.syn_unsent bR bM eR eM initial = ok seats)
    (selected : (if seats then seat_syn_iss bR bM eR eM initial key now else ok initial) = ok row)
    (planned : output.Conn.plan bR bM eR eM row = ok (.Segment plan))
    (earlier : plan.seq < row.send.max)
    (occupies : ((plan.text > 0#u64) || ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8)) = true)
    (denied : arrive.Conn.check_retrans_r1_r2 bR bM eR eM row now = ok (false, checked)) :
    let reached : Prop := row.timers.persist.val ≤ now.val ∧ row.timers.persist.val < seq.FAR.val
    ∃ wake : U64,
      (reached → wake.val = min row.timers.retransmit.val
        (min row.timers.ack.val (min row.timers.time_wait.val (min seq.FAR.val row.timers.idle.val)))) ∧
      (¬ reached → wake = row.timers.wake) ∧
      let current := { row with
        resend := conn.Resend.No
        timers := { row.timers with
          persist := if reached then seq.FAR else row.timers.persist
          wake := wake } }
      plan_row bR bM eR eM initial key built now = (do
        let ack ← output.Conn.plan_ack bR bM eR eM current
        match ack with
        | none => ok (0#u8, { current with owes := false }, built)
        | some ack => do
          let clock := if now > current.now then now else current.now
          let out ← output.Conn.build bR bM eR eM { current with now := clock } ack
          match out with
          | none => ok (0#u8, { current with now := clock }, built)
          | some out => ok (1#u8, { current with now := clock }, out)) := by
  obtain ⟨allow, after, run, whenDenied, _⟩ := check_retrans_r1_r2_spec bR bM eR eM row now
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (run.symm.trans denied))
  have checkedShape := (whenDenied rfl).2
  cases checkedShape
  dsimp only
  have liftClock :
      (if now > row.now then ok now else ok row.now) =
        ok (if now > row.now then now else row.now) := by
    split <;> rfl
  have operational : plan_row bR bM eR eM initial key built now = (do
      let hit ← seq.reached row.timers.persist now
      let timers ← if hit then conn.Timers.settle { row.timers with persist := seq.FAR }
        else ok row.timers
      let current := { row with resend := conn.Resend.No, timers := timers }
      let ack ← output.Conn.plan_ack bR bM eR eM current
      match ack with
      | none => ok (0#u8, { current with owes := false }, built)
      | some ack => do
        let clock := if now > current.now then now else current.now
        let out ← output.Conn.build bR bM eR eM { current with now := clock } ack
        match out with
        | none => ok (0#u8, { current with now := clock }, built)
        | some out => ok (1#u8, { current with now := clock }, out)) := by
    unfold plan_row
    rw [syn, bind_ok, selected, bind_ok, planned, bind_ok]
    simp only [earlier, ↓reduceIte, lift, bind_ok, occupies, denied, uncurry_apply_pair]
    simp only [Bool.false_eq_true, ↓reduceIte, liftClock, bind_ok]
    rfl
  by_cases hit : row.timers.persist.val ≤ now.val ∧ row.timers.persist.val < seq.FAR.val
  · obtain ⟨wake, settled, wakeEq⟩ := timers_settle_spec { row.timers with persist := seq.FAR }
    refine ⟨wake, fun _ => wakeEq, fun absent => False.elim (absent hit), ?_⟩
    rw [operational, seq_reached_eq, bind_ok]
    simp [hit, settled]
  · refine ⟨row.timers.wake, fun present => False.elim (hit present), fun _ => rfl, ?_⟩
    rw [operational, seq_reached_eq, bind_ok]
    simp [hit]

/-- Holding output changes persist scheduling, preserving the flight timer. -/
theorem hold_retransmit_eq {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row after : conn.Conn B E) (now : U64)
    (run : output.Conn.hold bR bM eR eM row now = ok after) :
    after.timers.retransmit = row.timers.retransmit := by
  unfold output.Conn.hold at run
  obtain ⟨persist, armed, _, _⟩ := arm_persist_spec bR bM eR eM row now
  rw [armed, bind_ok] at run
  obtain ⟨⟨stamps, on⟩, _, run⟩ := bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨room, _, run⟩ := bind_ok_inv run
  obtain ⟨timers, selected, run⟩ := bind_ok_inv run
  have retained : timers.retransmit = row.timers.retransmit := by
    split at selected
    · obtain ⟨_, _, selected⟩ := bind_ok_inv selected
      obtain ⟨_, _, selected⟩ := bind_ok_inv selected
      obtain rfl := ok_inj selected
      rfl
    · obtain rfl := ok_inj selected
      rfl
  obtain ⟨wake, settled, _⟩ := timers_settle_spec timers
  rw [settled, bind_ok] at run
  obtain rfl := ok_inj run
  exact retained

/-- Planning retains the armed flight timer and every selected packet is built at the planner clock or later. -/
theorem plan_row_result {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row after : conn.Conn B E) (key : Array U8 32#usize)
    (built built' : output.Built) (now : U64) (flags : U8)
    (run : plan_row bR bM eR eM row key built now = ok (flags, after, built')) :
    after.timers.retransmit = row.timers.retransmit ∧
      (flags = 0#u8 ∨ (flags = 1#u8 ∧ now.val ≤ after.now.val)) := by
  have chooseClock (current : conn.Conn B E) (clock : U64)
      (selected : (if now > current.now then ok now else ok current.now) = ok clock) :
      now.val ≤ clock.val := by
    split at selected
    · obtain rfl := ok_inj selected
      exact Nat.le_refl _
    · rename_i later
      obtain rfl := ok_inj selected
      exact Nat.le_of_not_gt later
  unfold plan_row at run
  obtain ⟨syn, _, run⟩ := bind_ok_inv run
  obtain ⟨selected, selection, run⟩ := bind_ok_inv run
  have selectedTimer : selected.timers.retransmit = row.timers.retransmit := by
    cases syn with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at selection
      obtain rfl := ok_inj selection
      rfl
    | true =>
      simp only [↓reduceIte] at selection
      obtain ⟨_, _, _, seated, seatedRun, _, _, _, _, _, _, seatedEq⟩ :=
        seat_syn_iss_spec bR bM eR eM row key now
      obtain rfl := ok_inj (seatedRun.symm.trans selection)
      rw [seatedEq]
  obtain ⟨plan, planned, run⟩ := bind_ok_inv run
  cases plan with
  | Nothing =>
    obtain ⟨rfl, rfl, _⟩ := Prod.mk.inj (ok_inj run)
    exact ⟨selectedTimer, Or.inl rfl⟩
  | Held =>
    obtain ⟨held, heldRun, finished⟩ := bind_ok_inv run
    obtain ⟨rfl, rfl, _⟩ := Prod.mk.inj (ok_inj finished)
    exact ⟨(hold_retransmit_eq bR bM eR eM _ _ now heldRun).trans selectedTimer, Or.inl rfl⟩
  | Segment plan =>
    dsimp only at run
    have builtFacts (current : conn.Conn B E) (clock : U64)
        (timer : current.timers.retransmit = row.timers.retransmit)
        (clockOk : now.val ≤ clock.val) (chosen : output.Plan)
        (builtRun : (do
          let output ← output.Conn.build bR bM eR eM { current with now := clock } chosen
          match output with
          | none => ok (0#u8, { current with now := clock }, built)
          | some out => ok (1#u8, { current with now := clock }, out)) =
            ok (flags, after, built')) :
        after.timers.retransmit = row.timers.retransmit ∧
          (flags = 0#u8 ∨ (flags = 1#u8 ∧ now.val ≤ after.now.val)) := by
      obtain ⟨output, _, finished⟩ := bind_ok_inv builtRun
      cases output with
      | none =>
        obtain ⟨rfl, rfl, _⟩ := Prod.mk.inj (ok_inj finished)
        exact ⟨timer, Or.inl rfl⟩
      | some output =>
        obtain ⟨rfl, rfl, _⟩ := Prod.mk.inj (ok_inj finished)
        exact ⟨timer, Or.inr ⟨rfl, clockOk⟩⟩
    split at run
    · simp only [lift, bind_ok] at run
      split at run
      · obtain ⟨⟨allow, checked⟩, checkedRun, run⟩ := bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        obtain ⟨actualAllow, actual, actualRun, denied, allowed⟩ :=
          check_retrans_r1_r2_spec bR bM eR eM selected now
        obtain ⟨sameAllow, sameRow⟩ := Prod.mk.inj (ok_inj (actualRun.symm.trans checkedRun))
        subst actualAllow
        subst actual
        have checkedTimer : checked.timers.retransmit = selected.timers.retransmit := by
          cases allow with
          | false => rw [(denied rfl).2]
          | true =>
            rw [(allowed rfl).1]
        cases allow with
        | true =>
          simp only [↓reduceIte] at run
          obtain ⟨clock, time, finished⟩ := bind_ok_inv run
          exact builtFacts checked clock (checkedTimer.trans selectedTimer)
            (chooseClock checked clock time) plan finished
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at run
          obtain ⟨hit, _, finished⟩ := bind_ok_inv run
          obtain ⟨timers, selectedTimers, finished⟩ := bind_ok_inv finished
          have timerEq : timers.retransmit = checked.timers.retransmit := by
            cases hit with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at selectedTimers
              obtain rfl := ok_inj selectedTimers
              rfl
            | true =>
              simp only [↓reduceIte] at selectedTimers
              obtain ⟨wake, settled, _⟩ := timers_settle_spec { checked.timers with persist := seq.FAR }
              obtain rfl := ok_inj (settled.symm.trans selectedTimers)
              rfl
          obtain ⟨ack, _, finished⟩ := bind_ok_inv finished
          cases ack with
          | none =>
            obtain ⟨rfl, rfl, _⟩ := Prod.mk.inj (ok_inj finished)
            exact ⟨timerEq.trans (checkedTimer.trans selectedTimer), Or.inl rfl⟩
          | some ack =>
            obtain ⟨clock, time, finished⟩ := bind_ok_inv finished
            exact builtFacts { checked with timers := timers } clock
              (timerEq.trans (checkedTimer.trans selectedTimer)) (chooseClock checked clock time) ack finished
      · obtain ⟨clock, time, finished⟩ := bind_ok_inv run
        exact builtFacts selected clock selectedTimer (chooseClock selected clock time) plan finished
    · obtain ⟨clock, time, finished⟩ := bind_ok_inv run
      exact builtFacts selected clock selectedTimer (chooseClock selected clock time) plan finished

/-- Planning, holding and denial retain the previously armed flight timer. -/
theorem plan_row_retransmit_eq {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row after : conn.Conn B E) (key : Array U8 32#usize)
    (built built' : output.Built) (now : U64) (flags : U8)
    (run : plan_row bR bM eR eM row key built now = ok (flags, after, built')) :
    after.timers.retransmit = row.timers.retransmit :=
  (plan_row_result bR bM eR eM row after key built built' now flags run).1

/-- The first lower deferral arms its retry and stall clocks without changing the send range. -/
theorem arm_deferred_first_fields {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (plan : output.Plan) (now : U64) :
    ∃ armed, output.Conn.arm_deferred_first bR bM eR eM row plan now = ok armed ∧
      (armed = row ∨
        row.send.una = row.send.max ∧ row.timers.retransmit = seq.FAR ∧
        ∃ deadline wake,
          armed = { row with
            retrans := { row.retrans with
              una_since := now
              r1_advised := false
              retransmissions := 0#u8
              probe_since := if row.send.una != row.send.iss then
                if row.send.window = 0#u64 then now else row.retrans.probe_since
                else row.retrans.probe_since }
            timers := { row.timers with retransmit := deadline, wake := wake } } ∧
          deadline.val = min (now.val + row.rtt.rto.val) seq.FAR.val ∧
          wake.val = min deadline.val
            (min row.timers.ack.val (min row.timers.time_wait.val
              (min row.timers.persist.val row.timers.idle.val)))) := by
  rw [TcpLayerTopTimersChosen.arm_deferred_first_spec]
  by_cases ready : TcpLayerTopTimersChosen.canArmDeferredFirst row plan = true
  · simp only [ready, ↓reduceIte]
    have guards := ready
    simp only [TcpLayerTopTimersChosen.canArmDeferredFirst, Bool.and_eq_true, decide_eq_true_eq] at guards
    have noFlight : row.send.una = row.send.max := by symm; tauto
    have noTimer : row.timers.retransmit = seq.FAR := by tauto
    let retrans : conn.RetransLimits := { row.retrans with
      una_since := now
      r1_advised := false
      retransmissions := 0#u8
      probe_since := if row.send.una != row.send.iss then
        if row.send.window = 0#u64 then now else row.retrans.probe_since
        else row.retrans.probe_since }
    let arming : conn.Conn B E := { row with retrans := retrans }
    obtain ⟨rto, call, val⟩ := conn_rto_ms_spec bR bM eR eM arming
    let deadline := core.num.U64.saturating_add now rto
    obtain ⟨wake, settle, wakeEq⟩ := timers_settle_spec { row.timers with retransmit := deadline }
    have deadlineEq : deadline.val = min (now.val + row.rtt.rto.val) seq.FAR.val := by
      unfold deadline
      rw [u64_sat_add_val, val]
      change min (now.val + min row.rtt.rto.val seq.FAR.val) seq.FAR.val =
        min (now.val + row.rtt.rto.val) seq.FAR.val
      omega
    have done : conn.Conn.set_retransmit bR bM eR eM arming deadline =
        ok { arming with timers := { row.timers with retransmit := deadline, wake := wake } } := by
      unfold conn.Conn.set_retransmit
      change (Aeneas.Std.bind (conn.Timers.settle { row.timers with retransmit := deadline }) _) = _
      rw [settle, bind_ok]
    refine ⟨_, ?_, Or.inr ⟨noFlight, noTimer, deadline, wake, rfl, deadlineEq, wakeEq⟩⟩
    change (Aeneas.Std.bind (conn.Conn.rto_ms bR bM eR eM arming) _) = _
    rw [call, bind_ok]
    exact done
  · simp only [ready, ↓reduceIte]
    exact ⟨row, rfl, Or.inl rfl⟩

#print axioms arm_deferred_first_fields
#print axioms hold_retransmit_eq
#print axioms plan_row_result
#print axioms plan_row_retransmit_eq
#print axioms plan_row_denied_shape

#print axioms isn_hash_total
#print axioms isn_spec
#print axioms ts_offset_spec
#print axioms syn_unsent_spec
#print axioms seat_iss_spec
#print axioms seat_syn_iss_spec
#print axioms arm_persist_spec
#print axioms hold_spec
#print axioms hold_timestamp_wake

end TcpLayerTopTimersEmitRow
