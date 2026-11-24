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
        exact ih st1 d2 (by omega)
      · simp [hlt]
  unfold fictionet_core.endpoints.prf fictionet_core.endpoints.PRF_MESSAGE
  have hlt40 : mlen < 40#usize := by simpa [UScalar.lt_equiv] using hmlen_lt
  change (if mlen < 40#usize then _ else _) = _
  simp only [hlt40, ↓reduceIte]
  obtain ⟨p1, hp1⟩ := hl0 8 (Array.repeat 48#usize 0#u8) 0#usize (by decide)
  rw [hp1, bind_ok]
  obtain ⟨p2, hp2⟩ := hl1 mlen.val p1 0#usize (by omega)
  rw [hp2, bind_ok]
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.add_spec (x := 8#usize) (y := mlen) (by scalar_tac))
  rw [hi1, bind_ok]
  obtain ⟨w, hw, hwv⟩ := ok_of_spec (UScalar.div_ceil.spec i1 8#usize (by decide))
  have hdiv : core.num.Usize.div_ceil i1 8#usize = ok w := by rw [core.num.Usize.div_ceil]; exact hw
  rw [hdiv, bind_ok]
  have hw_le6 : w.val ≤ 6 := by
    have : i1.val ≤ 47 := by omega
    rw [hwv]; omega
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
  obtain ⟨p1, m1, hm1, hp1⟩ := hput (Array.repeat 40#usize 0#u8) 0#usize l (by decide)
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
  rw [hoff, bind_ok]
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
    rfl
  | V6 s d =>
    unfold addresses_of fictionet_core.addresses.Address.v6 tcpCoreAddrOf
    simp [lift]
    rfl

theorem isn_spec (key : Array U8 32#usize) (ends : conn.Ends) (now : U64) :
    let netSpec : Network := match ends.network with
      | .V4 s d => .ipv4 s.bv d.bv
      | .V6 s d => .ipv6 s.bv d.bv
    ∃ v : U32, isn key ends now = ok v ∧
      v.val = (tcpIsnOffset key netSpec (UInt16.ofNat ends.local_port.val)
                (UInt16.ofNat ends.remote_port.val) + 250 * now.val) % 2 ^ 32 := by
  dsimp only
  set netSpec : Network := match ends.network with
    | .V4 s d => .ipv4 s.bv d.bv
    | .V6 s d => .ipv6 s.bv d.bv
  set laddr := (match netSpec with
    | .ipv4 l _ => tcpCoreAddrOf (.v4 l)
    | .ipv6 l _ => tcpCoreAddrOf (.v6 l))
  set raddr := (match netSpec with
    | .ipv4 _ r => tcpCoreAddrOf (.v4 r)
    | .ipv6 _ r => tcpCoreAddrOf (.v6 r))
  have haddr : addresses_of ends.network = ok (laddr, raddr) := addresses_of_spec ends.network
  obtain ⟨off, hoff⟩ := isn_hash_total key laddr raddr ends.local_port ends.remote_port
  have hoff_eq : tcpIsnOffset key netSpec (UInt16.ofNat ends.local_port.val)
      (UInt16.ofNat ends.remote_port.val) = off.val := by
    unfold tcpIsnOffset
    have hlp : (UScalar.mk (UInt16.ofNat ends.local_port.val).toBitVec : U16) = ends.local_port := by
      apply UScalar.eq_of_val_eq
      change (UInt16.ofNat ends.local_port.val).toNat = ends.local_port.val
      have hlt : ends.local_port.val < 2 ^ 16 := ends.local_port.hBounds
      simp [UInt16.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    have hrp : (UScalar.mk (UInt16.ofNat ends.remote_port.val).toBitVec : U16) = ends.remote_port := by
      apply UScalar.eq_of_val_eq
      change (UInt16.ofNat ends.remote_port.val).toNat = ends.remote_port.val
      have hlt : ends.remote_port.val < 2 ^ 16 := ends.remote_port.hBounds
      simp [UInt16.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    have hmatch : (match netSpec with
        | .ipv4 l r => (tcpCoreAddrOf (.v4 l), tcpCoreAddrOf (.v4 r))
        | .ipv6 l r => (tcpCoreAddrOf (.v6 l), tcpCoreAddrOf (.v6 r))) = (laddr, raddr) := by
      cases netSpec <;> rfl
    dsimp only
    rw [hmatch, hlp, hrp]
    have hex : ∃ v, fictionet_core.endpoints.isn_hash
        fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator
        () key laddr ends.local_port raddr ends.remote_port = ok v := ⟨off, hoff⟩
    rw [dif_pos hex]
    have hch := Classical.choose_spec hex
    rw [hoff] at hch
    exact congrArg UScalar.val (ok_inj hch)
  obtain ⟨v, hv, hvv⟩ := TcpLayerIsn.isn_val key ends now laddr raddr off haddr hoff
  exact ⟨v, hv, by rwa [hoff_eq]⟩

theorem ts_offset_spec (key : Array U8 32#usize) (ends : conn.Ends) :
    let netSpec : Network := match ends.network with
      | .V4 s d => .ipv4 s.bv d.bv
      | .V6 s d => .ipv6 s.bv d.bv
    ∃ v : U32, ts_offset key ends = ok v ∧
      v.val = tcpTsOffset key netSpec (UInt16.ofNat ends.local_port.val)
                (UInt16.ofNat ends.remote_port.val) := by
  dsimp only
  unfold ts_offset
  obtain ⟨b0, hb0, -⟩ := ok_of_spec (Array.index_usize_spec key 0#usize (by decide))
  obtain ⟨k1, hk1, -⟩ := ok_of_spec (Array.update_spec key 0#usize (b0 ^^^ 84#u8) (by decide))
  obtain ⟨b1, hb1, -⟩ := ok_of_spec (Array.index_usize_spec k1 1#usize (by decide))
  obtain ⟨k2, hk2, -⟩ := ok_of_spec (Array.update_spec k1 1#usize (b1 ^^^ 83#u8) (by decide))
  have hk2_eq : tcpTsKey key = k2 := by
    unfold tcpTsKey
    have h0 : ∃ b, key.index_usize 0#usize = ok b := ⟨b0, hb0⟩
    rw [dif_pos h0]
    have hb0' : Classical.choose h0 = b0 := ok_inj ((Classical.choose_spec h0).symm.trans hb0)
    rw [hb0']
    have h1 : ∃ k, key.update 0#usize (b0 ^^^ 84#u8) = ok k := ⟨k1, hk1⟩
    rw [dif_pos h1]
    have hk1' : Classical.choose h1 = k1 := ok_inj ((Classical.choose_spec h1).symm.trans hk1)
    rw [hk1']
    have h2 : ∃ b, k1.index_usize 1#usize = ok b := ⟨b1, hb1⟩
    rw [dif_pos h2]
    have hb1' : Classical.choose h2 = b1 := ok_inj ((Classical.choose_spec h2).symm.trans hb1)
    rw [hb1']
    have h3 : ∃ k, k1.update 1#usize (b1 ^^^ 83#u8) = ok k := ⟨k2, hk2⟩
    rw [dif_pos h3]
    exact ok_inj ((Classical.choose_spec h3).symm.trans hk2)
  rw [hb0, bind_ok]
  simp only [lift, bind_ok]
  rw [hk1, bind_ok, hb1, bind_ok]
  simp only [lift, bind_ok]
  rw [hk2, bind_ok]
  set netSpec : Network := match ends.network with
    | .V4 s d => .ipv4 s.bv d.bv
    | .V6 s d => .ipv6 s.bv d.bv
  set laddr := (match netSpec with
    | .ipv4 l _ => tcpCoreAddrOf (.v4 l)
    | .ipv6 l _ => tcpCoreAddrOf (.v6 l))
  set raddr := (match netSpec with
    | .ipv4 _ r => tcpCoreAddrOf (.v4 r)
    | .ipv6 _ r => tcpCoreAddrOf (.v6 r))
  have haddr : addresses_of ends.network = ok (laddr, raddr) := addresses_of_spec ends.network
  rw [haddr, bind_ok]
  obtain ⟨v, hv⟩ := isn_hash_total k2 laddr raddr ends.local_port ends.remote_port
  refine ⟨v, hv, ?_⟩
  unfold tcpTsOffset tcpIsnOffset
  rw [hk2_eq]
  have hlp : (UScalar.mk (UInt16.ofNat ends.local_port.val).toBitVec : U16) = ends.local_port := by
    apply UScalar.eq_of_val_eq
    change (UInt16.ofNat ends.local_port.val).toNat = ends.local_port.val
    have hlt : ends.local_port.val < 2 ^ 16 := ends.local_port.hBounds
    simp [UInt16.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hrp : (UScalar.mk (UInt16.ofNat ends.remote_port.val).toBitVec : U16) = ends.remote_port := by
    apply UScalar.eq_of_val_eq
    change (UInt16.ofNat ends.remote_port.val).toNat = ends.remote_port.val
    have hlt : ends.remote_port.val < 2 ^ 16 := ends.remote_port.hBounds
    simp [UInt16.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hmatch : (match netSpec with
      | .ipv4 l r => (tcpCoreAddrOf (.v4 l), tcpCoreAddrOf (.v4 r))
      | .ipv6 l r => (tcpCoreAddrOf (.v6 l), tcpCoreAddrOf (.v6 r))) = (laddr, raddr) := by
    cases netSpec <;> rfl
  dsimp only
  rw [hmatch, hlp, hrp]
  have hex : ∃ w, fictionet_core.endpoints.isn_hash
      fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator
      () k2 laddr ends.local_port raddr ends.remote_port = ok w := ⟨v, hv⟩
  rw [dif_pos hex]
  have hch := Classical.choose_spec hex
  rw [hv] at hch
  exact (congrArg UScalar.val (ok_inj hch)).symm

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
  | Seated => simp
  | Due =>
    simp only [bind_ok, ↓reduceIte]
    cases hs : row.state <;> simp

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
  have hlt : seq.CYCLE.val + (core.convert.num.FromU64U32.from iss).val ≤ U64.max := by
    have hb := iss.hBounds
    rw [hfrom]; simp [seq.CYCLE, U64.max]; omega
  obtain ⟨start, hstart, hstartv⟩ := ok_of_spec (UScalar.add_spec (x := seq.CYCLE) (y := core.convert.num.FromU64U32.from iss) hlt)
  rw [hstart, bind_ok]
  have hsv : start.val = seq.CYCLE.val + iss.val := by rw [hstartv, hfrom]
  have hlim : start.val < seq.LIMIT.val - 1 := by
    have hb := iss.hBounds; simp [seq.CYCLE, seq.LIMIT] at hsv ⊢; omega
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
      have hwire : ∀ x : U64, seq.wire x = ok (UScalar.cast .U32 x) := fun _ => rfl
      rw [hwire pm1, bind_ok]
      set prev_last : U32 := UScalar.cast .U32 pm1
      have hpl_v : prev_last.val = (row.reopen.prev_max.val - 1) % 4294967296 := by
        dsimp only [prev_last]
        rw [UScalar.cast_val_eq, hpm1v]
        rfl
      have hlt32 : ∀ a b : U32, seq.lt32 a b = ok (lt32 (UInt32.ofNat a.val) (UInt32.ofNat b.val)) := by
        intro a b
        unfold seq.lt32 lt32
        simp only [lift, bind_ok]
        have hwa : (core.num.U32.wrapping_sub b a).val = (b.val + 2 ^ 32 - a.val) % 2 ^ 32 := by
          change (b.bv - a.bv).toNat = _
          rw [BitVec.toNat_sub]
          have ha := a.hBounds; have hb := b.hBounds
          simp only [UScalar.val, UScalar.max, UScalarTy.numBits] at ha hb ⊢
          omega
        have hlt_eq : ((UInt32.ofNat b.val - UInt32.ofNat a.val).toNat) =
            (core.num.U32.wrapping_sub b a).val := by
          rw [hwa]
          have ha := a.hBounds; have hb := b.hBounds
          simp only [UInt32.toNat_sub, UInt32.toNat_ofNat, UScalar.max, UScalarTy.numBits] at ha hb ⊢
          omega
        by_cases h1 : core.num.U32.wrapping_sub b a > 0#u32 ∧
            core.num.U32.wrapping_sub b a < 2147483648#u32
        · have h1v : 0 < (core.num.U32.wrapping_sub b a).val ∧
              (core.num.U32.wrapping_sub b a).val < 2147483648 := by
            simpa [uscalar_gt_iff, UScalar.lt_equiv] using h1
          have hcond : (decide (core.num.U32.wrapping_sub b a > 0#u32) &&
              decide (core.num.U32.wrapping_sub b a < 2147483648#u32)) = true := by
            simp [h1.1, h1.2]
          rw [hcond]
          congr 1; symm
          simp [SerialArithmetic.lt, SerialArithmetic.distance, SerialArithmetic.tcpBits,
            SerialArithmetic.modulus, SerialArithmetic.half, SerialArithmetic.Valid]
          omega
        · have hcond : (decide (core.num.U32.wrapping_sub b a > 0#u32) &&
              decide (core.num.U32.wrapping_sub b a < 2147483648#u32)) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
            tauto
          rw [hcond]
          congr 1; symm
          simp only [uscalar_gt_iff, UScalar.lt_equiv] at h1
          simp [SerialArithmetic.lt, SerialArithmetic.distance, SerialArithmetic.tcpBits,
            SerialArithmetic.modulus, SerialArithmetic.half, SerialArithmetic.Valid]
          omega
      rw [hlt32 prev_last iss, bind_ok]
      cases hlt : lt32 (UInt32.ofNat prev_last.val) (UInt32.ofNat iss.val) with
      | true =>
        simp only [↓reduceIte]
        exact ⟨iss, rfl, (fun h => by cases h), (fun _ => by rwa [← hpl_v])⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hwire, bind_ok]
        set next_iss : U32 := core.num.U32.wrapping_add (UScalar.cast .U32 row.reopen.prev_max) 1#u32
        refine ⟨next_iss, rfl, (fun h => by cases h), (fun _ => ?_)⟩
        -- `(next_iss - prev_last) mod 2^32 = 1` or `2` (both in `(0, 2^31)`)!
        have hpm_v : (UScalar.cast .U32 row.reopen.prev_max).val = row.reopen.prev_max.val % 4294967296 := by
          rw [UScalar.cast_val_eq]; rfl
        have hni_v : next_iss.val = (row.reopen.prev_max.val + 1) % 4294967296 := by
          change ((UScalar.cast .U32 row.reopen.prev_max).bv + (1#u32).bv).toNat = _
          rw [BitVec.toNat_add]
          change ((UScalar.cast .U32 row.reopen.prev_max).val + 1) % 2 ^ 32 = _
          rw [hpm_v]
          have : 2 ^ 32 = 4294967296 := by decide
          rw [this, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        unfold lt32 SerialArithmetic.lt SerialArithmetic.distance SerialArithmetic.tcpBits
          SerialArithmetic.modulus SerialArithmetic.half SerialArithmetic.Valid
        simp only [UInt32.toNat_ofNat, hni_v]
        by_cases hpos : 0 < row.reopen.prev_max.val
        · have hdiff2 : (((row.reopen.prev_max.val + 1) % 4294967296) + 4294967296 -
              ((row.reopen.prev_max.val - 1) % 4294967296)) % 4294967296 = 2 := by omega
          simp only [show (2 : Nat) ^ 32 = 4294967296 by decide, show (2 : Nat) ^ 31 = 2147483648 by decide]
          omega
        · have hzero : row.reopen.prev_max.val = 0 := by omega
          simp [hzero]
  obtain ⟨iss1, hiss1_eq, hiss1_f, hiss1_t⟩ := hiss1_step
  rw [hiss1_eq, bind_ok]
  obtain ⟨start, hstartv, hcy, hlim, row1, hseat, hrow1_eq⟩ := seat_iss_spec bR bM eR eM row iss1
  rw [hseat, bind_ok]
  have hends1 : row1.ends = row.ends := by rw [hrow1_eq]; rfl
  obtain ⟨tsOff, hts, htsv⟩ := ts_offset_spec key row.ends
  rw [hends1, hts, bind_ok]
  have hu32_start : UInt32.ofNat start.val = UInt32.ofNat iss1.val := by
    apply UInt32.ext
    simp only [UInt32.toNat_ofNat, hstartv, seq.CYCLE]
    omega
  refine ⟨iss1, tsOff, start, _, rfl, hstartv, hcy, hlim, htsv, ?_, ?_, ?_⟩
  · intro hftw
    rw [hu32_start, hiss1_f hftw]
    apply UInt32.ext
    simp only [UInt32.toNat_ofNat, hissv]
    omega
  · intro hftw
    rw [hu32_start]
    exact hiss1_t hftw
  · rw [hrow1_eq]; rfl

/-! ## 3. `output.Conn.arm_persist` and `output.Conn.hold` -/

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
        (row.timers.persist = seq.FAR →
          p'.val = min (now.val + min row.rtt.rto.val seq.FAR.val) seq.FAR.val) ∧
        (row.timers.persist ≠ seq.FAR → p' = row.timers.persist)) := by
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
      by_cases hpf : row.timers.persist = seq.FAR
      · simp only [hpf, ↓reduceIte]
        obtain ⟨r, hr, hrv⟩ := conn_rto_ms_spec bR bM eR eM row
        rw [hr, bind_ok]
        simp only [lift, bind_ok]
        exact ⟨core.num.U64.saturating_add now r, rfl,
          fun h => by rcases h with h1 | h2; exact absurd heq h1; exact absurd h2 hu0,
          fun _ => ⟨fun _ => by rw [u64_sat_add_val, hrv], fun h => absurd hpf h⟩⟩
      · simp only [hpf, ↓reduceIte]
        exact ⟨row.timers.persist, rfl,
          fun h => by rcases h with h1 | h2; exact absurd heq h1; exact absurd h2 hu0,
          fun _ => ⟨fun h => absurd h hpf, fun _ => rfl⟩⟩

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
  unfold output.Conn.hold
  obtain ⟨p1, hp1, hp1_off, hp1_on⟩ := arm_persist_spec bR bM eR eM row now
  rw [hp1, bind_ok]
  set row1 : conn.Conn B E := { row with timers := { row.timers with persist := p1 } }
  set stOn : Bool := match row.agreed.stamps with | .On => true | .Off => false
  have hst_m : (match row1.agreed.stamps with | .Off => ok (conn.Stamps.Off, false) | .On => ok (conn.Stamps.On, true)) =
      ok (row.agreed.stamps, stOn) := by
    dsimp only [stOn, row1]; cases row.agreed.stamps <;> rfl
  rw [hst_m, bind_ok]
  have hrow1_st : { row1 with agreed := { row1.agreed with stamps := row.agreed.stamps } } = row1 := rfl
  obtain ⟨room, hroom⟩ := TcpLayerTopTimersPlan.ts_byte_room_total bR bM eR eM row1
  rw [hrow1_st, hroom, bind_ok]
  set next_ms : U64 := core.num.U64.saturating_add now 1#u64
  have hnm_v : next_ms.val = min (now.val + 1) seq.FAR.val := by
    simpa [next_ms] using u64_sat_add_val now 1#u64
  have hp1_floor : p1 ≠ seq.FAR → ∃ t_arm, t_arm ≤ now.val ∧ min (t_arm + 1) seq.FAR.val ≤ p1.val := by
    intro hne
    by_cases hcond : row.send.next = row.send.una ∧
        0 < row.send.buffer.len.val - (row.send.next.val - row.send.una.val)
    · by_cases hpf : row.timers.persist = seq.FAR
      · have hv := (hp1_on hcond).1 hpf
        refine ⟨now.val, le_refl _, ?_⟩
        have hfar_pos : 1 ≤ seq.FAR.val := by rw [seq_FAR_nat]; decide
        omega
      · rw [(hp1_on hcond).2 hpf]; exact hprev_pers hpf
    · have hdisj : row.send.next ≠ row.send.una ∨
          row.send.buffer.len.val - (row.send.next.val - row.send.una.val) = 0 := by
        by_cases h1 : row.send.next = row.send.una
        · right; by_contra h2; exact hcond ⟨h1, by omega⟩
        · exact Or.inl h1
      exact absurd (hp1_off hdisj) hne
  by_cases hts : (stOn &&
      (decide (room = 0#u64) || decide (room < row1.agreed.send_mss))) = true
  · simp only [hts, ↓reduceIte, lift, bind_ok]
    set p2 : U64 := if next_ms < p1 then next_ms else p1
    have hp2_eq : (if next_ms < p1 then ok next_ms else ok p1) = ok p2 := by
      by_cases h : next_ms < p1 <;> simp [p2, h]
    rw [hp2_eq, bind_ok]
    obtain ⟨w', hw', hw'v⟩ := timers_settle_spec { row.timers with persist := p2 }
    have htim_eq : { row1.timers with persist := p2 } = { row.timers with persist := p2 } := rfl
    rw [htim_eq, hw', bind_ok]
    refine ⟨p2, w', rfl, hw'v, ?_, ?_⟩
    · intro hne
      by_cases hlt : next_ms < p1
      · simp only [p2, hlt, ↓reduceIte]
        exact ⟨now.val, le_refl _, by rw [hnm_v]⟩
      · simp only [p2, hlt, ↓reduceIte] at hne ⊢
        exact hp1_floor hne
    · intro hcond
      by_cases hlt : next_ms < p1
      · have hp2_v : p2 = next_ms := by simp [p2, hlt]
        have hltv : next_ms.val < p1.val := by simpa [UScalar.lt_equiv] using hlt
        left; rw [hp2_v]; intro hf; rw [hf] at hltv
        have := u64_val_le_far p1; omega
      · have hp2_v : p2 = p1 := by simp [p2, hlt]
        rw [hp2_v]
        by_cases hpf : row.timers.persist = seq.FAR
        · have hv := (hp1_on hcond).1 hpf
          by_cases hsat : seq.FAR.val ≤ now.val + max 1000 row.rtt.rto.val
          · exact Or.inr hsat
          · left; intro hf; rw [hf] at hv; omega
        · left; rw [(hp1_on hcond).2 hpf]; exact hpf
  · simp only [hts, ↓reduceIte]
    obtain ⟨w', hw', hw'v⟩ := timers_settle_spec row1.timers
    rw [hw', bind_ok]
    refine ⟨p1, w', rfl, hw'v, hp1_floor, ?_⟩
    intro hcond
    by_cases hpf : row.timers.persist = seq.FAR
    · have hv := (hp1_on hcond).1 hpf
      by_cases hsat : seq.FAR.val ≤ now.val + max 1000 row.rtt.rto.val
      · exact Or.inr hsat
      · left; intro hf; rw [hf] at hv; omega
    · left; rw [(hp1_on hcond).2 hpf]; exact hpf

#print axioms isn_hash_total
#print axioms isn_spec
#print axioms ts_offset_spec
#print axioms syn_unsent_spec
#print axioms seat_iss_spec
#print axioms seat_syn_iss_spec
#print axioms arm_persist_spec
#print axioms hold_spec

end TcpLayerTopTimersEmitRow
