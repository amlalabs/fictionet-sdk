import TcpLayer.Lemmas.Timers.Emit.Sent
import TcpLayer.Lemmas.RetransAllowed
import TcpLayer.Lemmas.Timers.Plan
import TcpLayer.Lemmas.Isn
import TcpLayer.Lemmas.Segment.Out
import TcpLayer.Lemmas.Segment.Fin
import Endpoints

/-! # Phase 4 row-level emission helpers (`TcpLayerTopTimersEmitRow`)

Exact specifications and invariant/RFC bridges for row-level transmission setup
and hold/persist management:
* `isn_hash_total`: totality of `fictionet_core.endpoints.isn_hash` (SipHash-2-4)
  for ALL IPv4 and IPv6 addresses (from `EndpointsProofs.isn_hash_total`).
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

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersEmitRow

export TcpLayerTopInv (FirstSynPending FreshIssSelected)

/-! ## 1. Totality of `fictionet_core.endpoints.isn_hash` and `ts_offset_hash` for all IPv4 and IPv6 addresses -/

/-- `fictionet_core.endpoints.isn_hash` (SipHash-2-4) is total for every IPv4 or IPv6
4-tuple (matching the same-version endpoints produced by `addresses_of`). -/
theorem isn_hash_total (key : Array U8 32#usize)
    (l r : fictionet_core.addresses.Address) (lp rp : U16) :
    ∃ v : U32, fictionet_core.endpoints.isn_hash key l lp r rp = ok v :=
  EndpointsProofs.isn_hash_total key l lp r rp

/-- `fictionet_core.endpoints.ts_offset_hash` (SipHash-2-4) is total for every IPv4 or IPv6
4-tuple. -/
theorem ts_offset_hash_total (key : Array U8 32#usize)
    (l r : fictionet_core.addresses.Address) (lp rp : U16) :
    ∃ v : U32, fictionet_core.endpoints.ts_offset_hash key l lp r rp = ok v :=
  EndpointsProofs.ts_offset_hash_total key l lp r rp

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
          key (tcpCoreAddrOf (.v4 s.bv)) lp (tcpCoreAddrOf (.v4 d.bv)) rp = ok v := ⟨off, hoff⟩
      rw [dite_eq_left hex]
      exact congrArg UScalar.val (ok_inj ((Classical.choose_spec hex).symm.trans hoff))
    | V6 s d =>
      dsimp only [netSpec, laddr, raddr] at hoff ⊢
      rw [hlp, hrp]
      have hex : ∃ v, fictionet_core.endpoints.isn_hash
          key (tcpCoreAddrOf (.v6 s.bv)) lp (tcpCoreAddrOf (.v6 d.bv)) rp = ok v := ⟨off, hoff⟩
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
  obtain ⟨v, hv⟩ := ts_offset_hash_total key laddr raddr lp rp
  refine ⟨v, hv, ?_⟩
  unfold tcpTsOffset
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
    have hex : ∃ w, fictionet_core.endpoints.ts_offset_hash
        key (tcpCoreAddrOf (.v4 s.bv)) lp (tcpCoreAddrOf (.v4 d.bv)) rp = ok w := ⟨v, hv⟩
    rw [dite_eq_left hex]
    exact (congrArg UScalar.val (ok_inj ((Classical.choose_spec hex).symm.trans hv))).symm
  | V6 s d =>
    dsimp only [netSpec, laddr, raddr] at hv ⊢
    rw [hlp, hrp]
    have hex : ∃ w, fictionet_core.endpoints.ts_offset_hash
        key (tcpCoreAddrOf (.v6 s.bv)) lp (tcpCoreAddrOf (.v6 d.bv)) rp = ok w := ⟨v, hv⟩
    rw [dite_eq_left hex]
    exact (congrArg UScalar.val (ok_inj ((Classical.choose_spec hex).symm.trans hv))).symm

open Classical in
theorem syn_unsent_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) :
    user.Conn.syn_unsent bR bM eR eM row =
      ok (decide (row.incarnation.isn = conn.Isn.Due ∧
        (row.incarnation.state = conn.State.SynSent ∨ row.incarnation.state = conn.State.SynReceived) ∧
        row.incarnation.send.max = row.incarnation.send.iss)) := by
  unfold user.Conn.syn_unsent
  cases hi : row.incarnation.isn with
  | Seated => simp [hi]
  | Due =>
    simp only [bind_ok, ↓reduceIte]
    cases hs : row.incarnation.state <;> simp [hi, hs]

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
          incarnation.send := { row.incarnation.send with
            iss := start, una := start, next := start, max := start, wl2 := start },
          incarnation.congestion := { row.incarnation.congestion with recover := start },
          incarnation.isn := conn.Isn.Seated,
          incarnation.send_cold :=
            if row.incarnation.send_cold.urgent_active then
              { row.incarnation.send_cold with
                urgent := core.num.U64.saturating_add
                  (core.num.U64.saturating_add start 1#u64)
                  (core.num.U64.saturating_sub row.incarnation.send_cold.urgent
                    (core.num.U64.saturating_add row.incarnation.send.iss 1#u64)) }
            else row.incarnation.send_cold } := by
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
  cases hua : row.incarnation.send_cold.urgent_active with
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
    let netSpec : Network := match row.incarnation.ends.network with
      | .V4 s d => .ipv4 s.bv d.bv
      | .V6 s d => .ipv6 s.bv d.bv
    ∃ (iss1 : U32) (start : U64) (row' : conn.Conn B E),
      seat_syn_iss bR bM eR eM row key now = ok row' ∧
      start.val = seq.CYCLE.val + iss1.val ∧
      seq.CYCLE.val ≤ start.val ∧ start.val < seq.LIMIT.val - 1 ∧
      (row.reopen.from_tw = false →
        UInt32.ofNat start.val =
          UInt32.ofNat (250 * now.val +
            tcpIsnOffset key netSpec (UInt16.ofNat row.incarnation.ends.local_port.val)
              (UInt16.ofNat row.incarnation.ends.remote_port.val))) ∧
      (row.reopen.from_tw = true →
        lt32 (UInt32.ofNat ((row.reopen.prev_max.val - 1) % 4294967296))
          (UInt32.ofNat start.val) = true) ∧
      row' = { row with
        incarnation.send := { row.incarnation.send with
          iss := start, una := start, next := start, max := start, wl2 := start },
        incarnation.congestion := { row.incarnation.congestion with recover := start },
        incarnation.isn := conn.Isn.Seated,
        incarnation.isn_chosen_at := now,
        incarnation.send_cold :=
          if row.incarnation.send_cold.urgent_active then
            { row.incarnation.send_cold with
              urgent := core.num.U64.saturating_add
                (core.num.U64.saturating_add start 1#u64)
                (core.num.U64.saturating_sub row.incarnation.send_cold.urgent
                  (core.num.U64.saturating_add row.incarnation.send.iss 1#u64)) }
          else row.incarnation.send_cold } := by
  dsimp only
  unfold seat_syn_iss
  obtain ⟨iss, hiss, hissv⟩ := isn_spec key row.incarnation.ends now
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
  have hcy_v : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
  have hu32_start : UInt32.ofNat start.val = UInt32.ofNat iss1.val := by
    apply UInt32.ext
    simp only [UInt32.toNat_ofNat', UInt32.size, hstartv, hcy_v]
    omega
  refine ⟨iss1, start, _, rfl, hstartv, hcy, hlim, ?_, ?_, ?_⟩
  · intro hftw
    rw [hu32_start, hiss1_f hftw]
    apply UInt32.ext
    simp only [UInt32.toNat_ofNat', UInt32.size, hissv]
    omega
  · intro hftw
    rw [hu32_start]
    exact hiss1_t hftw
  · rw [hrow1_eq]

theorem freshIssSelected_of_seat {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {row next : conn.Conn B E} {key : Array U8 32#usize} {now : U64}
    (fresh : row.reopen.from_tw = false)
    (seat : seat_syn_iss bR bM eR eM row key now = ok next) :
    FreshIssSelected key next ∧ next.incarnation.isn_chosen_at = now := by
  obtain ⟨_, _, seated, result, _, _, _, formula, _, fields⟩ :=
    seat_syn_iss_spec bR bM eR eM row key now
  rw [result] at seat
  rw [← ok_inj seat, fields]
  exact ⟨formula fresh, rfl⟩

/-! ## 3. `output.Conn.arm_persist` and `output.Conn.hold` -/

/-- A zero window waits for the RTO. A positive window also has a bounded
sender silly window avoidance override. -/
def persistDelay {B E : Type} (row : conn.Conn B E) : Nat :=
  min row.incarnation.rtt.rto.val
    (if row.incarnation.send.window = 0#u64 then seq.FAR.val else output.SWS_OVERRIDE_MS.val)

theorem persist_ms_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) :
    ∃ delay, output.Conn.persist_ms bR bM eR eM row = ok delay ∧ delay.val = persistDelay row := by
  obtain ⟨rto, read, value⟩ := conn_rto_ms_spec bR bM eR eM row
  have ceiling : output.SWS_OVERRIDE_MS.val ≤ seq.FAR.val := u64_val_le_far _
  unfold output.Conn.persist_ms
  rw [read, bind_ok]
  by_cases zero : row.incarnation.send.window = 0#u64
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

/-- Open-window persist waits for the retransmission timer during an ECN hold. -/
def EcnHoldBlocksPersist {B E : Type} (row : conn.Conn B E) : Prop :=
  row.ecn.timer_hold = true ∧ row.send.window ≠ 0#u64

theorem arm_persist_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64) :
    ∃ p' : U64,
      output.Conn.arm_persist bR bM eR eM row now =
        ok { row with incarnation.timers := { row.incarnation.timers with persist := p' } } ∧
      (row.incarnation.send.max ≠ row.incarnation.send.una ∨
        row.send_buffer.len.val - (row.incarnation.send.next.val - row.incarnation.send.una.val) = 0 ∨
        EcnHoldBlocksPersist row →
        p' = seq.FAR) ∧
      (row.incarnation.send.max = row.incarnation.send.una ∧
        0 < row.send_buffer.len.val - (row.incarnation.send.next.val - row.incarnation.send.una.val) ∧
        ¬ EcnHoldBlocksPersist row →
        (row.incarnation.ecn.timer_hold = true ∧ row.incarnation.timers.persist ≠ seq.FAR ∧
          row.incarnation.timers.persist.val ≤ now.val → p' = row.incarnation.timers.retransmit) ∧
        (¬ (row.incarnation.ecn.timer_hold = true ∧ row.incarnation.timers.persist ≠ seq.FAR) →
          row.incarnation.timers.persist = seq.FAR ∨ row.incarnation.timers.persist.val ≤ now.val →
          p'.val = min (now.val + persistDelay row) seq.FAR.val) ∧
        (row.incarnation.timers.persist ≠ seq.FAR ∧ now.val < row.incarnation.timers.persist.val → p' = row.incarnation.timers.persist)) := by
  unfold output.Conn.arm_persist
  let blocks := (row.incarnation.send.max != row.incarnation.send.una) ||
    (row.incarnation.ecn.timer_hold && (row.incarnation.send.window != 0#u64))
  have hblocks : blocks = true ↔ row.send.max ≠ row.send.una ∨ EcnHoldBlocksPersist row := by
    simp [blocks, EcnHoldBlocksPersist]
  by_cases blocked : blocks = true
  · have enabled := hblocks.mp blocked
    dsimp only [blocks] at blocked
    exact ⟨seq.FAR, by simp only [blocked, ↓reduceIte], fun _ => rfl, fun h =>
      enabled.elim (fun ne => absurd h.1 ne) (fun held => absurd held h.2.2)⟩
  · have inactive : ¬(row.send.max ≠ row.send.una ∨ EcnHoldBlocksPersist row) :=
      fun h => blocked (hblocks.mpr h)
    have heq : row.send.max = row.send.una := by
      by_contra ne
      exact inactive (Or.inl ne)
    have notHeld : ¬ EcnHoldBlocksPersist row := fun held => inactive (Or.inr held)
    have hb : blocks = false := Bool.eq_false_iff.mpr blocked
    dsimp only [blocks] at hb
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨u, hu, huv⟩ := TcpLayerTopTimersPlan.unsent_total bR bM eR eM row
    rw [hu, bind_ok]
    by_cases hu0 : row.send_buffer.len.val - (row.incarnation.send.next.val - row.incarnation.send.una.val) = 0
    · have hu_eq : u = 0#u64 := UScalar.eq_of_val_eq (by simpa [huv] using hu0)
      exact ⟨seq.FAR, by simp [hu_eq], fun _ => rfl, fun h => by have positive := h.2.1; omega⟩
    · have hu_ne : u ≠ 0#u64 := fun h => hu0 (by rw [← huv, h]; rfl)
      simp only [hu_ne, ↓reduceIte]
      rw [seq_reached_eq, bind_ok]
      by_cases hd : row.incarnation.ecn.timer_hold = true ∧ row.incarnation.timers.persist ≠ seq.FAR ∧
          row.incarnation.timers.persist.val ≤ now.val
      · have hlt_f : row.incarnation.timers.persist.val < seq.FAR.val := by
          have hb := u64_val_le_far row.incarnation.timers.persist
          have hne_v : row.incarnation.timers.persist.val ≠ seq.FAR.val :=
            fun hv => hd.2.1 (UScalar.eq_of_val_eq hv)
          omega
        have hdue : (row.incarnation.ecn.timer_hold && decide (row.incarnation.timers.persist.val ≤ now.val ∧
            row.incarnation.timers.persist.val < seq.FAR.val)) = true := by
          simp [hd.1, hd.2.2, hlt_f]
        rw [ite_eq_left hdue]
        exact ⟨row.incarnation.timers.retransmit, rfl,
          fun h => by
            rcases h with h1 | h2 | h3
            · exact absurd heq h1
            · exact absurd h2 hu0
            · exact absurd h3 notHeld,
          fun _ => ⟨fun _ => rfl, fun hn => absurd ⟨hd.1, hd.2.1⟩ hn,
            fun ⟨_, hlt⟩ => absurd hd.2.2 (by omega)⟩⟩
      have hndue : ¬ (row.incarnation.ecn.timer_hold && decide (row.incarnation.timers.persist.val ≤ now.val ∧
          row.incarnation.timers.persist.val < seq.FAR.val)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        rintro ⟨h1, h3, h2⟩
        exact hd ⟨h1, fun hf => by rw [hf] at h2; exact Nat.lt_irrefl _ h2, h3⟩
      rw [ite_eq_right hndue]
      by_cases hpf : row.incarnation.timers.persist = seq.FAR ∨ row.incarnation.timers.persist.val ≤ now.val
      · have hcond_b : (decide (row.incarnation.timers.persist = seq.FAR) ||
            decide (row.incarnation.timers.persist.val ≤ now.val ∧ row.incarnation.timers.persist.val < seq.FAR.val)) = true := by
          rcases hpf with hfar | hle
          · simp [hfar]
          · by_cases hf : row.incarnation.timers.persist = seq.FAR
            · simp [hf]
            · have hlt_f : row.incarnation.timers.persist.val < seq.FAR.val := by
                have hb := u64_val_le_far row.incarnation.timers.persist
                have hne_v : row.incarnation.timers.persist.val ≠ seq.FAR.val := fun hv => hf (UScalar.eq_of_val_eq hv)
                omega
              simp [hle, hlt_f]
        rw [ite_eq_left hcond_b]
        obtain ⟨r, hr, hrv⟩ := persist_ms_spec bR bM eR eM row
        rw [hr, bind_ok]
        simp only [lift, bind_ok]
        exact ⟨core.num.U64.saturating_add now r, rfl,
          fun h => by
            rcases h with h1 | h2 | h3
            · exact absurd heq h1
            · exact absurd h2 hu0
            · exact absurd h3 notHeld,
          fun _ => ⟨fun hd' => absurd hd' hd, fun _ _ => by rw [u64_sat_add_val, hrv], fun ⟨hnf, hlt⟩ => by
            rcases hpf with hfar | hle
            · exact absurd hfar hnf
            · omega⟩⟩
      · push Not at hpf
        have hcond_f : ¬ ((decide (row.incarnation.timers.persist = seq.FAR) ||
            decide (row.incarnation.timers.persist.val ≤ now.val ∧ row.incarnation.timers.persist.val < seq.FAR.val)) = true) := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]
          rintro (h1 | ⟨h2, _⟩)
          · exact hpf.1 h1
          · omega
        rw [ite_eq_right hcond_f]
        exact ⟨row.incarnation.timers.persist, rfl,
          fun h => by
            rcases h with h1 | h2 | h3
            · exact absurd heq h1
            · exact absurd h2 hu0
            · exact absurd h3 notHeld,
          fun _ => ⟨fun hd' => absurd hd' hd, fun _ h => by rcases h with h1 | h2; exact absurd h1 hpf.1; omega,
            fun _ => rfl⟩⟩


theorem hold_spec_with_timestamp_wake {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64)
    (hprev_pers : row.incarnation.timers.persist ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ now.val ∧ min (t_arm + 1) seq.FAR.val ≤ row.incarnation.timers.persist.val)
    (hrt_floor : row.incarnation.ecn.timer_hold = true → row.incarnation.timers.retransmit ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ now.val ∧ min (t_arm + 1) seq.FAR.val ≤ row.incarnation.timers.retransmit.val)
    (hrto_lo : 1 ≤ row.incarnation.rtt.rto.val) :
    ∃ p' w' : U64,
      output.Conn.hold bR bM eR eM row now =
        ok { row with incarnation.timers := { row.incarnation.timers with persist := p', wake := w' } } ∧
      w'.val = min row.incarnation.timers.retransmit.val
        (min row.incarnation.timers.ack.val (min row.incarnation.timers.time_wait.val (min p'.val row.incarnation.timers.idle.val))) ∧
      (p' ≠ seq.FAR → ∃ t_arm, t_arm ≤ now.val ∧ min (t_arm + 1) seq.FAR.val ≤ p'.val) ∧
      (row.incarnation.send.max = row.incarnation.send.una ∧
        0 < row.send_buffer.len.val - (row.incarnation.send.next.val - row.incarnation.send.una.val) ∧
        ¬ EcnHoldBlocksPersist row →
        p' ≠ seq.FAR ∨
          (row.incarnation.ecn.timer_hold = true ∧ row.incarnation.timers.retransmit = seq.FAR) ∨
          seq.FAR.val ≤ now.val + max 1000 row.incarnation.rtt.rto.val) ∧
      (p' ≠ seq.FAR → row.incarnation.send.max ≠ row.incarnation.send.una →
        row.incarnation.agreed.stamps = .On ∧ p' = core.num.U64.saturating_add now 1#u64 ∧
        ∃ room, output.Conn.ts_byte_room bR bM eR eM row = ok room ∧
          (room = 0#u64 ∨ room < row.incarnation.agreed.send_mss)) := by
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
  have delayBound : persistDelay row ≤ max 1000 row.incarnation.rtt.rto.val := by
    unfold persistDelay
    exact (Nat.min_le_left _ _).trans (Nat.le_max_right _ _)
  set row1 : conn.Conn B E := { row with incarnation.timers := { row.incarnation.timers with persist := p1 } }
  set stOn : Bool := match row.incarnation.agreed.stamps with | .On => true | .Off => false
  have hrow1_st : { row1 with incarnation.agreed := { row1.incarnation.agreed with stamps := row.incarnation.agreed.stamps } } = row1 := rfl
  obtain ⟨room, hroom⟩ := TcpLayerTopTimersPlan.ts_byte_room_total bR bM eR eM row1
  set next_ms : U64 := core.num.U64.saturating_add now 1#u64
  have hnm_v : next_ms.val = min (now.val + 1) seq.FAR.val := by
    simpa [next_ms] using u64_sat_add_val now 1#u64
  have hp1_floor : p1 ≠ seq.FAR → ∃ t_arm, t_arm ≤ now.val ∧ min (t_arm + 1) seq.FAR.val ≤ p1.val := by
    intro hne
    by_cases hcond : row.incarnation.send.max = row.incarnation.send.una ∧
        0 < row.send_buffer.len.val - (row.incarnation.send.next.val - row.incarnation.send.una.val) ∧
        ¬ EcnHoldBlocksPersist row
    · by_cases hpf : row.incarnation.timers.persist = seq.FAR ∨ row.incarnation.timers.persist.val ≤ now.val
      · by_cases hd : row.incarnation.ecn.timer_hold = true ∧ row.incarnation.timers.persist ≠ seq.FAR
        · have hrt := (hp1_on hcond).1 ⟨hd.1, hd.2, hpf.resolve_left hd.2⟩
          rw [hrt] at hne ⊢; exact hrt_floor hd.1 hne
        have hv := (hp1_on hcond).2.1 hd hpf
        refine ⟨now.val, le_refl _, ?_⟩
        have hfar_pos : 1 ≤ seq.FAR.val := by rw [seq_FAR_nat]; decide
        omega
      · push Not at hpf
        rw [(hp1_on hcond).2.2 ⟨hpf.1, hpf.2⟩]; exact hprev_pers hpf.1
    · have hdisj : row.incarnation.send.max ≠ row.incarnation.send.una ∨
          row.send_buffer.len.val - (row.incarnation.send.next.val - row.incarnation.send.una.val) = 0 ∨
          EcnHoldBlocksPersist row := by
        by_cases h1 : row.incarnation.send.max = row.incarnation.send.una
        · by_cases hold : EcnHoldBlocksPersist row
          · exact Or.inr (Or.inr hold)
          · exact Or.inr (Or.inl (by by_contra h2; exact hcond ⟨h1, by omega, hold⟩))
        · exact Or.inl h1
      exact absurd (hp1_off hdisj) hne
  set p2 : U64 := if (stOn && (decide (room = 0#u64) || decide (room < row1.incarnation.agreed.send_mss))) = true
    then (if next_ms < p1 then next_ms else p1) else p1
  obtain ⟨w', hw', hw'v⟩ := timers_settle_spec { row.incarnation.timers with persist := p2 }
  refine ⟨p2, w', ?_, hw'v, ?_, ?_, ?_⟩
  · refine Eq.trans (by
      have hm : ∀ {γ} (m : Result (conn.Stamps × Bool)) (f : conn.Stamps × Bool → Result γ),
          m = ok (row.incarnation.agreed.stamps, stOn) → (do let x ← m; f x) = f (row.incarnation.agreed.stamps, stOn) :=
        fun _ _ h => by rw [h, bind_ok]
      exact hm _ _ (by dsimp only [stOn, row1]; cases row.incarnation.agreed.stamps <;> rfl)) ?_
    simp only [uncurry_apply_pair, hrow1_st, hroom, bind_ok]
    have ht_eq :
        (if (stOn && (decide (room = 0#u64) || decide (room < row1.incarnation.agreed.send_mss))) = true
         then do
           let nm ← lift (core.num.U64.saturating_add now 1#u64)
           let i1 ← if nm < row1.incarnation.timers.persist then ok nm else ok row1.incarnation.timers.persist
           ok { row1.incarnation.timers with persist := i1 }
         else ok row1.incarnation.timers) = ok { row.incarnation.timers with persist := p2 } := by
      by_cases hts : (stOn && (decide (room = 0#u64) || decide (room < row1.incarnation.agreed.send_mss))) = true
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
    by_cases hts : (stOn && (decide (room = 0#u64) || decide (room < row1.incarnation.agreed.send_mss))) = true
    · by_cases hlt : next_ms < p1
      · have hp2_v : p2 = next_ms := by dsimp only [p2]; rw [ite_eq_left hts, ite_eq_left hlt]
        rw [hp2_v]; exact ⟨now.val, le_refl _, by rw [hnm_v]⟩
      · have hp2_v : p2 = p1 := by dsimp only [p2]; rw [ite_eq_left hts, ite_eq_right hlt]
        rw [hp2_v] at hne ⊢; exact hp1_floor hne
    · have hp2_v : p2 = p1 := by dsimp only [p2]; rw [ite_eq_right hts]
      rw [hp2_v] at hne ⊢; exact hp1_floor hne
  · intro hcond
    by_cases hts : (stOn && (decide (room = 0#u64) || decide (room < row1.incarnation.agreed.send_mss))) = true
    · by_cases hlt : next_ms < p1
      · have hp2_v : p2 = next_ms := by dsimp only [p2]; rw [ite_eq_left hts, ite_eq_left hlt]
        have hltv : next_ms.val < p1.val := by simpa [UScalar.lt_equiv] using hlt
        left; rw [hp2_v]; intro hf; rw [hf] at hltv
        have := u64_val_le_far p1; omega
      · have hp2_v : p2 = p1 := by dsimp only [p2]; rw [ite_eq_left hts, ite_eq_right hlt]
        rw [hp2_v]
        by_cases hpf : row.incarnation.timers.persist = seq.FAR ∨ row.incarnation.timers.persist.val ≤ now.val
        · by_cases hd : row.incarnation.ecn.timer_hold = true ∧ row.incarnation.timers.persist ≠ seq.FAR
          · have hrt := (hp1_on hcond).1 ⟨hd.1, hd.2, hpf.resolve_left hd.2⟩
            by_cases rf : row.incarnation.timers.retransmit = seq.FAR
            · exact Or.inr (Or.inl ⟨hd.1, rf⟩)
            · exact Or.inl (by rw [hrt]; exact rf)
          have hv := (hp1_on hcond).2.1 hd hpf
          by_cases hsat : seq.FAR.val ≤ now.val + max 1000 row.incarnation.rtt.rto.val
          · exact Or.inr (Or.inr hsat)
          · left; intro hf; rw [hf] at hv; omega
        · push Not at hpf
          left; rw [(hp1_on hcond).2.2 ⟨hpf.1, hpf.2⟩]; exact hpf.1
    · have hp2_v : p2 = p1 := by dsimp only [p2]; rw [ite_eq_right hts]
      rw [hp2_v]
      by_cases hpf : row.incarnation.timers.persist = seq.FAR ∨ row.incarnation.timers.persist.val ≤ now.val
      · by_cases hd : row.incarnation.ecn.timer_hold = true ∧ row.incarnation.timers.persist ≠ seq.FAR
        · have hrt := (hp1_on hcond).1 ⟨hd.1, hd.2, hpf.resolve_left hd.2⟩
          by_cases rf : row.incarnation.timers.retransmit = seq.FAR
          · exact Or.inr (Or.inl ⟨hd.1, rf⟩)
          · exact Or.inl (by rw [hrt]; exact rf)
        have hv := (hp1_on hcond).2.1 hd hpf
        by_cases hsat : seq.FAR.val ≤ now.val + max 1000 row.incarnation.rtt.rto.val
        · exact Or.inr (Or.inr hsat)
        · left; intro hf; rw [hf] at hv; omega
      · push Not at hpf
        left; rw [(hp1_on hcond).2.2 ⟨hpf.1, hpf.2⟩]; exact hpf.1
  · intro finite ahead
    have noPersist : p1 = seq.FAR := hp1_off (Or.inl ahead)
    by_cases capped : (stOn && (decide (room = 0#u64) || decide (room < row1.incarnation.agreed.send_mss))) = true
    · by_cases earlier : next_ms < p1
      · have retry : p2 = next_ms := by dsimp only [p2]; rw [ite_eq_left capped, ite_eq_left earlier]
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at capped
        have stamps : row.incarnation.agreed.stamps = .On := by
          cases h : row.incarnation.agreed.stamps <;> simp [stOn, h] at capped ⊢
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
    (hprev_pers : row.incarnation.timers.persist ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ now.val ∧ min (t_arm + 1) seq.FAR.val ≤ row.incarnation.timers.persist.val)
    (hrt_floor : row.incarnation.ecn.timer_hold = true → row.incarnation.timers.retransmit ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ now.val ∧ min (t_arm + 1) seq.FAR.val ≤ row.incarnation.timers.retransmit.val)
    (hrto_lo : 1 ≤ row.incarnation.rtt.rto.val) :
    ∃ p' w' : U64,
      output.Conn.hold bR bM eR eM row now =
        ok { row with incarnation.timers := { row.incarnation.timers with persist := p', wake := w' } } ∧
      w'.val = min row.incarnation.timers.retransmit.val
        (min row.incarnation.timers.ack.val (min row.incarnation.timers.time_wait.val (min p'.val row.incarnation.timers.idle.val))) ∧
      (p' ≠ seq.FAR → ∃ t_arm, t_arm ≤ now.val ∧ min (t_arm + 1) seq.FAR.val ≤ p'.val) ∧
      (row.incarnation.send.max = row.incarnation.send.una ∧
        0 < row.send_buffer.len.val - (row.incarnation.send.next.val - row.incarnation.send.una.val) ∧
        ¬ EcnHoldBlocksPersist row →
        p' ≠ seq.FAR ∨
          (row.incarnation.ecn.timer_hold = true ∧ row.incarnation.timers.retransmit = seq.FAR) ∨
          seq.FAR.val ≤ now.val + max 1000 row.incarnation.rtt.rto.val) := by
  obtain ⟨persist, wake, result, settled, floor, armed, _⟩ :=
    hold_spec_with_timestamp_wake bR bM eR eM row now hprev_pers hrt_floor hrto_lo
  exact ⟨persist, wake, result, settled, floor, armed⟩

/-- A finite hold wake with the cursor still past UNA is the timestamp
byte-cap retry at the next clock millisecond. -/
theorem hold_timestamp_wake {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64)
    (hprev_pers : row.incarnation.timers.persist ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ now.val ∧ min (t_arm + 1) seq.FAR.val ≤ row.incarnation.timers.persist.val)
    (hrt_floor : row.incarnation.ecn.timer_hold = true → row.incarnation.timers.retransmit ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ now.val ∧ min (t_arm + 1) seq.FAR.val ≤ row.incarnation.timers.retransmit.val)
    (hrto_lo : 1 ≤ row.incarnation.rtt.rto.val) :
    ∃ p' w' : U64,
      output.Conn.hold bR bM eR eM row now =
        ok { row with incarnation.timers := { row.incarnation.timers with persist := p', wake := w' } } ∧
      (p' ≠ seq.FAR → row.incarnation.send.max ≠ row.incarnation.send.una →
        row.incarnation.agreed.stamps = .On ∧ p' = core.num.U64.saturating_add now 1#u64 ∧
        ∃ room, output.Conn.ts_byte_room bR bM eR eM row = ok room ∧
          (room = 0#u64 ∨ room < row.incarnation.agreed.send_mss)) := by
  obtain ⟨persist, wake, result, _, _, _, timestamp⟩ :=
    hold_spec_with_timestamp_wake bR bM eR eM row now hprev_pers hrt_floor hrto_lo
  exact ⟨persist, wake, result, timestamp⟩


/-- A denied retransmission falls back to the actual pure acknowledgment planner.
The no-acknowledgment case clears the owed flag; a selected acknowledgment uses
the same clock update and builder as normal output. -/
theorem plan_row_denied_shape {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (initial seated row checked : conn.Conn B E) (key : Array U8 32#usize)
    (built : output.Built) (now : U64) (seats : Bool) (plan : output.Plan)
    (syn : user.Conn.syn_unsent bR bM eR eM initial = ok seats)
    (selected : (if seats then seat_syn_iss bR bM eR eM initial key now else ok initial) = ok seated)
    (planned : output.Conn.plan bR bM eR eM seated = ok (.Segment plan))
    (continued :
      (¬plan.text > 0#u64 ∧ seated = row) ∨
        (plan.text > 0#u64 ∧ ∃ idle rto : U64,
          seq.sub0 now seated.incarnation.last_send = ok idle ∧
          conn.Conn.rto_ms bR bM eR eM seated = ok rto ∧
          ((¬idle > rto ∧ seated = row) ∨
            (idle > rto ∧ output.Conn.restart_after_idle bR bM eR eM seated now = ok (false, row)))))
    (earlier : plan.seq < row.incarnation.send.max)
    (occupies : ((plan.text > 0#u64) || ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8)) = true)
    (denied : arrive.Conn.retransmission_allowed bR bM eR eM row plan.flags now = ok (false, checked)) :
    let reached : Prop := row.incarnation.timers.persist.val ≤ now.val ∧ row.incarnation.timers.persist.val < seq.FAR.val
    ∃ wake : U64,
      (reached → wake.val = min row.incarnation.timers.retransmit.val
        (min row.incarnation.timers.ack.val (min row.incarnation.timers.time_wait.val (min seq.FAR.val row.incarnation.timers.idle.val)))) ∧
      (¬ reached → wake = row.incarnation.timers.wake) ∧
      let current := { row with
        incarnation.resend := conn.Resend.No
        incarnation.timers := { row.incarnation.timers with
          persist := if reached then seq.FAR else row.incarnation.timers.persist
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
  obtain ⟨allow, after, run, whenDenied, _⟩ :=
    TcpLayerRetransAllowed.retransmission_allowed_spec bR bM eR eM row plan.flags now
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (run.symm.trans denied))
  have checkedShape := (whenDenied rfl).2
  cases checkedShape
  dsimp only
  have liftClock :
      (if now > row.now then ok now else ok row.now) =
        ok (if now > row.now then now else row.now) := by
    split <;> rfl
  have operational : plan_row bR bM eR eM initial key built now = (do
      let hit ← seq.reached row.incarnation.timers.persist now
      let timers ← if hit then conn.Timers.settle { row.incarnation.timers with persist := seq.FAR }
        else ok row.incarnation.timers
      let current := { row with incarnation.resend := conn.Resend.No, incarnation.timers := timers }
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
    dsimp only
    rcases continued with ⟨noText, rfl⟩ | ⟨hasText, idle, rto, idleRun, rtoRun, continued⟩
    case' inl => rw [ite_eq_right noText]
    case' inr =>
      rw [ite_eq_left hasText, idleRun, bind_ok, rtoRun, bind_ok]
      rcases continued with ⟨notDue, rfl⟩ | ⟨due, restarted⟩
      case' inl => rw [ite_eq_right notDue]
      case' inr => simp only [due, ↓reduceIte, restarted, bind_ok, uncurry_apply_pair, Bool.false_eq_true]
    all_goals
      simp only [earlier, ↓reduceIte, lift, bind_ok, occupies, denied, uncurry_apply_pair]
      simp only [Bool.false_eq_true, ↓reduceIte, liftClock, bind_ok]
      rfl
  by_cases hit : row.incarnation.timers.persist.val ≤ now.val ∧ row.incarnation.timers.persist.val < seq.FAR.val
  · obtain ⟨wake, settled, wakeEq⟩ := timers_settle_spec { row.incarnation.timers with persist := seq.FAR }
    refine ⟨wake, fun _ => wakeEq, fun absent => False.elim (absent hit), ?_⟩
    rw [operational, seq_reached_eq, bind_ok]
    simp [hit, settled]
  · refine ⟨row.incarnation.timers.wake, fun present => False.elim (hit present), fun _ => rfl, ?_⟩
    rw [operational, seq_reached_eq, bind_ok]
    simp [hit]

/-- Holding output retains the flight timer and the initial sequence selection. -/
private theorem hold_keeps_selection {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row after : conn.Conn B E) (now : U64)
    (run : output.Conn.hold bR bM eR eM row now = ok after) :
    after.incarnation.timers.retransmit = row.incarnation.timers.retransmit ∧
      after.incarnation.isn = row.incarnation.isn ∧
      after.incarnation.ends = row.incarnation.ends ∧
      after.incarnation.send = row.incarnation.send ∧
      after.incarnation.state = row.incarnation.state ∧
      after.incarnation.isn_chosen_at = row.incarnation.isn_chosen_at ∧
      after.reopen = row.reopen := by
  unfold output.Conn.hold at run
  obtain ⟨persist, armed, _, _⟩ := arm_persist_spec bR bM eR eM row now
  rw [armed, bind_ok] at run
  obtain ⟨⟨stamps, on⟩, _, run⟩ := bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨room, _, run⟩ := bind_ok_inv run
  obtain ⟨timers, selected, run⟩ := bind_ok_inv run
  have retained : timers.retransmit = row.incarnation.timers.retransmit := by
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
  exact ⟨retained, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Planning retains or seats the fresh ISS even when the row has no packet ready. -/
theorem plan_row_result_with_iss {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row after : conn.Conn B E) (key : Array U8 32#usize)
    (built built' : output.Built) (now : U64) (flags : U8)
    (run : plan_row bR bM eR eM row key built now = ok (flags, after, built')) :
    after.incarnation.timers.retransmit = row.incarnation.timers.retransmit ∧
      (flags = 0#u8 ∨ (flags = 1#u8 ∧ now.val ≤ after.now.val) ∨ flags = PLAN_AGAIN) ∧
      after.reopen = row.reopen ∧
      (FirstSynPending after → FirstSynPending row) ∧
      (∀ cutoff : Nat, now.val ≤ cutoff → row.reopen.from_tw = false →
        (row.incarnation.isn = .Seated → FirstSynPending row →
          FreshIssSelected key row ∧ row.incarnation.isn_chosen_at.val ≤ cutoff) →
        after.incarnation.isn = .Seated → FirstSynPending after →
        FreshIssSelected key after ∧ after.incarnation.isn_chosen_at.val ≤ cutoff) := by
  let preserves (next : conn.Conn B E) : Prop :=
    next.reopen = row.reopen ∧
    (FirstSynPending next → FirstSynPending row) ∧
    ∀ cutoff : Nat, now.val ≤ cutoff → row.reopen.from_tw = false →
      (row.incarnation.isn = .Seated → FirstSynPending row →
        FreshIssSelected key row ∧ row.incarnation.isn_chosen_at.val ≤ cutoff) →
      next.incarnation.isn = .Seated → FirstSynPending next →
      FreshIssSelected key next ∧ next.incarnation.isn_chosen_at.val ≤ cutoff
  have preserveFrame {old next : conn.Conn B E}
      (oldSelected : preserves old)
      (state : next.incarnation.isn = old.incarnation.isn)
      (ends : next.incarnation.ends = old.incarnation.ends)
      (send : next.incarnation.send = old.incarnation.send)
      (phase : next.incarnation.state = old.incarnation.state)
      (clock : next.incarnation.isn_chosen_at = old.incarnation.isn_chosen_at)
      (reopen : next.reopen = old.reopen) :
      preserves next := by
    have pending : FirstSynPending next → FirstSynPending old := by
      unfold FirstSynPending
      rw [phase, send]
      exact id
    refine ⟨reopen.trans oldSelected.1, oldSelected.2.1 ∘ pending,
      fun cutoff before fresh prior seated waiting => ?_⟩
    obtain ⟨formula, time⟩ := oldSelected.2.2 cutoff before fresh prior (state.symm.trans seated) (pending waiting)
    exact ⟨formula.frame ends (congrArg conn.Sending.iss send) clock, by rwa [clock]⟩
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
  obtain ⟨syn, first, run⟩ := bind_ok_inv run
  obtain ⟨selected, selection, run⟩ := bind_ok_inv run
  have ⟨selectedTimer, selectedIss⟩ :
      selected.incarnation.timers.retransmit = row.incarnation.timers.retransmit ∧
      preserves selected := by
    cases syn with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at selection
      obtain rfl := ok_inj selection
      exact ⟨rfl, rfl, id, fun _ _ _ prior => prior⟩
    | true =>
      simp only [↓reduceIte] at selection
      obtain ⟨_, _, seated, seatedRun, _, _, _, _, _, seatedEq⟩ :=
        seat_syn_iss_spec bR bM eR eM row key now
      obtain rfl := ok_inj (seatedRun.symm.trans selection)
      rw [syn_unsent_spec] at first
      have pending : FirstSynPending row := by
        classical
        exact (of_decide_eq_true (ok_inj first)).2
      refine ⟨by rw [seatedEq], by rw [seatedEq], fun _ => pending, fun _ before fresh _ _ _ => ?_⟩
      obtain ⟨formula, chosenAt⟩ := freshIssSelected_of_seat bR bM eR eM fresh selection
      exact ⟨formula, by rwa [chosenAt]⟩
  obtain ⟨plan, _, run⟩ := bind_ok_inv run
  cases plan with
  | Nothing =>
    obtain ⟨rfl, rfl, _⟩ := Prod.mk.inj (ok_inj run)
    exact ⟨selectedTimer, Or.inl rfl, selectedIss⟩
  | Held =>
    obtain ⟨held, heldRun, finished⟩ := bind_ok_inv run
    obtain ⟨rfl, rfl, _⟩ := Prod.mk.inj (ok_inj finished)
    obtain ⟨timer, state, ends, send, phase, clock, reopen⟩ := hold_keeps_selection bR bM eR eM _ _ now heldRun
    exact ⟨timer.trans selectedTimer, Or.inl rfl, preserveFrame selectedIss state ends send phase clock reopen⟩
  | Segment plan =>
    dsimp only at run
    by_cases hasText : plan.text > 0#u64
    case' neg =>
      rw [ite_eq_right hasText] at run
      let restarted := selected
      have unchanged : restarted = selected := rfl
      rw [← unchanged] at run
      have restartedTimer : restarted.incarnation.timers.retransmit = row.incarnation.timers.retransmit :=
        selectedTimer
      have restartedIss := selectedIss
    case' pos =>
      rw [ite_eq_left hasText] at run
      obtain ⟨idle, _, run⟩ := bind_ok_inv run
      obtain ⟨rto, _, run⟩ := bind_ok_inv run
      by_cases idleDue : idle > rto
      case' neg =>
        rw [ite_eq_right idleDue] at run
        let restarted := selected
        have unchanged : restarted = selected := rfl
        rw [← unchanged] at run
        have restartedTimer : restarted.incarnation.timers.retransmit = row.incarnation.timers.retransmit :=
          selectedTimer
        have restartedIss := selectedIss
      case' pos =>
        rw [ite_eq_left idleDue] at run
        obtain ⟨⟨again, restarted⟩, restartRun, run⟩ := bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        have ⟨restartedTimer, restartedIss⟩ :
            restarted.incarnation.timers.retransmit = row.incarnation.timers.retransmit ∧
            preserves restarted := by
          unfold output.Conn.restart_after_idle at restartRun
          obtain ⟨_, _, restartRun⟩ := bind_ok_inv restartRun
          obtain ⟨_, _, restartRun⟩ := bind_ok_inv restartRun
          obtain ⟨⟨_, _⟩, _, restartRun⟩ := bind_ok_inv restartRun
          simp only [uncurry_apply_pair] at restartRun
          obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj restartRun)
          exact ⟨selectedTimer, selectedIss⟩
        by_cases retry : again = true
        case' neg =>
          rw [ite_eq_right retry] at run
        case' pos =>
          rw [ite_eq_left retry] at run
          obtain ⟨rfl, rfl, _⟩ := Prod.mk.inj (ok_inj run)
          exact ⟨restartedTimer, Or.inr (Or.inr rfl), restartedIss⟩
    all_goals
      have builtFacts (current : conn.Conn B E) (clock : U64)
          (timer : current.incarnation.timers.retransmit = row.incarnation.timers.retransmit)
          (iss : preserves current)
          (clockOk : now.val ≤ clock.val) (chosen : output.Plan)
          (builtRun : (do
            let output ← output.Conn.build bR bM eR eM { current with now := clock } chosen
            match output with
            | none => ok (0#u8, { current with now := clock }, built)
            | some out => ok (1#u8, { current with now := clock }, out)) =
              ok (flags, after, built')) :
          after.incarnation.timers.retransmit = row.incarnation.timers.retransmit ∧
            (flags = 0#u8 ∨ (flags = 1#u8 ∧ now.val ≤ after.now.val) ∨ flags = PLAN_AGAIN) ∧
            preserves after := by
        obtain ⟨output, _, finished⟩ := bind_ok_inv builtRun
        cases output with
        | none =>
          obtain ⟨rfl, rfl, _⟩ := Prod.mk.inj (ok_inj finished)
          exact ⟨timer, Or.inl rfl, iss⟩
        | some output =>
          obtain ⟨rfl, rfl, _⟩ := Prod.mk.inj (ok_inj finished)
          exact ⟨timer, Or.inr (Or.inl ⟨rfl, clockOk⟩),
            iss⟩
      split at run
      · simp only [lift, bind_ok] at run
        split at run
        · obtain ⟨⟨allow, checked⟩, checkedRun, run⟩ := bind_ok_inv run
          simp only [uncurry_apply_pair] at run
          obtain ⟨actualAllow, actual, actualRun, denied, allowed⟩ :=
            TcpLayerRetransAllowed.retransmission_allowed_spec bR bM eR eM restarted plan.flags now
          obtain ⟨sameAllow, sameRow⟩ := Prod.mk.inj (ok_inj (actualRun.symm.trans checkedRun))
          subst actualAllow
          subst actual
          have ⟨checkedTimer, checkedIss⟩ :
              checked.incarnation.timers.retransmit = restarted.incarnation.timers.retransmit ∧
              preserves checked := by
            cases allow with
            | false => rw [(denied rfl).2]; exact ⟨rfl, restartedIss⟩
            | true => rw [(allowed rfl).1]; exact ⟨rfl, restartedIss⟩
          cases allow with
          | true =>
            simp only [↓reduceIte] at run
            obtain ⟨clock, time, finished⟩ := bind_ok_inv run
            exact builtFacts checked clock (checkedTimer.trans restartedTimer) checkedIss
              (chooseClock checked clock time) plan finished
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at run
            obtain ⟨hit, _, finished⟩ := bind_ok_inv run
            obtain ⟨timers, selectedTimers, finished⟩ := bind_ok_inv finished
            have timerEq : timers.retransmit = checked.incarnation.timers.retransmit := by
              cases hit with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at selectedTimers
                obtain rfl := ok_inj selectedTimers
                rfl
              | true =>
                simp only [↓reduceIte] at selectedTimers
                obtain ⟨wake, settled, _⟩ := timers_settle_spec { checked.incarnation.timers with persist := seq.FAR }
                obtain rfl := ok_inj (settled.symm.trans selectedTimers)
                rfl
            obtain ⟨ack, _, finished⟩ := bind_ok_inv finished
            cases ack with
            | none =>
              obtain ⟨rfl, rfl, _⟩ := Prod.mk.inj (ok_inj finished)
              exact ⟨timerEq.trans (checkedTimer.trans restartedTimer), Or.inl rfl,
                checkedIss⟩
            | some ack =>
              obtain ⟨clock, time, finished⟩ := bind_ok_inv finished
              exact builtFacts { checked with incarnation.timers := timers } clock
                (timerEq.trans (checkedTimer.trans restartedTimer))
                (checkedIss) (chooseClock checked clock time) ack finished
        · obtain ⟨clock, time, finished⟩ := bind_ok_inv run
          exact builtFacts restarted clock restartedTimer restartedIss (chooseClock restarted clock time) plan finished
      · obtain ⟨clock, time, finished⟩ := bind_ok_inv run
        exact builtFacts restarted clock restartedTimer restartedIss (chooseClock restarted clock time) plan finished

/-- Planning keeps the host's fresh-ISS invariant: a row it seats is selected
from `key` at the planner clock, and a row already seated keeps its selection. -/
theorem freshIsnClock_of_plan_row {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {row after : conn.Conn B E} {key : Array U8 32#usize}
    {built built' : output.Built} {now : U64} {flags : U8} {c c' : U64}
    (run : plan_row bR bM eR eM row key built now = ok (flags, after, built'))
    (prior : TcpLayerTopInv.FreshIsnClock key row c) (hc : c.val ≤ c'.val) (hn : now.val ≤ c'.val) :
    TcpLayerTopInv.FreshIsnClock key after c' := by
  obtain ⟨_, _, reopen, _, choice⟩ := plan_row_result_with_iss bR bM eR eM row after key built built' now flags run
  intro f seated pending
  have fr : row.reopen.from_tw = false := by rw [← reopen]; exact f
  exact choice c'.val hn fr (fun s p => let ⟨a, b⟩ := prior fr s p; ⟨a, Nat.le_trans b hc⟩) seated pending

/-- The native planner runs that produced a prepared row. -/
def PreparedPlanRuns {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (before after : conn.Conn Bf Rn) (key : Array U8 32#usize)
    (built built' : output.Built) (clock : U64) (flags : U8) : Prop :=
  let plan := plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst
  plan before key built clock = ok (flags, after, built') ∨
    ∃ middle middleBuilt,
      plan before key built clock = ok (PLAN_AGAIN, middle, middleBuilt) ∧
      plan middle key middleBuilt clock = ok (flags, after, built')

theorem PreparedPlanRuns.last_run {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {before after : conn.Conn Bf Rn} {key : Array U8 32#usize}
    {built built' : output.Built} {clock : U64} {flags : U8}
    (runs : PreparedPlanRuns mem before after key built built' clock flags) :
    ∃ finalRow finalBuilt,
      plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        finalRow key finalBuilt clock = ok (flags, after, built') := by
  rcases runs with single | ⟨middle, middleBuilt, _, last⟩
  · exact ⟨before, built, single⟩
  · exact ⟨middle, middleBuilt, last⟩

/-- The prepared row keeps the native fresh ISS and its time bound through a planner retry. -/
theorem PreparedPlanRuns.fresh_iss {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {before after : conn.Conn Bf Rn} {key : Array U8 32#usize}
    {built built' : output.Built} {clock : U64} {flags : U8}
    (runs : PreparedPlanRuns mem before after key built built' clock flags)
    {cutoff : Nat} (clockLe : clock.val ≤ cutoff) (fresh : after.reopen.from_tw = false)
    (prior : before.incarnation.isn = .Seated → FirstSynPending before →
      FreshIssSelected key before ∧ before.incarnation.isn_chosen_at.val ≤ cutoff)
    (seated : after.incarnation.isn = .Seated) (pending : FirstSynPending after) :
    FreshIssSelected key after ∧ after.incarnation.isn_chosen_at.val ≤ cutoff := by
  have preserve {source target : conn.Conn Bf Rn} {input output : output.Built} {code : U8}
      (run : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        source key input clock = ok (code, target, output)) :=
    (plan_row_result_with_iss
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      source target key input output clock code run).2.2
  rcases runs with single | ⟨middle, middleBuilt, first, last⟩
  · obtain ⟨reopen, _, choice⟩ := preserve single
    exact choice cutoff clockLe (by rwa [← reopen]) prior seated pending
  · obtain ⟨reopenFirst, _, choiceFirst⟩ := preserve first
    obtain ⟨reopenLast, _, choiceLast⟩ := preserve last
    have freshMiddle : middle.reopen.from_tw = false := by rwa [← reopenLast]
    have freshBefore : before.reopen.from_tw = false := by rwa [← reopenFirst]
    exact choiceLast cutoff clockLe freshMiddle (choiceFirst cutoff clockLe freshBefore prior) seated pending

#print axioms PreparedPlanRuns.fresh_iss

/-- Planning retains the armed flight timer and every selected packet is built at the planner clock or later. -/
theorem plan_row_result {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row after : conn.Conn B E) (key : Array U8 32#usize)
    (built built' : output.Built) (now : U64) (flags : U8)
    (run : plan_row bR bM eR eM row key built now = ok (flags, after, built')) :
    after.incarnation.timers.retransmit = row.incarnation.timers.retransmit ∧
      (flags = 0#u8 ∨ (flags = 1#u8 ∧ now.val ≤ after.now.val) ∨ flags = PLAN_AGAIN) := by
  have facts := plan_row_result_with_iss bR bM eR eM row after key built built' now flags run
  exact ⟨facts.1, facts.2.1⟩

/-- Planning, holding and denial retain the previously armed flight timer. -/
theorem plan_row_retransmit_eq {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row after : conn.Conn B E) (key : Array U8 32#usize)
    (built built' : output.Built) (now : U64) (flags : U8)
    (run : plan_row bR bM eR eM row key built now = ok (flags, after, built')) :
    after.incarnation.timers.retransmit = row.incarnation.timers.retransmit :=
  (plan_row_result bR bM eR eM row after key built built' now flags run).1

#print axioms hold_keeps_selection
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
