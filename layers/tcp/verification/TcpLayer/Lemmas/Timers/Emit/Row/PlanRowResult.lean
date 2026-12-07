import Endpoints
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.Progress
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Isn
import TcpLayer.Lemmas.RetransAllowed
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Emit.Row.HoldSpecWithTimestampWake
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Effect.Seq.Lt32
import TcpLayer.Effect.Seq.Wire
import TcpLayer.Effect.Tcp.AddressesOf
import TcpLayer.Effect.Tcp.PlanRow
import TcpLayer.Effect.Tcp.SeatSynIss
import TcpLayer.Effect.Tcp.TsOffset

open Aeneas Aeneas.Std Result ControlFlow
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)
open TcpLayerTopTimersTickRow

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersEmitRow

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
    simp only [TcpEffect.addresses_of_eq, fictionet_core.addresses.Address.v4, tcpCoreAddrOf]
    simp [lift]
  | V6 s d =>
    simp only [TcpEffect.addresses_of_eq, fictionet_core.addresses.Address.v6, tcpCoreAddrOf]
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
  simp only [TcpEffect.ts_offset_eq]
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
  simp only [TcpEffect.seat_syn_iss_eq]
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
        rw [TcpEffect.wire_eq]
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
        rw [TcpEffect.lt32_eq]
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
  have hcy_v : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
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
    simp only [TcpEffect.plan_row_eq]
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
  · obtain ⟨wake, settled, wakeEq⟩ := TcpEffect.settle_exists { row.incarnation.timers with persist := seq.FAR }
    refine ⟨wake, fun _ => wakeEq, fun absent => False.elim (absent hit), ?_⟩
    rw [operational, TcpLayerTier1.seq_reached_eq, bind_ok]
    simp [hit, settled]
  · refine ⟨row.incarnation.timers.wake, fun present => False.elim (hit present), fun _ => rfl, ?_⟩
    rw [operational, TcpLayerTier1.seq_reached_eq, bind_ok]
    simp [hit]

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
  simp only [TcpEffect.plan_row_eq] at run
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
                obtain ⟨wake, settled, _⟩ := TcpEffect.settle_exists { checked.incarnation.timers with persist := seq.FAR }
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

#print axioms plan_row_result
#print axioms plan_row_denied_shape

#print axioms isn_spec
#print axioms ts_offset_spec
#print axioms seat_syn_iss_spec
end TcpLayerTopTimersEmitRow
