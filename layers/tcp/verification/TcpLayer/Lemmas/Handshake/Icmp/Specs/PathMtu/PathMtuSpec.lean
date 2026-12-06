import CodecMeaning
import TcpProtoSpec.Progress
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Congestion.LoweredBeforeDataSpec
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Handshake.Icmp.Specs.PathMtu.CongestionLeSmssCap
import TcpLayer.Lemmas.Handshake.Icmp.Specs.Quoted
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Icmp.Constants
import TcpLayer.Effect.Seq.Min64

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeArriveDispatch
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeIcmpSpecs

/-- Quoted length presented to the IPv4 legacy plateau table by the native writer. -/
def legacyPathMtuInput {B E : Type} (row : conn.Conn B E) (total ihl : U16) : U64 :=
  let options := match row.agreed.stamps with | .Off => 0#u64 | .On => arrive.TIMESTAMPS_LEN
  let send := core.num.U64.saturating_add row.agreed.send_mss options
  let raw := if row.send_cold.path_mss < send then row.send_cold.path_mss else send
  let current := core.num.U64.saturating_add raw 40#u64
  let quoted := core.convert.num.FromU64U16.from total
  if current ≤ quoted then core.num.U64.saturating_sub quoted (core.convert.num.FromU64U16.from ihl)
  else quoted

private def pathMtuLower {B E : Type} (row : conn.Conn B E)
    (pathMss sendMss mss : U64) (owes : Bool) : Result (conn.Conn B E) := do
  let (st, syn) ←
    match row.incarnation.state with
    | .Closed => ok (conn.State.Closed, false)
    | .Listen => ok (conn.State.Listen, false)
    | .SynSent => ok (conn.State.SynSent, false)
    | .SynReceived => ok (conn.State.SynReceived, true)
    | .Established => ok (conn.State.Established, false)
    | .FinWait1 => ok (conn.State.FinWait1, false)
    | .FinWait2 => ok (conn.State.FinWait2, false)
    | .CloseWait => ok (conn.State.CloseWait, false)
    | .Closing => ok (conn.State.Closing, false)
    | .LastAck => ok (conn.State.LastAck, false)
    | .TimeWait => ok (conn.State.TimeWait, false)
  if syn || (row.incarnation.send.una = row.incarnation.send.iss) then
    let cg ← congestion.Congestion.lowered_before_data row.congestion mss
    ok { row with
      owes := owes
      incarnation.state := st
      incarnation.agreed := { row.agreed with send_mss := sendMss }
      incarnation.congestion := cg
      incarnation.send_cold := { row.send_cold with path_mss := pathMss } }
  else
    ok { row with
      owes := owes
      incarnation.state := st
      incarnation.agreed := { row.agreed with send_mss := sendMss }
      incarnation.congestion := { row.congestion with mss := mss }
      incarnation.send_cold := { row.send_cold with path_mss := pathMss } }

/-- Read the selected limit and all three MSS values from the native MTU write. -/
private theorem path_mtu_exact_with_floor {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (mtu : U32) (quoted_total_len quoted_ihl_bytes : U16) :
    ∃ row', icmp.Conn.path_mtu bR bM eR eM row mtu quoted_total_len quoted_ihl_bytes = ok row' ∧
      ((row' = row ∧ pathMtuReject row.ends.network mtu quoted_total_len) ∨
      ∃ reported : U32, (mtu ≠ 0#u32 → reported = mtu) ∧
        (match row.ends.network with | .V4 _ _ => 20 | .V6 _ _ => 40) + 48 ≤ reported.val ∧
        PathMtuWrite row row' reported.val
          (match row.ends.network with | .V4 _ _ => 20 | .V6 _ _ => 40)
          (match row.agreed.stamps with | .Off => 0 | .On => 12) ∧
        (mtu = 0#u32 → quotedNetworkIpv6 row.ends.network = false →
          quoted_total_len ≠ 0#u16 ∧
          icmp.plateau_below (legacyPathMtuInput row quoted_total_len quoted_ihl_bytes) = ok reported)) := by
  unfold icmp.Conn.path_mtu
  have finish_tail : ∀ (room ip opt : U64),
      ip.val ≤ 40 → opt.val ≤ 12 → ip.val + 20 + opt.val < room.val →
      ∃ row',
        (do
          let i2 ← room - ip
          let raw_mss ← i2 - 20#u64
          let i3 ←
            if raw_mss < row.send_cold.path_mss
            then ok raw_mss
            else ok row.send_cold.path_mss
          let mss ← raw_mss - opt
          let (i4, b) ←
            if mss < row.agreed.send_mss
            then ok (mss, true)
            else ok (row.agreed.send_mss, row.owes)
          if mss < row.congestion.mss
          then pathMtuLower row i3 i4 mss b
          else ok { row with
            owes := b,
            incarnation.agreed := { row.agreed with send_mss := i4 },
            incarnation.send_cold := { row.send_cold with path_mss := i3 } }) = ok row' ∧
        PathMtuWrite row row' room.val ip.val opt.val := by
    intro room ip opt hip hopt hgt
    obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (UScalar.sub_spec (x := room) (y := ip) (by scalar_tac))
    obtain ⟨raw_mss, hrm, hrmv⟩ := ok_of_spec (UScalar.sub_spec (x := i2) (y := 20#u64) (by scalar_tac))
    obtain ⟨mss, hmss, hmssv⟩ := ok_of_spec (UScalar.sub_spec (x := raw_mss) (y := opt) (by scalar_tac))
    rw [hi2, bind_ok, hrm, bind_ok]
    let pmss : U64 := if raw_mss < row.send_cold.path_mss then raw_mss else row.send_cold.path_mss
    have hpm : (if raw_mss < row.send_cold.path_mss then ok raw_mss else ok row.send_cold.path_mss) = ok pmss := by
      dsimp only [pmss]; split <;> rfl
    rw [hpm, bind_ok, hmss, bind_ok]
    let ow : Bool := if mss < row.agreed.send_mss then true else row.owes
    let smss : U64 := if mss < row.agreed.send_mss then mss else row.agreed.send_mss
    have hbi4 : (if mss < row.agreed.send_mss then ok (mss, true) else ok (row.agreed.send_mss, row.owes)) = ok (smss, ow) := by
      dsimp only [ow, smss]; split <;> rfl
    rw [hbi4, bind_ok]; simp only [uncurry_apply_pair]
    have hsm_le : smss.val ≤ row.agreed.send_mss.val := by
      dsimp only [smss]; split <;> rename_i h <;> [exact Nat.le_of_lt h; exact Nat.le_refl _]
    have hsm_le_mss : smss.val ≤ mss.val := by
      dsimp only [smss]; split
      · exact Nat.le_refl _
      · rename_i h; change ¬ mss.val < row.agreed.send_mss.val at h; omega
    have how_m : row.owes = true → ow = true := by
      dsimp only [ow]; split <;> intro h <;> [rfl; exact h]
    have minRead (current candidate : U64) :
        (if candidate < current then candidate else current).val =
          min current.val candidate.val := by
      by_cases below : candidate < current
      · rw [ite_eq_left below, Nat.min_eq_right (Nat.le_of_lt below)]
      · rw [ite_eq_right below, Nat.min_eq_left (Nat.le_of_not_gt below)]
    have rawRead : raw_mss.val = room.val - ip.val - 20 := by scalar_tac
    have mssRead : mss.val = room.val - ip.val - 20 - opt.val := by scalar_tac
    have pathRead : pmss.val = min row.send_cold.path_mss.val (room.val - ip.val - 20) := by
      rw [← rawRead]
      exact minRead _ _
    have sendRead : smss.val = min row.agreed.send_mss.val (room.val - ip.val - 20 - opt.val) := by
      rw [← mssRead]
      exact minRead _ _
    by_cases hcm : mss < row.congestion.mss
    · simp only [hcm, ↓reduceIte]
      have mssReadback : mss.val = min row.congestion.mss.val
          (room.val - ip.val - 20 - opt.val) := by
        rw [← mssRead, Nat.min_eq_right (Nat.le_of_lt hcm)]
      have sameMss (same : row.agreed.send_mss = row.congestion.mss) : smss = mss := by
        simp [smss, same, hcm]
      by_cases pre : row.state = .SynReceived ∨ row.send.una = row.send.iss
      ·
        obtain ⟨cwnd, lowered, one, many⟩ :=
          TcpLayerCongestion.lowered_before_data_spec row.congestion mss
        have hrun : pathMtuLower row pmss smss mss ow = ok { row with
            owes := ow,
            incarnation.agreed := { row.agreed with send_mss := smss },
            incarnation.congestion := { row.congestion with mss := mss, cwnd := cwnd },
            incarnation.send_cold := { row.send_cold with path_mss := pmss } } := by
          rcases pre with syn | awaiting
          · simp [pathMtuLower, conn.Conn.state, syn, lowered]
          · cases state : row.incarnation.state <;>
              simp [pathMtuLower, state, conn.Conn.send, awaiting, lowered]
        rw [hrun]
        exact ⟨_, rfl, pmss, smss, mss, ow, pathRead, sendRead, mssReadback,
          hsm_le, Nat.le_of_lt hcm, fun _ => hsm_le_mss, sameMss, how_m,
          by simpa [PathMtuWindow, pre, hcm] using And.intro one many, rfl⟩
      · have notSyn : row.incarnation.state ≠ .SynReceived := fun h => pre (Or.inl h)
        have acknowledged : row.incarnation.send.una ≠ row.incarnation.send.iss :=
          fun h => pre (Or.inr h)
        have hrun : pathMtuLower row pmss smss mss ow = ok { row with
            owes := ow,
            incarnation.agreed := { row.agreed with send_mss := smss },
            incarnation.congestion := { row.congestion with mss := mss },
            incarnation.send_cold := { row.send_cold with path_mss := pmss } } := by
          cases state : row.incarnation.state <;>
            simp_all [pathMtuLower, conn.Conn.send]
        rw [hrun]
        exact ⟨_, rfl, pmss, smss, mss, ow, pathRead, sendRead, mssReadback,
          hsm_le, Nat.le_of_lt hcm, fun _ => hsm_le_mss, sameMss, how_m,
          by simp [PathMtuWindow, pre], rfl⟩
    · simp only [hcm, ↓reduceIte]
      refine ⟨_, rfl, pmss, smss, row.congestion.mss, ow, pathRead, sendRead, ?_,
        hsm_le, Nat.le_refl _, fun hle => Nat.le_trans hsm_le hle, ?_, how_m,
        by simp [PathMtuWindow], rfl⟩
      · rw [← mssRead, Nat.min_eq_left (Nat.le_of_not_gt hcm)]
      · intro same
        simp [smss, same, hcm]
  have roomRead (reported : U32) : (core.convert.num.FromU64U32.from reported).val = reported.val := by
    change (BitVec.setWidth 64 reported.bv).toNat = reported.val
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by scalar_tac)
  have finish : ∀ (ip opt : U64),
      ip.val ≤ 40 → opt.val ≤ 12 → ip.val + 48 ≤ mtu.val →
      (mtu = 0#u32 → quotedNetworkIpv6 row.ends.network = true) →
      ∃ row',
        (do
          let room ← lift (core.convert.num.FromU64U32.from mtu)
          let i ← ip + 20#u64
          let i1 ← i + opt
          if room <= i1 then ok row
          else
            let i2 ← room - ip
            let raw_mss ← i2 - 20#u64
            let i3 ←
              if raw_mss < row.send_cold.path_mss
              then ok raw_mss
              else ok row.send_cold.path_mss
            let mss ← raw_mss - opt
            let (i4, b) ←
              if mss < row.agreed.send_mss
              then ok (mss, true)
              else ok (row.agreed.send_mss, row.owes)
            if mss < row.congestion.mss
            then pathMtuLower row i3 i4 mss b
            else ok { row with
              owes := b,
              incarnation.agreed := { row.agreed with send_mss := i4 },
              incarnation.send_cold := { row.send_cold with path_mss := i3 } }) = ok row' ∧
        ((row' = row ∧ pathMtuReject row.ends.network mtu quoted_total_len) ∨
      ∃ reported : U32, (mtu ≠ 0#u32 → reported = mtu) ∧
          ip.val + 48 ≤ reported.val ∧ PathMtuWrite row row' reported.val ip.val opt.val ∧
          (mtu = 0#u32 → quotedNetworkIpv6 row.ends.network = false →
            quoted_total_len ≠ 0#u16 ∧
            icmp.plateau_below (legacyPathMtuInput row quoted_total_len quoted_ihl_bytes) = ok reported)) := by
    intro ip opt hip hopt floor explicit
    simp only [lift, bind_ok]
    obtain ⟨i, hi, hiv⟩ := ok_of_spec (UScalar.add_spec (x := ip) (y := 20#u64) (by scalar_tac))
    obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.add_spec (x := i) (y := opt) (by scalar_tac))
    rw [hi, bind_ok, hi1, bind_ok]
    by_cases hrm : core.convert.num.FromU64U32.from mtu <= i1
    · have small : (core.convert.num.FromU64U32.from mtu).val ≤ i1.val := hrm
      rw [roomRead] at small
      have twenty : (20#u64 : U64).val = 20 := rfl
      omega
    · simp only [hrm, ↓reduceIte]
      have hgt : ip.val + 20 + opt.val < (core.convert.num.FromU64U32.from mtu).val := by
        have : ¬ (core.convert.num.FromU64U32.from mtu).val ≤ i1.val := hrm
        have h20 : (20#u64 : U64).val = 20 := rfl; omega
      obtain ⟨row', hok, hpost⟩ := finish_tail (core.convert.num.FromU64U32.from mtu) ip opt hip hopt hgt
      rw [roomRead] at hpost
      refine ⟨row', hok, Or.inr ⟨mtu, fun _ => rfl, floor, hpost, ?_⟩⟩
      intro zero v4
      exact Bool.noConfusion ((explicit zero).symm.trans v4)
  have floor4 (reported : U32) (h : ¬ reported < icmp.MTU_MIN_V4) : 20 + 48 ≤ reported.val := by
    change ¬ reported.val < icmp.MTU_MIN_V4.val at h
    rw [show icmp.MTU_MIN_V4.val = 68 by rewrite [icmp.MTU_MIN_V4_eq]; decide] at h
    omega
  have floor6 (reported : U32) (h : ¬ reported < icmp.MTU_MIN_V6) : 40 + 48 ≤ reported.val := by
    change ¬ reported.val < icmp.MTU_MIN_V6.val at h
    rw [show icmp.MTU_MIN_V6.val = 1280 by rewrite [icmp.MTU_MIN_V6_eq]; decide] at h
    omega
  have hnorm : ∀ (n : fictionet_proto_tcp.segment.Network) (s : conn.Stamps),
      row.ends.network = n → row.agreed.stamps = s →
      ({ row with incarnation.ends := { row.ends with network := n }, incarnation.agreed := { row.agreed with stamps := s } } : conn.Conn B E) = row ∧
      (∀ b i4 i3, ({ row with
          owes := b, incarnation.ends := { row.ends with network := n },
          incarnation.agreed := { row.agreed with send_mss := i4, stamps := s },
          incarnation.send_cold := { row.send_cold with path_mss := i3 } } : conn.Conn B E) =
        { row with
          owes := b, incarnation.agreed := { row.agreed with send_mss := i4 },
          incarnation.send_cold := { row.send_cold with path_mss := i3 } }) ∧
      (∀ st b i4 cg i3, ({ row with
          owes := b, incarnation.state := st, incarnation.ends := { row.ends with network := n },
          incarnation.agreed := { row.agreed with send_mss := i4, stamps := s },
          incarnation.congestion := cg,
          incarnation.send_cold := { row.send_cold with path_mss := i3 } } : conn.Conn B E) =
        { row with
          owes := b, incarnation.state := st,
          incarnation.agreed := { row.agreed with send_mss := i4 },
          incarnation.congestion := cg,
          incarnation.send_cold := { row.send_cold with path_mss := i3 } }) := by
    intro n s hn hs
    subst hn
    subst hs
    exact ⟨rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  cases hn : row.ends.network with
  | V6 a b =>
    cases hs : row.agreed.stamps with
    | Off =>
      obtain ⟨h1, h2, h4⟩ := hnorm (.V6 a b) .Off hn hs
      simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, h1, h2, h4]
      by_cases hfl : mtu < icmp.MTU_MIN_V6
      · simp only [hfl, ↓reduceIte]
        exact ⟨row, rfl, Or.inl ⟨rfl, by simp [pathMtuReject, hn, quotedNetworkIpv6, hfl]⟩⟩
      · simp only [hfl, ↓reduceIte]
        obtain ⟨row', hok, hpost⟩ :=
          finish 40#u64 0#u64 (by decide) (by decide) (floor6 mtu hfl) (by intro _; rw [hn]; rfl)
        exact ⟨row', hok, by simpa [hn] using hpost⟩
    | On =>
      obtain ⟨h1, h2, h4⟩ := hnorm (.V6 a b) .On hn hs
      simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, h1, h2, h4]
      by_cases hfl : mtu < icmp.MTU_MIN_V6
      · simp only [hfl, ↓reduceIte]
        exact ⟨row, rfl, Or.inl ⟨rfl, by simp [pathMtuReject, hn, quotedNetworkIpv6, hfl]⟩⟩
      · simp only [hfl, ↓reduceIte]
        obtain ⟨row', hok, hpost⟩ :=
          finish 40#u64 arrive.TIMESTAMPS_LEN (by decide) (by simp [arrive.TIMESTAMPS_LEN_eq]) (floor6 mtu hfl) (by intro _; rw [hn]; rfl)
        exact ⟨row', hok, by simpa [arrive.TIMESTAMPS_LEN_eq, hn] using hpost⟩
  | V4 a b =>
    cases hs : row.agreed.stamps with
    | Off =>
      obtain ⟨h1, h2, h4⟩ := hnorm (.V4 a b) .Off hn hs
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, h1, h2, h4]
      by_cases hm0 : mtu = 0#u32
      · simp only [hm0, ↓reduceIte]
        by_cases hq0 : quoted_total_len = 0#u16
        · simp only [hq0, ↓reduceIte]
          exact ⟨row, rfl, Or.inl ⟨rfl, by simp [pathMtuReject, hn, quotedNetworkIpv6, hm0, hq0]⟩⟩
        · simp only [hq0, ↓reduceIte, lift, bind_ok]
          obtain ⟨cur_raw, hcr, -⟩ := TcpEffect.min64_exists row.send_cold.path_mss (core.num.U64.saturating_add row.agreed.send_mss 0#u64)
          rw [hcr, bind_ok]
          obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.add_spec (x := 20#u64) (y := 20#u64) (by scalar_tac))
          rw [hi1, bind_ok]
          let total := core.convert.num.FromU64U16.from quoted_total_len
          let cur_pmtu := core.num.U64.saturating_add cur_raw i1
          let corrected := if total >= cur_pmtu then core.num.U64.saturating_sub total (core.convert.num.FromU64U16.from quoted_ihl_bytes) else total
          have hcorr : (if total >= cur_pmtu then ok (core.num.U64.saturating_sub total (core.convert.num.FromU64U16.from quoted_ihl_bytes)) else ok total) = ok corrected := by
            dsimp only [corrected]; split <;> rfl
          rw [hcorr, bind_ok]
          obtain ⟨rep, hrep⟩ := plateau_below_spec corrected
          rw [hrep, bind_ok]
          by_cases hfl : rep < icmp.MTU_MIN_V4
          · have below : rep.val < icmp.MTU_MIN_V4.val := hfl
            have floor := plateau_below_at_least_floor hrep
            rw [show icmp.MTU_MIN_V4.val = 68 by rewrite [icmp.MTU_MIN_V4_eq]; decide] at below
            omega
          · simp only [hfl, ↓reduceIte]
            obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (UScalar.add_spec (x := i1) (y := 0#u64) (by scalar_tac))
            rw [hi2, bind_ok]
            by_cases hrm : core.convert.num.FromU64U32.from rep <= i2
            · have small : (core.convert.num.FromU64U32.from rep).val ≤ i2.val := hrm
              rw [roomRead] at small
              have floor := floor4 rep hfl
              scalar_tac
            · simp only [hrm, ↓reduceIte]
              have hgt : (20#u64 : U64).val + 20 + (0#u64 : U64).val < (core.convert.num.FromU64U32.from rep).val := by
                have : ¬ (core.convert.num.FromU64U32.from rep).val ≤ i2.val := hrm; scalar_tac
              obtain ⟨row', hok, hpost⟩ := finish_tail (core.convert.num.FromU64U32.from rep) 20#u64 0#u64 (by decide) (by decide) hgt
              rw [roomRead] at hpost
              have headerSum : i1 = 40#u64 := by apply UScalar.eq_of_val_eq; scalar_tac
              have selected : legacyPathMtuInput row quoted_total_len quoted_ihl_bytes = corrected := by
                unfold legacyPathMtuInput
                rw [hs]
                simp only [corrected, total, cur_pmtu, (Library.ok_inj ((TcpEffect.min64_eq _ _).symm.trans hcr)).symm, TcpEffect.lesser, headerSum]
              refine ⟨row', hok, Or.inr ⟨rep, fun nonzero => (nonzero rfl).elim, floor4 rep hfl, hpost, ?_⟩⟩
              intro _ _
              rw [selected]
              exact ⟨hq0, hrep⟩
      · simp only [hm0, ↓reduceIte]
        by_cases hfl : mtu < icmp.MTU_MIN_V4
        · simp only [hfl, ↓reduceIte]
          exact ⟨row, rfl, Or.inl ⟨rfl, by simp [pathMtuReject, hn, quotedNetworkIpv6, hm0, hfl]⟩⟩
        · simp only [hfl, ↓reduceIte]
          obtain ⟨row', hok, hpost⟩ :=
            finish 20#u64 0#u64 (by decide) (by decide) (floor4 mtu hfl) (fun zero => (hm0 zero).elim)
          exact ⟨row', hok, by simpa [hn, hm0] using hpost⟩
    | On =>
      obtain ⟨h1, h2, h4⟩ := hnorm (.V4 a b) .On hn hs
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, h1, h2, h4]
      by_cases hm0 : mtu = 0#u32
      · simp only [hm0, ↓reduceIte]
        by_cases hq0 : quoted_total_len = 0#u16
        · simp only [hq0, ↓reduceIte]
          exact ⟨row, rfl, Or.inl ⟨rfl, by simp [pathMtuReject, hn, quotedNetworkIpv6, hm0, hq0]⟩⟩
        · simp only [hq0, ↓reduceIte, lift, bind_ok]
          obtain ⟨cur_raw, hcr, -⟩ := TcpEffect.min64_exists row.send_cold.path_mss (core.num.U64.saturating_add row.agreed.send_mss arrive.TIMESTAMPS_LEN)
          rw [hcr, bind_ok]
          obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.add_spec (x := 20#u64) (y := 20#u64) (by scalar_tac))
          rw [hi1, bind_ok]
          let total := core.convert.num.FromU64U16.from quoted_total_len
          let cur_pmtu := core.num.U64.saturating_add cur_raw i1
          let corrected := if total >= cur_pmtu then core.num.U64.saturating_sub total (core.convert.num.FromU64U16.from quoted_ihl_bytes) else total
          have hcorr : (if total >= cur_pmtu then ok (core.num.U64.saturating_sub total (core.convert.num.FromU64U16.from quoted_ihl_bytes)) else ok total) = ok corrected := by
            dsimp only [corrected]; split <;> rfl
          rw [hcorr, bind_ok]
          obtain ⟨rep, hrep⟩ := plateau_below_spec corrected
          rw [hrep, bind_ok]
          by_cases hfl : rep < icmp.MTU_MIN_V4
          · have below : rep.val < icmp.MTU_MIN_V4.val := hfl
            have floor := plateau_below_at_least_floor hrep
            rw [show icmp.MTU_MIN_V4.val = 68 by rewrite [icmp.MTU_MIN_V4_eq]; decide] at below
            omega
          · simp only [hfl, ↓reduceIte]
            obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (UScalar.add_spec (x := i1) (y := arrive.TIMESTAMPS_LEN) (by simp [arrive.TIMESTAMPS_LEN_eq]; scalar_tac))
            rw [hi2, bind_ok]
            by_cases hrm : core.convert.num.FromU64U32.from rep <= i2
            · have small : (core.convert.num.FromU64U32.from rep).val ≤ i2.val := hrm
              rw [roomRead] at small
              have floor := floor4 rep hfl
              have h20 : (20#u64 : U64).val = 20 := rfl
              have h12 : (12#u64 : U64).val = 12 := rfl
              simp only [arrive.TIMESTAMPS_LEN_eq] at hi2v
              omega
            · simp only [hrm, ↓reduceIte]
              have hgt : (20#u64 : U64).val + 20 + arrive.TIMESTAMPS_LEN.val < (core.convert.num.FromU64U32.from rep).val := by
                have : ¬ (core.convert.num.FromU64U32.from rep).val ≤ i2.val := hrm
                have h20 : (20#u64 : U64).val = 20 := rfl
                simp only [arrive.TIMESTAMPS_LEN_eq] at hi2v ⊢
                omega
              obtain ⟨row', hok, hpost⟩ := finish_tail (core.convert.num.FromU64U32.from rep) 20#u64 arrive.TIMESTAMPS_LEN (by decide) (by simp [arrive.TIMESTAMPS_LEN_eq]) hgt
              rw [roomRead] at hpost
              have headerSum : i1 = 40#u64 := by
                apply UScalar.eq_of_val_eq
                have h20 : (20#u64 : U64).val = 20 := rfl
                have h40 : (40#u64 : U64).val = 40 := rfl
                omega
              have selected : legacyPathMtuInput row quoted_total_len quoted_ihl_bytes = corrected := by
                unfold legacyPathMtuInput
                rw [hs]
                simp only [corrected, total, cur_pmtu, (Library.ok_inj ((TcpEffect.min64_eq _ _).symm.trans hcr)).symm, TcpEffect.lesser, headerSum]
              refine ⟨row', hok, Or.inr ⟨rep, fun nonzero => (nonzero rfl).elim, floor4 rep hfl, (by simpa [arrive.TIMESTAMPS_LEN_eq] using hpost), ?_⟩⟩
              intro _ _
              rw [selected]
              exact ⟨hq0, hrep⟩
      · simp only [hm0, ↓reduceIte]
        by_cases hfl : mtu < icmp.MTU_MIN_V4
        · simp only [hfl, ↓reduceIte]
          exact ⟨row, rfl, Or.inl ⟨rfl, by simp [pathMtuReject, hn, quotedNetworkIpv6, hm0, hfl]⟩⟩
        · simp only [hfl, ↓reduceIte]
          obtain ⟨row', hok, hpost⟩ :=
            finish 20#u64 arrive.TIMESTAMPS_LEN (by decide) (by simp [arrive.TIMESTAMPS_LEN_eq]) (floor4 mtu hfl) (fun zero => (hm0 zero).elim)
          exact ⟨row', hok, by simpa [arrive.TIMESTAMPS_LEN_eq, hn, hm0] using hpost⟩

/-- Read the selected limit and all three MSS values from the native MTU write. -/
theorem path_mtu_exact_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (mtu : U32) (quoted_total_len quoted_ihl_bytes : U16) :
    ∃ row', icmp.Conn.path_mtu bR bM eR eM row mtu quoted_total_len quoted_ihl_bytes = ok row' ∧
      (row' = row ∨ ∃ reported : U32, (mtu ≠ 0#u32 → reported = mtu) ∧
        PathMtuWrite row row' reported.val
          (match row.ends.network with | .V4 _ _ => 20 | .V6 _ _ => 40)
          (match row.agreed.stamps with | .Off => 0 | .On => 12)) := by
  obtain ⟨after, run, unchanged | ⟨reported, chosen, _, write, _⟩⟩ :=
    path_mtu_exact_with_floor bR bM eR eM row mtu quoted_total_len quoted_ihl_bytes
  · exact ⟨after, run, Or.inl unchanged.1⟩
  · exact ⟨after, run, Or.inr ⟨reported, chosen, write⟩⟩

/-- A native IPv4 zero-MTU write uses the plateau selected after quote correction. -/
theorem path_mtu_legacy_plateau {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {row after : conn.Conn B E} {total ihl : U16}
    (ipv4 : quotedNetworkIpv6 row.ends.network = false)
    (run : icmp.Conn.path_mtu bR bM eR eM row 0#u32 total ihl = ok after) :
    after = row ∨ ∃ reported : U32, total ≠ 0#u16 ∧
      icmp.plateau_below (legacyPathMtuInput row total ihl) = ok reported ∧
      68 ≤ reported.val ∧ PathMtuWrite row after reported.val 20
        (match row.agreed.stamps with | .Off => 0 | .On => 12) := by
  obtain ⟨observed, native, result⟩ := path_mtu_exact_with_floor bR bM eR eM row 0#u32 total ihl
  have same := TcpLayerScoreboard.ok_inj (native.symm.trans run)
  subst observed
  rcases result with unchanged | ⟨reported, _, floor, write, read⟩
  · exact Or.inl unchanged.1
  · obtain ⟨positive, selected⟩ := read rfl ipv4
    cases family : row.ends.network with
    | V4 _ _ =>
      exact Or.inr ⟨reported, positive, selected, by simpa [family] using floor, by simpa [family] using write⟩
    | V6 _ _ => simp [family, quotedNetworkIpv6] at ipv4

/-- A nonempty IPv4 legacy quote selects a plateau and writes its path bounds. -/
theorem path_mtu_legacy_write_of_nonzero {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {row after : conn.Conn B E} {total ihl : U16}
    (ipv4 : quotedNetworkIpv6 row.ends.network = false)
    (nonzero : total ≠ 0#u16)
    (run : icmp.Conn.path_mtu bR bM eR eM row 0#u32 total ihl = ok after) :
    ∃ reported : U32, icmp.plateau_below (legacyPathMtuInput row total ihl) = ok reported ∧
      68 ≤ reported.val ∧ PathMtuWrite row after reported.val 20
        (match row.agreed.stamps with | .Off => 0 | .On => 12) := by
  obtain ⟨observed, native, result⟩ := path_mtu_exact_with_floor bR bM eR eM row 0#u32 total ihl
  have same := TcpLayerScoreboard.ok_inj (native.symm.trans run)
  subst observed
  rcases result with ⟨_, rejected⟩ | ⟨reported, _, floor, write, read⟩
  · exact False.elim (nonzero (by simpa [pathMtuReject, ipv4] using rejected))
  · obtain ⟨_, selected⟩ := read rfl ipv4
    cases family : row.ends.network with
    | V4 _ _ => exact ⟨reported, selected, by simpa [family] using floor, by simpa [family] using write⟩
    | V6 _ _ => simp [family, quotedNetworkIpv6] at ipv4

/-- An explicit MTU at or above the family floor writes its path bounds. -/
theorem path_mtu_explicit_write_of_ge_floor {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {row after : conn.Conn B E} {mtu : U32} {total ihl : U16}
    (floor : (if quotedNetworkIpv6 row.ends.network then 1280 else 68) ≤ mtu.val)
    (run : icmp.Conn.path_mtu bR bM eR eM row mtu total ihl = ok after) :
    PathMtuWrite row after mtu.val (match row.ends.network with | .V4 _ _ => 20 | .V6 _ _ => 40)
      (match row.agreed.stamps with | .Off => 0 | .On => 12) := by
  have nonzero : mtu ≠ 0#u32 := by
    intro zero
    rw [zero] at floor
    split at floor <;> scalar_tac
  obtain ⟨observed, native, result⟩ := path_mtu_exact_with_floor bR bM eR eM row mtu total ihl
  have same := TcpLayerScoreboard.ok_inj (native.symm.trans run)
  subst observed
  rcases result with ⟨_, rejected⟩ | ⟨reported, chosen, _, write, _⟩
  · unfold pathMtuReject at rejected
    split at rejected <;> rename_i version
    · simp only [version, ↓reduceIte] at floor
      change mtu.val < icmp.MTU_MIN_V6.val at rejected
      rw [show icmp.MTU_MIN_V6.val = 1280 by rewrite [icmp.MTU_MIN_V6_eq]; decide] at rejected
      omega
    · simp only [version, Bool.false_eq_true, ↓reduceIte, nonzero] at floor rejected
      change mtu.val < icmp.MTU_MIN_V4.val at rejected
      rw [show icmp.MTU_MIN_V4.val = 68 by rewrite [icmp.MTU_MIN_V4_eq]; decide] at rejected
      omega
  · obtain rfl := chosen nonzero
    exact write

#print axioms path_mtu_legacy_write_of_nonzero

#print axioms path_mtu_explicit_write_of_ge_floor

/-- The native path MTU writer preserves room for the largest supported
Timestamp option when the row already has that room. -/
theorem path_mtu_preserves_floor {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {row row' : conn.Conn B E} (mtu : U32) (quoted_total_len quoted_ihl_bytes : U16)
    (h : icmp.Conn.path_mtu bR bM eR eM row mtu quoted_total_len quoted_ihl_bytes = ok row')
    (floor : 27 < row.send_cold.path_mss.val) : 27 < row'.send_cold.path_mss.val := by
  obtain ⟨after, run, outcome⟩ :=
    path_mtu_exact_with_floor bR bM eR eM row mtu quoted_total_len quoted_ihl_bytes
  rw [h] at run
  obtain rfl := TcpLayerArrive.ok_inj run
  rcases outcome with unchanged | ⟨reported, _, room, write, _⟩
  · rwa [unchanged.1]
  · obtain ⟨pmss, _, _, _, path, _, _, _, _, _, _, _, _, shape⟩ := write
    rw [shape]
    change 27 < pmss.val
    rw [path]
    omega

#print axioms path_mtu_preserves_floor

theorem path_mtu_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (mtu : U32) (quoted_total_len quoted_ihl_bytes : U16) :
    ∃ row', icmp.Conn.path_mtu bR bM eR eM row mtu quoted_total_len quoted_ihl_bytes = ok row' ∧
      (row' = row ∨
       ∃ pmss smss cmss cwnd : U64, ∃ ow : Bool,
         smss.val ≤ row.agreed.send_mss.val ∧
         cmss.val ≤ row.congestion.mss.val ∧
         (row.agreed.send_mss.val ≤ row.congestion.mss.val → smss.val ≤ cmss.val) ∧
         (row.agreed.send_mss = row.congestion.mss → smss = cmss) ∧
         (row.owes = true → ow = true) ∧
         row' = { row with
           owes := ow,
           incarnation.agreed := { row.agreed with send_mss := smss },
           incarnation.congestion := { row.congestion with mss := cmss, cwnd := cwnd },
           incarnation.send_cold := { row.send_cold with path_mss := pmss } }) := by
  obtain ⟨after, run, unchanged | ⟨_, _, update⟩⟩ :=
    path_mtu_exact_spec bR bM eR eM row mtu quoted_total_len quoted_ihl_bytes
  · exact ⟨after, run, Or.inl unchanged⟩
  · obtain ⟨pmss, smss, cmss, owes, _, _, _, send, cong, bound, equal, owed, _, rowEq⟩ := update
    exact ⟨after, run, Or.inr ⟨pmss, smss, cmss, after.congestion.cwnd, owes, send, cong, bound, equal, owed, rowEq⟩⟩

end TcpLayerTopHandshakeIcmpSpecs
