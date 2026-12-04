import TcpLayer.Lemmas.Congestion
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch
import TcpLayer.Lemmas.Handshake.Icmp.Trace
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Timers.Rto.Specs
import CodecMeaning
import TcpProtoSpec.Progress
import TcpLayer.Lemmas.Handshake.Icmp.Specs.Quoted
/-! # TcpLayerTopHandshakeIcmpSpecs: path_mtu_spec: the Path MTU window, the floor and the legacy plateau -/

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
open TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeSynSentSpecs
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopHandshakeIcmpTrace
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeIcmpSpecs

/-! ## `path_mtu_spec`, `icmp_reading_spec`, `icmp_error_spec`, `seqInFlight_of_lift_seq`, `abort_syn_sent_spec` -/

private theorem plateau_below_spec (mtu : U64) :
    ∃ r : U32, icmp.plateau_below mtu = ok r := by
  unfold icmp.plateau_below
  repeat (first | exact ⟨_, rfl⟩ | split)

/-- Quoted length presented to the IPv4 legacy plateau table by the native writer. -/
def legacyPathMtuInput {B E : Type} (row : conn.Conn B E) (total ihl : U16) : U64 :=
  let options := match row.agreed.stamps with | .Off => 0#u64 | .On => arrive.TIMESTAMPS_LEN
  let send := core.num.U64.saturating_add row.agreed.send_mss options
  let raw := if row.send_cold.path_mss < send then row.send_cold.path_mss else send
  let current := core.num.U64.saturating_add raw 40#u64
  let quoted := core.convert.num.FromU64U16.from total
  if current ≤ quoted then core.num.U64.saturating_sub quoted (core.convert.num.FromU64U16.from ihl)
  else quoted

private theorem min64_readback (a b result : U64) (run : seq.min64 a b = ok result) :
    result = if a < b then a else b := by
  unfold seq.min64 at run
  split at run <;> rename_i branch
  · rw [ite_eq_left branch]
    exact (TcpLayerScoreboard.ok_inj run).symm
  · rw [ite_eq_right branch]
    exact (TcpLayerScoreboard.ok_inj run).symm

/-- The pre-data path reduction also caps the initial congestion window: in
SYN-RECEIVED and at SND.UNA = ISS (no data sent before our SYN is acknowledged,
`icmp.rs` `path_mtu`, RFC 5681 section 3.1). -/
def PathMtuWindow {B E : Type} (row : conn.Conn B E) (mss cwnd : U64) : Prop :=
  ((row.state = .SynReceived ∨ row.send.una = row.send.iss) ∧ mss < row.congestion.mss →
    (row.congestion.cwnd.val ≤ row.congestion.mss.val →
      cwnd.val = min row.congestion.cwnd.val mss.val) ∧
    (row.congestion.mss.val < row.congestion.cwnd.val →
      cwnd.val = min row.congestion.cwnd.val (initialWindow mss.val))) ∧
  (¬ ((row.state = .SynReceived ∨ row.send.una = row.send.iss) ∧ mss < row.congestion.mss) →
    cwnd = row.congestion.cwnd)

/-- Reducing the path MSS can only reduce the current window. -/
theorem PathMtuWindow.cwnd_le {B E : Type} {row : conn.Conn B E} {mss cwnd : U64}
    (w : PathMtuWindow row mss cwnd) : cwnd.val ≤ row.congestion.cwnd.val := by
  by_cases lowering : (row.state = .SynReceived ∨ row.send.una = row.send.iss) ∧
      mss < row.congestion.mss
  · by_cases one : row.congestion.cwnd.val ≤ row.congestion.mss.val
    · rw [(w.1 lowering).1 one]; exact Nat.min_le_left _ _
    · rw [(w.1 lowering).2 (Nat.lt_of_not_le one)]; exact Nat.min_le_left _ _
  · exact Nat.le_of_eq (congrArg UScalar.val (w.2 lowering))

/-- RFC 5681 section 3.1 across the pre-data path reduction of a SYN-RECEIVED
row, or of a row at SND.UNA = ISS: the window stays within the initial window of the new SMSS, and at one
SMSS when it was (`lowered_before_data`). -/
theorem PathMtuWindow.synRecv_cap {B E : Type} {row : conn.Conn B E} {mss cwnd : U64}
    (w : PathMtuWindow row mss cwnd) (hle : mss.val ≤ row.congestion.mss.val)
    (hsr : row.state = .SynReceived ∨ row.send.una = row.send.iss)
    (hiw : row.congestion.cwnd.val ≤ initialWindow row.congestion.mss.val) :
    cwnd.val ≤ initialWindow mss.val ∧
      (row.congestion.cwnd.val ≤ row.congestion.mss.val → cwnd.val ≤ mss.val) := by
  have le_iw : ∀ m : Nat, m ≤ initialWindow m := by
    intro m
    unfold initialWindow initialWindowSegments
    split
    · omega
    · split <;> omega
  by_cases hlt : mss.val < row.congestion.mss.val
  · have w1 := w.1 ⟨hsr, hlt⟩
    by_cases hc : row.congestion.cwnd.val ≤ row.congestion.mss.val
    · have e := w1.1 hc
      have hm : min row.congestion.cwnd.val mss.val ≤ mss.val := Nat.min_le_right _ _
      refine ⟨?_, fun _ => ?_⟩
      · rw [e]; exact Nat.le_trans hm (le_iw _)
      · rw [e]; exact hm
    · have e := w1.2 (Nat.lt_of_not_le hc)
      refine ⟨?_, fun h => absurd h hc⟩
      rw [e]; exact Nat.min_le_right _ _
  · have e := w.2 (fun h => hlt h.2)
    have heq : mss.val = row.congestion.mss.val := by omega
    rw [e, heq]
    exact ⟨hiw, id⟩

/-- A cut SMSS is positive: the written path MSS `min path (room - ip - 20)` stays above 12
(`path_mtu_preserves_floor`) and the options are at most 12, so a cut SMSS
`room - ip - 20 - options` below the old one is at least 1. -/
theorem cut_mss_pos {pm cm path mss room ip options : Nat}
    (hp : pm = min path (room - ip - 20)) (hc : cm = min mss (room - ip - 20 - options))
    (ho : options ≤ 12) (floor : 12 < pm) : cm < mss → 0 < cm := by
  omega

/-- A window of at most the new SMSS after the path MSS update came from a window of at most the
old SMSS, for a SYN-RECEIVED row or a row at SND.UNA = ISS whose lowered SMSS is positive: a larger
window becomes `min cwnd (initialWindow mss)`, and `mss < initialWindow mss` for `0 < mss`. -/
theorem PathMtuWindow.small_of_small {B E : Type} {row : conn.Conn B E} {mss cwnd : U64}
    (w : PathMtuWindow row mss cwnd) (hle : mss.val ≤ row.congestion.mss.val)
    (hsr : row.state = .SynReceived ∨ row.send.una = row.send.iss)
    (hpos : mss.val < row.congestion.mss.val → 0 < mss.val)
    (hsmall : cwnd.val ≤ mss.val) :
    row.congestion.cwnd.val ≤ row.congestion.mss.val := by
  have lt_iw : ∀ m : Nat, 0 < m → m < initialWindow m := by
    intro m hm
    unfold initialWindow initialWindowSegments
    split
    · omega
    · split <;> omega
  by_cases hlt : mss.val < row.congestion.mss.val
  · have w1 := w.1 ⟨hsr, hlt⟩
    refine Classical.byContradiction fun hc => ?_
    have e := w1.2 (Nat.lt_of_not_le hc)
    have hp := lt_iw _ (hpos hlt)
    rw [e] at hsmall
    omega
  · have e := w.2 (fun h => hlt h.2)
    have heq : mss.val = row.congestion.mss.val := by omega
    rw [e] at hsmall
    omega

/-- A window above one SMSS stays above the new SMSS across the path MSS update: a lowered SMSS
with the window following it gives `min cwnd (initialWindow mss)`, above `mss` for `0 < mss`;
otherwise the window is kept and the SMSS does not grow. -/
theorem PathMtuWindow.wide_of_wide {B E : Type} {row : conn.Conn B E} {mss cwnd : U64}
    (w : PathMtuWindow row mss cwnd) (hle : mss.val ≤ row.congestion.mss.val)
    (hpos : mss.val < row.congestion.mss.val → 0 < mss.val)
    (wide : row.congestion.mss.val < row.congestion.cwnd.val) : mss.val < cwnd.val := by
  have lt_iw : ∀ m : Nat, 0 < m → m < initialWindow m := by
    intro m hm
    unfold initialWindow initialWindowSegments
    split
    · omega
    · split <;> omega
  by_cases lowering : (row.state = .SynReceived ∨ row.send.una = row.send.iss) ∧
      mss < row.congestion.mss
  · have e := (w.1 lowering).2 wide
    have hlt : mss.val < row.congestion.mss.val := lowering.2
    have hp := lt_iw _ (hpos hlt)
    rw [e]
    omega
  · rw [w.2 lowering]
    omega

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

def PathMtuWrite {B E : Type} (row after : conn.Conn B E) (room ip options : Nat) : Prop :=
  ∃ pmss smss cmss : U64, ∃ owes : Bool,
    pmss.val = min row.send_cold.path_mss.val (room - ip - 20) ∧
    smss.val = min row.agreed.send_mss.val (room - ip - 20 - options) ∧
    cmss.val = min row.congestion.mss.val (room - ip - 20 - options) ∧
    smss.val ≤ row.agreed.send_mss.val ∧
    cmss.val ≤ row.congestion.mss.val ∧
    (row.agreed.send_mss.val ≤ row.congestion.mss.val → smss.val ≤ cmss.val) ∧
    (row.agreed.send_mss = row.congestion.mss → smss = cmss) ∧
    (row.owes = true → owes = true) ∧
    PathMtuWindow row cmss after.congestion.cwnd ∧
    after = { row with
      owes := owes,
      incarnation.agreed := { row.agreed with send_mss := smss },
      incarnation.congestion := { row.congestion with mss := cmss, cwnd := after.congestion.cwnd },
      incarnation.send_cold := { row.send_cold with path_mss := pmss } }

private def pathMtuReject
    (network : fictionet_proto_tcp.segment.Network) (mtu : U32) (total : U16) : Prop :=
  if quotedNetworkIpv6 network then mtu < icmp.MTU_MIN_V6
  else if mtu = 0#u32 then total = 0#u16 else mtu < icmp.MTU_MIN_V4

private theorem plateau_below_at_least_floor {x : U64} {reported : U32}
    (run : icmp.plateau_below x = ok reported) : 68 ≤ reported.val := by
  unfold icmp.plateau_below icmp.MTU_MIN_V4 at run
  split_ifs at run <;> simp only [ok.injEq] at run <;> subst run <;> scalar_tac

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
    rw [show icmp.MTU_MIN_V4.val = 68 by unfold icmp.MTU_MIN_V4; decide] at h
    omega
  have floor6 (reported : U32) (h : ¬ reported < icmp.MTU_MIN_V6) : 40 + 48 ≤ reported.val := by
    change ¬ reported.val < icmp.MTU_MIN_V6.val at h
    rw [show icmp.MTU_MIN_V6.val = 1280 by unfold icmp.MTU_MIN_V6; decide] at h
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
          finish 40#u64 arrive.TIMESTAMPS_LEN (by decide) (by simp [arrive.TIMESTAMPS_LEN]) (floor6 mtu hfl) (by intro _; rw [hn]; rfl)
        exact ⟨row', hok, by simpa [arrive.TIMESTAMPS_LEN, hn] using hpost⟩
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
          obtain ⟨cur_raw, hcr, -⟩ := min64_spec row.send_cold.path_mss (core.num.U64.saturating_add row.agreed.send_mss 0#u64)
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
            rw [show icmp.MTU_MIN_V4.val = 68 by unfold icmp.MTU_MIN_V4; decide] at below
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
                simp only [corrected, total, cur_pmtu, min64_readback _ _ _ hcr, headerSum]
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
          obtain ⟨cur_raw, hcr, -⟩ := min64_spec row.send_cold.path_mss (core.num.U64.saturating_add row.agreed.send_mss arrive.TIMESTAMPS_LEN)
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
            rw [show icmp.MTU_MIN_V4.val = 68 by unfold icmp.MTU_MIN_V4; decide] at below
            omega
          · simp only [hfl, ↓reduceIte]
            obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (UScalar.add_spec (x := i1) (y := arrive.TIMESTAMPS_LEN) (by simp [arrive.TIMESTAMPS_LEN]; scalar_tac))
            rw [hi2, bind_ok]
            by_cases hrm : core.convert.num.FromU64U32.from rep <= i2
            · have small : (core.convert.num.FromU64U32.from rep).val ≤ i2.val := hrm
              rw [roomRead] at small
              have floor := floor4 rep hfl
              have h20 : (20#u64 : U64).val = 20 := rfl
              have h12 : (12#u64 : U64).val = 12 := rfl
              simp only [arrive.TIMESTAMPS_LEN] at hi2v
              omega
            · simp only [hrm, ↓reduceIte]
              have hgt : (20#u64 : U64).val + 20 + arrive.TIMESTAMPS_LEN.val < (core.convert.num.FromU64U32.from rep).val := by
                have : ¬ (core.convert.num.FromU64U32.from rep).val ≤ i2.val := hrm
                have h20 : (20#u64 : U64).val = 20 := rfl
                simp only [arrive.TIMESTAMPS_LEN] at hi2v ⊢
                omega
              obtain ⟨row', hok, hpost⟩ := finish_tail (core.convert.num.FromU64U32.from rep) 20#u64 arrive.TIMESTAMPS_LEN (by decide) (by simp [arrive.TIMESTAMPS_LEN]) hgt
              rw [roomRead] at hpost
              have headerSum : i1 = 40#u64 := by
                apply UScalar.eq_of_val_eq
                have h20 : (20#u64 : U64).val = 20 := rfl
                have h40 : (40#u64 : U64).val = 40 := rfl
                omega
              have selected : legacyPathMtuInput row quoted_total_len quoted_ihl_bytes = corrected := by
                unfold legacyPathMtuInput
                rw [hs]
                simp only [corrected, total, cur_pmtu, min64_readback _ _ _ hcr, headerSum]
              refine ⟨row', hok, Or.inr ⟨rep, fun nonzero => (nonzero rfl).elim, floor4 rep hfl, (by simpa [arrive.TIMESTAMPS_LEN] using hpost), ?_⟩⟩
              intro _ _
              rw [selected]
              exact ⟨hq0, hrep⟩
      · simp only [hm0, ↓reduceIte]
        by_cases hfl : mtu < icmp.MTU_MIN_V4
        · simp only [hfl, ↓reduceIte]
          exact ⟨row, rfl, Or.inl ⟨rfl, by simp [pathMtuReject, hn, quotedNetworkIpv6, hm0, hfl]⟩⟩
        · simp only [hfl, ↓reduceIte]
          obtain ⟨row', hok, hpost⟩ :=
            finish 20#u64 arrive.TIMESTAMPS_LEN (by decide) (by simp [arrive.TIMESTAMPS_LEN]) (floor4 mtu hfl) (fun zero => (hm0 zero).elim)
          exact ⟨row', hok, by simpa [arrive.TIMESTAMPS_LEN, hn, hm0] using hpost⟩

/-- A report below the family floor preserves the whole native row. -/
theorem path_mtu_below_floor {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (mtu : U32) (total ihl : U16)
    (below : if quotedNetworkIpv6 row.ends.network then mtu < icmp.MTU_MIN_V6
      else mtu ≠ 0#u32 ∧ mtu < icmp.MTU_MIN_V4) :
    icmp.Conn.path_mtu bR bM eR eM row mtu total ihl = ok row := by
  have normalize (network : fictionet_proto_tcp.segment.Network) (stamps : conn.Stamps)
      (net : row.ends.network = network) (ts : row.agreed.stamps = stamps) :
      ({ row with incarnation.ends := { row.ends with network := network }, incarnation.agreed := { row.agreed with stamps := stamps } } : conn.Conn B E) = row := by
    subst net
    subst ts
    rfl
  unfold icmp.Conn.path_mtu
  cases family : row.ends.network with
  | V6 src dst =>
    have small : mtu < icmp.MTU_MIN_V6 := by simpa only [family, quotedNetworkIpv6, ↓reduceIte] using below
    cases stamps : row.agreed.stamps <;>
      simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, small, normalize _ _ family stamps]
  | V4 src dst =>
    have rejected : mtu ≠ 0#u32 ∧ mtu < icmp.MTU_MIN_V4 := by
      simpa only [family, quotedNetworkIpv6, Bool.false_eq_true, ↓reduceIte] using below
    cases stamps : row.agreed.stamps <;>
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
        rejected.1, rejected.2, normalize _ _ family stamps]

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
      rw [show icmp.MTU_MIN_V6.val = 1280 by unfold icmp.MTU_MIN_V6; decide] at rejected
      omega
    · simp only [version, Bool.false_eq_true, ↓reduceIte, nonzero] at floor rejected
      change mtu.val < icmp.MTU_MIN_V4.val at rejected
      rw [show icmp.MTU_MIN_V4.val = 68 by unfold icmp.MTU_MIN_V4; decide] at rejected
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

/-- A path-limit reduction caps SMSS while preserving the prior handshake and route observations. -/
theorem smssCap_append_icmp_path_reduction {M : Type} (cfg : LocalConfig) (net : Network)
    (a : Agreed) (tr : List (Entry M)) (t limit : Nat) (ie : IcmpError M) :
    smssCap cfg net a (tr ++ [.icmp t ie, .wire (.pathMtuReduced t limit)]) =
      min (smssCap cfg net a tr)
        (limit - (fixedHeaderLen + (if tsOkNow a (proj tr) then 12 else 0)) - routeOptionFloor net tr) := by
  let reduction : Event := .pathMtuReduced t limit
  have projected :
      proj (tr ++ [.icmp t ie, .wire reduction]) = proj tr ++ [reduction] := by
    unfold proj
    rw [List.filterMap_append]
    rfl
  have rx : rxs (proj tr ++ [reduction]) = rxs (proj tr) := by
    simp [rxs, reduction, List.filterMap_append, Event.rx?]
  have tx : txs (proj tr ++ [reduction]) = txs (proj tr) := by
    simp [txs, reduction, List.filterMap_append, Event.tx?]
  have peers : peerSyns (proj tr ++ [reduction]) = peerSyns (proj tr) := by
    simp [peerSyns, rx, TcpLayerTopHandshakeReclaim.withPrefix_snoc, reduction,
      List.findSome?_append]
  have stamps : tsOkNow a (proj tr ++ [reduction]) = tsOkNow a (proj tr) := by
    simp [tsOkNow, handshakeSeen, peerSyn, ourSyns, rx, tx, peers]
  have sendMss : sendMssNow net.version a (proj tr ++ [reduction]) =
      sendMssNow net.version a (proj tr) := by
    simp [sendMssNow, peerSyn, rx]
  have route : routeOptionFloor net (tr ++ [.icmp t ie, .wire reduction]) = routeOptionFloor net tr := by
    simp [routeOptionFloor, userRoute, returnRoutes, lastCall_append, lastCall, List.filterMap_append]
  change smssCap cfg net a (tr ++ [.icmp t ie, .wire reduction]) = _
  unfold smssCap
  rw [projected, sendMss, stamps, route]
  simp only [pathLimit, List.foldl_append, List.foldl_cons, List.foldl_nil, reduction, effSndMss]
  omega

/-- Read the congestion record bound after a native MTU reduction on a route without options. -/
theorem PathMtuWrite.congestion_le_smssCap {B E M : Type} {row after : conn.Conn B E}
    {room ip options : Nat} (write : PathMtuWrite row after room ip options)
    (cfg : LocalConfig) (net : Network) (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M)
    (oldCap : row.congestion.mss.val ≤ smssCap cfg net a tr)
    (optionBytes : options = if tsOkNow a (proj tr) then 12 else 0)
    (route : routeOptionFloor net tr = 0) :
    after.congestion.mss.val ≤
      smssCap cfg net a (tr ++ [.icmp t ie, .wire (.pathMtuReduced t (room - ip))]) := by
  obtain ⟨_, _, cmss, _, _, _, readMss, _, _, _, _, _, _, shape⟩ := write
  rw [smssCap_append_icmp_path_reduction, shape]
  change cmss.val ≤ _
  rw [readMss, optionBytes, route, Nat.sub_zero, fixedHeaderLen]
  omega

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

#print axioms TcpLayerTopHandshakeIcmpSpecs.path_mtu_below_floor
