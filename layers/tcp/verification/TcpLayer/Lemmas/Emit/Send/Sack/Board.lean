import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.ReceiveState
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Lists.RecvOctetsHeldSubsetQueued
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Row.Sack.Merge.SackIsLostOfHistory
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard

/-! # The held runs as SACK blocks (`TcpLayerTopEmitSendSackBoard`)

A row's out-of-order runs (`early`, the board `boardOf`) are exactly the maximal runs of the
octets the specification holds (`receiveState`'s queue less the FIN) above RCV.NXT, read off
fields the row already carries:

* every octet of a run is queued (`recv_early_bytes`, `recvOctets_held_subset_queued`) and is
  not the FIN: a FIN kept ahead of RCV.NXT is the end of a run (`rcv_sync`, `kept_fin_backed`),
  which no run holds, and a FIN taken lies just below RCV.NXT (`receiveState_fin_of_finDone`);
* every queued octet other than the FIN lies in a run (`rcv_sync`), and every newest octet at or
  past RCV.NXT lies in the run at `early_last` (`early_last_newest`), so the octets just below a
  run's start and at its end are neither held nor newest: the runs are apart (`RunsInv`).

The runs lie above RCV.NXT and at most 2^30 past it (`early_above_next`, `RunsInv.within`,
`window_limit`), so sequence numbers of their octets are distinct. `blockOk_of_run`: each run,
on the wire, meets `SackBlockOk` (RFC 2018 sections 3 and 8). `first_rule`: the run at
`early_last` holds the triggering segment (RFC 2018 section 4). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.SackRecovery TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerArrive (ofNat32 ofNat32_eq lt32_nat le32_nat)
open TcpLayerTopDataProcPos (inRange32_iff_nat ofNat32_sub_toNat le32_ofNat_true)

set_option autoImplicit false

namespace TcpLayerTopEmitSendSackBoard

/-! ## Sequence numbers of a window's octets -/

theorem ofNat_mod (n : Nat) : UInt32.ofNat (n % 4294967296) = UInt32.ofNat n := by
  rw [ofNat32_eq, Nat.mod_mod]

theorem ofNat_sub_one {s : Nat} (hs : 1 ≤ s) : UInt32.ofNat s - 1 = UInt32.ofNat (s - 1) := by
  apply UInt32.toNat_inj.mp
  have h1 : (1 : UInt32).toNat = 1 := rfl
  simp only [UInt32.toNat_sub, ofNat32, h1, Nat.reducePow]
  omega

theorem ofNat_eq_imp {a b N : Nat} (h : UInt32.ofNat a = UInt32.ofNat b)
    (ha : N ≤ a) (ha' : a ≤ N + 1073741824) (hb : N ≤ b) (hb' : b ≤ N + 1073741824) : a = b := by
  rw [ofNat32_eq] at h
  omega

theorem lt32_ofNat {a b : Nat} (hab : a < b) (hd : b - a < 2147483648) :
    lt32 (UInt32.ofNat a) (UInt32.ofNat b) = true := by
  rw [lt32_nat, ofNat32, ofNat32, decide_eq_true_eq]
  omega

/-- An octet in `[ofNat s, ofNat s + n)` is `ofNat p` for some `p` in `[s, s + n)`. -/
theorem of_inRange {s n : Nat} {x : UInt32} (h : inRange32 (UInt32.ofNat s) n x = true) :
    ∃ p, s ≤ p ∧ p < s + n ∧ x = UInt32.ofNat p := by
  rw [inRange32_iff_nat] at h
  refine ⟨s + (x - UInt32.ofNat s).toNat, by omega, by omega, ?_⟩
  apply UInt32.toNat_inj.mp
  have hx : x.toNat < 4294967296 := x.toBitVec.isLt
  simp only [UInt32.toNat_sub, ofNat32, Nat.reducePow]
  omega

/-! ## Runs on a board in order -/

/-- On a board in order, the octet just below a run's start lies in no run. -/
theorem apart_pred_not_sacked {b : Board} (hap : Apart b) {r : Nat × Nat} (hr : r ∈ b) :
    ¬ ∃ s ∈ b, s.1 ≤ r.1 - 1 ∧ r.1 - 1 < s.2 ∧ 1 ≤ r.1 := by
  obtain ⟨hw, hpw⟩ := (TcpLayerScoreboard.apart_iff b).1 hap
  rintro ⟨s, hs, h1, h2, h3⟩
  have hwr := hw r hr
  have hws := hw s hs
  rcases TcpLayerTopRowSackMerge.pairwise_trichotomy b hpw hr hs with rfl | h | h <;> omega

theorem mem_board {rows : Slice assemble.Run} {len : Usize} {j : Nat} (hj : j < len.val)
    {r : assemble.Run} (h : rows.val[j]? = some r) : (r.start.val, r.«end».val) ∈ boardOf rows len := by
  refine List.mem_map.mpr ⟨r, List.mem_iff_getElem?.mpr ⟨j, ?_⟩, rfl⟩
  rw [List.getElem?_take]
  simp [hj, h]

/-! ## The held octets and the runs -/

/-- The held octets of `SendLocal` for the log `p`: queued above RCV.NXT and not the FIN. -/
def heldOf (a : Agreed) (p : List Event) (y : UInt32) : Bool :=
  match receiveState a p with
  | some q => decide (y ∈ q.queued ∧ q.fin ≠ some y)
  | none => false

/-- The SACK state of an ACK sent after the log `p`. -/
def stateOf (a : Agreed) (p : List Event) : SackState :=
  { held := heldOf a p, trigger := sackTrigger a p, priorHeld := sackPriorQueued a p }

theorem lookup_mem {xs : List (UInt32 × UInt8)} {y : UInt32} {v : UInt8}
    (h : xs.lookup y = some v) : (y, v) ∈ xs := by
  induction xs with
  | nil => cases h
  | cons hd tl ih =>
    rcases hd with ⟨k, u⟩
    simp only [List.lookup_cons] at h
    cases hky : (y == k)
    · rw [hky] at h; exact List.mem_cons_of_mem _ (ih h)
    · rw [hky] at h; obtain rfl := Option.some.inj h; obtain rfl := beq_iff_eq.mp hky
      exact List.mem_cons_self ..

section board

variable {Bf Rn : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {Secret : Type}

/-- The facts the SACK blocks of a row read: the row matches its incarnation outside SYN-SENT,
its runs are in order within the receive window, the window is at most 2^30, and the
incarnation's log is a valid trace. -/
structure SackRows (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (l : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg)
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network) (hi : Nat) : Prop where
  hrm : RowMatchesInc lwB lwE l nm row inc
  hft : HasFourTuple row.state
  hnss : row.state ≠ .SynSent
  hruns : RunsInv lwE row.early row.recv.next.val hi
  hhi : hi ≤ row.recv.edge.val
  hwin : row.recv.edge.val - row.recv.next.val ≤ 1073741824
  hevs : ∀ pe ∈ withPrefix inc.proto, EventOk net (cfgOf secret) inc.agreed pe

namespace SackRows

variable {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
  {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
  {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {hi : Nat}
  (B : SackRows lwB lwE l nm row inc cfgOf secret net hi)
include B

/-- A run lies above RCV.NXT and at most 2^30 past it. -/
theorem bounds {r : Nat × Nat} (hr : r ∈ boardOf (lwE.view row.early.rows) row.early.len) :
    row.recv.next.val < r.1 ∧ r.1 < r.2 ∧ r.2 ≤ row.recv.next.val + 1073741824 := by
  have h1 := B.hrm.early_above_next B.hft r hr
  have h2 := ((TcpLayerScoreboard.apart_iff _).1 B.hruns.apart).1 r hr
  have h3 := (B.hruns.within r hr).2
  have := B.hhi
  have := B.hwin
  omega

/-- An octet of a run is held. -/
theorem held_of_run {r : Nat × Nat} (hr : r ∈ boardOf (lwE.view row.early.rows) row.early.len)
    {p : Nat} (h1 : r.1 ≤ p) (h2 : p < r.2) : heldOf inc.agreed inc.proto (UInt32.ofNat p) = true := by
  obtain ⟨rs, hrs, hnx, hfd, hfk, -, -, -, -⟩ := B.hrm.rcv_sync B.hft B.hnss
  obtain ⟨hn, -, he⟩ := B.bounds hr
  unfold heldOf
  rw [hrs, decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · obtain ⟨hlk, -⟩ := B.hrm.recv_early_bytes B.hft B.hnss r hr p h1 h2
    have hc := TcpLayerTopDataArriveRfcCore.recvOctets_held_subset_queued inc.agreed inc.proto rs hrs
      _ (lookup_mem hlk)
    simpa [List.contains_eq_mem] using hc
  · intro hf
    cases hrf : row.recv.fin with
    | false =>
      rw [hfk hrf] at hf
      have hk : (keptPeerFin row).isSome = true := by rw [hf]; rfl
      obtain ⟨r0, hr0, hr0e⟩ := B.hrm.kept_fin_backed B.hft hk
      unfold keptPeerFin at hf
      split at hf
      · rename_i hcond
        obtain ⟨-, hlo, hhi'⟩ := hcond
        have heq := ofNat_eq_imp (N := row.recv.next.val) (Option.some.inj hf) hlo (by have := B.hwin; omega)
          (by omega) (by omega)
        exact TcpLayerTopRowSackMerge.apart_end_not_sacked B.hruns.apart hr0
          ⟨r, hr, by omega, by omega⟩
      · cases hf
    | true =>
      have hfin := TcpLayerTopCloseArriveTwSpec.receiveState_fin_of_finDone B.hevs hrs (hfd.trans hrf)
      rw [hfin, hnx] at hf
      have h1' : (1 : UInt32).toNat = 1 := rfl
      have hv := congrArg UInt32.toNat (Option.some.inj hf)
      simp only [UInt32.toNat_sub, ofNat32, h1', Nat.reducePow] at hv
      omega

/-- A queued octet other than the FIN, or a newest octet at or past RCV.NXT, lies in a run. -/
theorem run_of_reported {y : UInt32}
    (hy : (stateOf inc.agreed inc.proto).reported y = true)
    (hle : le32 (UInt32.ofNat row.recv.next.val) y = true) (hlen : 0 < row.early.len.val) :
    ∃ r ∈ boardOf (lwE.view row.early.rows) row.early.len, ∃ p, r.1 ≤ p ∧ p < r.2 ∧
      y = UInt32.ofNat p := by
  unfold SackState.reported at hy
  rcases Bool.or_eq_true _ _ |>.mp hy with hh | hn
  · obtain ⟨rs, hrs, -, -, -, -, -, -, hq⟩ := B.hrm.rcv_sync B.hft B.hnss
    change heldOf inc.agreed inc.proto y = true at hh
    unfold heldOf at hh
    rw [hrs, decide_eq_true_eq] at hh
    rcases hq y hh.1 with h | h
    · exact h
    · exact absurd h hh.2
  · have hn' : newestOctet inc.agreed inc.proto y = true := hn
    obtain ⟨hlt, r0, hr0, p, h1, h2, rfl⟩ := B.hrm.early_last_newest B.hft hlen y hn' hle
    exact ⟨_, mem_board hlt hr0, p, h1, h2, rfl⟩

/-- A run on the wire meets `SackBlockOk` against the ACK of RCV.NXT (RFC 2018 sections 3
and 8). -/
theorem blockOk_of_run {r : Nat × Nat} (hr : r ∈ boardOf (lwE.view row.early.rows) row.early.len)
    (hlen : 0 < row.early.len.val) :
    SackBlockOk (stateOf inc.agreed inc.proto) (UInt32.ofNat row.recv.next.val)
      { left := UInt32.ofNat r.1, right := UInt32.ofNat r.2 } := by
  obtain ⟨hn, hse, he⟩ := B.bounds hr
  have hsub : (UInt32.ofNat r.2 - UInt32.ofNat r.1).toNat = r.2 - r.1 :=
    ofNat32_sub_toNat (by omega) (by omega)
  refine ⟨lt32_ofNat hse (by omega), lt32_ofNat hn (by omega), ?_, ?_, ?_⟩
  · intro x hx
    rw [hsub] at hx
    obtain ⟨p, h1, h2, rfl⟩ := of_inRange hx
    unfold SackState.reported
    rw [Bool.or_eq_true]
    exact Or.inl (B.held_of_run hr h1 (by omega))
  · show (stateOf inc.agreed inc.proto).reported (UInt32.ofNat r.1 - 1) = false
    rw [ofNat_sub_one (by omega)]
    apply Bool.eq_false_iff.mpr
    intro hy
    obtain ⟨s, hs, p, h1, h2, hp⟩ :=
      B.run_of_reported hy (le32_ofNat_true (by omega) (by omega)) hlen
    obtain ⟨hn', -, he'⟩ := B.bounds hs
    have := ofNat_eq_imp (N := row.recv.next.val) hp (by omega) (by omega) (by omega) (by omega)
    exact apart_pred_not_sacked B.hruns.apart hr ⟨s, hs, by omega, by omega, by omega⟩
  · show (stateOf inc.agreed inc.proto).reported (UInt32.ofNat r.2) = false
    apply Bool.eq_false_iff.mpr
    intro hy
    obtain ⟨s, hs, p, h1, h2, hp⟩ :=
      B.run_of_reported hy (le32_ofNat_true (by omega) (by omega)) hlen
    obtain ⟨hn', -, he'⟩ := B.bounds hs
    have := ofNat_eq_imp (N := row.recv.next.val) hp (by omega) (by omega) (by omega) (by omega)
    exact TcpLayerTopRowSackMerge.apart_end_not_sacked B.hruns.apart hr ⟨s, hs, by omega, by omega⟩

/-- The run at `early_last` holds every octet at or past RCV.NXT of the segment that triggered
the ACK, unless that segment advanced the Acknowledgment Number (RFC 2018 section 4): a first
block `f` that is that run on the wire, whenever the run exists, meets the first-block rule. -/
theorem first_rule (hlen : 0 < row.early.len.val) (f : SackBlock)
    (hf : ∀ r, row.recv_cold.early_last.val < row.early.len.val →
      (lwE.view row.early.rows).val[row.recv_cold.early_last.val]? = some r →
      f = { left := UInt32.ofNat r.start.val, right := UInt32.ofNat r.«end».val }) :
    match (stateOf inc.agreed inc.proto).trigger with
    | some tr =>
        tr.advancedAck = false →
        ∀ y, inRange32 tr.firstSeq tr.len y = true →
          le32 (UInt32.ofNat row.recv.next.val) y = true →
          inRange32 f.left (f.right - f.left).toNat y = true
    | none => True := by
  dsimp only [stateOf]
  split
  · rename_i tr htr
    intro hadv y hy hle
    have hnew : newestOctet inc.agreed inc.proto y = true := by
      unfold newestOctet; rw [htr]; simp [hadv, hy]
    obtain ⟨hlt, r, hr, p, h1, h2, rfl⟩ := B.hrm.early_last_newest B.hft hlen y hnew hle
    rw [hf r hlt hr]
    obtain ⟨hn, hse, he⟩ : row.recv.next.val < r.start.val ∧ r.start.val < r.«end».val ∧
        r.«end».val ≤ row.recv.next.val + 1073741824 := B.bounds (mem_board hlt hr)
    have hd1 : (UInt32.ofNat p - UInt32.ofNat r.start.val).toNat = p - r.start.val :=
      ofNat32_sub_toNat h1 (by omega)
    have hd2 : (UInt32.ofNat r.«end».val - UInt32.ofNat r.start.val).toNat =
        r.«end».val - r.start.val := ofNat32_sub_toNat (by omega) (by omega)
    dsimp only
    rw [inRange32_iff_nat, hd1, hd2]
    omega
  · trivial

end SackRows

end board

end TcpLayerTopEmitSendSackBoard
