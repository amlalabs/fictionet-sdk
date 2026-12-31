import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Congestion.LoweredBeforeDataSpec
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Row.Sack.Merge.SackIsLostOfHistory
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Output.PlanLost
import TcpLayer.Effect.Output.PlanAgain
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopStreamRetxLost: every position of a lost segment is lost on the SACK history

`plan_lost` (`output.rs`, RFC 6675 section 4 `NextSeg` rule 1) plans a segment inside the first
hole from `max (SND.UNA, HighRxt)` below the native loss edge. The edge is the start of a
scoreboard run from which three runs, or more than two SMSS of octets, lie above
(`lost_edge_suffix`), so every position below it has that evidence above it. Read against the
spec's SACK history (`RowSackCong`), `IsLost` holds at each position of the segment, and at the
FIN's position when the segment carries the FIN.

`RowSackCong` states the history against SND.UNA. For a position `s` above SND.UNA the blocks
that end at or below `s` either fail `IsLost (s)`'s block test or pass it with an offset past
SND.MAX (a block left behind by SND.UNA whose left edge reads as far ahead of `s`); such an
interval touches no octet up to SND.MAX, so it joins none of the intervals counted
(`lost_of_blocks`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpProtoSpec.SackRecovery (Board Apart)
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj bind_ok_inv)
open TcpLayerTopRowSackMerge
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopStreamRetxLost

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! ## The history read from a position above SND.UNA -/

/-- Moving the base back: the offset grows by the distance, within a cycle. -/
theorem seqOff_back {U U' : Nat} (v : UInt32) (h1 : U ≤ U')
    (h2 : seqOff U' v + (U' - U) < 4294967296) :
    seqOff U v = seqOff U' v + (U' - U) := by
  have hv : v.toNat < 4294967296 := v.toBitVec.isLt
  rw [seqOff_eq U' v] at h2 ⊢
  rw [seqOff_eq U v]
  omega

/-- `lost_of_history` with the block test in the hypotheses: every octet of a run above `U`
lies in a block that passes the test, and a block that passes the test is held on the board
octet by octet, or ends at or below the dropped marker, or starts past `M`. -/
theorem lost_of_blocks {U M Dr mss : Nat} {b : Board} {H : List SackBlock}
    (hap : Apart b) (hin : ∀ r ∈ b, r.2 ≤ M)
    (habove : ∀ r ∈ b, U < r.1 → ∀ p, r.1 ≤ p → p < r.2 →
      ∃ blk ∈ H, (lt32 (UInt32.ofNat U) blk.left && lt32 blk.left blk.right &&
          le32 blk.right (UInt32.ofNat M)) = true ∧
        r.1 ≤ U + seqOff U blk.left ∧ U + seqOff U blk.left ≤ p ∧
        p < U + seqOff U blk.right)
    (hpass : ∀ blk ∈ H, (lt32 (UInt32.ofNat U) blk.left && lt32 blk.left blk.right &&
          le32 blk.right (UInt32.ofNat M)) = true →
      ((∀ p, U + seqOff U blk.left ≤ p → p < U + seqOff U blk.right →
        ∃ r ∈ b, r.1 ≤ p ∧ p < r.2) ∨ U + seqOff U blk.right ≤ Dr) ∨
      M - U < seqOff U blk.left)
    {k : Nat} (hk : k < b.length) (hUk : U < (b[k]'hk).1)
    (hev : 3 ≤ ((b.drop k).filter (fun r => decide (Dr ≤ r.1))).length ∨
      (0 < mss ∧ 2 * mss < ((b.drop k).map fun r => r.2 - r.1).sum))
    (blocks : List (Nat × Nat))
    (hblocks : blocks = H.filterMap fun blk =>
      if lt32 (UInt32.ofNat U) blk.left && lt32 blk.left blk.right &&
          le32 blk.right (UInt32.ofNat M) then
        some ((blk.left - UInt32.ofNat U).toNat, (blk.right - UInt32.ofNat U).toNat)
      else none) :
    (decide (3 ≤ (mergeSackIntervals blocks).length) ||
      (decide (0 < mss) &&
        decide (2 * mss < ((mergeSackIntervals blocks).map fun iv => iv.2 - iv.1).sum))) =
      true := by
  obtain ⟨hw, hpw⟩ := (TcpLayerScoreboard.apart_iff b).1 hap
  -- every interval of `blocks` is a block of the history that passes the test
  have hiv : ∀ iv ∈ blocks, ∃ blk ∈ H, (lt32 (UInt32.ofNat U) blk.left &&
      lt32 blk.left blk.right && le32 blk.right (UInt32.ofNat M)) = true ∧
      iv = (seqOff U blk.left, seqOff U blk.right) := by
    intro iv hiv
    rw [hblocks] at hiv
    obtain ⟨blk, hblk, hsome0⟩ := List.mem_filterMap.mp hiv
    have hsome : (if lt32 (UInt32.ofNat U) blk.left && lt32 blk.left blk.right &&
          le32 blk.right (UInt32.ofNat M) then
        some ((blk.left - UInt32.ofNat U).toNat, (blk.right - UInt32.ofNat U).toNat)
      else none) = some iv := hsome0
    split at hsome
    · rename_i hf
      exact ⟨blk, hblk, hf, (Option.some.inj hsome).symm⟩
    · cases hsome
  have hmk : ∀ blk ∈ H, (lt32 (UInt32.ofNat U) blk.left && lt32 blk.left blk.right &&
      le32 blk.right (UInt32.ofNat M)) = true →
      (seqOff U blk.left, seqOff U blk.right) ∈ blocks := by
    intro blk hblk hf
    rw [hblocks]
    refine List.mem_filterMap.mpr ⟨blk, hblk, ?_⟩
    show (if lt32 (UInt32.ofNat U) blk.left && lt32 blk.left blk.right &&
          le32 blk.right (UInt32.ofNat M) then
        some ((blk.left - UInt32.ofNat U).toNat, (blk.right - UInt32.ofNat U).toNat)
      else none) = some (seqOff U blk.left, seqOff U blk.right)
    exact ite_eq_left hf
  -- an octet of a run above `U` is in a merged interval
  have cov : ∀ r ∈ b, U < r.1 → ∀ x, r.1 ≤ x → x < r.2 →
      ivCover (mergeSackIntervals blocks) (x - U) := by
    intro r hr hU x h1 h2
    obtain ⟨blk, hblk, hf, l1, l2, l3⟩ := habove r hr hU x h1 h2
    refine (mergeSackIntervals_cover blocks (x - U)).mpr ⟨_, hmk blk hblk hf, ?_, ?_⟩
    · show seqOff U blk.left ≤ x - U
      omega
    · show x - U < seqOff U blk.right
      omega
  -- an octet above `U` and the dropped marker, up to `M`, on no run, is in no merged interval
  have gap : ∀ x, U < x → Dr ≤ x → x ≤ M → ¬ (∃ s ∈ b, s.1 ≤ x ∧ x < s.2) →
      ¬ ivCover (mergeSackIntervals blocks) (x - U) := by
    intro x hx hd hxM hns hc
    obtain ⟨iv, hivm, i1, i2⟩ := (mergeSackIntervals_cover blocks (x - U)).mp hc
    obtain ⟨blk, hblk, hf, rfl⟩ := hiv iv hivm
    dsimp only at i1 i2
    rcases hpass blk hblk hf with (hon | hdr) | hfar
    · exact hns (hon x (by omega) (by omega))
    · omega
    · omega
  -- the suffix the edge names: every run of it starts above `U`
  have hdrop : b.drop k = b[k] :: b.drop (k + 1) := List.drop_eq_getElem_cons hk
  have hDpw : (b.drop k).Pairwise (fun r q => r.2 < q.1) := hpw.sublist (List.drop_sublist k b)
  have hDsub : ∀ r ∈ b.drop k, r ∈ b := fun r hr => (List.drop_sublist k b).subset hr
  have hDabove : ∀ r ∈ b.drop k, U < r.1 := by
    intro r hr
    have hDpw' := hDpw
    rw [hdrop] at hr hDpw'
    rcases List.mem_cons.mp hr with h | hr'
    · rw [h]; exact hUk
    · have h1 := (List.pairwise_cons.mp hDpw').1 r hr'
      have h2 := hw b[k] (List.getElem_mem hk)
      omega
  rw [Bool.or_eq_true]
  rcases hev with hruns | ⟨hmss, hbytes⟩
  · -- three runs at or past the dropped marker: three merged intervals
    left
    obtain ⟨K, hK⟩ : ∃ K, K = (b.drop k).filter (fun r => decide (Dr ≤ r.1)) := ⟨_, rfl⟩
    rw [← hK] at hruns
    have hKsub : K.Sublist (b.drop k) := by rw [hK]; exact List.filter_sublist
    have hKpw : K.Pairwise (fun r q => r.2 < q.1) := hDpw.sublist hKsub
    have hKmem : ∀ r ∈ K, r ∈ b ∧ U < r.1 ∧ Dr ≤ r.1 ∧ r.1 < r.2 := by
      intro r hr
      have hrD := hKsub.subset hr
      rw [hK] at hr
      exact ⟨hDsub r hrD, hDabove r hrD, of_decide_eq_true (List.mem_filter.mp hr).2,
        hw r (hDsub r hrD)⟩
    have h0 : 0 < K.length := by omega
    have h1 : 1 < K.length := by omega
    have h2 : 2 < K.length := by omega
    obtain ⟨inb0, ab0, dr0, w0⟩ := hKmem (K[0]'h0) (List.getElem_mem h0)
    obtain ⟨inb1, ab1, dr1, w1⟩ := hKmem (K[1]'h1) (List.getElem_mem h1)
    obtain ⟨inb2, ab2, dr2, w2⟩ := hKmem (K[2]'h2) (List.getElem_mem h2)
    have p01 : (K[0]'h0).2 < (K[1]'h1).1 :=
      List.pairwise_iff_getElem.1 hKpw 0 1 h0 h1 (by omega)
    have p12 : (K[1]'h1).2 < (K[2]'h2).1 :=
      List.pairwise_iff_getElem.1 hKpw 1 2 h1 h2 (by omega)
    obtain ⟨M0, hM0, a0, b0⟩ := cov _ inb0 ab0 (K[0]'h0).1 (Nat.le_refl _) w0
    obtain ⟨M1, hM1, a1, b1⟩ := cov _ inb1 ab1 (K[1]'h1).1 (Nat.le_refl _) w1
    obtain ⟨M2, hM2, a2, b2⟩ := cov _ inb2 ab2 (K[2]'h2).1 (Nat.le_refl _) w2
    have g0 := gap (K[0]'h0).2 (by omega) (by omega) (hin _ inb0)
      (apart_end_not_sacked hap inb0)
    have g1 := gap (K[1]'h1).2 (by omega) (by omega) (hin _ inb1)
      (apart_end_not_sacked hap inb1)
    have d01 : M0 ≠ M1 := by
      intro h
      exact g0 ⟨M0, hM0, by omega, by rw [h]; omega⟩
    have d02 : M0 ≠ M2 := by
      intro h
      exact g0 ⟨M0, hM0, by omega, by rw [h]; omega⟩
    have d12 : M1 ≠ M2 := by
      intro h
      exact g1 ⟨M1, hM1, by omega, by rw [h]; omega⟩
    exact decide_eq_true (three_le_length_of_mem hM0 hM1 hM2 d01 d02 d12)
  · -- more than two segments of octets: the merged intervals hold at least as many
    right
    obtain ⟨P, hP⟩ : ∃ P, P = (points (b.drop k)).map (· - U) := ⟨_, rfl⟩
    have hPnd : P.Nodup := by
      rw [hP]
      refine List.Nodup.map_on ?_ (points_nodup _ (hDpw.imp (fun h => Nat.le_of_lt h)))
      intro x hx y hy hxy
      have hxy' : x - U = y - U := hxy
      obtain ⟨r, hr, hr1, -⟩ := mem_points.mp hx
      obtain ⟨s, hs, hs1, -⟩ := mem_points.mp hy
      have := hDabove r hr
      have := hDabove s hs
      omega
    have hPlen : P.length = ((b.drop k).map fun r => r.2 - r.1).sum := by
      rw [hP, List.length_map, points_length]
    have hPcov : ∀ p ∈ P, ivCover (mergeSackIntervals blocks) p := by
      intro p hp
      rw [hP] at hp
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
      obtain ⟨r, hr, hx1, hx2⟩ := mem_points.mp hx
      exact cov r (hDsub r hr) (hDabove r hr) x hx1 hx2
    have hle := nodup_cover_length_le (mergeSackIntervals blocks) P hPnd hPcov
    rw [Bool.and_eq_true]
    exact ⟨decide_eq_true hmss, decide_eq_true (by omega)⟩

/-- **`IsLost (s)` for a position `s` from SND.UNA (`U0`) up**, from a native loss edge above
`s` and a SACK history with the three properties `RowSackCong` states against SND.UNA. -/
theorem sackIsLost_above {Message : Type} (a : Agreed) (tr : List (Entry Message))
    {U0 s M Dr : Nat} {pc : CongestionVars} {b : Board}
    (hol : outstanding (sndState a (proj tr)) (UInt32.ofNat s) = true)
    (hnxt : (sndState a (proj tr)).nxt = UInt32.ofNat M)
    (hcong : congestionNow tr = some pc)
    (hU : U0 ≤ s) (hsM : s ≤ M) (hspan : M - U0 ≤ 1073741826)
    (hap : Apart b) (hin : ∀ r ∈ b, r.2 ≤ M)
    (hright : ∀ blk ∈ sackedBlocksSinceRto a tr,
      0 < seqOff U0 blk.right ∧ seqOff U0 blk.right ≤ M - U0)
    (habove : ∀ r ∈ b, U0 < r.1 → ∀ p, r.1 ≤ p → p < r.2 →
      ∃ blk ∈ sackedBlocksSinceRto a tr, r.1 ≤ U0 + seqOff U0 blk.left ∧
        U0 + seqOff U0 blk.left ≤ p ∧ p < U0 + seqOff U0 blk.right)
    (hhist : ∀ blk ∈ sackedBlocksSinceRto a tr, 0 < seqOff U0 blk.left →
      seqOff U0 blk.left < seqOff U0 blk.right →
      (∀ p, U0 + seqOff U0 blk.left ≤ p → p < U0 + seqOff U0 blk.right →
        ∃ r ∈ b, r.1 ≤ p ∧ p < r.2) ∨ U0 + seqOff U0 blk.right ≤ Dr)
    {k : Nat} (hk : k < b.length) (hUk : s < (b[k]'hk).1)
    (hev : 3 ≤ ((b.drop k).filter (fun r => decide (Dr ≤ r.1))).length ∨
      (0 < pc.smss ∧ 2 * pc.smss < ((b.drop k).map fun r => r.2 - r.1).sum)) :
    sackIsLost a tr (UInt32.ofNat s) = true := by
  unfold sackIsLost
  simp only [hol, hnxt, hcong, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hM : seqOff s (UInt32.ofNat M) = M - s := seqOff_ofNat hsM (by omega)
  refine lost_of_blocks hap hin ?_ ?_ hk hUk hev _ rfl
  · -- a run above `s` starts above SND.UNA: its octets lie in a block starting above `s`
    intro r hr hsr p h1 h2
    obtain ⟨blk, hblk, l1, l2, l3⟩ := habove r hr (by omega) p h1 h2
    obtain ⟨-, hr2⟩ := hright blk hblk
    have eL : seqOff s blk.left = U0 + seqOff U0 blk.left - s :=
      seqOff_rebase blk.left hU (by omega)
    have eR : seqOff s blk.right = U0 + seqOff U0 blk.right - s :=
      seqOff_rebase blk.right hU (by omega)
    refine ⟨blk, hblk, ?_, by omega, by omega, by omega⟩
    rw [Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨(lt32_base_iff s blk.left).mpr ⟨by omega, by omega⟩,
      (lt32_seqOff_iff s _ _ (by omega) (by omega)).mpr (by omega)⟩,
      (le32_seqOff_iff s _ _ (by omega) (by omega)).mpr (by omega)⟩
  · -- a block that passes the test at `s`
    intro blk hblk hf
    rw [Bool.and_eq_true, Bool.and_eq_true] at hf
    obtain ⟨⟨hsl, hlr⟩, -⟩ := hf
    obtain ⟨dl0, dl1⟩ := (lt32_base_iff s blk.left).mp hsl
    obtain ⟨hr1, hr2⟩ := hright blk hblk
    by_cases hc : s < U0 + seqOff U0 blk.right
    · -- it ends above `s`: it starts above SND.UNA, where the history is read
      left
      have eR : seqOff s blk.right = U0 + seqOff U0 blk.right - s :=
        seqOff_rebase blk.right hU (by omega)
      have hlt : seqOff s blk.left < seqOff s blk.right :=
        (lt32_seqOff_iff s _ _ dl1 (by omega)).mp hlr
      have eL : seqOff U0 blk.left = seqOff s blk.left + (s - U0) :=
        seqOff_back blk.left hU (by omega)
      rcases hhist blk hblk (by omega) (by omega) with hon | hdr
      · exact Or.inl fun p h1 h2 => hon p (by omega) (by omega)
      · exact Or.inr (by omega)
    · -- it ends at or below `s`: its left edge reads as past SND.MAX
      right
      have hlen := (TcpProtoSpec.SendStream.lt32_iff _ _).mp hlr
      rw [UInt32.toNat_sub] at hlen
      simp only [Nat.reducePow] at hlen
      have hL : blk.left.toNat < 4294967296 := blk.left.toBitVec.isLt
      have hR : blk.right.toNat < 4294967296 := blk.right.toBitVec.isLt
      have e1 := seqOff_eq s blk.left
      have e2 := seqOff_eq U0 blk.right
      omega

/-! ## The planned lost segment -/

/-- **The segment `plan_lost` plans**, read off the native code: it has text, starts at or
past SND.UNA and HighRxt and ends at or below the native loss edge; with the FIN bit it ends
at the position of our FIN. -/
theorem plan_lost_below_edge {B E : Type}
    (rB : core.convert.AsRef B (Slice U8)) (mB : core.convert.AsMut B (Slice U8))
    (rE : core.convert.AsRef E (Slice assemble.Run)) (mE : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful rE mE) (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_lost rB mB rE mE c = ok (some pl))
    (hap : Apart (TcpLayerSackInv.boardOf (lw.view c.sacked.rows) c.sacked.len)) :
    ∃ edge : U64,
      assemble.lost_edge (lw.view c.sacked.rows) c.sacked.len c.incarnation.congestion.mss
        c.sacked.dropped = ok edge ∧
      0 < pl.text.val ∧ c.incarnation.send.una.val ≤ pl.seq.val ∧
      c.incarnation.send_cold.rxt.val ≤ pl.seq.val ∧
      pl.seq.val + pl.text.val ≤ edge.val ∧
      (pl.flags.val.testBit 0 = true →
        ∃ at0, c.incarnation.send.fin = .Sent at0 ∧ pl.seq.val + pl.text.val = at0.val) := by
  have hrun := (TcpEffect.plan_lost_effect rB mB rE mE c (some pl)).mp h
  generalize ho_eq : (some pl : Option output.Plan) = out at hrun
  match hrun with
  | .no_hole .. | .blocked .. => cases ho_eq
  | .planned (frm := frm) (edge := edge) (hStart := hs) (hEnd := he)
      (holeLen := i2) (minHeld := i3) (minMss := text0) (text := text)
      (from_ok := hfrm) (edge_ok := hedge) (hole_ok := hhole) (has_hole := hge)
      (hole_len_ok := hi2) (min_held_ok := hi3) (min_mss_ok := htext0)
      (text_ok := htext) (not_blocked := hcw) (plan_ok := hp) .. =>
    obtain rfl := Option.some.inj ho_eq
    rw [TcpLayerScoreboard.runs_lost_edge_eq _ _ lw] at hedge
    rw [TcpLayerScoreboard.runs_first_hole_eq _ _ lw] at hhole
    have hfrmv := TcpEffect.max64_val hfrm
    have hltv : hs.val < he.val := by
      have : ¬ (he.val ≤ hs.val) := hge
      omega
    have hi2v := TcpLayerArrive.sub_ok he hs i2 hi2
    have hi3v := TcpEffect.min64_val hi3
    have htext0v := TcpEffect.min64_val htext0
    have htextv := TcpEffect.min64_val htext
    have htxt_ne : text.val ≠ 0 := by
      intro hz
      have h0 : text = 0#u64 := UScalar.eq_of_val_eq hz
      simp [TcpEffect.planLostBlocked, h0] at hcw
    -- the hole lies below the loss edge, from `max (SND.UNA, HighRxt)`
    have hole : frm.val ≤ hs.val ∧ he.val ≤ edge.val := by
      rcases TcpLayerScoreboard.first_hole_rfc _ _ frm edge hs he hhole hap with
        ⟨_, e1, e2⟩ | ⟨_, f2, _, ⟨_, g2, _⟩ | ⟨g1, g2⟩⟩
      · omega
      · exact ⟨f2, g2⟩
      · omega
    -- the planned segment
    have planned : pl.seq = hs ∧ pl.text = text ∧
        (pl.flags.val.testBit 0 = true →
          ∃ at0, c.incarnation.send.fin = .Sent at0 ∧ hs.val + text.val = at0.val) := by
      have hbase : (TcpEffect.planAgainBaseFlags c hs text).val.testBit 0 = false := by
        unfold TcpEffect.planAgainBaseFlags
        split
        · rewrite [arrive.ACK_eq, arrive.PSH_eq]; decide
        · rewrite [arrive.ACK_eq]; decide
      match (TcpEffect.plan_again_effect rB mB rE mE c hs text pl).mp hp with
      | .not_sent .. =>
        refine ⟨rfl, rfl, fun hf => absurd hf (by dsimp only; rw [hbase]; decide)⟩
      | .sent (finAt := at0) (endSeq := j) (is_sent := hf) (end_ok := hj) =>
        refine ⟨rfl, rfl, fun hbit => ?_⟩
        cases hfg : decide (j = at0) && TcpEffect.finFits c at0 with
        | true =>
          have heq : j = at0 := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hfg).1
          exact ⟨at0, hf, by rw [← heq, TcpLayerArrive.add_ok hs text j hj]⟩
        | false =>
          exfalso
          dsimp only at hbit
          unfold TcpEffect.planAgainFlags at hbit
          rw [hfg, hbase] at hbit
          cases hbit
    obtain ⟨pseq, ptext, pfin⟩ := planned
    rw [pseq, ptext]
    exact ⟨edge, hedge, by omega, by omega, by omega, by omega, pfin⟩

/-- A run at the position of our FIN, the last below SND.MAX, has no loss evidence from it
up: it is one octet and no run lies above it. -/
theorem no_evidence_at_fin {b : Board} {Dr mss at0 mx k : Nat} (hap : Apart b)
    (hin : ∀ r ∈ b, r.2 ≤ mx) (hmx : mx ≤ at0 + 1) (hk : k < b.length)
    (hat : (b[k]'hk).1 = at0)
    (hev : 3 ≤ ((b.drop k).filter (fun r => decide (Dr ≤ r.1))).length ∨
      (0 < mss ∧ 2 * mss < ((b.drop k).map fun r => r.2 - r.1).sum)) : False := by
  obtain ⟨hw, hpw⟩ := (TcpLayerScoreboard.apart_iff b).1 hap
  have runEnd := hin _ (List.getElem_mem hk)
  have hdrop : b.drop k = [b[k]] := by
    rw [List.drop_eq_getElem_cons hk]
    congr 1
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r hr
    have hD := hpw.sublist (List.drop_sublist k b)
    rw [List.drop_eq_getElem_cons hk] at hD
    have h1 := (List.pairwise_cons.mp hD).1 r hr
    have rin := (List.drop_sublist (k + 1) b).subset hr
    have h2 := hw r rin
    have h3 := hin r rin
    have h4 := hw _ (List.getElem_mem hk)
    omega
  rw [hdrop] at hev
  rcases hev with three | ⟨_, bytes⟩
  · have := List.length_filter_le (fun r : Nat × Nat => decide (Dr ≤ r.1)) [b[k]]
    simp only [List.length_singleton] at this
    omega
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at bytes
    omega

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}

/-- **Every position from SND.UNA to below the native loss edge is lost on the SACK history**
(RFC 6675 section 4, `IsLost`). -/
theorem lost_below_edge {nm : Nat} {edge : U64}
    (rows : RowsInv mem laws config key cookieKey deviceMtu s' cs l) (slot : SlotSome mem s' at_ row)
    (four : HasFourTuple row.state)
    (sackRow : TcpLayerTopRowSack.RowSackCong (runsLaw laws) row inc)
    (hrm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (est : established inc.agreed inc.proto = true)
    (hedge : assemble.lost_edge ((runsLaw laws).view row.sacked.rows) row.sacked.len
      row.incarnation.congestion.mss row.sacked.dropped = ok edge)
    {z : Nat} (zU : row.incarnation.send.una.val ≤ z) (below : z < edge.val) :
    sackIsLost inc.agreed (entries inc.log) (UInt32.ofNat z) = true := by
  have hinv : TcpLayerSackInv.SackBoardInv (runsLaw laws) row :=
    (rows.slot_wf at_ row slot).sack_board
  have hap := hinv.apart
  have hin : ∀ r ∈ TcpLayerSackInv.boardOf ((runsLaw laws).view row.sacked.rows) row.sacked.len,
      r.2 ≤ row.incarnation.send.max.val := fun r hr => (hinv.within r hr).2
  -- the edge is the start of a run with the loss evidence from it up
  obtain ⟨k, hk, edgeAt, hev⟩ := TcpLayerScoreboard.lost_edge_suffix _ _ _ _ edge hedge (by omega)
  have runKw := ((TcpLayerScoreboard.apart_iff _).1 hap).1 _ (List.getElem_mem hk)
  have runKin := hin _ (List.getElem_mem hk)
  have hwf := (rows.slot_wf at_ row slot).connected four
  have issUna : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val := hwf.iss_le_una
  have hspanw : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826 :=
    span_of_room hwf.send_room
  have zM : z < row.incarnation.send.max.val := by omega
  have issMax : row.send.iss.val < row.send.max.val := by
    show row.incarnation.send.iss.val < row.incarnation.send.max.val
    omega
  -- the sending state and the congestion record of the log
  obtain ⟨hsiss, hsuna, hsnxt, _⟩ := hrm.snd_sync four issMax
  obtain ⟨⟨pc, hpc, _, _, hsmss⟩, _⟩ := hrm.cong_sync four est
  refine sackIsLost_above inc.agreed (entries inc.log) (U0 := row.incarnation.send.una.val)
    (M := row.incarnation.send.max.val) (Dr := row.sacked.dropped.val) ?_ hsnxt hpc zU
    (Nat.le_of_lt zM) hspanw hap hin (sackRow.sack_right four)
    (sackRow.sack_above four) (sackRow.sack_hist four) hk (by rw [← edgeAt]; exact below)
    (by rw [hsmss]; exact hev)
  show outstanding (sndState inc.agreed inc.proto) (UInt32.ofNat z) = true
  unfold outstanding
  rw [hsiss, hsuna, hsnxt]
  exact TcpLayerTopRowRecovery.inRange32_lift zU zM (Nat.lt_of_le_of_lt hspanw (by decide))

/-- **Every position of the segment `plan_lost` plans is lost on the SACK history** (RFC 6675
section 4, `NextSeg` rule 1 and `IsLost`), and so is the position of our FIN when the segment
carries the FIN. The segment has text and starts at or past SND.UNA and HighRxt. -/
theorem lost_plan_lost {nm : Nat} {src : conn.Conn Bf Rn} {pl : output.Plan}
    (rows : RowsInv mem laws config key cookieKey deviceMtu s' cs l) (slot : SlotSome mem s' at_ row)
    (four : HasFourTuple row.state)
    (sackRow : TcpLayerTopRowSack.RowSackCong (runsLaw laws) row inc)
    (hrm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (est : established inc.agreed inc.proto = true)
    (srcEq : ({ src with incarnation.congestion.cwnd := row.incarnation.congestion.cwnd, incarnation.cc := row.incarnation.cc, now := row.now } : conn.Conn Bf Rn) = row)
    (lost : output.Conn.plan_lost mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst src = ok (some pl)) :
    0 < pl.text.val ∧ row.send.una.val ≤ pl.seq.val ∧ row.send_cold.rxt.val ≤ pl.seq.val ∧
    (∀ z, pl.seq.val ≤ z → z < pl.seq.val + pl.text.val →
      sackIsLost inc.agreed (entries inc.log) (UInt32.ofNat z) = true) ∧
    (pl.flags.val.testBit 0 = true →
      sackIsLost inc.agreed (entries inc.log) (UInt32.ofNat (pl.seq.val + pl.text.val)) = true) := by
  -- the planning row is the row, but for cwnd, the CUBIC state and the clock
  have esend : src.incarnation.send = row.incarnation.send :=
    by have e := congrArg (fun r : conn.Conn Bf Rn => r.incarnation.send) srcEq; exact e
  have esack : src.sacked = row.sacked :=
    by have e := congrArg (fun r : conn.Conn Bf Rn => r.sacked) srcEq; exact e
  have ecold : src.incarnation.send_cold = row.incarnation.send_cold :=
    by have e := congrArg (fun r : conn.Conn Bf Rn => r.incarnation.send_cold) srcEq; exact e
  have emss : src.incarnation.congestion.mss = row.incarnation.congestion.mss :=
    by have e := congrArg (fun r : conn.Conn Bf Rn => r.incarnation.congestion.mss) srcEq; exact e
  -- the scoreboard: in order, every run above SND.UNA and ending by SND.MAX
  have hinv : TcpLayerSackInv.SackBoardInv (runsLaw laws) row :=
    (rows.slot_wf at_ row slot).sack_board
  have hap := hinv.apart
  have hin : ∀ r ∈ TcpLayerSackInv.boardOf ((runsLaw laws).view row.sacked.rows) row.sacked.len,
      r.2 ≤ row.incarnation.send.max.val := fun r hr => (hinv.within r hr).2
  obtain ⟨edge, hedge, tpos, seqUna, seqRxt, endEdge, pfin⟩ :=
    plan_lost_below_edge _ _ _ _ (runsLaw laws) src pl lost (by rw [esack]; exact hap)
  rw [esack, emss] at hedge
  rw [esend] at seqUna pfin
  rw [ecold] at seqRxt
  -- the edge is the start of a run with the loss evidence from it up
  obtain ⟨k, hk, edgeAt, hev⟩ := TcpLayerScoreboard.lost_edge_suffix _ _ _ _ edge hedge (by omega)
  have runKw := ((TcpLayerScoreboard.apart_iff _).1 hap).1 _ (List.getElem_mem hk)
  have runKin := hin _ (List.getElem_mem hk)
  -- the send sequence of the row
  have hwf := (rows.slot_wf at_ row slot).connected four
  have issUna := hwf.iss_le_una
  have finSlot := hwf.fin_sent
  have issUna' : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val := issUna
  have lostAt : ∀ z, pl.seq.val ≤ z → z < edge.val →
      sackIsLost inc.agreed (entries inc.log) (UInt32.ofNat z) = true := fun z from_ below =>
    lost_below_edge rows slot four sackRow hrm est hedge (Nat.le_trans seqUna from_) below
  refine ⟨tpos, seqUna, seqRxt, fun z hz1 hz2 => lostAt z hz1 (by omega), fun finBit => ?_⟩
  -- the position of the FIN: below the edge, since a run at it has no loss evidence
  obtain ⟨at0, hf, atv⟩ := pfin finBit
  refine lostAt _ (by omega) ?_
  by_contra notBelow
  have unaAt : row.send.una.val ≤ at0.val := by
    show row.incarnation.send.una.val ≤ at0.val
    omega
  have atSlot := (finSlot at0 hf).1 unaAt
  have maxBuf := rows.send_max_le_buf at_ row slot four
  rw [show row.send.fin = conn.Fin.Sent at0 from hf] at maxBuf
  simp only [unaAt, ↓reduceIte] at maxBuf
  have maxAt : row.incarnation.send.max.val ≤ at0.val + 1 := by
    have m' : row.incarnation.send.max.val ≤ textStart row + row.send_buffer.len.val + 1 := maxBuf
    omega
  have edgeFin : edge.val = at0.val := by omega
  exact no_evidence_at_fin hap hin maxAt hk (edgeAt.symm.trans edgeFin) hev

#print axioms lost_of_blocks
#print axioms sackIsLost_above
#print axioms lost_plan_lost

end TcpLayerTopStreamRetxLost
