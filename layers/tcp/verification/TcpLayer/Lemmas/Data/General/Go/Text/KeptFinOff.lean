import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.AdvanceUnaColdAckStorage
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.ArriveFinOpenUnack
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Helpers
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Hold.Early
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.Proc.Text.ArriveTextNofinOpenBytesSpec
import TcpLayer.Lemmas.Data.Proc.Text.TakeTextNofinEarlyNonemptySpec
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff

/-! # A FIN with no text at RCV.NXT on a row keeping a FIN (`TcpLayerTopDataGeneralGoTextKeptFinOff`)

RFC 9293 section 3.10.7.4, seventh and eighth checks, on an ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2
row that keeps a peer FIN ahead of RCV.NXT (`KeptFin`): a FIN segment whose text does not reach
RCV.NXT in order (none, past RCV.NXT, or all below it) and whose run does not take a FIN. The text
step reads the FIN only to owe an ACK for a bare FIN beyond RCV.NXT, so the run is the FIN-free
run's (`finFree`) up to that ACK bit, then `hold_fin` at the FIN's place: ignored at or below
RCV.NXT, at or past the edge or the kept FIN, or past every held run; else the held runs cut at it
(native arrive.rs `hold_fin`).

* `take_text_finFree_off`: `take_text` off RCV.NXT does not read the FIN.
* `arrive_text_kept_fin_off`: the run is `hold_fin` on the FIN-free run's row with the ACK bit
  raised, at a place other than RCV.NXT.
* `arrive_text_kept_untaken_twin`: the row is the FIN-free run's but for the ACK bit, the cold
  mask, the kept FIN and the run table.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerAcceptable (ok_of_spec lifted)
open TcpLayerArrive (ok_inj)
open TcpLayerTopCloseArriveFinTake (finFree finFree_fin finFree_syn urgStep textStage finStep
  limitStep)

set_option autoImplicit false

namespace TcpLayerTopDataGeneralGoTextKeptFinOff

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **`take_text` off RCV.NXT reads no FIN**: text starting past RCV.NXT is held
(`hold_early`) and not whole; text all below RCV.NXT owes an ACK and is whole exactly when it
ends at RCV.NXT. Neither branch reads the flags. -/
theorem take_text_finFree_off (c : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8) (pos : U64)
    (hoff : c.recv.next.val < pos.val ∨ pos.val + sg.text.val ≤ c.recv.next.val)
    (hskip : c.recv.next.val - pos.val < 2 ^ UScalarTy.Usize.numBits) :
    arrive.Conn.take_text iR iM eR eM c sg bytes pos =
      arrive.Conn.take_text iR iM eR eM c (finFree sg) bytes pos ∧
    (c.recv.next.val < pos.val → ∀ w x,
      arrive.Conn.take_text iR iM eR eM c sg bytes pos = ok (w, x) → w = false) ∧
    (pos.val + sg.text.val ≤ c.recv.next.val → ∃ w,
      arrive.Conn.take_text iR iM eR eM c sg bytes pos =
        ok (w, { c with incarnation := { c.incarnation with ack_owed := true } }) ∧
      (w = true ↔ pos.val + sg.text.val = c.recv.next.val)) := by
  have hat : (finFree sg).at = sg.at := rfl
  have htx : (finFree sg).text = sg.text := rfl
  by_cases hgt : pos > c.recv.next
  · have hgtv : c.recv.next.val < pos.val := hgt
    refine ⟨?_, ?_, fun h => absurd h (by omega)⟩
    · unfold arrive.Conn.take_text
      rw [hat, htx]
      simp only [hgt, ↓reduceIte]
    · intro _ w x run
      unfold arrive.Conn.take_text at run
      simp only [hgt, ↓reduceIte] at run
      obtain ⟨y, -, hy⟩ := TcpLayerArrive.bind_ok_inv run
      exact (Prod.mk.inj (ok_inj hy).symm).1
  · have hle : pos.val ≤ c.recv.next.val := by
      have : ¬ c.recv.next.val < pos.val := hgt
      omega
    have hbelow : pos.val + sg.text.val ≤ c.recv.next.val := by
      rcases hoff with h | h
      · omega
      · exact h
    obtain ⟨diff, hdiff, hdiffv⟩ := TcpLayerTopCloseArriveTextSpec.sub_ok c.recv.next pos hle
    have hskip_v : (UScalar.cast .Usize diff).val = diff.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by omega)
    have hsk : (UScalar.cast .Usize diff) >= sg.text := by
      change sg.text.val ≤ (UScalar.cast .Usize diff).val
      rw [hskip_v, hdiffv]; omega
    have hrun : arrive.Conn.take_text iR iM eR eM c sg bytes pos =
        ok (decide (UScalar.cast .Usize diff = sg.text),
          { c with incarnation := { c.incarnation with ack_owed := true } }) := by
      unfold arrive.Conn.take_text
      simp only [hgt, ↓reduceIte, hdiff, bind_ok, lift, hsk]
    have hrun0 : arrive.Conn.take_text iR iM eR eM c (finFree sg) bytes pos =
        ok (decide (UScalar.cast .Usize diff = sg.text),
          { c with incarnation := { c.incarnation with ack_owed := true } }) := by
      unfold arrive.Conn.take_text
      rw [htx]
      simp only [hgt, ↓reduceIte, hdiff, bind_ok, lift, hsk]
    refine ⟨hrun.trans hrun0.symm, fun h => absurd h (by omega), fun _ => ⟨_, hrun, ?_⟩⟩
    constructor
    · intro h
      have he : UScalar.cast .Usize diff = sg.text := of_decide_eq_true h
      have := congrArg UScalar.val he
      rw [hskip_v, hdiffv] at this
      omega
    · intro h
      apply decide_eq_true
      apply UScalar.eq_of_val_eq
      rw [hskip_v, hdiffv]
      omega

/-- The FIN step of a whole text on an open row below the edge takes a FIN. -/
private theorem whole_takes (X c' : conn.Conn B E) (sg : arrive.Seg) (pos : U64)
    (hfin : (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true)
    (hXf : X.recv.fin = false) (hroom : X.recv.next.val < X.recv.edge.val)
    (hlim : X.recv.edge.val < seq.LIMIT.val)
    (hrun : (do
      let c3 ← finStep iR iM eR eM X true sg pos
      limitStep iR iM eR eM c3) = ok c') :
    c'.recv.fin = true := by
  rw [TcpLayerTopCloseArriveFinTake.finStep_whole iR iM eR eM X sg pos hfin] at hrun
  obtain ⟨c'', hfr, htl⟩ := TcpLayerTopCloseArriveFinTake.finTail_fin iR iM eR eM X hroom hXf
    (by omega)
  rw [htl] at hrun
  obtain rfl := ok_inj hrun
  exact (TcpLayerArrive.arrive_fin_fin_edge iR iM eR eM _ _ hfr).1

/-- **The run of a FIN with no text at RCV.NXT on a kept row** (`KeptFin`, the text past RCV.NXT,
all below it, or none), when it takes no FIN: the FIN-free run's row `c0`, with the ACK bit raised
or kept, then `hold_fin` at the FIN's place, which is not RCV.NXT (a bare FIN or old text ending at
RCV.NXT is whole and taken). -/
theorem arrive_text_kept_fin_off (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c c' : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hfresh : c.recv.fin = false)
    (hfin : (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true)
    (hsyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false)
    (hcms : ColdMaskSound c) (hwf_rx : RingWf lwB c.recv_buffer)
    (hinv_early : TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val c.recv.edge.val)
    (hwin_le_rm : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnext_le_edge : c.recv.next.val ≤ c.recv.edge.val)
    (hedge_lt : c.recv.edge.val < seq.LIMIT.val)
    (hnot_at_next : ¬ TcpLayerTopDataRunsMem.inBoard
      (TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val)
    (hseg : sg.at.val + sg.text.val ≤ bytes.length) (htext_lt : sg.text.val < 2 ^ 62)
    (hkept : TcpLayerArrive.KeptFin c)
    (hoff : sg.text.val = 0 ∨ c.recv.next.val < lifted c.recv.next.val sg.seq.val ∨
      lifted c.recv.next.val sg.seq.val + sg.text.val ≤ c.recv.next.val)
    (hrun : arrive.Conn.arrive_text iR iM eR eM c sg bytes = ok c')
    (huntaken : c'.recv.fin = false) :
    ∃ c0, arrive.Conn.arrive_text iR iM eR eM c (finFree sg) bytes = ok c0 ∧
      TcpLayerTopDataProcText.ArriveTextOpenPost lwB lwE c c0 (finFree sg) bytes ∧
      TcpLayerTopDataProcText.KeptOffNextPost lwE c c0 (finFree sg) ∧
      TcpLayerTopDataProcText.MarkerKept c c0 ∧
      lifted c.recv.next.val sg.seq.val + sg.text.val ≠ c.recv.next.val ∧
      ∃ (ao : Bool) (fin : U64), (c0.ack_owed = true → ao = true) ∧
        fin.val = lifted c.recv.next.val sg.seq.val + sg.text.val ∧
        arrive.Conn.hold_fin iR iM eR eM { c0 with incarnation.ack_owed := ao } fin = ok c' := by
  have hlim_eq : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  have hnext_lt : c.recv.next.val < 2 ^ 62 := by omega
  obtain ⟨pos, hpos, hposv⟩ := ok_of_spec (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq hnext_lt)
  have hpos_near : pos.val ≤ c.recv.next.val + 2147483648 ∧
      c.recv.next.val ≤ pos.val + 2147483648 := by
    rw [hposv]; unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist; split <;> omega
  have h32 : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := by
    apply Nat.pow_le_pow_right (by decide)
    rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
  have hskip : c.recv.next.val - pos.val < 2 ^ UScalarTy.Usize.numBits := by omega
  have hfit : pos.val + sg.text.val < 2 ^ 64 := by omega
  have hkf1 : c.recv.next.val ≤ c.recv_cold.early_fin.val := hkept.1
  have hkf2 : c.recv_cold.early_fin.val < c.recv.edge.val := hkept.2
  -- Both runs in stages, after the same URG step.
  have hstages := TcpLayerTopCloseArriveFinTake.arrive_text_stages iR iM eR eM c sg bytes pos
    hstate hsyn hpos
  have hstages0 := TcpLayerTopCloseArriveFinTake.arrive_text_stages iR iM eR eM c (finFree sg)
    bytes pos hstate (by rw [finFree_syn]; exact hsyn) hpos
  have hbuf : c.recv_buffer.len.val < 2 ^ 64 - 1 := by
    have h1 := hwf_rx.1
    have h2 := hwf_rx.2.1
    have h3 := TcpLayerTopDataRing.usize_max_le_u64_max
    simp only [U64.max_def, U64.numBits, UScalarTy.numBits] at h3
    omega
  obtain ⟨c1, hc1, hn1, he1, hb1, hearly1, hf1, -, -, hcms1, -⟩ :=
    TcpLayerTopCloseArriveFinTake.urgStep_frame iR iM eR eM c sg hcms (by omega) hbuf
  have hc1' : urgStep iR iM eR eM c (finFree sg) = ok c1 := by
    rw [TcpLayerTopCloseArriveFinTake.urgStep_finFree]; exact hc1
  rw [hc1, bind_ok] at hstages
  rw [hc1', bind_ok] at hstages0
  rw [hstages] at hrun
  have hn1v : c1.recv.next.val = c.recv.next.val := by rw [hn1]
  have he1v : c1.recv.edge.val = c.recv.edge.val := by rw [he1]
  -- A whole text step takes the FIN.
  have notWhole : ∀ (Y : conn.Conn B E),
      textStage iR iM eR eM c1 sg bytes pos = ok (Y, true) →
      Y.recv.fin = false → Y.recv.next.val = c.recv.next.val →
      Y.recv.edge.val = c.recv.edge.val → False := by
    intro Y hts hYf hYn hYe
    rw [hts, bind_ok] at hrun
    have := whole_takes Y c' sg pos hfin hYf (by omega) (by omega) hrun
    rw [huntaken] at this
    cases this
  -- A bare FIN at RCV.NXT is whole and taken: the text is off RCV.NXT.
  have hoffP : c.recv.next.val < pos.val ∨ pos.val + sg.text.val ≤ c.recv.next.val := by
    rcases hoff with h0 | h0
    · by_cases hp : pos = c1.incarnation.recv.next
      · exfalso
        have htext0 : sg.text = 0#usize := by
          apply UScalar.eq_of_val_eq; rw [h0]; rfl
        have hts := TcpLayerTopCloseArriveFinTake.textStage_bare iR iM eR eM c1 sg bytes pos htext0
        rw [ite_eq_left hp] at hts
        exact notWhole _ hts
          (by show c1.recv.fin = false; rw [hf1]; exact hfresh) hn1v he1v
      · have hpv : pos.val ≠ c1.recv.next.val := fun h => hp (UScalar.eq_of_val_eq h)
        rw [hn1v] at hpv
        omega
    · rw [hposv]; exact h0
  -- The run of the same segment without its FIN.
  have hsyn0 : ((finFree sg).flags &&& arrive.SYN) = 0#u8 :=
    TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_syn _)
      (by rw [finFree_syn]; exact hsyn)
  have hfin0 : ((finFree sg).flags &&& arrive.FIN) = 0#u8 :=
    TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_fin _) (finFree_fin sg)
  obtain ⟨c0, hrun0, hpost0, -, koff0, mark0⟩ :=
    TcpLayerTopDataProcText.arrive_text_open_bytes_marker lwB lwE c (finFree sg) bytes
      hstate hfresh hsyn0 hfin0 hwf_rx hinv_early hwin_le_rm hnext_le_edge hedge_lt hnot_at_next
      hseg (Or.inr (by
        show c.recv.next.val < lifted c.recv.next.val sg.seq.val ∨
          lifted c.recv.next.val sg.seq.val + sg.text.val ≤ c.recv.next.val
        rw [← hposv]; exact hoffP))
  refine ⟨c0, hrun0, hpost0, koff0, mark0, ?_⟩
  obtain ⟨hn0, -⟩ := koff0 hkept
  have hpost := hpost0
  dsimp only [TcpLayerTopDataProcText.ArriveTextOpenPost] at hpost
  obtain ⟨-, -, -, -, -, -, -, htake0⟩ := hpost
  dsimp only [TcpLayerTopDataProcText.TakeTextBytesPost, finFree] at htake0
  obtain ⟨-, -, -, -, -, -, -, hruns0, -⟩ := htake0
  have hlen0 : c0.early.len.val ≤ (lwE.view c0.early.rows).length := hruns0.len_le
  rw [hstages0] at hrun0
  -- The FIN-free run is its text step's row.
  have twin : ∀ (Y : conn.Conn B E) (whole : Bool),
      textStage iR iM eR eM c1 (finFree sg) bytes pos = ok (Y, whole) →
      Y.recv.next.val = c.recv.next.val → c0 = Y := by
    intro Y whole hts hYn
    rw [hts, bind_ok] at hrun0
    change (do let c3 ← finStep iR iM eR eM Y whole (finFree sg) pos; limitStep iR iM eR eM c3) =
      ok c0 at hrun0
    rw [TcpLayerTopCloseArriveFinTake.finStep_nofin iR iM eR eM Y whole (finFree sg) pos
      (finFree_fin sg), bind_ok,
      TcpLayerTopCloseArriveFinTake.limitStep_ok iR iM eR eM Y (by omega)] at hrun0
    exact (ok_inj hrun0).symm
  -- A text step leaving the FIN-free row with the ACK bit raised: `hold_fin`.
  have finish : ∀ (Y : conn.Conn B E) (ao : Bool),
      textStage iR iM eR eM c1 sg bytes pos = ok (Y, false) →
      Y = { c0 with incarnation.ack_owed := ao } → (c0.ack_owed = true → ao = true) →
      pos.val + sg.text.val ≠ c.recv.next.val →
      lifted c.recv.next.val sg.seq.val + sg.text.val ≠ c.recv.next.val ∧
      ∃ (ao : Bool) (fin : U64), (c0.ack_owed = true → ao = true) ∧
        fin.val = lifted c.recv.next.val sg.seq.val + sg.text.val ∧
        arrive.Conn.hold_fin iR iM eR eM { c0 with incarnation.ack_owed := ao } fin = ok c' := by
    intro Y ao hts hY hao hne
    rw [hts, bind_ok] at hrun
    obtain ⟨fin, hfinv, hst⟩ := TcpLayerTopCloseArriveFinTake.finStep_held iR iM eR eM Y sg pos
      hfin hfit
    change (do let c3 ← finStep iR iM eR eM Y false sg pos; limitStep iR iM eR eM c3) = ok c'
      at hrun
    rw [hst] at hrun
    have hlenY : Y.early.len.val ≤ (lwE.view Y.early.rows).length := by rw [hY]; exact hlen0
    obtain ⟨final, hhold, hcases⟩ := TcpLayerTier1.hold_fin_exact iR iM lwE Y fin hlenY
    rw [hhold, bind_ok] at hrun
    have hfn : final.recv.next = Y.recv.next := by
      rcases hcases with ⟨rfl, -⟩ | ⟨-, -, -, -, -, -, -, -, -, ⟨-, -, -, -, -, rfl⟩ | ⟨-, -, -, rfl⟩⟩
      · rfl
      · rfl
      · rfl
    have hYn : Y.recv.next = c0.recv.next := by rw [hY]
    rw [TcpLayerTopCloseArriveFinTake.limitStep_ok iR iM eR eM final
      (by rw [hfn, hYn, hn0]; omega)] at hrun
    obtain rfl := ok_inj hrun
    refine ⟨by rw [← hposv]; exact hne, ao, fin, hao, by rw [hfinv, hposv], ?_⟩
    rw [← hY]; exact hhold
  by_cases htx : sg.text > 0#usize
  · have hopen : c1.recv.next.val < c1.recv.edge.val := by rw [hn1v, he1v]; omega
    have hts := TcpLayerTopCloseArriveFinTake.textStage_open iR iM eR eM c1 sg bytes pos htx hopen
    have hts0 := TcpLayerTopCloseArriveFinTake.textStage_open iR iM eR eM c1 (finFree sg) bytes
      pos htx hopen
    obtain ⟨hsame, -, hbelow⟩ := take_text_finFree_off (iR := iR) (iM := iM) (eR := eR) (eM := eM)
      c1 sg bytes pos (by rw [hn1v]; exact hoffP) (by rw [hn1v]; exact hskip)
    by_cases hgt : c.recv.next.val < pos.val
    · -- Text past RCV.NXT: held, not whole.
      have hgt1 : c1.recv.next.val < pos.val := by rw [hn1v]; exact hgt
      have hgt' : pos > c1.recv.next := hgt1
      have hearlyMin : TcpLayerSackInv.RunsInv lwE c1.early c1.recv.next.val
          (min c1.recv.edge.val (c1.recv.next.val +
            ((lwB.view c1.recv_buffer.storage).length - c1.recv_buffer.len.val))) := by
        have hm : min c1.recv.edge.val (c1.recv.next.val +
            ((lwB.view c1.recv_buffer.storage).length - c1.recv_buffer.len.val)) =
            c1.recv.edge.val := by
          rw [hb1, hn1v, he1v]; omega
        rw [hm, hearly1, hn1v, he1v]; exact hinv_early
      obtain ⟨cm, buf', early', rcold', hhe, -⟩ :=
        TcpLayerTopCloseArriveTextSpec.hold_early_total_spec iR iM eR eM lwB lwE c1 sg.at sg.text
          bytes pos hcms1 (by rw [hb1]; exact hwf_rx) hearlyMin (by rw [hn1v, he1v]; exact hnext_le_edge)
          (by rw [he1v]; omega) hgt1 hseg
      have htk : arrive.Conn.take_text iR iM eR eM c1 sg bytes pos = ok (false,
          { c1 with
            incarnation.ack_owed := true, incarnation.cold_mask := cm,
            recv_buffer := buf', early := early', incarnation.recv_cold := rcold' }) := by
        unfold arrive.Conn.take_text
        simp only [hgt', ↓reduceIte, hhe, bind_ok]
      have hts' : textStage iR iM eR eM c1 sg bytes pos = ok
          ({ c1 with
            incarnation.ack_owed := true, incarnation.cold_mask := cm,
            recv_buffer := buf', early := early', incarnation.recv_cold := rcold' }, false) := by
        simp only [hts, htk, bind_ok, uncurry_apply_pair]
      have hts0' : textStage iR iM eR eM c1 (finFree sg) bytes pos = ok
          ({ c1 with
            incarnation.ack_owed := true, incarnation.cold_mask := cm,
            recv_buffer := buf', early := early', incarnation.recv_cold := rcold' }, false) := by
        simp only [hts0, ← hsame, htk, bind_ok, uncurry_apply_pair]
      have e0 := twin _ false hts0' (by show c1.recv.next.val = _; exact hn1v)
      exact finish _ c0.ack_owed hts' (by rw [e0]) id (by omega)
    · -- Text all below RCV.NXT: an ACK owed, whole only when it ends at RCV.NXT.
      have hbel : pos.val + sg.text.val ≤ c1.recv.next.val := by
        rw [hn1v]; rcases hoffP with h | h
        · exact absurd h hgt
        · exact h
      obtain ⟨w, htk, hw⟩ := hbelow hbel
      have hts' : textStage iR iM eR eM c1 sg bytes pos = ok
          ({ c1 with incarnation := { c1.incarnation with ack_owed := true } }, w) := by
        simp only [hts, htk, bind_ok, uncurry_apply_pair]
      have hts0' : textStage iR iM eR eM c1 (finFree sg) bytes pos = ok
          ({ c1 with incarnation := { c1.incarnation with ack_owed := true } }, w) := by
        simp only [hts0, ← hsame, htk, bind_ok, uncurry_apply_pair]
      cases w with
      | true =>
        exact (notWhole _ hts'
          (by show c1.recv.fin = false; rw [hf1]; exact hfresh) hn1v he1v).elim
      | false =>
        have hne : pos.val + sg.text.val ≠ c.recv.next.val := by
          intro h; rw [← hn1v] at h; exact Bool.false_ne_true (hw.mpr h)
        have e0 := twin _ false hts0' (by show c1.recv.next.val = _; exact hn1v)
        exact finish _ c0.ack_owed hts' (by rw [e0]) id hne
  · -- No text: the FIN at the segment's place.
    have htext0 : sg.text = 0#usize := by
      apply UScalar.eq_of_val_eq
      have : ¬ (0 < sg.text.val) := fun h => htx h
      have z : (0#usize : Usize).val = 0 := rfl
      omega
    have htv : sg.text.val = 0 := by rw [htext0]; rfl
    have hts := TcpLayerTopCloseArriveFinTake.textStage_bare iR iM eR eM c1 sg bytes pos htext0
    have hts0 := TcpLayerTopCloseArriveFinTake.textStage_bare iR iM eR eM c1 (finFree sg) bytes pos
      htext0
    by_cases hp : pos = c1.incarnation.recv.next
    · rw [ite_eq_left hp] at hts
      exact (notWhole _ hts
        (by show c1.recv.fin = false; rw [hf1]; exact hfresh) hn1v he1v).elim
    · rw [ite_eq_right hp] at hts hts0
      have hpv : pos.val ≠ c1.recv.next.val := fun h => hp (UScalar.eq_of_val_eq h)
      have e0 := twin _ false hts0 (by show c1.recv.next.val = _; exact hn1v)
      refine finish _ (((TcpProtoSpec.Flags.ofNat sg.flags.val).fin &&
        decide (pos > c1.incarnation.recv.next)) || c1.incarnation.ack_owed) hts
        (by rw [e0]) (fun h => ?_) (by rw [htv, ← hn1v]; omega)
      rw [e0] at h
      have h1 : c1.incarnation.ack_owed = true := by
        simpa only [conn.Conn.ack_owed, finFree_fin, Bool.false_and, Bool.false_or] using h
      simp only [h1, Bool.or_true]

/-- **The FIN-free twin of a kept row's untaken FIN with no text at RCV.NXT**: the run's row is
`c0`'s but for the ACK bit (raised, never cleared), the cold mask, the kept FIN and the run
table. -/
theorem arrive_text_kept_untaken_twin (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c c' : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hfresh : c.recv.fin = false)
    (hfin : (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true)
    (hsyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false)
    (hcms : ColdMaskSound c) (hwf_rx : RingWf lwB c.recv_buffer)
    (hinv_early : TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val c.recv.edge.val)
    (hwin_le_rm : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnext_le_edge : c.recv.next.val ≤ c.recv.edge.val)
    (hedge_lt : c.recv.edge.val < seq.LIMIT.val)
    (hnot_at_next : ¬ TcpLayerTopDataRunsMem.inBoard
      (TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val)
    (hseg : sg.at.val + sg.text.val ≤ bytes.length) (htext_lt : sg.text.val < 2 ^ 62)
    (hkept : TcpLayerArrive.KeptFin c)
    (hoff : sg.text.val = 0 ∨ c.recv.next.val < lifted c.recv.next.val sg.seq.val ∨
      lifted c.recv.next.val sg.seq.val + sg.text.val ≤ c.recv.next.val)
    (hrun : arrive.Conn.arrive_text iR iM eR eM c sg bytes = ok c')
    (huntaken : c'.recv.fin = false) :
    ∃ c0, arrive.Conn.arrive_text iR iM eR eM c (finFree sg) bytes = ok c0 ∧
      TcpLayerTopDataProcText.ArriveTextOpenPost lwB lwE c c0 (finFree sg) bytes ∧
      TcpLayerTopDataProcText.KeptOffNextPost lwE c c0 (finFree sg) ∧
      TcpLayerTopDataProcText.MarkerKept c c0 ∧
      c' = { c0 with
        incarnation.ack_owed := c'.ack_owed
        incarnation.cold_mask := c'.cold_mask
        incarnation.recv_cold.early_fin := c'.recv_cold.early_fin
        early := c'.early } ∧
      (c0.ack_owed = true → c'.ack_owed = true) ∧
      c'.state = c0.state ∧ c'.timers = c0.timers ∧ c'.recv = c0.recv ∧
      c'.recv_buffer = c0.recv_buffer ∧ c'.owes = c0.owes ∧ c'.reports = c0.reports ∧
      c'.recv_cold.urgent_signaled = c0.recv_cold.urgent_signaled := by
  obtain ⟨c0, h0, post0, koff0, mark0, -, ao, fin, hao, -, hhold⟩ :=
    arrive_text_kept_fin_off lwB lwE c c' sg bytes hstate hfresh hfin hsyn hcms hwf_rx hinv_early
      hwin_le_rm hnext_le_edge hedge_lt hnot_at_next hseg htext_lt hkept hoff hrun huntaken
  suffices key : c' = { c0 with
        incarnation.ack_owed := c'.ack_owed
        incarnation.cold_mask := c'.cold_mask
        incarnation.recv_cold.early_fin := c'.recv_cold.early_fin
        early := c'.early } ∧
      (c0.ack_owed = true → c'.ack_owed = true) by
    obtain ⟨frame, hao'⟩ := key
    refine ⟨c0, h0, post0, koff0, mark0, frame, hao', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [frame]
  rcases TcpLayerTier1.hold_fin_cases iR iM eR eM _ c' fin hhold with rfl | ⟨tbl, n, rfl, -, -⟩ |
    ⟨n, mask, -, rfl, -⟩
  · exact ⟨rfl, hao⟩
  · exact ⟨rfl, hao⟩
  · exact ⟨rfl, hao⟩

end TcpLayerTopDataGeneralGoTextKeptFinOff
