import CodecMeaning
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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Handshake.Trace.CopyIntoFreePreservesLive
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Inv.TopInv.RowsInvKeep

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopHandshakeTrace

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeDiscardedHelpers

open TcpLayerScoreboard (ok_inj bind_ok_inv)

/-! # Phase 1 (`Handshake`) discarded arrivals (`segment.decode = ok (.Err decErr)`)

Completes `ArriveObl` for EVERY `Upward (.Transport proto dg)` whose bytes fail
TCP decoding (`segment.decode net bytes = ok (.Err decErr)`), including:
* `ce = true` (`Tcp.take_with_ce` → `Tcp.take_general` → `Arrived.Dropped`, state unchanged up to clock)
* `ce = false` slow-path fallthrough (`Tcp.take` → `Tcp.take_general` → `Arrived.Dropped`)
* `ce = false` fast-path pure-ACK (`text = 0`) bad-checksum rejection (`Arrived.Dropped`, rows unchanged)
* `ce = false` fast-path data (`text > 0`) speculative `ring.Ring.copy_into_free` + bad-checksum
  rejection (`Arrived.Dropped`, touching ONLY free bytes of `row.recv_buffer.storage` while
  `row.early.len = 0#usize`, preserving `TcpTopRel` via `copy_into_free_preserves_live`).
-/

/-! ## `ring.Ring.copy_into_free` totality + checksum fold + live-byte preservation -/

theorem copy_into_free_spec {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lw : PoolProofs.Lawful bR bM)
    (r : ring.Ring B) (sum : fictionet_codec.checksum.Internet) (data : Slice U8)
    (hwf : RingWf lw r)
    (hcnt : 0 < data.length)
    (hroom : r.len.val + data.length ≤ (lw.view r.storage).length) :
    ∃ r' sum',
      ring.Ring.copy_into_free bR bM r sum data = ok (r', sum') ∧
      sum' = data.val.foldl CodecMeaning.ibyte sum ∧
      (lw.view r'.storage).length = (lw.view r.storage).length ∧
      r'.start = r.start ∧
      r'.len = r.len ∧
      ∀ k < r.len.val,
        (lw.view r'.storage).val[(r.start.val + k) % (lw.view r.storage).length]? =
          (lw.view r.storage).val[(r.start.val + k) % (lw.view r.storage).length]? := by
  obtain ⟨hcap_pos, hcap_ok, hst_lt, hlen_le⟩ := hwf
  set cap := (lw.view r.storage).length
  have hmax_ge : 4294967295 ≤ Usize.max := by
    rw [Usize.max_def]; rcases System.Platform.numBits_eq with e | e <;> simp [Usize.numBits, e]
  have hsz_data : data.length + 8 ≤ Usize.max := by omega
  have hcap_ne0 : Slice.len (lw.view r.storage) ≠ 0#usize := fun h => by
    have hv := congrArg UScalar.val h; rw [Slice.len_val] at hv; change cap = 0 at hv; omega
  have hcnt_ne0 : Slice.len data ≠ 0#usize := fun h => by
    have hv := congrArg UScalar.val h; rw [Slice.len_val] at hv; change data.length = 0 at hv; omega
  have hadd_ok : r.start.val + r.len.val ≤ Usize.max := by omega
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (UScalar.add_spec (x := r.start) (y := r.len)
    (by rw [usize_max_eq]; exact hadd_ok))
  have hat_ex : ∃ at' : Usize, ring.wrap i (Slice.len (lw.view r.storage)) = ok at' ∧
      at'.val < cap := by
    unfold ring.wrap
    by_cases hlt : i < Slice.len (lw.view r.storage)
    · refine ⟨i, by simp [hlt], ?_⟩
      have : i.val < (Slice.len (lw.view r.storage)).val := hlt
      rwa [Slice.len_val] at this
    · simp only [hlt, ↓reduceIte]
      have hge : cap ≤ i.val := by
        have : ¬ i.val < (Slice.len (lw.view r.storage)).val := hlt
        rw [Slice.len_val] at this; omega
      obtain ⟨d, hd, hdv, -⟩ := ok_of_spec (UScalar.sub_spec (x := i) (y := Slice.len (lw.view r.storage))
        (by rw [Slice.len_val]; exact hge))
      refine ⟨d, hd, ?_⟩
      rw [hdv, Slice.len_val, hiv]; omega
  obtain ⟨at', hat', hat_lt⟩ := hat_ex
  obtain ⟨i1, hi1, hi1v, -⟩ := ok_of_spec (UScalar.sub_spec (x := Slice.len (lw.view r.storage)) (y := at')
    (by rw [Slice.len_val]; omega))
  have hi1_eq : i1.val = cap - at'.val := by rw [hi1v, Slice.len_val]
  let first : Usize := if Slice.len data < i1 then Slice.len data else i1
  have hfirst_eq : (if Slice.len data < i1 then ok (Slice.len data) else ok i1) = ok first := by
    dsimp only [first]; split <;> rfl
  have hfirst_le_data : first.val ≤ data.length := by
    dsimp only [first]; split
    · rw [Slice.len_val]
    · rename_i hng; change ¬ (Slice.len data).val < i1.val at hng; rw [Slice.len_val] at hng; omega
  have hfirst_le_i1 : first.val ≤ cap - at'.val := by
    dsimp only [first]; split
    · rename_i hlt; change (Slice.len data).val < i1.val at hlt; omega
    · omega
  obtain ⟨s1, hs1, hs1v, hs1l⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := first } data hfirst_le_data)
  obtain ⟨back0, hmut0, hback0_eq⟩ := lw.as_mut r.storage
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (UScalar.add_spec (x := at') (y := first)
    (by rw [usize_max_eq]; omega))
  have hat_le_i2 : at' ≤ i2 := by change at'.val ≤ i2.val; omega
  have hi2_le_len : i2.val ≤ (lw.view r.storage).length := by omega
  have hs3_ex : ∃ s3 back1,
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8)
        (lw.view r.storage) { start := at', «end» := i2 } = ok (s3, back1) ∧
      s3.val.length = first.val ∧
      ∀ s4 : Slice U8, s4.val.length = first.val → (back1 s4).length = cap := by
    simp only [Slice.index_mut_SliceIndexRangeUsizeSliceInst,
      core.slice.index.SliceIndexRangeUsizeSlice.index_mut]
    simp only [hat_le_i2, hi2_le_len, and_self, ↓reduceIte]
    refine ⟨_, _, rfl, ?_, fun s4 hs4 => ?_⟩
    · simp only [Slice.slice, Slice.from_val, List.slice, List.length_take, List.length_drop, hi2v]
      change min (at'.val + first.val - at'.val) (cap - at'.val) = first.val; omega
    · simp only [Slice.setSlice!, Slice.length, Slice.from_val, List.length_setSlice!]; rfl
  obtain ⟨s3, back1, hs3, hs3l, hback1_len⟩ := hs3_ex
  have hs1l' : s1.val.length = first.val := hs1l
  obtain ⟨⟨n1, sum1, s4⟩, hcopy1, -, hsum1, hs4v⟩ := ok_of_spec
    (CodecMeaning.copy_spec sum s1 s3 (by rw [hs1l', hs3l]) (by rw [hs1l']; omega))
  dsimp only at hsum1 hs4v
  have hs4l : s4.val.length = first.val := by rw [hs4v, hs1l']
  have hrun : ∃ r' sum', ring.Ring.copy_into_free bR bM r sum data = ok (r', sum') ∧
      sum' = data.val.foldl CodecMeaning.ibyte sum := by
    unfold ring.Ring.copy_into_free
    rw [lw.as_ref, bind_ok]
    simp only [hcap_ne0, hcnt_ne0, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rw [hi, bind_ok, hat', bind_ok, hi1, bind_ok, hfirst_eq, bind_ok]
    rw [Slice.index_SliceIndexRangeToUsizeSliceInst, hs1, bind_ok]
    rw [hmut0, bind_ok]; simp only [uncurry_apply_pair]
    rw [hi2, bind_ok, hs3, bind_ok]; simp only [uncurry_apply_pair]
    rw [hcopy1, bind_ok]; simp only [uncurry_apply_pair]
    by_cases hlt : first < Slice.len data
    · simp only [hlt, ↓reduceIte]
      have hflt : first.val < data.length := by
        have : first.val < (Slice.len data).val := hlt; rwa [Slice.len_val] at this
      have hf_le_dl : first ≤ Slice.len data := by
        change first.val ≤ (Slice.len data).val; rw [Slice.len_val]; omega
      have hdl_le : (Slice.len data).val ≤ data.length := by rw [Slice.len_val]
      have hs5_ex : ∃ s5 : Slice U8,
          core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) data
            { start := first, «end» := Slice.len data } = ok s5 ∧
          s5.val = data.val.drop first.val ∧ s5.val.length = data.length - first.val := by
        simp only [Slice.index_SliceIndexRangeUsizeSliceInst,
          core.slice.index.SliceIndexRangeUsizeSlice.index]
        simp only [hf_le_dl, hdl_le, and_self, ↓reduceIte]
        refine ⟨_, rfl, ?_, ?_⟩
        · simp only [Slice.slice, Slice.from_val, List.slice, Slice.len_val]
          exact List.take_of_length_le (by simp [Slice.length])
        · simp only [Slice.slice, Slice.from_val, List.slice, Slice.len_val, List.length_take, List.length_drop]
          change min (data.length - first.val) (data.length - first.val) = _; omega
      obtain ⟨s5, hs5, hs5v, hs5l⟩ := hs5_ex
      rw [hs5, bind_ok]
      let t := back0 (back1 s4)
      have ht_len : (lw.view t).length = cap := by
        rw [hback0_eq (back1 s4) (hback1_len s4 hs4l)]; exact hback1_len s4 hs4l
      obtain ⟨back2, hmut2, -⟩ := lw.as_mut t
      rw [hmut2, bind_ok]; simp only [uncurry_apply_pair]
      obtain ⟨i3, hi3, hi3v, -⟩ := ok_of_spec (UScalar.sub_spec (x := Slice.len data) (y := first)
        (by rw [Slice.len_val]; omega))
      rw [hi3, bind_ok]
      have hi3_eq : i3.val = data.length - first.val := by rw [hi3v, Slice.len_val]
      have hi3_le_len : i3.val ≤ (lw.view t).length := by omega
      have hs8_ex : ∃ s8 back3,
          core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8)
            (lw.view t) { «end» := i3 } = ok (s8, back3) ∧
          s8.val.length = i3.val := by
        simp only [Slice.index_mut_SliceIndexRangeToUsizeSliceInst,
          core.slice.index.SliceIndexRangeToUsizeSlice.index_mut]
        simp only [hi3_le_len, ↓reduceIte]
        refine ⟨_, _, rfl, ?_⟩
        simp only [Slice.slice, Slice.from_val, List.slice, List.length_take, List.length_drop, Nat.sub_zero]
        change min i3.val ((lw.view t).length - 0) = i3.val; rw [ht_len]; omega
      obtain ⟨s8, back3, hs8, hs8l⟩ := hs8_ex
      rw [hs8, bind_ok]; simp only [uncurry_apply_pair]
      obtain ⟨⟨n2, sum2, s9⟩, hcopy2, -, hsum2, -⟩ := ok_of_spec
        (CodecMeaning.copy_spec sum1 s5 s8 (by rw [hs5l, hs8l, hi3_eq]) (by rw [hs5l]; omega))
      dsimp only at hsum2
      rw [hcopy2, bind_ok]; simp only [uncurry_apply_pair]
      refine ⟨_, sum2, rfl, ?_⟩
      rw [hsum2, hsum1, ← List.foldl_append]
      have hs1_take : s1.val = data.val.take first.val := by simpa [List.slice] using hs1v
      rw [hs1_take, hs5v, List.take_append_drop]
    · simp only [hlt, ↓reduceIte]
      have hfeq : first.val = data.length := by
        change ¬ first.val < (Slice.len data).val at hlt; rw [Slice.len_val] at hlt; omega
      refine ⟨_, sum1, rfl, ?_⟩
      have hs1_take : s1.val = data.val.take first.val := by simpa [List.slice] using hs1v
      rw [hsum1, hs1_take, hfeq, List.take_of_length_le (by simp [Slice.length])]
  obtain ⟨r', sum', hcopy, hsum⟩ := hrun
  obtain ⟨hlen', hst', hrlen', hlive'⟩ :=
    copy_into_free_preserves_live lw r r' sum sum' data ⟨hcap_pos, hcap_ok, hst_lt, hlen_le⟩ hroom hcopy
  exact ⟨r', sum', hcopy, hsum, hlen', hst', hrlen', hlive'⟩

/-! ## Replacing `row.recv_buffer` with free-space-copied `r_buf` preserves `TcpTopRel` -/

variable {M Bf Rn Rw Ow : Type}

theorem tcpTopRel_replace_recv_buf_free
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s_a s_b : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {h' : List LayerEv}
    (at_ : Usize) (row : conn.Conn Bf Rn) (r_buf : ring.Ring Bf)
    (hearly0 : row.early.len = 0#usize)
    (hbuf_len : ((bufLaw laws).view r_buf.storage).length = ((bufLaw laws).view row.recv_buffer.storage).length)
    (hbuf_st : r_buf.start = row.recv_buffer.start)
    (hbuf_rl : r_buf.len = row.recv_buffer.len)
    (hbuf_live : ∀ k < row.recv_buffer.len.val,
      ((bufLaw laws).view r_buf.storage).val[(row.recv_buffer.start.val + k) % ((bufLaw laws).view row.recv_buffer.storage).length]? =
        ((bufLaw laws).view row.recv_buffer.storage).val[(row.recv_buffer.start.val + k) % ((bufLaw laws).view row.recv_buffer.storage).length]?)
    (h_o : s_a.owed = s_b.owed) (h_os : s_a.owed_start = s_b.owed_start) (h_ol : s_a.owed_len = s_b.owed_len)
    (h_k : s_a.key = s_b.key) (h_t : s_a.turn = s_b.turn) (h_rep : s_a.reports_owed = s_b.reports_owed)
    (h_adv : s_a.advice_owed = s_b.advice_owed)
    (h_dm : s_a.deferred_mask = s_b.deferred_mask) (h_da : s_a.deferred_at = s_b.deferred_at)
    (h_clk : s_a.clock = s_b.clock)
    (hcnt_ab : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s_a.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s_b.rows)
    (h_rne : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s_a.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s_b.rows j)
    (h_rat_a : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s_a.rows at_ =
      ok (some { row with recv_buffer := r_buf }))
    (h_rat_b : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s_b.rows at_ = ok (some row))
    (hR : TcpTopRel mem laws config key s_b l' h')
    (hs'_gen : s_a.generation = s_b.generation := by first | rfl | assumption) :
    TcpTopRel mem laws config key s_a l' h' := by
  let row2 : conn.Conn Bf Rn := { row with recv_buffer := r_buf }
  have hslot_cases : ∀ j r, SlotSome mem s_a j r →
      (j = at_ ∧ r = row2 ∧ SlotSome mem s_b at_ row) ∨ (j ≠ at_ ∧ SlotSome mem s_b j r) := by
    intro j r ⟨n1, hn1, hlt1, hr1⟩
    by_cases hja : j = at_
    · subst hja; rw [h_rat_a] at hr1; obtain rfl := Option.some.inj (ok_inj hr1)
      exact Or.inl ⟨rfl, rfl, n1, hcnt_ab.symm.trans hn1, hlt1, h_rat_b⟩
    · rw [h_rne j hja] at hr1
      exact Or.inr ⟨hja, n1, hcnt_ab.symm.trans hn1, hlt1, hr1⟩
  have hslot_b_to_a : ∀ j r, SlotSome mem s_b j r →
      (j = at_ ∧ r = row ∧ SlotSome mem s_a at_ row2) ∨ (j ≠ at_ ∧ SlotSome mem s_a j r) := by
    intro j r ⟨n1, hn1, hlt1, hr1⟩
    by_cases hja : j = at_
    · subst hja; rw [h_rat_b] at hr1; obtain rfl := Option.some.inj (ok_inj hr1)
      exact Or.inl ⟨rfl, rfl, n1, hcnt_ab.trans hn1, hlt1, h_rat_a⟩
    · rw [← h_rne j hja] at hr1
      exact Or.inr ⟨hja, n1, hcnt_ab.trans hn1, hlt1, hr1⟩
  have hbyte_eq : ∀ k < row.recv_buffer.len.val,
      ringByteAt (bufLaw laws) r_buf k = ringByteAt (bufLaw laws) row.recv_buffer k := by
    intro k hk
    unfold ringByteAt
    dsimp only
    rw [hbuf_st, hbuf_len, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hbuf_live k hk]
  have hboard_nil : TcpLayerSackInv.boardOf ((runsLaw laws).view row.early.rows) row.early.len = [] := by
    rw [hearly0]; simp [TcpLayerSackInv.boardOf]
  have hrm_iff : ∀ inc, RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ row2) row2 inc ↔
      RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ row) row inc := by
    intro inc
    have hrid : slotRecordId at_ row2 = slotRecordId at_ row := rfl
    rw [hrid]
    constructor <;> intro hrm
    · exact
        { hrm with
          ack_allowance_sync := fun hf hns => by
            have h := hrm.ack_allowance_sync hf hns
            dsimp only [row2, OfferOpens] at h ⊢
            rw [hbuf_len, hbuf_rl] at h
            exact h
          recv_buf_bytes := fun hf hns => by
            obtain ⟨h1, h2, h3, h4⟩ := hrm.recv_buf_bytes hf hns
            dsimp only [row2] at h1 h2 h3 h4
            rw [hbuf_rl] at h1 h4
            exact ⟨h1, h2, h3, fun k hk => by rw [← hbyte_eq k hk]; exact h4 k hk⟩
          recv_early_bytes := fun _ _ r hr => by rw [hboard_nil] at hr; cases hr
          syn_sent_syns := fun hs o ho => by
            have h := hrm.syn_sent_syns hs o ho
            dsimp only [row2] at h
            rw [hbuf_len] at h
            exact h }
    · exact
        { hrm with
          ack_allowance_sync := fun hf hns => by
            have h := hrm.ack_allowance_sync hf hns
            dsimp only [row2, OfferOpens] at h ⊢
            rw [hbuf_len, hbuf_rl]
            exact h
          recv_buf_bytes := fun hf hns => by
            obtain ⟨h1, h2, h3, h4⟩ := hrm.recv_buf_bytes hf hns
            dsimp only [row2]
            rw [hbuf_rl]
            exact ⟨h1, h2, h3, fun k hk => by rw [hbyte_eq k hk]; exact h4 k hk⟩
          recv_early_bytes := fun _ _ r hr => by dsimp only [row2] at hr; rw [hboard_nil] at hr; cases hr
          syn_sent_syns := fun hs o ho => by
            have h := hrm.syn_sent_syns hs o ho
            dsimp only [row2]
            rw [hbuf_len]
            exact h }
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hR.witness
  refine
    { kept := hR.kept
      no_wire_close := hR.no_wire_close
      no_rtt_cleared := hR.no_rtt_cleared
      open_first := hR.open_first
      clock_inv := by
        refine hR.clock_inv.frame [.rows] ?_ ?_
        · clock_same
          case clockLe => exact Nat.le_of_eq (by rw [h_clk])
        · clock_rest
          case row_now_le =>
            intro j r hs
            rw [h_clk]
            rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
            · subst j; subst r; exact hR.clock_inv.row_now_le at_ row hsb
            · exact hR.clock_inv.row_now_le j r hsb
          case row_ecn_hold_clock =>
            intro j r hs
            rw [h_clk]
            rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
            · subst j; subst r
              exact (hR.clock_inv.row_ecn_hold_clock at_ row hsb).of_frame rfl id rfl le_rfl
            · exact hR.clock_inv.row_ecn_hold_clock j r hsb
          case row_fresh_isn =>
            intro j r hs
            rw [h_clk]
            rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
            · subst j; subst r
              exact (hR.clock_inv.row_fresh_isn at_ row hsb).of_frame id rfl rfl rfl rfl rfl le_rfl
            · exact hR.clock_inv.row_fresh_isn j r hsb
      host_queue :=
        { owed_match := by
            obtain ⟨ost, host, hl, hg, hnd, hab1, hab2⟩ := hR.host_queue.owed_match
            refine ⟨ost, host, by rw [h_ol]; exact hl, fun k hk => by rw [h_o, h_os]; exact hg k (by rwa [← h_ol]), hnd, ?_, ?_⟩
            · intro nm e hm
              obtain ⟨j, r, en, sq, ts, hp, tp, tv, te, hs, hi, hr, hm'⟩ := hab1 nm e hm
              rcases hslot_b_to_a j r hs with ⟨hja, hre, hsa⟩ | ⟨-, hsa⟩
              · subst j; subst r; exact ⟨at_, row2, en, sq, ts, hp, tp, tv, te, hsa, hi, hr, hm'⟩
              · exact ⟨j, r, en, sq, ts, hp, tp, tv, te, hsa, hi, hr, hm'⟩
            · intro j r en sq ts hp tp tv te hs hr
              rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
              · subst j; subst r; exact hab2 at_ row en sq ts hp tp tv te hsb hr
              · exact hab2 j r en sq ts hp tp tv te hsb hr
          deferred_rows_sync := fun ⟨j, r, hs, hne, hcd⟩ => by
            rw [h_dm]
            rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
            · subst j; subst r; exact hR.host_queue.deferred_rows_sync ⟨at_, row, hsb, hne, hcd⟩
            · exact hR.host_queue.deferred_rows_sync ⟨j, r, hsb, hne, hcd⟩
          deferred_row_logged := fun j r hs hne hcd => by
            rw [h_da]
            rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
            · subst j; subst r; exact hR.host_queue.deferred_row_logged at_ row hsb hne hcd
            · exact hR.host_queue.deferred_row_logged j r hsb hne hcd
          deferred_tw_live := fun j r hs hne hcd => by
            rw [h_da]
            rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
            · subst j; subst r; exact hR.host_queue.deferred_tw_live at_ row hsb hne hcd
            · deferred_tw (hR.host_queue.deferred_tw_live j r hsb hne hcd)
          deferred_owed_imp := by rw [h_dm, h_ol]; exact hR.host_queue.deferred_owed_imp
          deferred_mask_bits := by rw [h_dm]; exact hR.host_queue.deferred_mask_bits
          deferred_at_far := by rw [h_dm, h_da]; exact hR.host_queue.deferred_at_far
          reports_owed_sound := fun hf j r hs => by
            rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
            · subst j; subst r; exact hR.host_queue.reports_owed_sound (by rwa [← h_rep]) at_ row hsb
            · exact hR.host_queue.reports_owed_sound (by rwa [← h_rep]) j r hsb
          advice_owed_sound := fun hf j r hs => by
            rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
            · subst j; subst r; exact hR.host_queue.advice_owed_sound (by rwa [← h_adv]) at_ row hsb
            · exact hR.host_queue.advice_owed_sound (by rwa [← h_adv]) j r hsb
          pending_reports_match := by
            obtain ⟨prs, hprs, hnd, hi1, hi2⟩ := hR.host_queue.pending_reports_match
            refine ⟨prs, hprs, hnd, fun j r hs => ?_, fun nm rep => (hi2 nm rep).trans ⟨?_, ?_⟩⟩
            · rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
              · subst j; subst r; exact hi1 at_ row hsb
              · exact hi1 j r hsb
            · rintro ⟨j, r, hsb, hid, hmem⟩
              rcases hslot_b_to_a j r hsb with ⟨hja, hre, hsa⟩ | ⟨-, hsa⟩
              · subst j; subst r; exact ⟨at_, row2, hsa, hid, hmem⟩
              · exact ⟨j, r, hsa, hid, hmem⟩
            · rintro ⟨j, r, hsa, hid, hmem⟩
              rcases hslot_cases j r hsa with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
              · subst j; subst r; exact ⟨at_, row, hsb, hid, hmem⟩
              · exact ⟨j, r, hsb, hid, hmem⟩ }
      witness := ⟨cs, hreads, ?_, ?_, ?_⟩ }
  · exact
      (hrows.keep (gen := hs'_gen) (fun j g hmem => by
          exact hmem)
      { count_ok := by rw [hcnt_ab]; exact hrows.count_ok
        cold_mask_sound := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hrows.cold_mask_sound at_ row hsb
          · exact hrows.cold_mask_sound j r hsb
        live_no_reset := fun j r hs hne => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hrows.live_no_reset at_ row hsb hne
          · exact hrows.live_no_reset j r hsb hne
        live_no_close_report := fun j r hs hne => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hrows.live_no_close_report at_ row hsb hne
          · exact hrows.live_no_close_report j r hsb hne
        est_fin_none := fun j r hs established => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hrows.est_fin_none at_ row hsb established
          · exact hrows.est_fin_none j r hsb established
        est_recv_fin := fun j r hs established => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hrows.est_recv_fin at_ row hsb established
          · exact hrows.est_recv_fin j r hsb established
        rx_shift_eq := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; dsimp only [row2]; rw [hbuf_len]; exact hrows.rx_shift_eq at_ row hsb
          · exact hrows.rx_shift_eq j r hsb
        retrans_limits_wf := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hrows.retrans_limits_wf at_ row hsb
          · exact hrows.retrans_limits_wf j r hsb
        syn_una_iss_sync := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hrows.syn_una_iss_sync at_ row hsb
          · exact hrows.syn_una_iss_sync j r hsb
        ts_offset_sync := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hrows.ts_offset_sync at_ row hsb
          · exact hrows.ts_offset_sync j r hsb
        receive_shift_sync := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hrows.receive_shift_sync at_ row hsb
          · exact hrows.receive_shift_sync j r hsb
        pre_sync_clean := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; dsimp only [row2]; rw [hbuf_rl]; exact hrows.pre_sync_clean at_ row hsb
          · exact hrows.pre_sync_clean j r hsb
        send_max_le_buf := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hrows.send_max_le_buf at_ row hsb
          · exact hrows.send_max_le_buf j r hsb
        reopen_no_syn_data := hrows.reopen_no_syn_data
        listen_start_clean := hrows.listen_start_clean
        all_syns_ws := hrows.all_syns_ws
        slot_wf := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; have hwf := hrows.slot_wf at_ row hsb
            refine { hwf with
                recv_ring := by dsimp only [row2]; unfold RingWf; rw [hbuf_len, hbuf_st, hbuf_rl]; exact hwf.recv_ring
                recv_storage := by dsimp only [row2]; rw [hbuf_len]; exact hwf.recv_storage
                early_runs := by dsimp only [row2]; rw [hbuf_len, hbuf_rl]; exact hwf.early_runs
                listener := (fun hl => by
                    obtain ⟨hwk, inc, hlast, hrm, hpos⟩ := hwf.listener hl
                    exact ⟨hwk, inc, hlast, (hrm_iff inc).mpr hrm, hpos⟩)
                connected := (fun hf => by
                    have c28 := (hwf.connected hf).window_storage
                    obtain ⟨inc, hlast, hrm, hpos⟩ := (hwf.connected hf).matched
                    exact { (hwf.connected hf) with
                        window_storage := by dsimp only [row2]; rw [hbuf_len, hbuf_rl]; exact c28
                        matched := ⟨inc, hlast, (hrm_iff inc).mpr hrm, hpos⟩ }) }
          · exact hrows.slot_wf j r hsb
        closed_inc_ended := fun nm hnm inc hinc hna =>
          hrows.closed_inc_ended nm hnm inc hinc (fun ⟨j, r, hsb, hne, hid, hrm⟩ => by
            apply hna
            rcases hslot_b_to_a j r hsb with ⟨hja, hre, hsa⟩ | ⟨-, hsa⟩
            · subst j; subst r
              exact ⟨at_, row2, hsa, hne, hid, by rw [← hid] at hrm ⊢; exact (hrm_iff inc).mpr hrm⟩
            · exact ⟨j, r, hsa, hne, hid, hrm⟩)
        unique_tcb := fun i1 i2 r1 r2 hne h1 h2 hf1 hf2 => by
          rcases hslot_cases i1 r1 h1 with ⟨hja1, hr1e, hb1⟩ | ⟨-, hb1⟩
          · subst i1; subst r1
            rcases hslot_cases i2 r2 h2 with ⟨hja2, hr2e, -⟩ | ⟨-, hb2⟩
            · exact absurd hja2.symm hne
            · exact hrows.unique_tcb at_ i2 row r2 hne hb1 hb2 hf1 hf2
          · rcases hslot_cases i2 r2 h2 with ⟨hja2, hr2e, hb2⟩ | ⟨-, hb2⟩
            · subst i2; subst r2; exact hrows.unique_tcb i1 at_ r1 row hne hb1 hb2 hf1 hf2
            · exact hrows.unique_tcb i1 i2 r1 r2 hne hb1 hb2 hf1 hf2
        unique_listen := fun i1 i2 r1 r2 hne h1 h2 hl1 hl2 hlp => by
          rcases hslot_cases i1 r1 h1 with ⟨hja1, hr1e, hb1⟩ | ⟨-, hb1⟩
          · subst i1; subst r1
            rcases hslot_cases i2 r2 h2 with ⟨hja2, hr2e, -⟩ | ⟨-, hb2⟩
            · exact absurd hja2.symm hne
            · exact hrows.unique_listen at_ i2 row r2 hne hb1 hb2 hl1 hl2 hlp
          · rcases hslot_cases i2 r2 h2 with ⟨hja2, hr2e, hb2⟩ | ⟨-, hb2⟩
            · subst i2; subst r2; exact hrows.unique_listen i1 at_ r1 row hne hb1 hb2 hl1 hl2 hlp
            · exact hrows.unique_listen i1 i2 r1 r2 hne hb1 hb2 hl1 hl2 hlp
        reopen_saved_sync := fun j r inc ⟨hs, hne, hlast, hrm⟩ => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r
            have h := hrows.reopen_saved_sync at_ row inc ⟨hsb, hne, hlast, (hrm_iff inc).mp hrm⟩
            dsimp only [row2]; rw [hbuf_len]; exact h
          · exact hrows.reopen_saved_sync j r inc ⟨hsb, hne, hlast, hrm⟩ })
  · exact
      { rto_floor := fun j r inc ⟨hs, hne, hlast, hrm⟩ => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hnb.rto_floor at_ row inc ⟨hsb, hne, hlast, (hrm_iff inc).mp hrm⟩
          · exact hnb.rto_floor j r inc ⟨hsb, hne, hlast, hrm⟩
        persist_at_una := fun j r inc ⟨hs, hne, hlast, hrm⟩ => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r
            rw [h_clk]
            exact hnb.persist_at_una at_ row inc ⟨hsb, hne, hlast, (hrm_iff inc).mp hrm⟩
          · rw [h_clk]
            exact hnb.persist_at_una j r inc ⟨hsb, hne, hlast, hrm⟩
        persist_floor := fun j r inc ⟨hs, hne, hlast, hrm⟩ => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hnb.persist_floor at_ row inc ⟨hsb, hne, hlast, (hrm_iff inc).mp hrm⟩
          · exact hnb.persist_floor j r inc ⟨hsb, hne, hlast, hrm⟩
        time_wait_exact := fun j r inc ⟨hs, hne, hlast, hrm⟩ => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hnb.time_wait_exact at_ row inc ⟨hsb, hne, hlast, (hrm_iff inc).mp hrm⟩
          · exact hnb.time_wait_exact j r inc ⟨hsb, hne, hlast, hrm⟩
        time_wait_only := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hnb.time_wait_only at_ row hsb
          · exact hnb.time_wait_only j r hsb
        user_timeout_valid := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hnb.user_timeout_valid at_ row hsb
          · exact hnb.user_timeout_valid j r hsb
        idle_positive_and_eligible := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hnb.idle_positive_and_eligible at_ row hsb
          · exact hnb.idle_positive_and_eligible j r hsb
        idle_deadlines_exact := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hnb.idle_deadlines_exact at_ row hsb
          · exact hnb.idle_deadlines_exact j r hsb
        rtt_min_floor := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hnb.rtt_min_floor at_ row hsb
          · exact hnb.rtt_min_floor j r hsb
        timers_wake_eq := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hnb.timers_wake_eq at_ row hsb
          · exact hnb.timers_wake_eq j r hsb }
  · exact
      { owed_conn_replies := fun j r inc ⟨hs, hne, hlast, hrm⟩ => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hdue.owed_conn_replies at_ row inc ⟨hsb, hne, hlast, (hrm_iff inc).mp hrm⟩
          · exact hdue.owed_conn_replies j r inc ⟨hsb, hne, hlast, hrm⟩
        active_open_syn_due := fun j r inc ⟨hs, hne, hlast, hrm⟩ => by
          rw [h_clk]
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hdue.active_open_syn_due at_ row inc ⟨hsb, hne, hlast, (hrm_iff inc).mp hrm⟩
          · exact hdue.active_open_syn_due j r inc ⟨hsb, hne, hlast, hrm⟩
        ack_deadline_armed := fun j r inc idx rx ⟨hs, hne, hlast, hrm⟩ => by
          rw [h_clk]
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hdue.ack_deadline_armed at_ row inc idx rx ⟨hsb, hne, hlast, (hrm_iff inc).mp hrm⟩
          · exact hdue.ack_deadline_armed j r inc idx rx ⟨hsb, hne, hlast, hrm⟩
        unacked_rto_armed := fun j r inc t0 ⟨hs, hne, hlast, hrm⟩ => by
          rw [h_clk]
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hdue.unacked_rto_armed at_ row inc t0 ⟨hsb, hne, hlast, (hrm_iff inc).mp hrm⟩
          · exact hdue.unacked_rto_armed j r inc t0 ⟨hsb, hne, hlast, hrm⟩
        unacked_retransmit_armed := fun j r inc ⟨hs, hne, hlast, hrm⟩ => by
          rw [h_clk]
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hdue.unacked_retransmit_armed at_ row inc ⟨hsb, hne, hlast, (hrm_iff inc).mp hrm⟩
          · exact hdue.unacked_retransmit_armed j r inc ⟨hsb, hne, hlast, hrm⟩
        zwp_armed := fun j r inc b ⟨hs, hne, hlast, hrm⟩ => by
          rw [h_clk]
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hdue.zwp_armed at_ row inc b ⟨hsb, hne, hlast, (hrm_iff inc).mp hrm⟩
          · exact hdue.zwp_armed j r inc b ⟨hsb, hne, hlast, hrm⟩
        fin_queued_progress := fun j r inc ⟨hs, hne, hlast, hrm⟩ => by
          rw [h_clk]
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hdue.fin_queued_progress at_ row inc ⟨hsb, hne, hlast, (hrm_iff inc).mp hrm⟩
          · exact hdue.fin_queued_progress j r inc ⟨hsb, hne, hlast, hrm⟩
        fin_queued_ready := fun j r inc ⟨hs, hne, hlast, hrm⟩ => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hdue.fin_queued_ready at_ row inc ⟨hsb, hne, hlast, (hrm_iff inc).mp hrm⟩
          · exact hdue.fin_queued_ready j r inc ⟨hsb, hne, hlast, hrm⟩
        unsent_progress := fun j r inc ⟨hs, hne, hlast, hrm⟩ => by
          rw [h_clk]
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hdue.unsent_progress at_ row inc ⟨hsb, hne, hlast, (hrm_iff inc).mp hrm⟩
          · exact hdue.unsent_progress j r inc ⟨hsb, hne, hlast, hrm⟩
        pending_reset_tracked := fun j r hs => by
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hdue.pending_reset_tracked at_ row hsb
          · exact hdue.pending_reset_tracked j r hsb
        pending_report_pullable := fun j r inc ⟨hs, hne, hlast, hrm⟩ => by
          rw [h_rep]
          rcases hslot_cases j r hs with ⟨hja, hr2e, hsb⟩ | ⟨-, hsb⟩
          · subst j; subst r; exact hdue.pending_report_pullable at_ row inc ⟨hsb, hne, hlast, (hrm_iff inc).mp hrm⟩
          · exact hdue.pending_report_pullable j r inc ⟨hsb, hne, hlast, hrm⟩ }

end TcpLayerTopHandshakeDiscardedHelpers
