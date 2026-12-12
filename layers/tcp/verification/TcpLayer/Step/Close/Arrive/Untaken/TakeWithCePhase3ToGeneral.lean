import TcpSegmentRfc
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
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Tcp.TakeWithCe
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Effect.Seq.Wire
import TcpLayer.Effect.Tcp.CeOf
import TcpLayer.Effect.Tcp.Take
import TcpLayer.Lemmas.Flow.TakeByFindFor
import TcpLayer.Effect.Tcp.TakePredictedStateAckDue

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveUntaken

open TcpLayerScoreboard (ok_of_spec ok_inj bind_ok_inv)

theorem ce_of_ok (network : fictionet_proto_tcp.segment.Network)
    (d : fictionet_interface_datagrams.Datagram (Slice U8)) :
    ∃ b, ce_of network d = ok b := by
  simp only [TcpEffect.ce_of_eq]
  by_cases hlt : Slice.len d.packet < 2#usize
  · simp only [hlt, ↓reduceIte]; exact ⟨false, rfl⟩
  · simp only [hlt, ↓reduceIte]
    have hge : 2 ≤ d.packet.val.length := by
      have : ¬ (Slice.len d.packet).val < 2 := hlt
      rw [Slice.len_val] at this; simpa [Slice.length] using (Nat.le_of_not_lt this)
    cases network with
    | V4 _ _ =>
      obtain ⟨tos, htos, -⟩ := ok_of_spec (Slice.index_usize_spec d.packet 1#usize (by simp [Slice.length]; omega))
      rw [htos, bind_ok]; simp only [lift, bind_ok]; exact ⟨_, rfl⟩
    | V6 _ _ =>
      obtain ⟨i1, hi1, -⟩ := ok_of_spec (Slice.index_usize_spec d.packet 0#usize (by simp [Slice.length]; omega))
      obtain ⟨i3, hi3, -⟩ := ok_of_spec
        (U8.ShiftLeft_IScalar_spec (i1 &&& 15#u8) 4#i32 (by decide) (by decide))
      obtain ⟨i4, hi4, -⟩ := ok_of_spec (Slice.index_usize_spec d.packet 1#usize (by simp [Slice.length]; omega))
      obtain ⟨i5, hi5, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec i4 4#i32 (by decide) (by decide))
      rw [hi1, bind_ok]; simp only [lift, bind_ok]; rw [hi3, bind_ok, hi4, bind_ok, hi5, bind_ok]; exact ⟨_, rfl⟩

variable {M Bf Rn Rw Ow : Type}

/-- Every Phase 3 arrival (`IsClosingState row.state` OR `hasFin = true`) skips
the speculative predicted path of `Tcp.take` and enters `Tcp.take_general` on
observationally identical rows (`SameRows`). -/
theorem take_with_ce_phase3_to_general
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (syns : Syns) (ce : Bool) (now : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (hdec : fictionet_proto_tcp.segment.decode net bytes = ok (.Ok decoded))
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some i))
    (hslot : SlotSome mem s i row)
    (hfin : hasFin = ((decoded.fields.flags.val &&& arrive.FIN.val) != 0))
    (hp3 : IsClosingState row.state ∨ (IsOpenDataState row.state ∧ hasFin = true))
    (hack_due : row.state = .Closing ∨ row.state = .LastAck →
      (decoded.fields.flags &&& ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) |||
        arrive.ECE) ||| arrive.CWR) ||| arrive.ACK)) = arrive.ACK →
      row.timers.wake.val ≤ (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now
        else s.clock).val ∧ row.timers.wake.val < seq.FAR.val)
    (one : ∀ sp dp, TcpLayerFlow.OneConnection mem s.rows net sp dp := by one_connection) :
    let now1 : U64 := if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock
    let sClk : Tcp M Bf Rn Rw Ow := { s with clock := now1 }
    ∃ rows', SameRows mem rows' s.rows ∧
      Tcp.take_with_ce mem s net bytes syns ce now =
        Tcp.take_general mem { sClk with rows := rows' } net bytes syns ce now1 := by
  intro now1 sClk
  have hsc : Tcp.step_clock mem s now = ok (now1, sClk) := by
    rw [TcpLayerStepClock.step_clock_ite]
    by_cases hgt : TcpLayerStepClock.clockAt now > s.clock
    · simp [now1, sClk, hgt]
    · simp [now1, sClk, hgt]
  have htg_idem : ∀ rows', SameRows mem rows' s.rows →
      Tcp.take_general mem { sClk with rows := rows' } net bytes syns ce now1 =
      Tcp.take_general mem { s with rows := rows' } net bytes syns ce now := by
    intro rows' _
    rw [TcpLayerTakeGeneral.take_general_step mem { s with rows := rows' }]; rfl
  rw [TcpLayerTakeWithCe.take_with_ce_eq]
  cases ce
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [TcpLayerFlow.take_by_find_for laws.rows (by obtain ⟨n, hn, -⟩ := hslot; exact ⟨n, hn⟩) net one
        bytes syns now, TcpLayerFlow.takeWith_of_clock _ hsc]
    simp only [TcpLayerFlow.takeAfterClock, TcpLayerFlow.scanPredicted]
    obtain ⟨h20, -, -, -, hph⟩ := decode_ok_hdr_facts hdec
    have hge20 : Slice.len bytes >= 20#usize := by
      show (20#usize).val ≤ (Slice.len bytes).val; rw [Slice.len_val]; simpa using h20
    simp only [hge20, ↓reduceIte]
    obtain ⟨w0, i1, i2, w3, i3, i4, i5, w1, w2, w4, hlen,
      hw0, hi1, hsp, hdp, hw1, hw2, hw3, hi3, hi4, hfl, hw4, hhlen, rfl, rfl⟩ :=
      be32_hdr_ports_flags bytes h20 decoded hph
    simp only [hw0, hi1, hsp, hdp, hw1, hw2, hw3, hi3, hi4, hfl, hw4, hhlen, lift, bind_ok]
    set mask : U8 := ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) |||
      arrive.ECE) ||| arrive.CWR) ||| arrive.ACK)
    by_cases hfast : ((((UScalar.cast .Usize i3 = 5#usize) || (UScalar.cast .Usize i3 = 8#usize)) &&
        (hlen <= Slice.len bytes)) && ((decoded.fields.flags &&& mask) = arrive.ACK)) = true
    · simp only [hfast, ↓reduceIte]
      rcases hp3 with hcl | ⟨_, hfin_true⟩
      · have hfind1 : Tcp.find_for mem sClk net decoded.fields.source_port decoded.fields.destination_port = ok (some i) :=
          find_for_congr_ok mem (s2 := s) ⟨rfl, fun _ => rfl⟩ net _ _ hfind
        rw [hfind1, bind_ok]
        dsimp only
        obtain ⟨o, back, ho, hmut⟩ := (laws.rows).1 sClk.rows i
        obtain ⟨_, _, _, hrow⟩ := hslot
        have hrow1 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row sClk.rows i = ok (some row) := hrow
        rw [hrow1] at ho; obtain rfl := ok_inj ho
        rw [TcpEffect.Tcp.take_predicted_eq, hmut, bind_ok]; simp only [uncurry_apply_pair]
        have hwire : ∃ w, seq.wire row.recv.next = ok w := by exact ⟨_, TcpEffect.wire_eq _⟩
        obtain ⟨wr, hwr⟩ := hwire
        have hreach : ∃ b, seq.reached row.timers.wake now1 = ok b := by
          exact TcpLayerTier1.reached_ok _ _
        obtain ⟨br, hbr⟩ := hreach
        have hsame_t : SameRows mem (back (some row)) s.rows := by
          obtain ⟨hcnt, hget⟩ := (laws.rows).2.1 sClk.rows i row back hmut row
          refine ⟨hcnt, fun j => ?_⟩
          rw [hget j]
          by_cases hji : j = i
          · subst hji; simp [hrow]
          · simp [hji, sClk]
        -- a pure ACK on a CLOSING or LAST-ACK row goes on to `take_predicted_state_ack`, which
        -- declines it when the row's timer is due (`hack_due`) and puts the row back
        have hfive_take : row.state = .Closing ∨ row.state = .LastAck →
            ∃ back2 : Option (conn.Conn Bf Rn) → Rw,
              SameRows mem (back2 (some row)) s.rows ∧
              Tcp.take_predicted_state_ack mem { sClk with rows := back (some row) } i bytes now1 =
                ok (none, { sClk with rows := back2 (some row) }) := by
          intro hfive
          have hflg : (decoded.fields.flags &&& mask) = arrive.ACK := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hfast; exact hfast.2
          have hdue := hack_due hfive hflg
          obtain ⟨hcnt', hrow'⟩ := (laws.rows).2.1 sClk.rows i row back hmut row
          obtain ⟨o2, back2, hrd2, hmut2⟩ := laws.rows.1 (back (some row)) i
          rw [hrow' i] at hrd2
          simp only [↓reduceIte] at hrd2
          obtain rfl := (ok_inj hrd2).symm
          obtain ⟨hcnt2, hget2⟩ := laws.rows.2.1 (back (some row)) i row back2 hmut2 row
          have hge' : ¬ (Slice.len bytes < fictionet_proto_tcp.segment.FIXED_LEN) := by
            unfold fictionet_proto_tcp.segment.FIXED_LEN; exact not_lt.mpr hge20
          refine ⟨back2, ⟨hcnt2.trans hcnt', fun j => ?_⟩,
            TcpLayerTakePredictedStateAckDeclined.take_predicted_state_ack_due mem _ i bytes now1
              row back2 w1 w2 w3 w4 i3 i4 hlen hge' hw1 hw2 hw3 hi3 hi4 hw4 hhlen hmut2
              (TcpLayerTier1.reached_true hdue.1 hdue.2)⟩
          rw [hget2 j, hrow' j]
          by_cases hji : j = i
          · subst hji; simp [hrow]
          · simp [hji, sClk]
        cases hs : row.state <;> simp only [IsClosingState, hs] at hcl
        case Closing | LastAck =>
          obtain ⟨back2, hsame2, htf⟩ := hfive_take (by simp [hs])
          refine ⟨back2 (some row), hsame2, ?_⟩
          cases hfn : row.send.fin <;> cases hid : row.idle <;>
            (simp only [hs, hfn, hid, bind_ok, uncurry_apply_pair, hwr, hbr,
              Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
             rw [← hs, ← hfn, ← hid, htf]
             simp only [bind_ok, uncurry_apply_pair])
        all_goals
          refine ⟨back (some row), hsame_t, ?_⟩
          cases hfn : row.send.fin <;> cases hid : row.idle <;>
            (simp only [hs, hfn, hid, bind_ok, uncurry_apply_pair, hwr, hbr,
              Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte];
             rw [← hs, ← hfn, ← hid])
      · exfalso
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hfast
        have hfl_eq := hfast.2
        have hfin_bit : (decoded.fields.flags.val &&& arrive.FIN.val) ≠ 0 := by
          rw [hfin_true] at hfin; simpa [bne_iff_ne] using hfin.symm
        have h1 : ((decoded.fields.flags &&& mask) &&& arrive.FIN).val = (arrive.ACK &&& arrive.FIN).val := by
          rw [hfl_eq]
        have h2 : (arrive.ACK &&& arrive.FIN).val = 0 := by rewrite [arrive.ACK_eq, arrive.FIN_eq]; decide
        have h3 : (mask &&& arrive.FIN).val = arrive.FIN.val := by
          (unfold mask; rewrite [arrive.SYN_eq, arrive.RST_eq, arrive.FIN_eq, arrive.URG_eq, arrive.ECE_eq, arrive.CWR_eq, arrive.ACK_eq]); decide
        have h4 : ((decoded.fields.flags &&& mask) &&& arrive.FIN).val =
            (decoded.fields.flags.val &&& arrive.FIN.val) := by
          have ha1 : ((decoded.fields.flags &&& mask) &&& arrive.FIN).val =
              (decoded.fields.flags &&& mask).val &&& arrive.FIN.val :=
            BitVec.toNat_and (decoded.fields.flags &&& mask).bv arrive.FIN.bv
          have ha2 : (decoded.fields.flags &&& mask).val = decoded.fields.flags.val &&& mask.val :=
            BitVec.toNat_and decoded.fields.flags.bv mask.bv
          have ha3 : mask.val &&& arrive.FIN.val = arrive.FIN.val :=
            calc mask.val &&& arrive.FIN.val
              _ = (mask &&& arrive.FIN).val := (BitVec.toNat_and mask.bv arrive.FIN.bv).symm
              _ = arrive.FIN.val := h3
          rw [ha1, ha2, Nat.and_assoc, ha3]
        omega
    · simp only [hfast, Bool.false_eq_true, ↓reduceIte]
      exact ⟨s.rows, ⟨rfl, fun _ => rfl⟩, rfl⟩
  · simp only [↓reduceIte]
    exact ⟨s.rows, ⟨rfl, fun _ => rfl⟩, (htg_idem s.rows ⟨rfl, fun _ => rfl⟩).symm⟩

#print axioms TcpLayerTopCloseArriveUntaken.take_with_ce_phase3_to_general
end TcpLayerTopCloseArriveUntaken
