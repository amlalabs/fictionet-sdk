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
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.Data.General.Predicted.Spec
import TcpLayer.Lemmas.Data.Ring.RingCopyIntoFreeSpec
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import TcpLayer.Lemmas.Data.Take.Predicted.Decode
import TcpLayer.Lemmas.Data.Take.Predicted.Host
import TcpLayer.Lemmas.Data.Take.Predicted.Obs
import TcpLayer.Lemmas.Data.Take.Predicted.AckStateRouteRev
import TcpLayer.Lemmas.Data.Take.Predicted.Ring
import TcpLayer.Lemmas.Data.Take.Predicted.Row.PredictedAckTail
import TcpLayer.Lemmas.Data.Take.Predicted.Row.TakeWindowReports
import TcpLayer.Lemmas.Data.Tick.AliveIdleDueSpec
import TcpLayer.Lemmas.Handshake.DiscardedHelpers.PredictedOptionsSpec
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Effect.Ring.Room
import TcpLayer.Effect.Seq.Wire
import TcpLayer.Effect.Tcp.Take
import TcpLayer.Lemmas.Flow.TakeByFindFor
import TcpLayer.Effect.Conn.Room

/-! # `take` read backwards (`take_route_rev`)

The converse of `take_route` for a segment whose row is not ESTABLISHED: when
`take` answers, `takeGeneral` from a host that reads the same as the stepped
host answers the same arrival, with a host equal to `take`'s up to the flow
table and the row table's representation. On every branch but the pure-ACK
branch of the five states (`ack_state_route_rev`) the take is
`takeGeneral` itself.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataGeneralDefs
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace TcpLayerTopDataTakePredicted

open TcpLayerArrive (ok_inj bind_ok_inv uscalar_lt_iff uscalar_le_iff)
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopDataTakePredictedHost
open TcpLayerTopHandshakeDiscardedHelpers (be32_mod)

variable {M Bf Rn Rw Ow : Type}
variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

theorem take_route_rev {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hq : HostQueueInv mem laws s l)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (sy : Syns) (traffic : U8)
    (unmarked : TcpEffect.ceOf traffic = false) (now : U64)
    (d : fictionet_proto_tcp.segment.Decoded)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok d))
    (hne : ∀ at_ row, Tcp.find_for mem s net d.fields.source_port d.fields.destination_port = ok (some at_) →
      SlotSome mem s at_ row → row.state ≠ .Established)
    (arr : Arrived) (sf : Tcp M Bf Rn Rw Ow) (htake : Tcp.take mem s net bytes sy traffic now deviceMtu = ok (arr, sf)) :
    ∃ s0 sg, TcpObsEq mem s0 (if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s) ∧
      TcpEffect.takeGeneral mem s0 net bytes sy traffic
          (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock) deviceMtu = ok (arr, sg) ∧
      TcpObsEq mem { sf with flows := sg.flows } sg := by
  set now1 : U64 := if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock with hnow1
  set s1 : Tcp M Bf Rn Rw Ow := if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s with hs1
  have hsc : Tcp.step_clock mem s now = ok (now1, s1) := TcpLayerStepClock.step_clock_eq mem s now
  have hs1rows : s1.rows = s.rows := by rw [hs1]; split <;> rfl
  have hs1clk : s1.clock = now1 := by rw [hs1, hnow1]; split <;> rfl
  have hs1rep : s1.reports_owed = s.reports_owed := by rw [hs1]; split <;> rfl
  have hs1adv : s1.advice_owed = s.advice_owed := by rw [hs1]; split <;> rfl
  have hslot1 : ∀ i r, SlotSome mem s1 i r → SlotSome mem s i r := by
    intro i r h; unfold SlotSome at h ⊢; rw [hs1rows] at h; exact h
  generalize htk : Tcp.take mem s net bytes sy traffic now deviceMtu = T at htake
  have fall : ∀ s0, TcpObsEq mem s0 s1 →
      TcpEffect.takeGeneral mem s0 net bytes sy traffic now1 deviceMtu = T →
      ∃ s0 sg, TcpObsEq mem s0 s1 ∧ TcpEffect.takeGeneral mem s0 net bytes sy traffic now1 deviceMtu = ok (arr, sg) ∧
        TcpObsEq mem { sf with flows := sg.flows } sg :=
    fun s0 h0 he => ⟨s0, sf, h0, by rw [he, htake], TcpObsEq.refl mem sf⟩
  obtain ⟨n_rows, hn_rows, -⟩ := hRows.count_ok
  rw [TcpLayerFlow.take_by_find_for laws.rows ⟨n_rows, hn_rows⟩ net
      (TcpLayerFlow.oneConnection_of_rowsInv hRows net) bytes sy traffic now,
    TcpLayerFlow.takeWith_of_clock _ hsc] at htk
  simp only [TcpLayerFlow.takeAfterClock, TcpLayerFlow.scanPredicted, unmarked, Bool.not_false, Bool.true_and,
    decide_eq_true_eq] at htk
  by_cases hge20 : Slice.len bytes >= 20#usize
  swap
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hge20)] at htk; exact fall s1 (TcpObsEq.refl mem s1) htk
  rw [ite_eq_left_of_eq_true _ _ (eq_true hge20)] at htk
  have hge : 20 ≤ bytes.length := by
    have : 20 ≤ (Slice.len bytes).val := hge20; rwa [Slice.len_val] at this
  obtain ⟨w0, hw0, hw0v, hw0m⟩ := be32_mod bytes 0#usize 0 rfl (by omega)
  obtain ⟨i1, hi1, hi1v, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec w0 16#i32 (by decide) (by decide))
  obtain ⟨seq_wire, hseqw, hsqv, hsqm⟩ := be32_mod bytes 4#usize 4 rfl (by omega)
  obtain ⟨ack_wire, hackw, hakv, hakm⟩ := be32_mod bytes 8#usize 8 rfl (by omega)
  obtain ⟨w3, hw3, hw3v, hw3m⟩ := be32_mod bytes 12#usize 12 rfl (by omega)
  obtain ⟨i3, hi3, hi3v, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec w3 28#i32 (by decide) (by decide))
  obtain ⟨i4, hi4, hi4v, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec w3 16#i32 (by decide) (by decide))
  obtain ⟨w4, hw4, hw4v, hw4m⟩ := be32_mod bytes 16#usize 16 rfl (by omega)
  simp only [Nat.reduceAdd] at hw0v hw0m hsqv hsqm hakv hakm hw3v hw3m hw4v hw4m
  have hb12 : (bytes.val[12]! : U8).val < 256 := (bytes.val[12]! : U8).bv.isLt
  have hi3_eq : (UScalar.cast .Usize i3).val = bytes.val[12]!.val / 16 := by
    have h28 : (28#i32 : I32).toNat = 28 := by decide
    have h13 : (bytes.val[13]! : U8).val < 256 := (bytes.val[13]! : U8).bv.isLt
    have h14 : (bytes.val[14]! : U8).val < 256 := (bytes.val[14]! : U8).bv.isLt
    have h15 : (bytes.val[15]! : U8).val < 256 := (bytes.val[15]! : U8).bv.isLt
    have hv : i3.val = bytes.val[12]!.val / 16 := by
      rw [hi3v, Nat.shiftRight_eq_div_pow, h28, show (2 : Nat) ^ 28 = 268435456 by norm_num, hw3v]
      omega
    rw [UScalar.cast_val_eq, hv]
    rcases System.Platform.numBits_eq with e | e <;> simp only [UScalarTy.numBits, e] <;>
      exact Nat.mod_eq_of_lt (by omega)
  have hi3_le : (UScalar.cast .Usize i3).val * 4 ≤ UScalar.max .Usize := by
    have hmax_ge : 64 ≤ UScalar.max .Usize := by
      simp only [UScalar.max, UScalar.cMax, UScalarTy.numBits]
      rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> norm_num
    rw [hi3_eq]; omega
  obtain ⟨header_len, hhlen, hhlenv⟩ := ok_of_spec (UScalar.mul_spec (x := UScalar.cast .Usize i3)
    (y := 4#usize) (by simpa using hi3_le))
  have hlift : ∀ {α : Type} (x : α), lift x = ok x := fun _ => rfl
  simp only [hw0, hi1, hseqw, hackw, hw3, hi3, hi4, hw4, hhlen, hlift, bind_ok] at htk
  by_cases hhdr : ((decide (UScalar.cast UScalarTy.Usize i3 = 5#usize) || decide (UScalar.cast UScalarTy.Usize i3 = 8#usize)) &&
              decide (header_len ≤ bytes.len) &&
            decide
              (UScalar.cast UScalarTy.U8 (i4 &&& 255#u32) &&&
                  (arrive.SYN ||| arrive.RST ||| arrive.FIN ||| arrive.URG ||| arrive.ECE ||| arrive.CWR |||
                    arrive.ACK) =
                arrive.ACK)) = true
  swap
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hhdr)] at htk
    exact fall s1 (TcpObsEq.refl mem s1) htk
  rw [ite_eq_left_of_eq_true _ _ (eq_true hhdr)] at htk
  obtain ⟨n_cnt, hcnt, -⟩ := hRows.count_ok
  have hcnt1 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows = ok n_cnt := by
    rw [hs1rows]; exact hcnt
  obtain ⟨o, hfind, hsome, -⟩ := TcpLayerTopHandshakeSpecs.find_for_spec laws.rows s1 n_cnt hcnt1 net
    (UScalar.cast UScalarTy.U16 i1) (UScalar.cast UScalarTy.U16 (w0 &&& 65535#u32))
  rw [hfind, bind_ok] at htk
  rcases o with _ | at_
  · exact fall s1 (TcpObsEq.refl mem s1) htk
  obtain ⟨row, hslotr, hmatch⟩ := hsome at_ rfl
  have hnotE : row.state ≠ .Established := by
    obtain ⟨hsp, hdp, -, -, -, -, -⟩ :=
      TcpLayerTopDataTakePredictedDecode.predicted_seg net bytes d hdec w0 seq_wire ack_wire w3 i1 i3 i4 header_len
        hw0 hseqw hackw hw3 hi1 hi3 hi4 hhlen
    refine hne at_ row ?_ (hslot1 at_ row hslotr)
    rw [hsp, hdp, ← TcpLayerFindFor.find_for_of_rows hs1rows]
    exact hfind
  have hrow_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows at_ = ok (some row) := by
    obtain ⟨-, -, -, h⟩ := hslotr; exact h
  obtain ⟨o1, back, hrow_r, hmut⟩ := laws.rows.1 s1.rows at_
  rw [hrow_at] at hrow_r; obtain rfl := ok_inj hrow_r
  simp only [] at htk
  rw [TcpEffect.Tcp.take_predicted_eq, hmut, bind_ok] at htk
  simp only [uncurry_apply_pair, hlift, bind_ok] at htk
  obtain ⟨w_rx, hwire⟩ : ∃ w, seq.wire row.recv.next = ok w := by
    exact ⟨_, TcpEffect.wire_eq _⟩
  have hback : ∀ r', r' = row → TcpObsEq mem { s1 with rows := back (some r') } s1 := by
    intro r' h; subst h; exact obs_back mem laws s1 at_ r' back hmut
  simp only [hwire, TcpLayerTier1.reached_eq_le_lt, bind_ok, uncurry_apply_pair] at htk
  cases hst : row.state <;> simp only [hst, bind_ok, uncurry_apply_pair] at htk
  case SynReceived =>
    have hhdr' := hhdr
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hhdr'
    obtain ⟨⟨hdo_cases', -⟩, hflg'⟩ := hhdr'
    have hconn' : TcpLayerTopHandshakeSpecs.MatchesPeerConn row net (UScalar.cast UScalarTy.U16 i1)
        (UScalar.cast UScalarTy.U16 (w0 &&& 65535#u32)) := by
      rcases hmatch with hc | ⟨hl, -⟩
      · exact hc
      · unfold TcpLayerTopHandshakeSpecs.MatchesPeerListen at hl; rw [hst] at hl; cases hl.1
    have hck' : TcpProtoSpec.checksumOk (TcpSegmentRfc.netOf net) (TcpSegmentRfc.tb bytes.val) = true := by
      obtain ⟨r, hr, hrf⟩ := TcpLayerCalls.decode_received_total_rfc net bytes
      rw [hdec] at hr; obtain rfl := ok_inj hr
      obtain ⟨seg0, hrec, -⟩ := hrf
      exact hrec.2.2.2.2.1
    have hstate : TcpLayerTopDataTakePredictedHostAckState.AckState row.incarnation.state := by
      unfold TcpLayerTopDataTakePredictedHostAckState.AckState
      rw [show row.incarnation.state = row.state from rfl, hst]; simp
    cases hfin : row.send.fin <;> cases hidl : row.idle <;>
      simp only [hfin, hidl, bind_ok, uncurry_apply_pair, Bool.and_false, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte] at htk <;>
      rw [← hst, ← hfin, ← hidl] at htk <;>
      exact TcpLayerTopDataTakePredictedStateAck.ack_state_route_rev hRows hq net bytes sy traffic unmarked now1 hs1rows hs1clk
        hs1rep hs1adv d hdec hge20 hge w0 seq_wire ack_wire w3 w4 i1 i3 i4 header_len hw0 hseqw hackw hw3 hw4
        hi1 hi3 hi4 hhlen hdo_cases' hflg' at_ row back hslotr (hslot1 at_ row hslotr) hmut hfind hconn'
        hstate hw0v hi1v hsqm hakm hw3m hw4m hi3_eq (by simpa using hhlenv) hck' ⟨n_cnt, hcnt1⟩
        (fun _ => rfl) (fun _ _ => rfl) htk arr sf htake
  case FinWait1 =>
    have hhdr' := hhdr
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hhdr'
    obtain ⟨⟨hdo_cases', -⟩, hflg'⟩ := hhdr'
    have hconn' : TcpLayerTopHandshakeSpecs.MatchesPeerConn row net (UScalar.cast UScalarTy.U16 i1)
        (UScalar.cast UScalarTy.U16 (w0 &&& 65535#u32)) := by
      rcases hmatch with hc | ⟨hl, -⟩
      · exact hc
      · unfold TcpLayerTopHandshakeSpecs.MatchesPeerListen at hl; rw [hst] at hl; cases hl.1
    have hck' : TcpProtoSpec.checksumOk (TcpSegmentRfc.netOf net) (TcpSegmentRfc.tb bytes.val) = true := by
      obtain ⟨r, hr, hrf⟩ := TcpLayerCalls.decode_received_total_rfc net bytes
      rw [hdec] at hr; obtain rfl := ok_inj hr
      obtain ⟨seg0, hrec, -⟩ := hrf
      exact hrec.2.2.2.2.1
    have hstate : TcpLayerTopDataTakePredictedHostAckState.AckState row.incarnation.state := by
      unfold TcpLayerTopDataTakePredictedHostAckState.AckState
      rw [show row.incarnation.state = row.state from rfl, hst]; simp
    cases hfin : row.send.fin <;> cases hidl : row.idle <;>
      simp only [hfin, hidl, bind_ok, uncurry_apply_pair, Bool.and_false, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte] at htk <;>
      rw [← hst, ← hfin, ← hidl] at htk <;>
      exact TcpLayerTopDataTakePredictedStateAck.ack_state_route_rev hRows hq net bytes sy traffic unmarked now1 hs1rows hs1clk
        hs1rep hs1adv d hdec hge20 hge w0 seq_wire ack_wire w3 w4 i1 i3 i4 header_len hw0 hseqw hackw hw3 hw4
        hi1 hi3 hi4 hhlen hdo_cases' hflg' at_ row back hslotr (hslot1 at_ row hslotr) hmut hfind hconn'
        hstate hw0v hi1v hsqm hakm hw3m hw4m hi3_eq (by simpa using hhlenv) hck' ⟨n_cnt, hcnt1⟩
        (fun _ => rfl) (fun _ _ => rfl) htk arr sf htake
  case CloseWait =>
    have hhdr' := hhdr
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hhdr'
    obtain ⟨⟨hdo_cases', -⟩, hflg'⟩ := hhdr'
    have hconn' : TcpLayerTopHandshakeSpecs.MatchesPeerConn row net (UScalar.cast UScalarTy.U16 i1)
        (UScalar.cast UScalarTy.U16 (w0 &&& 65535#u32)) := by
      rcases hmatch with hc | ⟨hl, -⟩
      · exact hc
      · unfold TcpLayerTopHandshakeSpecs.MatchesPeerListen at hl; rw [hst] at hl; cases hl.1
    have hck' : TcpProtoSpec.checksumOk (TcpSegmentRfc.netOf net) (TcpSegmentRfc.tb bytes.val) = true := by
      obtain ⟨r, hr, hrf⟩ := TcpLayerCalls.decode_received_total_rfc net bytes
      rw [hdec] at hr; obtain rfl := ok_inj hr
      obtain ⟨seg0, hrec, -⟩ := hrf
      exact hrec.2.2.2.2.1
    have hstate : TcpLayerTopDataTakePredictedHostAckState.AckState row.incarnation.state := by
      unfold TcpLayerTopDataTakePredictedHostAckState.AckState
      rw [show row.incarnation.state = row.state from rfl, hst]; simp
    cases hfin : row.send.fin <;> cases hidl : row.idle <;>
      simp only [hfin, hidl, bind_ok, uncurry_apply_pair, Bool.and_false, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte] at htk <;>
      rw [← hst, ← hfin, ← hidl] at htk <;>
      exact TcpLayerTopDataTakePredictedStateAck.ack_state_route_rev hRows hq net bytes sy traffic unmarked now1 hs1rows hs1clk
        hs1rep hs1adv d hdec hge20 hge w0 seq_wire ack_wire w3 w4 i1 i3 i4 header_len hw0 hseqw hackw hw3 hw4
        hi1 hi3 hi4 hhlen hdo_cases' hflg' at_ row back hslotr (hslot1 at_ row hslotr) hmut hfind hconn'
        hstate hw0v hi1v hsqm hakm hw3m hw4m hi3_eq (by simpa using hhlenv) hck' ⟨n_cnt, hcnt1⟩
        (fun _ => rfl) (fun _ _ => rfl) htk arr sf htake
  case Closing =>
    have hhdr' := hhdr
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hhdr'
    obtain ⟨⟨hdo_cases', -⟩, hflg'⟩ := hhdr'
    have hconn' : TcpLayerTopHandshakeSpecs.MatchesPeerConn row net (UScalar.cast UScalarTy.U16 i1)
        (UScalar.cast UScalarTy.U16 (w0 &&& 65535#u32)) := by
      rcases hmatch with hc | ⟨hl, -⟩
      · exact hc
      · unfold TcpLayerTopHandshakeSpecs.MatchesPeerListen at hl; rw [hst] at hl; cases hl.1
    have hck' : TcpProtoSpec.checksumOk (TcpSegmentRfc.netOf net) (TcpSegmentRfc.tb bytes.val) = true := by
      obtain ⟨r, hr, hrf⟩ := TcpLayerCalls.decode_received_total_rfc net bytes
      rw [hdec] at hr; obtain rfl := ok_inj hr
      obtain ⟨seg0, hrec, -⟩ := hrf
      exact hrec.2.2.2.2.1
    have hstate : TcpLayerTopDataTakePredictedHostAckState.AckState row.incarnation.state := by
      unfold TcpLayerTopDataTakePredictedHostAckState.AckState
      rw [show row.incarnation.state = row.state from rfl, hst]; simp
    cases hfin : row.send.fin <;> cases hidl : row.idle <;>
      simp only [hfin, hidl, bind_ok, uncurry_apply_pair, Bool.and_false, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte] at htk <;>
      rw [← hst, ← hfin, ← hidl] at htk <;>
      exact TcpLayerTopDataTakePredictedStateAck.ack_state_route_rev hRows hq net bytes sy traffic unmarked now1 hs1rows hs1clk
        hs1rep hs1adv d hdec hge20 hge w0 seq_wire ack_wire w3 w4 i1 i3 i4 header_len hw0 hseqw hackw hw3 hw4
        hi1 hi3 hi4 hhlen hdo_cases' hflg' at_ row back hslotr (hslot1 at_ row hslotr) hmut hfind hconn'
        hstate hw0v hi1v hsqm hakm hw3m hw4m hi3_eq (by simpa using hhlenv) hck' ⟨n_cnt, hcnt1⟩
        (fun _ => rfl) (fun _ _ => rfl) htk arr sf htake
  case LastAck =>
    have hhdr' := hhdr
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hhdr'
    obtain ⟨⟨hdo_cases', -⟩, hflg'⟩ := hhdr'
    have hconn' : TcpLayerTopHandshakeSpecs.MatchesPeerConn row net (UScalar.cast UScalarTy.U16 i1)
        (UScalar.cast UScalarTy.U16 (w0 &&& 65535#u32)) := by
      rcases hmatch with hc | ⟨hl, -⟩
      · exact hc
      · unfold TcpLayerTopHandshakeSpecs.MatchesPeerListen at hl; rw [hst] at hl; cases hl.1
    have hck' : TcpProtoSpec.checksumOk (TcpSegmentRfc.netOf net) (TcpSegmentRfc.tb bytes.val) = true := by
      obtain ⟨r, hr, hrf⟩ := TcpLayerCalls.decode_received_total_rfc net bytes
      rw [hdec] at hr; obtain rfl := ok_inj hr
      obtain ⟨seg0, hrec, -⟩ := hrf
      exact hrec.2.2.2.2.1
    have hstate : TcpLayerTopDataTakePredictedHostAckState.AckState row.incarnation.state := by
      unfold TcpLayerTopDataTakePredictedHostAckState.AckState
      rw [show row.incarnation.state = row.state from rfl, hst]; simp
    cases hfin : row.send.fin <;> cases hidl : row.idle <;>
      simp only [hfin, hidl, bind_ok, uncurry_apply_pair, Bool.and_false, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte] at htk <;>
      rw [← hst, ← hfin, ← hidl] at htk <;>
      exact TcpLayerTopDataTakePredictedStateAck.ack_state_route_rev hRows hq net bytes sy traffic unmarked now1 hs1rows hs1clk
        hs1rep hs1adv d hdec hge20 hge w0 seq_wire ack_wire w3 w4 i1 i3 i4 header_len hw0 hseqw hackw hw3 hw4
        hi1 hi3 hi4 hhlen hdo_cases' hflg' at_ row back hslotr (hslot1 at_ row hslotr) hmut hfind hconn'
        hstate hw0v hi1v hsqm hakm hw3m hw4m hi3_eq (by simpa using hhlenv) hck' ⟨n_cnt, hcnt1⟩
        (fun _ => rfl) (fun _ _ => rfl) htk arr sf htake
  all_goals try
    (cases hfin : row.send.fin <;> cases hidl : row.idle <;>
        simp only [hfin, hidl, bind_ok, uncurry_apply_pair, Bool.and_false, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte] at htk <;>
        exact fall _ (hback _ (by rw [← hst, ← hfin, ← hidl])) htk)
  cases hfin : row.send.fin <;> cases hidl : row.idle <;>
    simp only [hfin, hidl, bind_ok, uncurry_apply_pair] at htk
  all_goals try
    (simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at htk;
        (try simp only [bind_ok, uncurry_apply_pair] at htk); exact fall _ (hback _ (by rw [← hst, ← hfin, ← hidl])) htk)
  all_goals exact absurd hst hnotE

#print axioms take_route_rev

end TcpLayerTopDataTakePredicted
