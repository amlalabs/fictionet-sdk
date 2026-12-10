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
import TcpLayer.Lemmas.Data.Take.Fast.Decode
import TcpLayer.Lemmas.Data.Take.Fast.Host
import TcpLayer.Lemmas.Data.Take.Fast.Obs
import TcpLayer.Lemmas.Data.Take.Fast.AckStateRoute
import TcpLayer.Lemmas.Data.Take.Fast.Ring
import TcpLayer.Lemmas.Data.Take.Fast.Row.FastAckTail
import TcpLayer.Lemmas.Data.Take.Fast.Row.TakeWindowReports
import TcpLayer.Lemmas.Data.Tick.AliveIdleDueSpec
import TcpLayer.Lemmas.Handshake.DiscardedHelpers.FastPathOptionsSpec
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

/-! # `Tcp::take` answers what `take_general` answers (`TcpLayerTopDataTakeFast`)

`Tcp::take` (layers/tcp/src/lib.rs) has its own header-predicted branch for
an ESTABLISHED row: it reads the header words, copies the payload into the
receive ring's free room while folding it into the checksum, and writes the
row itself when the checksum checks. A pure ACK on a row in SYN-RECEIVED,
FIN-WAIT-1, CLOSE-WAIT, CLOSING or LAST-ACK goes to `take_fast_ack_state`
(`TcpLayerTopDataTakeFastAckState.ack_state_route`); every other segment, and
every segment the branches' guards turn away, goes to `take_general`.

* `take_route`: on octets `decode_received` accepts, from a host meeting the
  invariant, there is a host `s0` observationally equal to the clock-stepped
  host such that whatever `take_general` answers from `s0`, `Tcp::take`
  answers the same arrival and a host observationally equal to
  `take_general`'s. Where the fast branch writes the row, `s0` is the
  clock-stepped host itself and the row is the one `arrive_open` writes
  (`fast_data_tail`, `fast_ack_tail`); where it turns the segment away,
  `s0` is the host `Tcp::take` hands to `take_general`. With octets that
  decode, the fast branch's checksum always checks.
* `generalTake_of_decoded`: `GeneralTake` for a transport datagram whose
  octets decode.

Octets `decode_received` turns away are covered by
`TcpLayerTopHandshakeArriveDiscarded.arrive_transport_discarded`: there the
fast branch's checksum fails and `Tcp::take` drops the segment, having
written only the ring's free room (the octets past the held ones).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataGeneralDefs

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace TcpLayerTopDataTakeFast

open TcpLayerArrive (ok_inj bind_ok_inv uscalar_lt_iff uscalar_le_iff)
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopDataTakeFastHost
open TcpLayerTopHandshakeDiscardedHelpers (be32_mod)

variable {M Bf Rn Rw Ow : Type}

/-- A route with both directions answers the converse under any premise. -/
private theorem lift_rev {α : Type} {O F R : α → Prop} {C : Prop}
    (h : ∃ s0, O s0 ∧ F s0 ∧ R s0) : ∃ s0, O s0 ∧ F s0 ∧ (C → R s0) :=
  let ⟨s0, o, f, r⟩ := h
  ⟨s0, o, f, fun _ => r⟩

theorem take_route_both {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hq : HostQueueInv mem laws s l)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (sy : Syns) (now : U64)
    (d : fictionet_proto_tcp.segment.Decoded)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok d)) :
    ∃ s0, TcpObsEq mem s0 (if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s) ∧
      (∀ arr sg, Tcp.take_general mem s0 net bytes sy false
          (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock) = ok (arr, sg) →
        ∃ sf, Tcp.take mem s net bytes sy now = ok (arr, sf) ∧
          TcpObsEq mem { sf with flows := sg.flows } sg) ∧
      ((∀ at_ row, Tcp.find_for mem s net d.fields.source_port d.fields.destination_port = ok (some at_) →
          SlotSome mem s at_ row → row.state ≠ .Established) →
        ∀ arr sf, Tcp.take mem s net bytes sy now = ok (arr, sf) →
          ∃ sg, Tcp.take_general mem s0 net bytes sy false
              (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock) =
            ok (arr, sg) ∧ TcpObsEq mem { sf with flows := sg.flows } sg) := by
  set now1 : U64 := if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock with hnow1
  set s1 : Tcp M Bf Rn Rw Ow := if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s with hs1
  have hsc : Tcp.step_clock mem s now = ok (now1, s1) := TcpLayerStepClock.step_clock_eq mem s now
  have hs1rows : s1.rows = s.rows := by rw [hs1]; split <;> rfl
  have hs1clk : s1.clock = now1 := by rw [hs1, hnow1]; split <;> rfl
  have hs1rep : s1.reports_owed = s.reports_owed := by rw [hs1]; split <;> rfl
  have hs1adv : s1.advice_owed = s.advice_owed := by rw [hs1]; split <;> rfl
  have hslot1 : ∀ i r, SlotSome mem s1 i r → SlotSome mem s i r := by
    intro i r h; unfold SlotSome at h ⊢; rw [hs1rows] at h; exact h
  generalize htk : Tcp.take mem s net bytes sy now = T
  have fall : ∀ s0, TcpObsEq mem s0 s1 →
      Tcp.take_general mem s0 net bytes sy false now1 = T →
      ∃ s0, TcpObsEq mem s0 s1 ∧
        (∀ arr sg, Tcp.take_general mem s0 net bytes sy false now1 = ok (arr, sg) →
          ∃ sf, T = ok (arr, sf) ∧ TcpObsEq mem { sf with flows := sg.flows } sg) ∧
        ((∀ at_ row, Tcp.find_for mem s net d.fields.source_port d.fields.destination_port = ok (some at_) →
            SlotSome mem s at_ row → row.state ≠ .Established) →
          ∀ arr sf, T = ok (arr, sf) →
            ∃ sg, Tcp.take_general mem s0 net bytes sy false now1 = ok (arr, sg) ∧
              TcpObsEq mem { sf with flows := sg.flows } sg) :=
    fun s0 h0 he => ⟨s0, h0, fun arr sg h => ⟨sg, by rw [← he, h], TcpObsEq.refl mem sg⟩,
      fun _ arr sf h => ⟨sf, by rw [he, h], TcpObsEq.refl mem sf⟩⟩
  obtain ⟨n_rows, hn_rows, -⟩ := hRows.count_ok
  rw [TcpLayerFlow.take_by_find_for laws.rows ⟨n_rows, hn_rows⟩ net
      (TcpLayerFlow.oneConnection_of_rowsInv hRows net) bytes sy now,
    TcpLayerFlow.takeWith_of_clock _ hsc] at htk
  simp only [TcpLayerFlow.takeAfterClock, TcpLayerFlow.scanFast] at htk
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
  have hnotE : (∀ at' row', Tcp.find_for mem s net d.fields.source_port d.fields.destination_port =
        ok (some at') → SlotSome mem s at' row' → row'.state ≠ .Established) →
      row.state ≠ .Established := by
    intro hne
    obtain ⟨hsp, hdp, -, -, -, -, -⟩ :=
      TcpLayerTopDataTakeFastDecode.fast_seg net bytes d hdec w0 seq_wire ack_wire w3 i1 i3 i4 header_len
        hw0 hseqw hackw hw3 hi1 hi3 hi4 hhlen
    refine hne at_ row ?_ (hslot1 at_ row hslotr)
    rw [hsp, hdp, ← TcpLayerFindFor.find_for_of_rows hs1rows]
    exact hfind
  have hrow_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows at_ = ok (some row) := by
    obtain ⟨-, -, -, h⟩ := hslotr; exact h
  obtain ⟨o1, back, hrow_r, hmut⟩ := laws.rows.1 s1.rows at_
  rw [hrow_at] at hrow_r; obtain rfl := ok_inj hrow_r
  simp only [] at htk
  rw [TcpEffect.Tcp.take_fast_eq, hmut, bind_ok] at htk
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
    have hstate : TcpLayerTopDataTakeFastHostAckState.AckState row.incarnation.state := by
      unfold TcpLayerTopDataTakeFastHostAckState.AckState
      rw [show row.incarnation.state = row.state from rfl, hst]; simp
    cases hfin : row.send.fin <;> cases hidl : row.idle <;>
      simp only [hfin, hidl, bind_ok, uncurry_apply_pair, Bool.and_false, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte] at htk <;>
      rw [← hst, ← hfin, ← hidl] at htk <;>
      exact lift_rev (TcpLayerTopDataTakeFastAckState.ack_state_route hRows hq net bytes sy now1 hs1rows hs1clk
        hs1rep hs1adv d hdec hge20 hge w0 seq_wire ack_wire w3 w4 i1 i3 i4 header_len hw0 hseqw hackw hw3 hw4
        hi1 hi3 hi4 hhlen hdo_cases' hflg' at_ row back hslotr (hslot1 at_ row hslotr) hmut hfind hconn'
        hstate hw0v hi1v hsqm hakm hw3m hw4m hi3_eq (by simpa using hhlenv) hck' ⟨n_cnt, hcnt1⟩
        (fun _ => rfl) (fun _ _ => rfl) htk)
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
    have hstate : TcpLayerTopDataTakeFastHostAckState.AckState row.incarnation.state := by
      unfold TcpLayerTopDataTakeFastHostAckState.AckState
      rw [show row.incarnation.state = row.state from rfl, hst]; simp
    cases hfin : row.send.fin <;> cases hidl : row.idle <;>
      simp only [hfin, hidl, bind_ok, uncurry_apply_pair, Bool.and_false, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte] at htk <;>
      rw [← hst, ← hfin, ← hidl] at htk <;>
      exact lift_rev (TcpLayerTopDataTakeFastAckState.ack_state_route hRows hq net bytes sy now1 hs1rows hs1clk
        hs1rep hs1adv d hdec hge20 hge w0 seq_wire ack_wire w3 w4 i1 i3 i4 header_len hw0 hseqw hackw hw3 hw4
        hi1 hi3 hi4 hhlen hdo_cases' hflg' at_ row back hslotr (hslot1 at_ row hslotr) hmut hfind hconn'
        hstate hw0v hi1v hsqm hakm hw3m hw4m hi3_eq (by simpa using hhlenv) hck' ⟨n_cnt, hcnt1⟩
        (fun _ => rfl) (fun _ _ => rfl) htk)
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
    have hstate : TcpLayerTopDataTakeFastHostAckState.AckState row.incarnation.state := by
      unfold TcpLayerTopDataTakeFastHostAckState.AckState
      rw [show row.incarnation.state = row.state from rfl, hst]; simp
    cases hfin : row.send.fin <;> cases hidl : row.idle <;>
      simp only [hfin, hidl, bind_ok, uncurry_apply_pair, Bool.and_false, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte] at htk <;>
      rw [← hst, ← hfin, ← hidl] at htk <;>
      exact lift_rev (TcpLayerTopDataTakeFastAckState.ack_state_route hRows hq net bytes sy now1 hs1rows hs1clk
        hs1rep hs1adv d hdec hge20 hge w0 seq_wire ack_wire w3 w4 i1 i3 i4 header_len hw0 hseqw hackw hw3 hw4
        hi1 hi3 hi4 hhlen hdo_cases' hflg' at_ row back hslotr (hslot1 at_ row hslotr) hmut hfind hconn'
        hstate hw0v hi1v hsqm hakm hw3m hw4m hi3_eq (by simpa using hhlenv) hck' ⟨n_cnt, hcnt1⟩
        (fun _ => rfl) (fun _ _ => rfl) htk)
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
    have hstate : TcpLayerTopDataTakeFastHostAckState.AckState row.incarnation.state := by
      unfold TcpLayerTopDataTakeFastHostAckState.AckState
      rw [show row.incarnation.state = row.state from rfl, hst]; simp
    cases hfin : row.send.fin <;> cases hidl : row.idle <;>
      simp only [hfin, hidl, bind_ok, uncurry_apply_pair, Bool.and_false, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte] at htk <;>
      rw [← hst, ← hfin, ← hidl] at htk <;>
      exact lift_rev (TcpLayerTopDataTakeFastAckState.ack_state_route hRows hq net bytes sy now1 hs1rows hs1clk
        hs1rep hs1adv d hdec hge20 hge w0 seq_wire ack_wire w3 w4 i1 i3 i4 header_len hw0 hseqw hackw hw3 hw4
        hi1 hi3 hi4 hhlen hdo_cases' hflg' at_ row back hslotr (hslot1 at_ row hslotr) hmut hfind hconn'
        hstate hw0v hi1v hsqm hakm hw3m hw4m hi3_eq (by simpa using hhlenv) hck' ⟨n_cnt, hcnt1⟩
        (fun _ => rfl) (fun _ _ => rfl) htk)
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
    have hstate : TcpLayerTopDataTakeFastHostAckState.AckState row.incarnation.state := by
      unfold TcpLayerTopDataTakeFastHostAckState.AckState
      rw [show row.incarnation.state = row.state from rfl, hst]; simp
    cases hfin : row.send.fin <;> cases hidl : row.idle <;>
      simp only [hfin, hidl, bind_ok, uncurry_apply_pair, Bool.and_false, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte] at htk <;>
      rw [← hst, ← hfin, ← hidl] at htk <;>
      exact lift_rev (TcpLayerTopDataTakeFastAckState.ack_state_route hRows hq net bytes sy now1 hs1rows hs1clk
        hs1rep hs1adv d hdec hge20 hge w0 seq_wire ack_wire w3 w4 i1 i3 i4 header_len hw0 hseqw hackw hw3 hw4
        hi1 hi3 hi4 hhlen hdo_cases' hflg' at_ row back hslotr (hslot1 at_ row hslotr) hmut hfind hconn'
        hstate hw0v hi1v hsqm hakm hw3m hw4m hi3_eq (by simpa using hhlenv) hck' ⟨n_cnt, hcnt1⟩
        (fun _ => rfl) (fun _ _ => rfl) htk)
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
  simp only [Bool.and_true, Bool.true_and] at htk
  by_cases hrg : (decide (bytes.len ≤ row.tx_max_len) && decide (seq_wire = w_rx) && decide (row.early.len = 0#usize) &&
                decide (row.incarnation.last_keep_alive = seq.FAR) && decide (row.send.window > 0#u64) &&
              decide (UScalar.cast UScalarTy.U16 (w3 &&& 65535#u32) > 0#u16) &&
            decide ¬(decide (row.timers.wake ≤ now1) && decide (row.timers.wake < seq.FAR)) = true) = true
  swap
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hrg)] at htk
    (try simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at htk); exact fall _ (hback _ (by rw [← hst, ← hfin, ← hidl])) htk
  rw [ite_eq_left_of_eq_true _ _ (eq_true hrg)] at htk
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hrg hhdr
  obtain ⟨⟨⟨⟨⟨⟨hlen_max, hseq_eq⟩, hearly⟩, hka⟩, hsw⟩, hwin⟩, hnot_due⟩ := hrg
  obtain ⟨⟨hdo_cases, hhl_le⟩, hflg⟩ := hhdr
  have hhl_le_len : header_len.val ≤ bytes.length := by
    have : header_len.val ≤ (Slice.len bytes).val := hhl_le; rwa [Slice.len_val] at this
  have hhl_val : header_len.val = (UScalar.cast .Usize i3).val * 4 := by simpa using hhlenv
  obtain ⟨opt_ok, opt_sum, stamps, hopt_raw, hopt_lt, hopt_facts⟩ :=
    TcpLayerTopHandshakeDiscardedHelpers.fast_path_options_spec mem bytes
      ({ row with incarnation.state := .Established, incarnation.idle := .Off, incarnation.send := { row.send with fin := .None } } : conn.Conn Bf Rn)
      i3 (UScalar.cast .U8 (i4 &&& 255#u32)) header_len hdo_cases hhl_val hhl_le_len
  have hopt := hopt_raw
  simp only [hlift, bind_ok, uncurry_apply_pair] at hopt
  erw [hopt] at htk
  simp only [bind_ok, uncurry_apply_pair] at htk
  cases opt_ok
  · simp only [Bool.false_eq_true, ↓reduceIte] at htk
    (try simp only [bind_ok, uncurry_apply_pair] at htk); exact fall _ (hback _ (by rw [← hst, ← hfin, ← hidl])) htk
  simp only [↓reduceIte] at htk
  have hrow_e : ({ row with incarnation.state := .Established, incarnation.idle := .Off, incarnation.send := { row.send with fin := .None } } :
      conn.Conn Bf Rn) = row := by rw [← hst, ← hfin, ← hidl]
  obtain ⟨hstamps_dec, hsack0, hpaws_r, hts_r⟩ :=
    TcpLayerTopDataTakeFastHost.fast_options_true mem net bytes d hdec
      ({ row with incarnation.state := .Established, incarnation.idle := .Off, incarnation.send := { row.send with fin := .None } } : conn.Conn Bf Rn)
      i3 (UScalar.cast .U8 (i4 &&& 255#u32)) _ opt_sum stamps hdo_cases hi3_eq (by exact hopt_raw)
  rw [hrow_e] at hpaws_r hts_r
  -- the row's checksum cache and the segment's size
  have hrw := fastRow_of_slot hRows hNB (hslot1 at_ row hslotr) hst
  have hconn_m : TcpLayerTopHandshakeSpecs.MatchesPeerConn row net (UScalar.cast UScalarTy.U16 i1)
      (UScalar.cast UScalarTy.U16 (w0 &&& 65535#u32)) := by
    rcases hmatch with hc | ⟨hl, -⟩
    · exact hc
    · unfold TcpLayerTopHandshakeSpecs.MatchesPeerListen at hl; rw [hst] at hl; cases hl.1
  obtain ⟨hpc_flip, hml_flip, pc, hpc, hpc_lt⟩ :=
    TcpLayerTopHandshakeDiscardedHelpers.pseudo_const_flip_net net row.ends.network hconn_m.2.2.2
  obtain ⟨⟨pc', hpc', htxsum'⟩, htxmax'⟩ := hrw.tx_cache
  rw [hpc_flip, hpc] at hpc'; obtain rfl := ok_inj hpc'
  rw [hml_flip] at htxmax'
  have htxsum : row.tx_base_sum.val = pc.val + (UScalar.cast UScalarTy.U16 (w0 &&& 65535#u32)).val +
      (UScalar.cast UScalarTy.U16 i1).val := by
    rw [htxsum', hconn_m.2.1, hconn_m.2.2.1]
  have hlen_le_max' : bytes.length ≤ row.tx_max_len.val := by
    have : (Slice.len bytes).val ≤ row.tx_max_len.val := hlen_max; rwa [Slice.len_val] at this
  have hml_val : row.tx_max_len.val = TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf net) := by
    cases net <;> simp [fictionet_proto_tcp.segment.max_segment_len] at htxmax' <;>
      rw [← htxmax'] <;> simp [TcpSegmentRfc.netOf, TcpProtoSpec.maxSegmentLen]
  have hmax : bytes.length ≤ TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf net) := by omega
  have hmx65 : bytes.length ≤ 65535 := by
    have : TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf net) ≤ 65535 := by
      cases net <;> simp [TcpSegmentRfc.netOf, TcpProtoSpec.maxSegmentLen]
    omega
  have hhl_cases : header_len.val = 20 ∨ header_len.val = 32 := by
    rcases hdo_cases with h5 | h8
    · left; rw [hhl_val, h5]; simp
    · right; rw [hhl_val, h8]; simp
  obtain ⟨i20, i22, i24, i26, i28, hdr_total, sum_hdr,
    hi20, hi22, hi24, hi26, hi28, hhdr_tot, hsum_hdr, hhdr_holds⟩ :=
    TcpLayerTopHandshakeDiscardedHelpers.fast_path_hdr_total_spec net bytes pc row.tx_base_sum w0 i1
      seq_wire ack_wire w3 w4 opt_sum header_len hge hmx65 hpc hpc_lt htxsum hw0v hi1v hsqm hakm hw3m hw4m
      hopt_lt (hopt_facts rfl).1 hhl_le_len hhl_cases
  obtain ⟨text, htext, htextv, -⟩ := ok_of_spec (UScalar.sub_spec (x := Slice.len bytes) (y := header_len)
    (by rw [Slice.len_val]; exact hhl_le_len))
  simp only [hi20, hi22, hi24, hi26, hi28, hhdr_tot, htext, bind_ok] at htk
  rw [hrow_e] at htk
  -- the checksum checks: the octets decode
  have hck : TcpProtoSpec.checksumOk (TcpSegmentRfc.netOf net) (TcpSegmentRfc.tb bytes.val) = true := by
    obtain ⟨r, hr, hrf⟩ := TcpLayerCalls.decode_received_total_rfc net bytes
    rw [hdec] at hr; obtain rfl := ok_inj hr
    obtain ⟨seg0, hrec, -⟩ := hrf
    exact hrec.2.2.2.2.1
  have hvalue0 : ∀ (sum_all : fictionet_codec.checksum.Internet) (v : U16),
      CodecMeaning.Holds sum_all (TcpSegmentRfc.pseudoBytes net bytes.length ++ bytes.val) →
      fictionet_codec.checksum.Internet.value sum_all = ok v → v = 0#u16 := fun sum_all v hh hv =>
    (TcpLayerTopHandshakeDiscardedHelpers.holds_value_iff_checksumOk net bytes hge hmax sum_all v hh hv).mpr hck
  have htextv' : text.val = bytes.length - header_len.val := by rw [htextv, Slice.len_val]
  by_cases htp : text > 0#usize
  · rw [ite_eq_left_of_eq_true _ _ (eq_true htp)] at htk
    have htext_gt0 : 0 < text.val := htp
    obtain ⟨w_una, hw_una⟩ : ∃ w, seq.wire row.send.una = ok w := by
      exact ⟨_, TcpEffect.wire_eq _⟩
    obtain ⟨rwnd, hrwnd⟩ : ∃ w, conn.Conn.receive_window
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row = ok w :=
      ⟨core.num.U64.saturating_sub row.recv.edge row.recv.next, rfl⟩
    obtain ⟨rm, hrm, hrmv⟩ : ∃ w : U64, conn.Conn.room
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row = ok w ∧
        w.val = ((bufLaw laws).view row.recv_buffer.storage).length - row.recv_buffer.len.val := by
      rewrite [conn.Conn.room_eq]
      rw [TcpEffect.room_lawful (bufLaw laws)]
      obtain ⟨d', hd', hdv', -⟩ := ok_of_spec (UScalar.sub_spec
        (x := Slice.len ((bufLaw laws).view row.recv_buffer.storage)) (y := row.recv_buffer.len)
        (by rw [Slice.len_val]; exact hrw.rx_wf.2.1))
      rw [hd', bind_ok]
      exact ⟨UScalar.cast .U64 d', rfl, by rw [TcpLayerArrive.cast_usize_u64, hdv', Slice.len_val]⟩
    obtain ⟨i33, hi33, hi33v, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec row.recv.next 61#i32
      (by decide) (by decide))
    simp only [hw_una, hrwnd, hrm, hi33, bind_ok] at htk
    by_cases hdc : (decide (ack_wire = w_una) && decide (row.send.una ≤ row.send.max) &&
                decide (UScalar.cast UScalarTy.U64 text ≤ rwnd) &&
              decide (UScalar.cast UScalarTy.U64 text ≤ rm) &&
            decide (i33 = 0#u64)) = true
    swap
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hdc)] at htk
      (try simp only [bind_ok, uncurry_apply_pair] at htk); exact fall _ (hback _ rfl) htk
    rw [ite_eq_left_of_eq_true _ _ (eq_true hdc)] at htk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hdc
    obtain ⟨⟨⟨⟨hack_eq, huna_le⟩, htw⟩, htrm⟩, hi33z⟩ := hdc
    -- the copy into the ring and the checksum
    obtain ⟨s2', hs2', hs2v, hs2l⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec { start := header_len } bytes hhl_le_len)
    have hs2_len : s2'.length = text.val := by
      have hbl : bytes.length = bytes.val.length := rfl
      have hsl : s2'.length = s2'.val.length := rfl
      dsimp only at hs2l; omega
    have htext_le_rm : text.val ≤ ((bufLaw laws).view row.recv_buffer.storage).length - row.recv_buffer.len.val := by
      have h1 : (UScalar.cast .U64 text).val ≤ rm.val := htrm
      rw [TcpLayerArrive.cast_usize_u64, hrmv] at h1; exact h1
    have hsz : s2'.length + 8 ≤ Usize.max := by
      rw [hs2_len]
      have : 4294967295 ≤ Usize.max := by
        rw [Usize.max_def]; rcases System.Platform.numBits_eq with e | e <;> simp [Usize.numBits, e]
      omega
    obtain ⟨r', sum', hcopy, hwf', hcap', hstart', hlen', hsumv, hrb', hfree'⟩ :=
      TcpLayerTopDataRing.ring_copy_into_free_spec (bufLaw laws) row.recv_buffer sum_hdr s2' hrw.rx_wf
        (by rw [hs2_len]; exact htext_le_rm) hsz
    have hholds_all : CodecMeaning.Holds sum' (TcpSegmentRfc.pseudoBytes net bytes.length ++ bytes.val) := by
      have h1 := CodecMeaning.holds_foldl s2'.val _ _ hhdr_holds
      rw [← hsumv, List.append_assoc, hs2v, List.take_append_drop] at h1
      exact h1
    obtain ⟨v, hv, -⟩ := ok_of_spec (CodecMeaning.value_spec sum')
    have hv0 := hvalue0 sum' v hholds_all hv
    simp only [hsum_hdr, Slice.index_SliceIndexRangeFromUsizeSliceInst, hs2', hcopy, hv, hv0,
      bind_ok, uncurry_apply_pair, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at htk
    -- the fast path writes the row: from here `take_general` runs from `s1` itself
    refine ⟨s1, TcpObsEq.refl mem s1, fun arr sg htg => ?_, fun hne => absurd hst (hnotE hne)⟩
    obtain ⟨hsp, hdp, seg, text', hsg, htext', hseg_eq⟩ :=
      TcpLayerTopDataTakeFastDecode.fast_seg net bytes d hdec w0 seq_wire ack_wire w3 i1 i3 i4 header_len
        hw0 hseqw hackw hw3 hi1 hi3 hi4 hhlen
    rw [htext] at htext'; obtain rfl := ok_inj htext'
    have hsegf : seg.flags = UScalar.cast .U8 (i4 &&& 255#u32) := by rw [hseg_eq]
    have hsegw : seg.window = UScalar.cast .U16 (w3 &&& 65535#u32) := by rw [hseg_eq]
    have hsegs : seg.stamps = stamps := by rw [hseg_eq]; exact hstamps_dec
    have hsegt : seg.text = text := by rw [hseg_eq]
    have hsega : seg.at = header_len := by rw [hseg_eq]
    have hsegq : seg.seq = seq_wire := by rw [hseg_eq]
    have hsegk : seg.ack = ack_wire := by rw [hseg_eq]
    have hflg' : (seg.flags &&& ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) |||
        arrive.ECE) ||| arrive.CWR) ||| arrive.ACK)) = arrive.ACK := by rw [hsegf]; exact hflg
    have hsynh := (TcpLayerTopDataGeneralPredictedSpec.pred_has _ hflg').1
    have hquiet : ((row.timers.wake <= now1) && (row.timers.wake < seq.FAR)) = false := by
      simpa using hnot_due
    have hfind_d : Tcp.find_for mem s1 net d.fields.source_port d.fields.destination_port = ok (some at_) := by
      rw [hsp, hdp]; exact hfind
    obtain ⟨rep, X, hX, hpost⟩ := TcpLayerTopDataTakeFastHost.take_general_open_run mem laws s1 net bytes sy
      now1 d seg at_ row arr sg hs1clk hdec hsg hsynh hfind_d hslotr hst hquiet hrw.tw_far hsack0 htg
    -- the copy is `Ring::write`
    obtain ⟨n, hn0, hnv, hwr0⟩ := TcpLayerTopDataTakeFastRing.write_of_copy_into_free (bufLaw laws)
      row.recv_buffer r' sum_hdr sum' s2' (by rw [hs2_len]; exact htext_gt0)
      (by rw [hs2_len]; exact htext_le_rm) hsz hcopy
    have hs2len : Slice.len s2' = text := UScalar.eq_of_val_eq (by rw [Slice.len_val]; exact hs2_len)
    rw [hs2len] at hn0 hwr0
    have hn : r'.len + text = ok n := by rw [hlen']; exact hn0
    have hwrite : ∀ i15 sl, seg.«at» + seg.text = ok i15 →
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes
          { start := seg.«at», «end» := i15 } = ok sl →
        ring.Ring.write mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst row.recv_buffer sl = ok (text, { r' with len := n }) := by
      intro i15 sl hi15 hsl
      have hi15v : i15.val = bytes.length := by
        rw [TcpLayerArrive.add_ok _ _ _ hi15, hsega, hsegt, htextv']; omega
      have hsl' := hsl
      simp only [Slice.index_SliceIndexRangeUsizeSliceInst,
        core.slice.index.SliceIndexRangeUsizeSlice.index] at hsl'
      split at hsl'
      · have hslv : sl.val = (bytes.val.drop seg.at.val).take (i15.val - seg.at.val) := by
          rw [← ok_inj hsl']; simp [List.slice]
        have hsle : sl = s2' := by
          apply Slice.ext
          rw [hslv, hs2v, hsega, hi15v]
          exact List.take_of_length_le (by simp only [List.length_drop]; show bytes.length - _ ≤ _; omega)
        rw [hsle]; exact hwr0
      · simp at hsl'
    have hnext : row.recv.next.val + text.val < seq.LIMIT.val := by
      have h61 : row.recv.next.val / 2 ^ 61 = 0 := by
        have h61' : (61#i32 : I32).toNat = 61 := by decide
        rw [← Nat.shiftRight_eq_div_pow, ← h61', ← hi33v, hi33z]; rfl
      have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
      have hp : (2 : Nat) ^ 61 = 2305843009213693952 := by norm_num
      rw [hp] at h61; omega
    have hpaws1 : arrive.Conn.paws_rejects_fields mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        { row with now := if now1 > row.now then now1 else row.now } seg.flags seg.stamps = ok false := by
      rw [hsegf, hsegs]
      apply TcpLayerTopDataTakeFastRow.paws_mono
      · by_cases h : now1 > row.now
        · simp only [h, ↓reduceIte]; exact Nat.le_of_lt h
        · simp only [h, ↓reduceIte]; exact Nat.le_refl _
      · exact hpaws_r
    obtain ⟨hrep, hXrep, htail⟩ := TcpLayerTopDataTakeFastRow.fast_data_tail mem s1 back at_ row
      { row with now := if now1 > row.now then now1 else row.now } X rep .Established .Off row.agreed .None
      r' now1 (UScalar.cast .U16 (w3 &&& 65535#u32)) text (UScalar.cast .U64 text) stamps seg bytes n rwnd rm
      hst.symm hidl.symm rfl hfin.symm rfl hsegw hsegs hsegt rfl hst hfin hidl hka
      (by rw [hsegq, hseq_eq]; exact hwire) hflg' hearly hsw (by rw [hsegw]; exact hwin)
      (by rw [hsegs]; exact hts_r) hpaws1 htp (by rw [hsegk, hack_eq]; exact hw_una) huna_le
      hrwnd htw hrm htrm hrw.send_shift hlen' hn hwrite hnext hX
    obtain ⟨s3, hs3⟩ := TcpLayerFlow.afterFast_ok laws.rows hcnt1 { s1 with rows := back (some X) } net
      (UScalar.cast UScalarTy.U16 i1) (UScalar.cast UScalarTy.U16 (w0 &&& 65535#u32)) at_ (Arrived.Row at_)
    have hT : T = ok (Arrived.Row at_, s3) := by
      rw [← htk]
      simp only [hlift, bind_ok, uncurry_apply_pair, Bool.and_true, Bool.true_and,
        Bool.false_eq_true] at htail
      refine TcpLayerTopDataTakeFastRow.bind_ok_of
        (some (Arrived.Row at_), { s1 with rows := back (some X) }) ?_ ?_
      · convert htail using 30
      · simp only [uncurry_apply_pair, hs3, bind_ok]
    obtain ⟨harr, rows2, hsg, hcnt2, hrow2, hother2⟩ := hpost hrep
    have obs := obs_accept mem laws s1 at_ row X back rows2 hmut hcnt2 hrow2 hother2
      (fun h => hq.reports_owed_sound (by rw [← hs1rep]; exact h) at_ row (hslot1 at_ row hslotr))
      (fun h => hq.advice_owed_sound (by rw [← hs1adv]; exact h) at_ row (hslot1 at_ row hslotr)) hXrep
    rw [← hsg] at obs
    refine ⟨s3, by rw [hT, harr], ?_⟩
    have same : ({ s1 with rows := back (some X) } : Tcp M Bf Rn Rw Ow).flows = sg.flows := by
      have e := congrArg Tcp.flows obs.1
      exact e
    convert obs using 1
    rw [TcpLayerFlow.afterFast_flows hs3, ← same]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false htp)] at htk
    have hlimv : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
    obtain ⟨ack, hlift_ack, -⟩ := ok_of_spec (TcpLayerAcceptable.lift_seq_spec row.send.una ack_wire
      (by have := hrw.una_max; have := hrw.max_lim; rw [hlimv] at this; norm_num; omega))
    simp only [hlift_ack, bind_ok] at htk
    by_cases hac : (decide (row.send.una < ack) && decide (ack ≤ row.send.max)) = true
    swap
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hac)] at htk
      (try simp only [bind_ok, uncurry_apply_pair] at htk); exact fall _ (hback _ rfl) htk
    rw [ite_eq_left_of_eq_true _ _ (eq_true hac)] at htk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hac
    obtain ⟨hack_lt, hack_le⟩ := hac
    have htext0 : text.val = 0 := by
      have : ¬ 0 < text.val := htp
      omega
    have htake_all : bytes.val.take header_len.val = bytes.val :=
      List.take_of_length_le (by show bytes.length ≤ header_len.val; omega)
    have hholds_all : CodecMeaning.Holds sum_hdr (TcpSegmentRfc.pseudoBytes net bytes.length ++ bytes.val) := by
      rw [← htake_all]; exact hhdr_holds
    obtain ⟨v, hv, -⟩ := ok_of_spec (CodecMeaning.value_spec sum_hdr)
    have hv0 := hvalue0 sum_hdr v hholds_all hv
    simp only [hsum_hdr, hv, hv0, bind_ok, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at htk
    -- the fast path writes the row: from here `take_general` runs from `s1` itself
    refine ⟨s1, TcpObsEq.refl mem s1, fun arr sg htg => ?_, fun hne => absurd hst (hnotE hne)⟩
    obtain ⟨hsp, hdp, seg, text', hsg, htext', hseg_eq⟩ :=
      TcpLayerTopDataTakeFastDecode.fast_seg net bytes d hdec w0 seq_wire ack_wire w3 i1 i3 i4 header_len
        hw0 hseqw hackw hw3 hi1 hi3 hi4 hhlen
    rw [htext] at htext'; obtain rfl := ok_inj htext'
    have hsegf : seg.flags = UScalar.cast .U8 (i4 &&& 255#u32) := by rw [hseg_eq]
    have hsegw : seg.window = UScalar.cast .U16 (w3 &&& 65535#u32) := by rw [hseg_eq]
    have hsegs : seg.stamps = stamps := by rw [hseg_eq]; exact hstamps_dec
    have hsegt : seg.text = text := by rw [hseg_eq]
    have hsegq : seg.seq = seq_wire := by rw [hseg_eq]
    have hsegk : seg.ack = ack_wire := by rw [hseg_eq]
    have hflg' : (seg.flags &&& ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) |||
        arrive.ECE) ||| arrive.CWR) ||| arrive.ACK)) = arrive.ACK := by rw [hsegf]; exact hflg
    have hsynh := (TcpLayerTopDataGeneralPredictedSpec.pred_has _ hflg').1
    have hquiet : ((row.timers.wake <= now1) && (row.timers.wake < seq.FAR)) = false := by
      simpa using hnot_due
    have hfind_d : Tcp.find_for mem s1 net d.fields.source_port d.fields.destination_port = ok (some at_) := by
      rw [hsp, hdp]; exact hfind
    obtain ⟨rep, X, hX, hpost⟩ := TcpLayerTopDataTakeFastHost.take_general_open_run mem laws s1 net bytes sy
      now1 d seg at_ row arr sg hs1clk hdec hsg hsynh hfind_d hslotr hst hquiet hrw.tw_far hsack0 htg
    have hpaws1 : arrive.Conn.paws_rejects_fields mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        { row with now := if now1 > row.now then now1 else row.now } seg.flags seg.stamps = ok false := by
      rw [hsegf, hsegs]
      apply TcpLayerTopDataTakeFastRow.paws_mono
      · by_cases h : now1 > row.now
        · simp only [h, ↓reduceIte]; exact Nat.le_of_lt h
        · simp only [h, ↓reduceIte]; exact Nat.le_refl _
      · exact hpaws_r
    obtain ⟨hrep, hXrep, htail⟩ := TcpLayerTopDataTakeFastRow.fast_ack_tail mem s1 back at_ row
      { row with now := if now1 > row.now then now1 else row.now } X rep .Established .Off row.agreed .None
      now1 (UScalar.cast .U16 (w3 &&& 65535#u32)) stamps seg bytes ack
      hst.symm hidl.symm rfl hfin.symm rfl hsegw hsegs hst hfin hidl hka
      (by rw [hsegq, hseq_eq]; exact hwire) hflg' hearly hsw (by rw [hsegw]; exact hwin)
      (by rw [hsegs]; exact hts_r) hpaws1 (by rw [hsegt]; exact htp)
      (by rw [hsegk]; exact hlift_ack) hack_lt hack_le hrw.send_shift hrw.next_lim
      (bufLaw laws) (runsLaw laws) hrw.cold hrw.tx_wf hrw.table.bounds hrw.sacked hrw.iss_lo hrw.iss_una hrw.max_lim
      hrw.flight hrw.cong hrw.rtt_v hrw.rtt_b hX
    obtain ⟨s3, hs3⟩ := TcpLayerFlow.afterFast_ok laws.rows hcnt1 { s1 with rows := back (some X) } net
      (UScalar.cast UScalarTy.U16 i1) (UScalar.cast UScalarTy.U16 (w0 &&& 65535#u32)) at_ (Arrived.Row at_)
    have hT : T = ok (Arrived.Row at_, s3) := by
      rw [← htk]
      simp only [hlift, bind_ok, uncurry_apply_pair, Bool.and_true, Bool.true_and,
        Bool.false_eq_true] at htail
      refine TcpLayerTopDataTakeFastRow.bind_ok_of
        (some (Arrived.Row at_), { s1 with rows := back (some X) }) ?_ ?_
      · convert htail using 30
      · simp only [uncurry_apply_pair, hs3, bind_ok]
    obtain ⟨harr, rows2, hsg, hcnt2, hrow2, hother2⟩ := hpost hrep
    have obs := obs_accept mem laws s1 at_ row X back rows2 hmut hcnt2 hrow2 hother2
      (fun h => hq.reports_owed_sound (by rw [← hs1rep]; exact h) at_ row (hslot1 at_ row hslotr))
      (fun h => hq.advice_owed_sound (by rw [← hs1adv]; exact h) at_ row (hslot1 at_ row hslotr)) hXrep
    rw [← hsg] at obs
    refine ⟨s3, by rw [hT, harr], ?_⟩
    have same : ({ s1 with rows := back (some X) } : Tcp M Bf Rn Rw Ow).flows = sg.flows := by
      have e := congrArg Tcp.flows obs.1
      exact e
    convert obs using 1
    rw [TcpLayerFlow.afterFast_flows hs3, ← same]

theorem take_route {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hq : HostQueueInv mem laws s l)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (sy : Syns) (now : U64)
    (d : fictionet_proto_tcp.segment.Decoded)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok d)) :
    ∃ s0, TcpObsEq mem s0 (if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s) ∧
      ∀ arr sg, Tcp.take_general mem s0 net bytes sy false
          (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock) = ok (arr, sg) →
        ∃ sf, Tcp.take mem s net bytes sy now = ok (arr, sf) ∧
          TcpObsEq mem { sf with flows := sg.flows } sg :=
  let ⟨s0, o, f, _⟩ := take_route_both hRows hNB hq net bytes sy now d hdec
  ⟨s0, o, f⟩

/-- `GeneralTake` for a transport datagram whose octets `decode_received`
accepts: with CE `take_with_ce` runs `take_general`; without it, `take_route`. -/
theorem generalTake_of_decoded {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hq : HostQueueInv mem laws s l) (now : U64)
    (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool) (d : fictionet_proto_tcp.segment.Decoded)
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hdg : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hsy : syns_of dg = ok sy) (hce : ce_of net dg = ok ce)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok d)) :
    GeneralTake mem s (.Upward (.Transport proto dg)) now := by
  refine ⟨proto, dg, src, dst, net, bytes, sy, rfl, haddr, hnet, hdg, hsy, ?_⟩
  cases ce
  · exact Or.inr ⟨hce, take_route hRows hNB hq net bytes sy now d hdec⟩
  · exact Or.inl hce


/-- Decoded arrivals targeting a live row have the general route from the
host relation, including the folded-checksum path for non-CE datagrams. -/
theorem generalTake_of_targetsRow
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {b : Bl} {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (hRel : TcpTopRel mem laws config key s l h) (now : U64)
    (hTarget : TcpLayerTopAssembly.TargetsRow mem s b i row hasFin) :
    GeneralTake mem s b now := by
  obtain ⟨_, _, hRows, hNB, _⟩ := hRel.witness
  obtain ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, haddr, hnet, hdg,
    hdec, hsy, _, _, _, _⟩ := hTarget
  exact generalTake_of_decoded hRows hNB hRel.host_queue now proto dg src dst net bytes sy _
    decoded haddr hnet hdg hsy (TcpLayerTopCloseArriveCommon.ce_of_eq_dgCeBit haddr hnet) hdec

end TcpLayerTopDataTakeFast

#print axioms TcpLayerTopDataTakeFast.take_route
#print axioms TcpLayerTopDataTakeFast.generalTake_of_decoded
#print axioms TcpLayerTopDataTakeFast.generalTake_of_targetsRow
