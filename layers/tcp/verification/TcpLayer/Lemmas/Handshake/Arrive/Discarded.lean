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
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.DiscardedHelpers.PredictedOptionsSpec
import TcpLayer.Lemmas.Handshake.DiscardedHelpers.TcpTopRelReplaceRecvBufFree
import TcpLayer.Lemmas.Handshake.Host.Specs.StepHostNonConnEvent
import TcpLayer.Lemmas.Handshake.RowSpecs.CallSetRefused
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Tcp.TakeWithCe
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Effect.Ring.Room
import TcpLayer.Effect.Seq.Wire
import TcpLayer.Effect.Tcp.Take
import TcpLayer.Effect.Conn.Room
import TcpLayer.Lemmas.Flow.TakeByFindFor
import TcpLayer.Lemmas.Calls.TakePredictedStateAckBadSum
import TcpLayer.Lemmas.Cookie.Tag

/-! # Phase 1 (`Handshake`) discarded arrivals (`segment.decode_received = ok (.Err decErr)`) -/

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
open TcpLayerTopHandshakeDiscardedHelpers

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveDiscarded

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerScoreboard (ok_inj bind_ok_inv)

/-! ## Complete `ArriveObl` for ALL `segment.decode = ok (.Err decErr)` arrivals -/

variable {M Bf Rn Rw Ow : Type}

/-- `Tcp.take` on a segment that does not decode: it drops the segment, and either keeps the
row table (`TcpRowsEquiv` with the clock-stepped state) or, on the established predicted path, has
copied the payload into one row's free receive space and kept its live bytes. -/
theorem take_decode_error_shape {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (now eff : U64) (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns)
    (decErr : fictionet_proto_tcp.segment.DecodeError)
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Err decErr))
    (hclk : Tcp.step_clock mem s now = ok (eff, { s with clock := eff })) :
    ∃ s_out : Tcp M Bf Rn Rw Ow,
      Tcp.take mem s net bytes syns now = ok (.Dropped, s_out) ∧
      (TcpRowsEquiv mem s_out { s with clock := eff } ∨
        ∃ (at_ : Usize) (row : conn.Conn Bf Rn) (r_buf : ring.Ring Bf)
          (back : Option (conn.Conn Bf Rn) → Rw),
          SlotSome mem s at_ row ∧
          row.early.len = 0#usize ∧
          ((bufLaw laws).view r_buf.storage).length = ((bufLaw laws).view row.recv_buffer.storage).length ∧
          r_buf.start = row.recv_buffer.start ∧
          r_buf.len = row.recv_buffer.len ∧
          (∀ k, k < row.recv_buffer.len.val →
            ((bufLaw laws).view r_buf.storage).val[(row.recv_buffer.start.val + k) %
              ((bufLaw laws).view row.recv_buffer.storage).length]? =
            ((bufLaw laws).view row.recv_buffer.storage).val[(row.recv_buffer.start.val + k) %
              ((bufLaw laws).view row.recv_buffer.storage).length]?) ∧
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back) ∧
          s_out = { s with clock := eff, rows := back (some { row with recv_buffer := r_buf }) }) := by
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have htg_drop : ∀ s0 : Tcp M Bf Rn Rw Ow, s0.clock = eff →
      Tcp.take_general mem s0 net bytes syns false eff = ok (.Dropped, s0) := fun s0 hcs0 =>
    TcpLayerTakeGeneral.of_run mem (.dropped (TcpLayerStepClock.step_clock_at_clock mem hcs0) hdec)
  have hspec_err : ∃ e, TcpProtoSpec.decode (TcpSegmentRfc.netOf net) (TcpSegmentRfc.tb bytes.val) = .error e := by
    obtain ⟨r, hr, hrf⟩ := TcpLayerCalls.decode_received_total_rfc net bytes
    rw [hdec] at hr; obtain rfl := ok_inj hr
    obtain ⟨e, he⟩ := hrf
    have hnet_eq : TcpSegmentRfc.netOf net = netOf net := by cases net <;> rfl
    have htb_eq : TcpSegmentRfc.tb bytes.val = tcpOcts bytes.val := rfl
    rw [hnet_eq, htb_eq]
    cases hd : TcpProtoSpec.decode (netOf net) (tcpOcts bytes.val) with
    | error e' => exact ⟨e', rfl⟩
    | ok seg =>
      exfalso
      unfold TcpProtoSpec.decode at hd
      by_cases h1 : (tcpOcts bytes.val).length < TcpProtoSpec.fixedHeaderLen
      · simp [h1] at hd
      by_cases h2 : TcpProtoSpec.maxSegmentLen (netOf net) < (tcpOcts bytes.val).length
      · simp [h1, h2] at hd
      by_cases h3 : (TcpProtoSpec.parseHeader (tcpOcts bytes.val)).dataOffset < 5
      · simp [h1, h2, h3] at hd
      by_cases h4 : (tcpOcts bytes.val).length < 4 * (TcpProtoSpec.parseHeader (tcpOcts bytes.val)).dataOffset
      · simp [h1, h2, h3, h4] at hd
      by_cases h5 : TcpProtoSpec.checksumOk (netOf net) (tcpOcts bytes.val) = true
      · cases hpo : TcpProtoSpec.parseOptions (TcpProtoSpec.optionArea (tcpOcts bytes.val)) with
        | error _ => simp [h1, h2, h3, h4, h5, hpo] at hd
        | ok _ =>
          have hhe : TcpProtoSpec.HasError (netOf net) (tcpOcts bytes.val) e := he
          cases e <;> simp only [TcpProtoSpec.HasError] at hhe
          · exact h1 hhe
          · exact h2 hhe
          · exact h3 hhe.2
          · exact h4 hhe.2
          · rw [h5] at hhe; cases hhe.2
          all_goals (rw [hpo] at hhe; cases hhe.2.2.2.2.2)
      · simp [h1, h2, h3, h4, h5] at hd
  obtain ⟨n_cnt, hcnt, -⟩ := hrows.count_ok
  have hlift : ∀ {α : Type} (x : α), lift x = ok x := fun _ => rfl
  have hbne_u16 : ∀ a b : U16, a ≠ b → (a != b) = true := fun a b h => by simp [bne_iff_ne, h]
  rw [TcpLayerFlow.take_by_find_for laws.rows ⟨n_cnt, hcnt⟩ net
      (TcpLayerFlow.oneConnection_of_rowsInv hrows net) bytes syns now,
    TcpLayerFlow.takeWith_of_clock _ hclk]
  unfold TcpLayerFlow.takeAfterClock
  -- A predicted path answer other than `Row` leaves the host `take_predicted` gave.
  have hafter := TcpLayerFlow.afterPredicted_of_not_row (self1 := { s with clock := eff }) laws.rows hcnt
    (taken := Arrived.Dropped) (fun _ => nofun)
  by_cases h20 : Slice.len bytes >= 20#usize
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h20)]
    have hge : 20 ≤ bytes.length := by
      have : 20 ≤ (Slice.len bytes).val := h20; rwa [Slice.len_val] at this
    obtain ⟨w0, hw0, hw0v, hw0m⟩ := be32_mod bytes 0#usize 0 rfl (by omega)
    obtain ⟨i1, hi1, hi1v, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec w0 16#i32 (by decide) (by decide))
    obtain ⟨seq_wire, hseqw, hsqv, hsqm⟩ := be32_mod bytes 4#usize 4 rfl (by omega)
    obtain ⟨ack_wire, hackw, hakv, hakm⟩ := be32_mod bytes 8#usize 8 rfl (by omega)
    obtain ⟨w3, hw3, hw3v, hw3m⟩ := be32_mod bytes 12#usize 12 rfl (by omega)
    obtain ⟨i3, hi3, hi3v, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec w3 28#i32 (by decide) (by decide))
    obtain ⟨i4, hi4, hi4v, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec w3 16#i32 (by decide) (by decide))
    obtain ⟨w4, hw4, hw4v, hw4m⟩ := be32_mod bytes 16#usize 16 rfl (by omega)
    simp only [Nat.reduceAdd] at hw0v hw0m hsqv hsqm hakv hakm hw3v hw3m hw4v hw4m
    have hi3_le : (UScalar.cast .Usize i3).val * 4 ≤ UScalar.max .Usize := by
      have hw3b : w3.val < 4294967296 := w3.bv.isLt
      have hi3_lt : i3.val < 16 := by
        have h28 : (28#i32 : I32).toNat = 28 := by decide
        rw [hi3v, Nat.shiftRight_eq_div_pow, h28, show (2 : Nat) ^ 28 = 268435456 by norm_num]
        omega
      have hcast : (UScalar.cast .Usize i3).val = i3.val := by
        rw [UScalar.cast_val_eq]
        have h32 : 16 < (2 : Nat) ^ 32 := by norm_num
        have h64 : 16 < (2 : Nat) ^ 64 := by norm_num
        rcases System.Platform.numBits_eq with e | e
        · simp only [UScalarTy.numBits, e]; exact Nat.mod_eq_of_lt (by omega)
        · simp only [UScalarTy.numBits, e]; exact Nat.mod_eq_of_lt (by omega)
      have hmax_ge : 64 ≤ UScalar.max .Usize := by
        simp only [UScalar.max, UScalar.cMax, UScalarTy.numBits]
        rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> norm_num
      omega
    obtain ⟨header_len, hhlen, hhlenv⟩ := ok_of_spec (UScalar.mul_spec (x := UScalar.cast .Usize i3) (y := 4#usize)
      (by simpa using hi3_le))
    rw [hw0, bind_ok, hi1, bind_ok, hlift, bind_ok, hlift, bind_ok, hlift, bind_ok,
      hseqw, bind_ok, hackw, bind_ok, hw3, bind_ok, hi3, bind_ok, hlift, bind_ok,
      hi4, bind_ok, hlift, bind_ok, hlift, bind_ok, hlift, bind_ok, hlift, bind_ok,
      hw4, bind_ok, hhlen, bind_ok,
      hlift, bind_ok, hlift, bind_ok, hlift, bind_ok, hlift, bind_ok, hlift, bind_ok, hlift, bind_ok, hlift, bind_ok]
    let sp := UScalar.cast .U16 i1
    let dp := UScalar.cast .U16 (w0 &&& 65535#u32)
    let flags := UScalar.cast .U8 (i4 &&& 255#u32)
    by_cases hfast : ((((UScalar.cast .Usize i3 = 5#usize) || (UScalar.cast .Usize i3 = 8#usize)) &&
        (header_len <= Slice.len bytes)) &&
        ((UScalar.cast .U8 (i4 &&& 255#u32) &&&
          ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) ||| arrive.ECE) ||| arrive.CWR) ||| arrive.ACK)) =
          arrive.ACK)) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hfast)]
      simp only [TcpLayerFlow.scanPredicted]
      obtain ⟨o, hfind, hsome, -⟩ := find_for_spec laws.rows s1 n_cnt hcnt net sp dp
      dsimp only [s1, sp, dp] at hfind
      rw [hfind, bind_ok]
      split
      · rw [htg_drop _ rfl]
        exact ⟨_, rfl, Or.inl (tcpRowsEquiv_refl mem s1)⟩
      · rename_i at_
        obtain ⟨row, hslot1, hmatch⟩ := hsome at_ rfl
        have hslot : SlotSome mem s at_ row := hslot1
        have hrow_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row) := by
          obtain ⟨_, _, _, hr⟩ := hslot; exact hr
        obtain ⟨o1, back, ho1, hmut1⟩ := laws.rows.1 s.rows at_
        have ho1_eq : o1 = some row := by rw [hrow_at] at ho1; exact (ok_inj ho1).symm
        have hmut1_row : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back) := by
          rwa [ho1_eq] at hmut1
        obtain ⟨hcnt_b, hrow_b⟩ := laws.rows.2.1 s.rows at_ row back hmut1_row row
        have heq_row : TcpRowsEquiv mem { s1 with rows := back (some row) } s1 :=
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcnt_b, (fun j => by
            rw [hrow_b j]; by_cases hja : j = at_
            · subst hja; simpa [s1] using hrow_at.symm
            · simp [hja, s1]), rfl, rfl, rfl, rfl, rfl⟩
        obtain ⟨w_rx, hwire⟩ : ∃ w, seq.wire row.recv.next = ok w := by
          exact ⟨_, TcpEffect.wire_eq _⟩
        obtain ⟨b_rch, hb_rch⟩ : ∃ b, seq.reached row.timers.wake eff = ok b := by
          exact TcpLayerTier1.reached_ok _ _
        have hmut1_s1 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut
            ({ s with clock := eff } : Tcp M Bf Rn Rw Ow).rows at_ =
            ok (o1, back) := hmut1
        rw [TcpEffect.Tcp.take_predicted_eq, hmut1_s1, bind_ok, uncurry_apply_pair]
        split
        · cases ho1_eq
        rename_i row'
        obtain rfl := (Option.some.inj ho1_eq).symm
        let win := UScalar.cast .U16 (w3 &&& 65535#u32)
        -- Helper to close all 10 non-Established branches without duplicating the predicted path `then` body
        have hbind_false_drop :
            ∀ (st_v : conn.State) (m_fin : Result (conn.Fin × Bool)) (m_idl : Result (conn.Idle × Bool))
              (A : conn.Fin → Bool → conn.Idle → Bool → Bool → Result (Option Arrived × Tcp M Bf Rn Rw Ow))
              (K : Option Arrived × Tcp M Bf Rn Rw Ow → Result (Arrived × Tcp M Bf Rn Rw Ow)),
              (∀ st, K (none, st) = Tcp.take_general mem st net bytes syns false eff) →
              row.state = st_v →
              (∃ b1, m_fin = ok (row.send.fin, b1)) →
              (∃ b2, m_idl = ok (row.idle, b2)) →
              Aeneas.Std.bind (do
                let (f, b1) ← m_fin
                let (i17, b2) ← m_idl
                let b3 ← seq.reached row.timers.wake eff
                if (((((false && b1) && b2) && (row.send.window > 0#u64)) && (win > 0#u16)) && decide (¬ b3 = true)) = true
                then A f b1 i17 b2 b3
                else
                  let t := back (some { row with incarnation.state := st_v, incarnation.idle := i17, incarnation.send := { row.send with fin := f } })
                  ok (none, { ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) with rows := t })) K =
              ok (.Dropped, { s1 with rows := back (some row) }) := by
          rintro st_v m_fin m_idl A K hK hst_e ⟨b1, hm_fin⟩ ⟨b2, hm_idl⟩
          rw [hm_fin, bind_ok, uncurry_apply_pair, hm_idl, bind_ok, uncurry_apply_pair, hb_rch, bind_ok,
            Bool.false_and, Bool.false_and, Bool.false_and, Bool.false_and, Bool.false_and,
            ite_eq_right_of_eq_false _ _ Bool.false_eq_true, ← hst_e]
          have hrow_id : ({ row with incarnation.state := row.state, incarnation.idle := row.idle, incarnation.send := { row.send with fin := row.send.fin } } : conn.Conn Bf Rn) = row := rfl
          rw [hrow_id]
          simp only [bind_ok]
          rw [hK]
          exact htg_drop _ rfl
        -- Helper to close any non-fast branch where `if false then ... else take_general` fires
        have hfalse_close : ∀ (st_v : conn.State) (fin_v : conn.Fin) (idl_v : conn.Idle),
            row.state = st_v → row.send.fin = fin_v → row.idle = idl_v →
            ∃ s_out,
              Tcp.take_general mem
                { ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) with rows := back (some { row with incarnation.state := st_v, incarnation.idle := idl_v, incarnation.send := { row.send with fin := fin_v } }) }
                net bytes syns false eff = ok (.Dropped, s_out) ∧
              (TcpRowsEquiv mem s_out s1 ∨
                ∃ (at_ : Usize) (row : conn.Conn Bf Rn) (r_buf : ring.Ring Bf)
                  (back : Option (conn.Conn Bf Rn) → Rw),
                  SlotSome mem s at_ row ∧
                  row.early.len = 0#usize ∧
                  ((bufLaw laws).view r_buf.storage).length = ((bufLaw laws).view row.recv_buffer.storage).length ∧
                  r_buf.start = row.recv_buffer.start ∧
                  r_buf.len = row.recv_buffer.len ∧
                  (∀ k, k < row.recv_buffer.len.val →
                    ((bufLaw laws).view r_buf.storage).val[(row.recv_buffer.start.val + k) %
                      ((bufLaw laws).view row.recv_buffer.storage).length]? =
                    ((bufLaw laws).view row.recv_buffer.storage).val[(row.recv_buffer.start.val + k) %
                      ((bufLaw laws).view row.recv_buffer.storage).length]?) ∧
                  mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back) ∧
                  s_out = { s1 with rows := back (some { row with recv_buffer := r_buf }) }) := by
          intro st_v fin_v idl_v hst_e hfin_e hidl_e
          rw [← hst_e, ← hfin_e, ← hidl_e]
          have hrow_id : ({ row with incarnation.state := row.state, incarnation.idle := row.idle, incarnation.send := { row.send with fin := row.send.fin } } : conn.Conn Bf Rn) = row := rfl
          rw [hrow_id, htg_drop _ rfl]
          exact ⟨_, rfl, Or.inl heq_row⟩
        -- SYN-RECEIVED, FIN-WAIT-1, CLOSE-WAIT, CLOSING and LAST-ACK go on to `take_predicted_state_ack`,
        -- which on octets that do not decode declines or drops, putting the row back
        have hfive_drop : (row.state = .SynReceived ∨ row.state = .FinWait1 ∨ row.state = .CloseWait ∨
              row.state = .Closing ∨ row.state = .LastAck) →
            ∀ (K : Option Arrived × Tcp M Bf Rn Rw Ow → Result (Arrived × Tcp M Bf Rn Rw Ow)),
              (∀ st, K (none, st) = Tcp.take_general mem st net bytes syns false eff) →
              (∀ st, K (some .Dropped, st) = ok (.Dropped, st)) →
              ∃ s_out, Aeneas.Std.bind (Tcp.take_predicted_state_ack mem
                  { ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) with rows := back (some row) } at_ bytes eff) K =
                ok (.Dropped, s_out) ∧
              (TcpRowsEquiv mem s_out s1 ∨
                ∃ (at_ : Usize) (row : conn.Conn Bf Rn) (r_buf : ring.Ring Bf)
                  (back : Option (conn.Conn Bf Rn) → Rw),
                  SlotSome mem s at_ row ∧
                  row.early.len = 0#usize ∧
                  ((bufLaw laws).view r_buf.storage).length = ((bufLaw laws).view row.recv_buffer.storage).length ∧
                  r_buf.start = row.recv_buffer.start ∧
                  r_buf.len = row.recv_buffer.len ∧
                  (∀ k, k < row.recv_buffer.len.val →
                    ((bufLaw laws).view r_buf.storage).val[(row.recv_buffer.start.val + k) %
                      ((bufLaw laws).view row.recv_buffer.storage).length]? =
                    ((bufLaw laws).view row.recv_buffer.storage).val[(row.recv_buffer.start.val + k) %
                      ((bufLaw laws).view row.recv_buffer.storage).length]?) ∧
                  mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back) ∧
                  s_out = { s1 with rows := back (some { row with recv_buffer := r_buf }) }) := by
          intro hfive K hKn hKd
          have hft : HasFourTuple row.state := by
            rcases hfive with e | e | e | e | e <;> simp [HasFourTuple, e]
          have hwf_ft := (hrows.slot_wf at_ row hslot).connected hft
          have huna_lt : row.incarnation.send.una.val < 2 ^ 62 := by
            show row.send.una.val < 2 ^ 62
            have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
            have hpow : (2 : Nat) ^ 62 = 4611686018427387904 := by norm_num
            have := hwf_ft.max_lt_limit
            have : row.send.una.val ≤ row.send.max.val := Nat.le_trans hwf_ft.una_le_next hwf_ft.next_le_max
            omega
          have hconn_m : MatchesPeerConn row net (UScalar.cast .U16 i1) (UScalar.cast .U16 (w0 &&& 65535#u32)) := by
            rcases hmatch with hc | ⟨hl, -⟩
            · exact hc
            · unfold MatchesPeerListen at hl
              exfalso
              rcases hfive with e | e | e | e | e <;> rw [e] at hl <;> cases hl.1
          obtain ⟨o2, back2, hrd2, hmut2⟩ := laws.rows.1 (back (some row)) at_
          rw [hrow_b at_] at hrd2
          simp only [↓reduceIte] at hrd2
          obtain rfl := (ok_inj hrd2).symm
          obtain ⟨hcnt2, hget2⟩ := laws.rows.2.1 (back (some row)) at_ row back2 hmut2 row
          have heq2 : TcpRowsEquiv mem { s1 with rows := back2 (some row) } s1 := by
            refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcnt2.trans hcnt_b, fun j => ?_, rfl, rfl, rfl, rfl, rfl⟩
            rw [hget2 j, hrow_b j]
            by_cases hja : j = at_
            · subst hja; simpa [s1] using hrow_at.symm
            · simp [hja, s1]
          obtain ⟨o, ho, htf⟩ := TcpLayerCalls.take_predicted_state_ack_bad_sum mem
            { ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) with rows := back (some row) } at_ bytes eff net row
            back2 w0 seq_wire ack_wire w3 w4 i1 i3 i4 header_len hge hseqw hackw hw3 hw4 hi3 hi4 hhlen hmut2
            hconn_m huna_lt hw0v hi1v hsqm hakm hw3v hw3m hw4m hi3v (by simpa using hhlenv) hspec_err
          refine ⟨{ s1 with rows := back2 (some row) }, ?_, Or.inl heq2⟩
          rw [htf, bind_ok]
          rcases ho with rfl | rfl
          · rw [hKn]; exact htg_drop _ rfl
          · exact hKd _
        -- Split on `row.state`: all 10 non-Established states immediately drop the `then` branch
        split
        case h_5 hest =>
          rw [bind_ok, uncurry_apply_pair, hwire, bind_ok]
          split
          case h_1 hfin_n =>
            rw [bind_ok, uncurry_apply_pair]
            split
            case h_1 hidle_off =>
              rw [bind_ok, uncurry_apply_pair, hb_rch, bind_ok]
              have hrow_eta :
                  ({ row with incarnation.state := .Established, incarnation.idle := .Off, incarnation.send := { row.send with fin := .None } } : conn.Conn Bf Rn) = row := by
                rw [← hest, ← hidle_off, ← hfin_n]
              have hrow_eta_ag :
                  ({ row with incarnation.state := .Established, incarnation.idle := .Off, incarnation.agreed := row.agreed, incarnation.send := { row.send with fin := .None } } : conn.Conn Bf Rn) = row := by
                rw [← hest, ← hidle_off, ← hfin_n]
              have hrow_eta_recv : ∀ r : ring.Ring Bf,
                  ({ row with incarnation.state := .Established, incarnation.idle := .Off, incarnation.agreed := row.agreed, incarnation.send := { row.send with fin := .None }, recv_buffer := r } : conn.Conn Bf Rn) =
                  { row with recv_buffer := r } := fun r => by
                rw [← hest, ← hidle_off, ← hfin_n]
              rw [hrow_eta, Bool.and_true, Bool.and_true, Bool.and_true]
              -- Check the predicted path row guard
              by_cases hrow_ok :
                  (((((((Slice.len bytes <= row.tx_max_len) && (seq_wire = w_rx)) &&
                    (row.early.len = 0#usize)) && (row.incarnation.last_keep_alive = seq.FAR)) &&
                    (row.send.window > 0#u64)) &&
                    (win > 0#u16)) && decide (¬ b_rch = true)) = true
              · rw [ite_eq_left_of_eq_true _ _ (eq_true hrow_ok)]
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow_ok
                obtain ⟨⟨⟨⟨⟨⟨hlen_le_max, hseq_eq⟩, hearly0⟩, -⟩, -⟩, -⟩, hb_rch_f⟩ := hrow_ok
                have hft : HasFourTuple row.state := by simp [HasFourTuple, hest]
                have hwf_row := hrows.slot_wf at_ row hslot
                have hwf_ft := hwf_row.connected hft
                have hwf_ft' := hwf_ft
                have htx_ok := hwf_ft'.tx_checksum_mtu
                have hconn_m : MatchesPeerConn row net sp dp := by
                  rcases hmatch with hc | ⟨hl, -⟩
                  · exact hc
                  · unfold MatchesPeerListen at hl
                    rw [show row.state = .Established from hest] at hl
                    cases hl.1
                obtain ⟨hpc_flip, hml_flip, pc, hpc, hpc_lt⟩ := pseudo_const_flip_net net row.ends.network hconn_m.2.2.2
                obtain ⟨⟨pc', hpc', htxsum'⟩, htxmax'⟩ := htx_ok
                rw [hpc_flip, hpc] at hpc'; obtain rfl := ok_inj hpc'
                rw [hml_flip] at htxmax'
                have htxsum : row.tx_base_sum.val = pc.val + dp.val + sp.val := by
                  rw [htxsum', hconn_m.2.1, hconn_m.2.2.1]
                have hlen_le_max' : bytes.length ≤ row.tx_max_len.val := by
                  have : (Slice.len bytes).val ≤ row.tx_max_len.val := hlen_le_max; rwa [Slice.len_val] at this
                have hml_val : row.tx_max_len.val = TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf net) := by
                  cases net <;> simp [fictionet_proto_tcp.segment.max_segment_len] at htxmax' <;>
                    rw [← htxmax'] <;> simp [TcpSegmentRfc.netOf, TcpProtoSpec.maxSegmentLen]
                have hmax : bytes.length ≤ TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf net) := by omega
                have hmx65 : bytes.length ≤ 65535 := by
                  have : TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf net) ≤ 65535 := by
                    cases net <;> simp [TcpSegmentRfc.netOf, TcpProtoSpec.maxSegmentLen]
                  omega
                simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hfast
                obtain ⟨⟨hdo_cases, hhl_le⟩, hfl_eq⟩ := hfast
                have hhl_le_len : header_len.val ≤ bytes.length := by
                  have : header_len.val ≤ (Slice.len bytes).val := hhl_le; rwa [Slice.len_val] at this
                have hhl_val : header_len.val = (UScalar.cast .Usize i3).val * 4 := by
                  simpa using hhlenv
                have hhl_cases : header_len.val = 20 ∨ header_len.val = 32 := by
                  rcases hdo_cases with h5 | h8
                  · left; rw [hhl_val, h5]; simp
                  · right; rw [hhl_val, h8]; simp
                obtain ⟨opt_ok, opt_sum, stamps, hopt_eq, hopt_lt, hopt_facts⟩ :=
                  predicted_options_spec mem bytes row i3 flags header_len hdo_cases hhl_val hhl_le_len
                dsimp only [flags] at hopt_eq
                have hbind_ex : ∀ {α : Type} {m : Result α} {a : α}
                    {f : α → Result (Option Arrived × Tcp M Bf Rn Rw Ow)}
                    {K : Option Arrived × Tcp M Bf Rn Rw Ow → Result (Arrived × Tcp M Bf Rn Rw Ow)}
                    {P : Tcp M Bf Rn Rw Ow → Prop},
                    m = ok a → (∃ x, Aeneas.Std.bind (f a) K = ok (.Dropped, x) ∧ P x) →
                    ∃ x, Aeneas.Std.bind (Aeneas.Std.bind m f) K = ok (.Dropped, x) ∧ P x :=
                  fun hm ⟨x, hf, hp⟩ => ⟨x, by rw [hm, bind_ok]; exact hf, hp⟩
                apply hbind_ex hopt_eq
                simp only [uncurry_apply_pair, hrow_eta_ag]
                cases opt_ok with
                | false =>
                  rw [ite_eq_right_of_eq_false _ _ Bool.false_eq_true]
                  simp only [bind_ok, uncurry_apply_pair]
                  rw [htg_drop _ rfl]
                  exact ⟨_, rfl, Or.inl heq_row⟩
                | true =>
                  rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
                  obtain ⟨i20, i22, i24, i26, i28, hdr_total, sum_hdr,
                    hi20, hi22, hi24, hi26, hi28, hhdr_tot, hsum_hdr, hhdr_holds⟩ :=
                    predicted_hdr_total_spec net bytes pc row.tx_base_sum w0 i1 seq_wire ack_wire w3 w4 opt_sum header_len
                      hge hmx65 hpc hpc_lt htxsum hw0v hi1v hsqm hakm hw3m hw4m hopt_lt (hopt_facts rfl).1 hhl_le_len hhl_cases
                  have hval_ne0 : ∀ (sum_all : fictionet_codec.checksum.Internet) (v : U16),
                      CodecMeaning.Holds sum_all (TcpSegmentRfc.pseudoBytes net bytes.length ++ bytes.val) →
                      fictionet_codec.checksum.Internet.value sum_all = ok v →
                      v ≠ 0#u16 :=
                    predicted_value_ne0 net bytes w3 i3 header_len hspec_err hge hmax hw3v hi3v hhl_val hhl_le_len
                      hhl_cases (hopt_facts rfl).2
                  obtain ⟨text, htext, htextv, -⟩ := ok_of_spec (UScalar.sub_spec (x := Slice.len bytes) (y := header_len)
                    (by rw [Slice.len_val]; exact hhl_le_len))
                  have htext_eq : text.val = bytes.length - header_len.val := by rw [htextv, Slice.len_val]
                  have hhdr_text_eval :
                      ∀ (f : U64 → Usize → Result (Option Arrived × Tcp M Bf Rn Rw Ow)),
                        (let i18 := Slice.len bytes
                         do
                         let i19 ← lift (UScalar.cast .U64 i18)
                         let i20 ← row.tx_base_sum + i19
                         let i21 ← lift (core.convert.num.FromU64U32.from seq_wire)
                         let i22 ← i20 + i21
                         let i23 ← lift (core.convert.num.FromU64U32.from ack_wire)
                         let i24 ← i22 + i23
                         let i25 ← lift (core.convert.num.FromU64U32.from w3)
                         let i26 ← i24 + i25
                         let i27 ← lift (core.convert.num.FromU64U32.from w4)
                         let i28 ← i26 + i27
                         let hdr_total ← i28 + opt_sum
                         let i29 := Slice.len bytes
                         let text ← i29 - header_len
                         f hdr_total text) = f hdr_total text := by
                    intro f
                    dsimp only [lift]
                    rw [bind_ok, hi20, bind_ok, bind_ok, hi22, bind_ok, bind_ok, hi24, bind_ok,
                      bind_ok, hi26, bind_ok, bind_ok, hi28, bind_ok, hhdr_tot, bind_ok, htext, bind_ok]
                  rw [hhdr_text_eval]
                  by_cases htext_pos : text > 0#usize
                  · rw [ite_eq_left_of_eq_true _ _ (eq_true htext_pos)]
                    have htext_gt0 : 0 < text.val := htext_pos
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
                      obtain ⟨d, hd, hdv, -⟩ := ok_of_spec (UScalar.sub_spec
                        (x := Slice.len ((bufLaw laws).view row.recv_buffer.storage)) (y := row.recv_buffer.len)
                        (by rw [Slice.len_val]; exact hwf_row.recv_ring.2.1))
                      rw [hd, bind_ok]
                      exact ⟨UScalar.cast .U64 d, rfl, by rw [TcpLayerArrive.cast_usize_u64, hdv, Slice.len_val]⟩
                    obtain ⟨i33, hi33, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec row.recv.next 61#i32 (by decide) (by decide))
                    rw [hlift, bind_ok, hw_una, bind_ok, hrwnd, bind_ok, hrm, bind_ok, hi33, bind_ok]
                    by_cases hdata_cond :
                        (((((ack_wire = w_una) && (row.send.una <= row.send.max)) &&
                          (UScalar.cast .U64 text <= rwnd)) && (UScalar.cast .U64 text <= rm)) && (i33 = 0#u64)) = true
                    · rw [ite_eq_left_of_eq_true _ _ (eq_true hdata_cond)]
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hdata_cond
                      have htext_le_rm : text.val ≤ ((bufLaw laws).view row.recv_buffer.storage).length - row.recv_buffer.len.val := by
                        have h1 : (UScalar.cast .U64 text).val ≤ rm.val := hdata_cond.1.2
                        rw [TcpLayerArrive.cast_usize_u64, hrmv] at h1; exact h1
                      obtain ⟨s2, hs2, hs2v, hs2l⟩ := ok_of_spec
                        (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec { start := header_len } bytes hhl_le_len)
                      dsimp only at hs2l
                      have hs2_len : s2.length = text.val := by
                        have hbl : bytes.length = bytes.val.length := rfl
                        have hsl : s2.length = s2.val.length := rfl
                        omega
                      obtain ⟨r_buf, sum1, hcopy, hsum1, hblen, hbst, hbrl, hblive⟩ :=
                        copy_into_free_spec (bufLaw laws) row.recv_buffer sum_hdr s2 hwf_row.recv_ring
                          (by rw [hs2_len]; exact htext_gt0) (by rw [hs2_len]; have := hwf_row.recv_ring.2.1; omega)
                      have hholds_all : CodecMeaning.Holds sum1 (TcpSegmentRfc.pseudoBytes net bytes.length ++ bytes.val) := by
                        have h1 := CodecMeaning.holds_foldl s2.val _ _ hhdr_holds
                        rw [← hsum1, List.append_assoc, hs2v, List.take_append_drop] at h1
                        exact h1
                      obtain ⟨v, hv, -⟩ := ok_of_spec (CodecMeaning.value_spec sum1)
                      have hv_ne : v ≠ 0#u16 := hval_ne0 sum1 v hholds_all hv
                      rw [hsum_hdr, bind_ok, Slice.index_SliceIndexRangeFromUsizeSliceInst, hs2, bind_ok,
                        hcopy, bind_ok, uncurry_apply_pair, hv, bind_ok,
                        hbne_u16 v 0#u16 hv_ne, ite_eq_left_of_eq_true _ _ (eq_true rfl), hrow_eta_recv]
                      simp only [bind_ok, uncurry_apply_pair, hafter]
                      exact ⟨{ s1 with rows := back (some { row with recv_buffer := r_buf }) }, rfl,
                        Or.inr ⟨at_, row, r_buf, back, hslot, hearly0, hblen, hbst, hbrl, hblive, hmut1_row, rfl⟩⟩
                    · rw [ite_eq_right_of_eq_false _ _ (eq_false hdata_cond)]; simp only [bind_ok, uncurry_apply_pair]; rw [htg_drop _ rfl]
                      exact ⟨_, rfl, Or.inl heq_row⟩
                  · rw [ite_eq_right_of_eq_false _ _ (eq_false htext_pos)]
                    have htext0 : text.val = 0 := by
                      change ¬ 0 < text.val at htext_pos; omega
                    have huna_lt : row.send.una.val < 2 ^ 62 := by
                      have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
                      have hpow : (2 : Nat) ^ 62 = 4611686018427387904 := by norm_num
                      have := hwf_ft.max_lt_limit
                      have : row.send.una.val ≤ row.send.max.val := Nat.le_trans hwf_ft.una_le_next hwf_ft.next_le_max
                      omega
                    obtain ⟨ack, hack, -⟩ := ok_of_spec (TcpLayerAcceptable.lift_seq_spec row.send.una ack_wire huna_lt)
                    rw [hack, bind_ok]
                    by_cases hack_cond : ((row.send.una < ack) && (ack <= row.send.max)) = true
                    · rw [ite_eq_left_of_eq_true _ _ (eq_true hack_cond)]
                      have htake_all : bytes.val.take header_len.val = bytes.val :=
                        List.take_of_length_le (by change bytes.length ≤ header_len.val; omega)
                      have hholds_all : CodecMeaning.Holds sum_hdr (TcpSegmentRfc.pseudoBytes net bytes.length ++ bytes.val) := by
                        rwa [htake_all] at hhdr_holds
                      obtain ⟨v, hv, -⟩ := ok_of_spec (CodecMeaning.value_spec sum_hdr)
                      have hv_ne : v ≠ 0#u16 := hval_ne0 sum_hdr v hholds_all hv
                      rw [hsum_hdr, bind_ok, hv, bind_ok,
                        hbne_u16 v 0#u16 hv_ne, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
                      simp only [bind_ok, uncurry_apply_pair, hafter]
                      exact ⟨_, rfl, Or.inl heq_row⟩
                    · rw [ite_eq_right_of_eq_false _ _ (eq_false hack_cond)]; simp only [bind_ok, uncurry_apply_pair]; rw [htg_drop _ rfl]
                      exact ⟨_, rfl, Or.inl heq_row⟩
              · rw [ite_eq_right_of_eq_false _ _ (eq_false hrow_ok)]
                simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]; rw [htg_drop _ rfl]
                exact ⟨_, rfl, Or.inl heq_row⟩
            case h_2 hidle_on =>
              rw [bind_ok, uncurry_apply_pair, hb_rch, bind_ok,
                Bool.and_false, Bool.false_and, Bool.false_and, Bool.false_and, Bool.false_and,
                ite_eq_right_of_eq_false _ _ Bool.false_eq_true]
              simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
              exact hfalse_close _ _ _ hest hfin_n hidle_on
          all_goals (
            rename_i hfin_ne
            rw [bind_ok, uncurry_apply_pair, Bool.and_false]
            split <;> (
              rename_i hidl_e
              rw [bind_ok, uncurry_apply_pair, hb_rch, bind_ok,
                Bool.false_and, Bool.false_and, Bool.false_and, Bool.false_and, Bool.false_and,
                ite_eq_right_of_eq_false _ _ Bool.false_eq_true]
              simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
              exact hfalse_close _ _ _ hest (by first | exact hfin_ne | rfl) hidl_e))
        all_goals (
          rename_i hst_ne
          rw [bind_ok, uncurry_apply_pair, hwire, bind_ok, Bool.and_false,
            Bool.false_and, Bool.false_and]
          first
          | (refine ⟨{ s1 with rows := back (some row) }, ?_, Or.inl heq_row⟩
             cases hfn : row.send.fin <;> cases hid : row.idle <;>
               (simp only [hfn, hid, bind_ok, uncurry_apply_pair, hb_rch, Bool.and_false, Bool.false_and,
                  Bool.false_eq_true, ↓reduceIte]
                rw [← hst_ne, ← hfn, ← hid]
                exact htg_drop _ rfl))
          | (cases hfn : row.send.fin <;> cases hid : row.idle <;>
               (simp only [hfn, hid, bind_ok, uncurry_apply_pair, hb_rch, Bool.and_false, Bool.false_and,
                  Bool.false_eq_true, ↓reduceIte, eq_self_iff_true]
                rw [← hst_ne, ← hfn, ← hid]
                exact hfive_drop (by rw [show row.state = _ from hst_ne]; simp) _ (fun _ => rfl)
                  (fun _ => by simp only [uncurry_apply_pair, hafter, bind_ok]))))
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hfast), htg_drop _ rfl]
      exact ⟨_, rfl, Or.inl (tcpRowsEquiv_refl mem s1)⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h20), htg_drop _ rfl]
    exact ⟨_, rfl, Or.inl (tcpRowsEquiv_refl mem s1)⟩

theorem arrive_transport_discarded {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn) (decErr : fictionet_proto_tcp.segment.DecodeError)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hhost_le : ∀ a ∈ toHostLog l, ∀ ta, a.time = some ta →
      ta ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Err decErr))
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
        some (netSwap (netOf net)))
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.drop (decodeErrorOf decErr)))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s')) :
    ArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨eff, hclk, heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  let t := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now
  let he : HostEv Msg := .discarded t (tcpToAddr srcA) (tcpToAddr dstA) segIn (decodeErrorOf decErr)
  have hrec := received_swap (netOf net) (tcpOcts bytes.val) (.drop (decodeErrorOf decErr)) hrec_raw
  obtain ⟨hRel1, hAt, hOT⟩ := step_host_non_conn_event
    (xs := .below (.Upward (.Transport proto dg)) :: answer .Done) now eff he hRel heff hhost_le
    (fun _ _ hc => by simp [he] at hc) rfl rfl
    (fun _ _ _ => ⟨hloc_eq, netSwap (netOf net), hnet_pair _ _, by rwa [hbytes_eq]⟩)
    (fun _ _ _ hc => by simp [he] at hc)
    (by simp [he, CallsEv.below, HostEv.below, hostBelowToCalls, tookBelow, answer, hbelow_eq])
    (by simp [he, CallsEv.above, HostEv.above, tookAbove, answer])
    (by simp [he, CallsEv.up, HostEv.up, ups, answer])
    (by simp [he, CallsEv.down, HostEv.down, downs, answer])
  -- Helper: finish when `Tcp.take`/`take_with_ce` returns `ok (.Dropped, s0)` with `TcpRowsEquiv mem s0 s1`
  have hfinish_equiv : ∀ s0,
      TcpRowsEquiv mem s0 s1 →
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (.Dropped, s0) →
      ArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := fun s0 heq htk =>
    ⟨.Done, s0, htake_arr .Dropped s0 htk, trivial,
      Or.inl ⟨[.host he], tcpTopRel_of_rowsEquiv heq hRel1, hAt, hOT,
        (fun h => by cases h), (fun _ h => by cases h)⟩⟩
  cases ce with
  | true =>
    have htk : Tcp.take_with_ce mem s net bytes syns true now = ok (.Dropped, s1) := by
      rw [TcpLayerTakeWithCe.take_with_ce_eq]
      simp only [↓reduceIte]
      exact TcpLayerTakeGeneral.of_run mem (.dropped hclk hdec)
    exact hfinish_equiv s1 (tcpRowsEquiv_refl mem s1) (by simpa using htk)
  | false =>
    obtain ⟨cs, -, hrows, -, -⟩ := hRel.witness
    obtain ⟨s_out, htk, heq | ⟨at_, row, r_buf, back, hrow_at, hearly0, hblen, hbst, hbrl, hblive, hmut1, hs_out⟩⟩ :=
      take_decode_error_shape now eff net bytes syns decErr hrows hdec hclk
    · exact hfinish_equiv s_out heq (by simpa using htk)
    · subst hs_out
      let row_new : conn.Conn Bf Rn := { row with recv_buffer := r_buf }
      obtain ⟨hcnt_new, hrow_new⟩ := laws.rows.2.1 s.rows at_ row back hmut1 row_new
      have hRel_new := tcpTopRel_replace_recv_buf_free
        (s_a := { s1 with rows := back (some row_new) }) (s_b := s1)
        at_ row r_buf hearly0 hblen hbst hbrl hblive
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hcnt_new
        (fun j hne => by dsimp only; rw [hrow_new j]; simp [hne]; rfl)
        (by dsimp only; rw [hrow_new at_]; simp [row_new])
        (by obtain ⟨_, _, _, hr⟩ := hrow_at; exact hr) hRel1
      exact ⟨.Done, { s1 with rows := back (some row_new) },
        htake_arr .Dropped { s1 with rows := back (some row_new) } (by simpa using htk), trivial,
        Or.inl ⟨[.host he], hRel_new, hAt, hOT, (fun h => by cases h), (fun _ h => by cases h)⟩⟩

end TcpLayerTopHandshakeArriveDiscarded
