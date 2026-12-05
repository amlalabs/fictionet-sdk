import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import TcpLayer.Lemmas.Data.Tick.AliveIdleDueSpec
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopDataUser
open TcpLayerTopDataArriveCore TcpLayerTopDataArriveText TcpLayerTopDataArriveAck
open TcpLayerTopDataTick TcpLayerTopAssembly

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataTake

/-- `omega` after reading the row-field abbreviations of `TcpLayerScoreboard`
(`c.recv` for `c.incarnation.recv`, ...) as the fields they name. -/
local macro "omega_c" : tactic =>
  `(tactic| ((try simp only [conn.Conn.state, conn.Conn.ack_owed, conn.Conn.idle, conn.Conn.resend, conn.Conn.keep_alive_owed, conn.Conn.ts_recent, conn.Conn.cold_mask, conn.Conn.has_rx_ack_window, conn.Conn.last_rx_ack_window, conn.Conn.last_ack_sent, conn.Conn.last_send, conn.Conn.ends, conn.Conn.tx_base_sum, conn.Conn.tx_max_len, conn.Conn.agreed, conn.Conn.timers, conn.Conn.send, conn.Conn.recv, conn.Conn.congestion, conn.Conn.rtt, conn.Conn.rtt_config, conn.Conn.opened, conn.Conn.isn, conn.Conn.probes_unanswered, conn.Conn.probe_answered, conn.Conn.last_heard, conn.Conn.keep_alive_from, conn.Conn.outstanding_since, conn.Conn.keep_alive_at, conn.Conn.user_timeout_at, conn.Conn.soft_error, conn.Conn.retrans, conn.Conn.karn, conn.Conn.challenge, conn.Conn.ecn, conn.Conn.send_cold, conn.Conn.recv_cold, conn.Conn.cc, conn.Conn.tw_at_far, conn.Conn.nagle, conn.Conn.user_timeout_ms, conn.Conn.keep_alive_ms, conn.Conn.tos, conn.Conn.hop_limit, conn.Conn.offer_timestamps, conn.Conn.ack_delay_ms] at *) <;> omega))

open TcpLayerArrive (ok_inj bind_ok_inv add_ok sub_ok cast_usize_u64)
open TcpLayerAcceptable (ok_of_spec sub0_spec lift_seq_spec acceptable_spec)
open TcpLayerSackInv (RunsInv SackBoardInv)

theorem decode_received_ok_bounds (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (decoded : fictionet_proto_tcp.segment.Decoded)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded)) :
    20 ≤ bytes.length ∧
    bytes.length ≤ 65535 ∧
    5 ≤ decoded.fields.data_offset.val ∧
    4 * decoded.fields.data_offset.val ≤ bytes.length ∧
    (∀ w0 i1, be32 bytes 0#usize = ok w0 → w0 >>> 16#i32 = ok i1 →
      UScalar.cast .U16 i1 = decoded.fields.source_port ∧
      UScalar.cast .U16 (w0 &&& 65535#u32) = decoded.fields.destination_port) := by
  unfold fictionet_proto_tcp.segment.decode_received at hdec
  have hfix : fictionet_proto_tcp.segment.FIXED_LEN.val = 20 := by
    unfold fictionet_proto_tcp.segment.FIXED_LEN; decide
  have hlenv : (Slice.len bytes).val = bytes.length := Slice.len_val _
  by_cases h1 : Slice.len bytes < fictionet_proto_tcp.segment.FIXED_LEN
  · simp only [h1, ↓reduceIte] at hdec; cases ok_inj hdec
  have h20 : 20 ≤ bytes.length := by
    have : ¬ (Slice.len bytes).val < fictionet_proto_tcp.segment.FIXED_LEN.val := h1; omega
  simp only [h1, ↓reduceIte] at hdec
  obtain ⟨ml, hml, hdec⟩ := bind_ok_inv hdec
  have hml_le : ml.val ≤ 65535 := by
    unfold fictionet_proto_tcp.segment.max_segment_len at hml
    cases net <;> (obtain rfl := ok_inj hml; decide)
  by_cases h2 : ml < Slice.len bytes
  · simp only [h2, ↓reduceIte] at hdec; cases ok_inj hdec
  have h65 : bytes.length ≤ 65535 := by
    have : ¬ ml.val < (Slice.len bytes).val := h2; omega
  simp only [h2, ↓reduceIte] at hdec
  obtain ⟨b12, hb12, hdec⟩ := bind_ok_inv hdec
  obtain ⟨do8, hdo8, hdec⟩ := bind_ok_inv hdec
  by_cases h3 : do8 < 5#u8
  · simp only [h3, ↓reduceIte] at hdec; cases ok_inj hdec
  have hdo5_raw : 5 ≤ do8.val := by
    have : ¬ do8.val < (5#u8).val := h3
    have h5 : (5#u8).val = 5 := rfl; omega
  simp only [h3, ↓reduceIte, lift, bind_ok] at hdec
  obtain ⟨hdr_len, hhdr_len, hdec⟩ := bind_ok_inv hdec
  by_cases h4 : Slice.len bytes < hdr_len
  · simp only [h4, ↓reduceIte] at hdec; cases ok_inj hdec
  simp only [h4, ↓reduceIte] at hdec
  obtain ⟨chk_ok, -, hdec⟩ := bind_ok_inv hdec
  cases chk_ok with
  | false => simp only [Bool.false_eq_true, ↓reduceIte] at hdec; cases ok_inj hdec
  | true =>
    simp only [↓reduceIte] at hdec
    obtain ⟨flds, hflds, hdec⟩ := bind_ok_inv hdec
    obtain ⟨_, _, hdec⟩ := bind_ok_inv hdec
    obtain ⟨opts, _, hdec⟩ := bind_ok_inv hdec
    have hdec_eq := core.result.Result.Ok.inj (ok_inj hdec)
    have hf_eq : decoded.fields = flds := by rw [← hdec_eq]
    obtain ⟨flds', hflds', hfok⟩ := ok_of_spec (TcpSegmentRfc.fields_spec bytes h20)
    rw [hflds] at hflds'
    obtain rfl := ok_inj hflds'
    have hblen : bytes.val.length = bytes.length := rfl
    have hdo_eq : flds.data_offset.val = do8.val := by
      have hb12' : b12 = bytes.val[12]! := by
        have h12 : (12#usize).val = 12 := rfl
        obtain ⟨b12', hb12', hb12v⟩ := ok_of_spec
          (Slice.index_usize_spec bytes 12#usize (by omega))
        rw [hb12] at hb12'; obtain rfl := ok_inj hb12'
        rw [hb12v, ← getElem!_pos _ (12#usize).val (by omega), h12]
      obtain ⟨do8', hdo8', hdo8v, -⟩ := ok_of_spec
        (UScalar.ShiftRight_IScalar_spec (x := b12) (y := 4#i32) (by decide) (by simp only [UScalarTy.numBits]; decide))
      rw [hdo8] at hdo8'; obtain rfl := ok_inj hdo8'
      have h4i : (4#i32).toNat = 4 := by decide
      rw [hfok.off, TcpSegmentRfc.byteAt_tb bytes.val 12 (by omega), hdo8v,
        Nat.shiftRight_eq_div_pow, h4i, hb12']
    have h4do : 4 * flds.data_offset.val ≤ bytes.length := by
      have hcast : (UScalar.cast .Usize do8).val = do8.val := by
        rw [UScalar.cast_val_eq]
        have hlt : do8.val < 256 := by have := do8.hBounds; simpa using this
        have hge := usize_max_ge; rw [Usize.max_def] at hge
        rcases System.Platform.numBits_eq with h | h <;>
          simp only [UScalarTy.numBits, Usize.numBits, h] at hge ⊢ <;>
          exact Nat.mod_eq_of_lt (by omega)
      have h4u : (4#usize).val = 4 := rfl
      have hdo8_lt : do8.val < 256 := by have := do8.hBounds; simpa using this
      obtain ⟨hl', hhl', hhlv⟩ := ok_of_spec
        (UScalar.mul_spec (x := 4#usize) (y := UScalar.cast .Usize do8)
          (by rw [usize_max_eq, h4u, hcast]; have := usize_max_ge; omega))
      rw [hhdr_len] at hhl'; obtain rfl := ok_inj hhl'
      rw [h4u, hcast] at hhlv
      have : ¬ (Slice.len bytes).val < hdr_len.val := h4
      rw [hdo_eq]; omega
    rw [hf_eq]
    refine ⟨h20, h65, by omega, h4do, fun w0 i1 hw0 hi1 => ?_⟩
    have hbe_eq : be32 bytes 0#usize = fictionet_proto_tcp.segment.be32 bytes 0#usize := rfl
    rw [hbe_eq] at hw0
    obtain ⟨w0', hw0', hw0v⟩ := ok_of_spec (TcpSegmentRfc.be32_spec bytes 0#usize (by
      have h0 : (0#usize).val = 0 := rfl; omega))
    rw [hw0] at hw0'; obtain rfl := ok_inj hw0'
    obtain ⟨i1', hi1', hi1v, -⟩ := ok_of_spec
      (UScalar.ShiftRight_IScalar_spec (x := w0) (y := 16#i32) (by decide) (by simp only [UScalarTy.numBits]; decide))
    rw [hi1] at hi1'; obtain rfl := ok_inj hi1'
    have h0v : (0#usize).val = 0 := rfl
    simp only [h0v, Nat.zero_add] at hw0v
    have hb0 : bytes.val[0]!.val < 256 := by have := bytes.val[0]!.hBounds; simpa using this
    have hb1 : bytes.val[1]!.val < 256 := by have := bytes.val[1]!.hBounds; simpa using this
    have hb2 : bytes.val[2]!.val < 256 := by have := bytes.val[2]!.hBounds; simpa using this
    have hb3 : bytes.val[3]!.val < 256 := by have := bytes.val[3]!.hBounds; simpa using this
    have hsp_nat : flds.source_port.val = bytes.val[0]!.val * 256 + bytes.val[1]!.val := by
      rw [hfok.src, TcpSegmentRfc.be16At_tb bytes.val 0 (by omega)]
    have hdp_nat : flds.destination_port.val = bytes.val[2]!.val * 256 + bytes.val[3]!.val := by
      rw [hfok.dst, TcpSegmentRfc.be16At_tb bytes.val 2 (by omega)]
    constructor
    · apply UScalar.eq_of_val_eq
      rw [UScalar.cast_val_eq, hi1v, Nat.shiftRight_eq_div_pow, hw0v, hsp_nat]
      have h16 : UScalarTy.U16.numBits = 16 := rfl
      have h16i : (16#i32).toNat = 16 := by decide
      rw [h16, h16i]; omega
    · apply UScalar.eq_of_val_eq
      rw [UScalar.cast_val_eq, UScalar.val_and, hw0v, hdp_nat]
      have h16 : UScalarTy.U16.numBits = 16 := rfl
      have h65535 : (65535#u32).val = 2 ^ 16 - 1 := rfl
      rw [h16, h65535, Nat.and_two_pow_sub_one_eq_mod]
      omega

theorem ends_of_spec (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) :
    ∃ e : conn.Ends, ends_of net sp dp = ok e ∧ e.local_port = dp ∧ e.remote_port = sp := by
  unfold ends_of
  cases net <;> exact ⟨_, rfl, rfl, rfl⟩

theorem conn_tx_tos_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (seqNo text : U64) (flags : U8) :
    ∃ tos : U8, conn.Conn.tx_tos bR bM eR eM c seqNo text flags = ok tos := by
  unfold conn.Conn.tx_tos
  cases c.incarnation.agreed.ecn with
  | Off => simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]; exact ⟨c.settings.tos &&& 252#u8, rfl⟩
  | On =>
    simp only [lift, bind_ok, ↓reduceIte]
    split <;> exact ⟨_, rfl⟩

variable {M Bf Rn Rw Ow : Type}

theorem tcp_owe_with_ts_spec
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (ends : conn.Ends) (reply : arrive.Reply)
    (tos : U8) (hop : Option U8) (ts_present : Bool) (ts_val ts_ecr : U32)
    (_hcap_pos : 0 < ((owedLaw laws).view s.owed).length)
    (hcap_ok : ((owedLaw laws).view s.owed).length ≤ Usize.max / 2)
    (hlen_le : s.owed_len.val ≤ ((owedLaw laws).view s.owed).length)
    (hstart_lt : s.owed_start.val < ((owedLaw laws).view s.owed).length) :
    ∃ s', Tcp.owe_with_ts mem s ends reply tos hop ts_present ts_val ts_ecr = ok s' ∧
      s' = { s with owed := s'.owed, owed_len := s'.owed_len } ∧
      ((owedLaw laws).view s'.owed).length = ((owedLaw laws).view s.owed).length ∧
      s'.owed_len.val ≤ ((owedLaw laws).view s'.owed).length ∧
      (reply = .None → s'.owed_len = s.owed_len ∧ (owedLaw laws).view s'.owed = (owedLaw laws).view s.owed) ∧
      (s.owed_len.val < ((owedLaw laws).view s.owed).length → reply ≠ .None →
        s'.owed_len.val = s.owed_len.val + 1) := by
  unfold Tcp.owe_with_ts
  obtain ⟨back, hmut, hback⟩ := (owedLaw laws).as_mut s.owed
  simp only [hmut, bind_ok, uncurry_apply_pair]
  set places := (owedLaw laws).view s.owed
  set size := Slice.len places
  have hszv : size.val = places.length := Slice.len_val _
  by_cases hfull : s.owed_len >= size
  · have hfv : places.length ≤ s.owed_len.val := by rw [← hszv]; exact hfull
    simp only [hfull, ↓reduceIte]
    have hv := hback places rfl
    exact ⟨_, rfl, rfl, by rw [hv], by rw [hv]; exact hlen_le, fun _ => ⟨rfl, hv⟩, fun hlt _ => by omega⟩
  · have hltv : s.owed_len.val < places.length := by
      have : ¬ size.val ≤ s.owed_len.val := hfull; omega
    simp only [hfull, ↓reduceIte]
    cases reply with
    | None =>
      have hv := hback places rfl
      exact ⟨_, rfl, rfl, by rw [hv], by rw [hv]; exact hlen_le, fun _ => ⟨rfl, hv⟩, fun _ hne => absurd rfl hne⟩
    | Reset seqNo =>
      obtain ⟨at_, hat_, hatv⟩ := ok_of_spec
        (UScalar.add_spec (x := s.owed_start) (y := s.owed_len) (by rw [usize_max_eq]; omega))
      have hat1 : ∃ at1 : Usize, (if at_ >= size then at_ - size else ok at_) = ok at1 ∧ at1.val < places.length := by
        by_cases hge : at_ >= size
        · have hgev : size.val ≤ at_.val := hge
          simp only [hge, ↓reduceIte]
          obtain ⟨a1, ha1, ha1v, -⟩ := ok_of_spec (UScalar.sub_spec (x := at_) (y := size) hgev)
          exact ⟨a1, ha1, by omega⟩
        · have : ¬ size.val ≤ at_.val := hge
          simp only [hge, ↓reduceIte]
          exact ⟨at_, rfl, by omega⟩
      obtain ⟨at1, hat1_eq, hat1_lt⟩ := hat1
      obtain ⟨pl1, hpl1, hpl1_eq⟩ := ok_of_spec
        (Slice.update_spec places at1
          { ends, seq := seqNo, ack := 0#u32, flags := arrive.RST, tos, hop_limit := hop,
            ts_present, ts_val, ts_ecr } hat1_lt)
      have hpl1_len : pl1.length = places.length := by
        rw [hpl1_eq]; show (places.set at1 _).val.length = places.val.length
        rw [Slice.set_val_eq, List.length_set]
      have h1s : (1#usize).val = 1 := rfl
      obtain ⟨len1, hlen1, hlen1v⟩ := ok_of_spec
        (UScalar.add_spec (x := s.owed_len) (y := 1#usize) (by rw [usize_max_eq]; omega))
      simp only [hat_, hat1_eq, hpl1, hlen1, bind_ok]
      have hv := hback pl1 hpl1_len
      exact ⟨_, rfl, rfl, by rw [hv]; exact hpl1_len, by dsimp only; rw [hv, hpl1_len]; omega,
        (fun h => nomatch h), fun _ _ => by dsimp only; omega⟩
    | ResetAck ackNo =>
      simp only [lift, bind_ok]
      obtain ⟨at_, hat_, hatv⟩ := ok_of_spec
        (UScalar.add_spec (x := s.owed_start) (y := s.owed_len) (by rw [usize_max_eq]; omega))
      have hat1 : ∃ at1 : Usize, (if at_ >= size then at_ - size else ok at_) = ok at1 ∧ at1.val < places.length := by
        by_cases hge : at_ >= size
        · have hgev : size.val ≤ at_.val := hge
          simp only [hge, ↓reduceIte]
          obtain ⟨a1, ha1, ha1v, -⟩ := ok_of_spec (UScalar.sub_spec (x := at_) (y := size) hgev)
          exact ⟨a1, ha1, by omega⟩
        · have : ¬ size.val ≤ at_.val := hge
          simp only [hge, ↓reduceIte]
          exact ⟨at_, rfl, by omega⟩
      obtain ⟨at1, hat1_eq, hat1_lt⟩ := hat1
      obtain ⟨pl1, hpl1, hpl1_eq⟩ := ok_of_spec
        (Slice.update_spec places at1
          { ends, seq := 0#u32, ack := ackNo, flags := arrive.RST ||| arrive.ACK, tos, hop_limit := hop,
            ts_present, ts_val, ts_ecr } hat1_lt)
      have hpl1_len : pl1.length = places.length := by
        rw [hpl1_eq]; show (places.set at1 _).val.length = places.val.length
        rw [Slice.set_val_eq, List.length_set]
      have h1s : (1#usize).val = 1 := rfl
      obtain ⟨len1, hlen1, hlen1v⟩ := ok_of_spec
        (UScalar.add_spec (x := s.owed_len) (y := 1#usize) (by rw [usize_max_eq]; omega))
      simp only [hat_, hat1_eq, hpl1, hlen1, bind_ok]
      have hv := hback pl1 hpl1_len
      exact ⟨_, rfl, rfl, by rw [hv]; exact hpl1_len, by dsimp only; rw [hv, hpl1_len]; omega,
        (fun h => nomatch h), fun _ _ => by dsimp only; omega⟩

theorem find_for_congr
    (mem : memory.Memory M Bf Rn Rw Ow)
    (s1 s2 : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network) (sp dp : U16)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s2.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows)
    (hrow : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows j)
    (r : Option Usize)
    (h1 : Tcp.find_for mem s1 net sp dp = ok r) :
    Tcp.find_for mem s2 net sp dp = ok r := by
  have hloop : ∀ (count listener at_ : Usize) (res : Option Usize),
      Tcp.find_for_loop mem s1.rows net sp dp count listener at_ = ok res →
      Tcp.find_for_loop mem s2.rows net sp dp count listener at_ = ok res := by
    intro count
    suffices ∀ (fuel : Nat) (listener at_ : Usize) (res : Option Usize),
        count.val - at_.val ≤ fuel →
        Tcp.find_for_loop mem s1.rows net sp dp count listener at_ = ok res →
        Tcp.find_for_loop mem s2.rows net sp dp count listener at_ = ok res by
      intro listener at_ res h; exact this (count.val - at_.val) listener at_ res (Nat.le_refl _) h
    intro fuel
    induction fuel with
    | zero =>
      intro listener at_ res hfuel h
      unfold Tcp.find_for_loop at h ⊢
      have hge : ¬ (at_ < count) := fun hlt => by have : at_.val < count.val := hlt; omega
      simp only [hge, ↓reduceIte] at h ⊢; exact h
    | succ fuel ih =>
      intro listener at_ res hfuel h
      unfold Tcp.find_for_loop at h ⊢
      by_cases hlt : at_ < count
      · have hltv : at_.val < count.val := hlt
        simp only [hlt, ↓reduceIte] at h ⊢
        rw [hrow at_]
        obtain ⟨o, ho, h⟩ := bind_ok_inv h
        rw [ho, bind_ok]
        cases o with
        | none =>
          dsimp only at h ⊢
          obtain ⟨at1, hat1, h⟩ := bind_ok_inv h
          rw [hat1, bind_ok]
          have hat1v := add_ok _ _ _ hat1
          exact ih listener at1 res (by have : (1#usize).val = 1 := rfl; omega) h
        | some row =>
          dsimp only at h ⊢
          obtain ⟨m, hm, h⟩ := bind_ok_inv h
          rw [hm, bind_ok]
          cases m with
          | Connection => exact h
          | Listener =>
            dsimp only at h ⊢
            obtain ⟨l1, hl1, h⟩ := bind_ok_inv h
            rw [hl1, bind_ok]
            obtain ⟨at1, hat1, h⟩ := bind_ok_inv h
            rw [hat1, bind_ok]
            have hat1v := add_ok _ _ _ hat1
            exact ih l1 at1 res (by have : (1#usize).val = 1 := rfl; omega) h
          | No =>
            dsimp only at h ⊢
            obtain ⟨at1, hat1, h⟩ := bind_ok_inv h
            rw [hat1, bind_ok]
            have hat1v := add_ok _ _ _ hat1
            exact ih listener at1 res (by have : (1#usize).val = 1 := rfl; omega) h
      · simp only [hlt, ↓reduceIte] at h ⊢; exact h
  unfold Tcp.find_for at h1 ⊢
  obtain ⟨count, hcount, h1⟩ := bind_ok_inv h1
  rw [hcnt, hcount, bind_ok]
  exact hloop count count 0#usize r h1

#print axioms decode_received_ok_bounds
#print axioms ends_of_spec
#print axioms conn_tx_tos_spec
#print axioms tcp_owe_with_ts_spec
#print axioms find_for_congr
end TcpLayerTopDataTake
