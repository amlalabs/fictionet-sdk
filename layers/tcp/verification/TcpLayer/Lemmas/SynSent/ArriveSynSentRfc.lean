import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import FictionetInterfaceDatagrams.Groups.DatagramSharedASliceU8_addresses
import LayerRfc
import AddressOctets
import RfcFormTcpHost
import RfcFormTcpHost.Facts4
import Pool
import TcpProtoSpec.SackRecovery
import RttProofs
import Sockets.Spec.Core
import TcpLayer.Effect.Arrive.ArriveSynSent
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Dispatch.AcceptSynZero
import TcpLayer.Lemmas.SynSent.ArriveTextSynAck
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

namespace TcpLayerSynSent

open TcpLayerArrive (ok_inj has_rst has_syn has_ack)
open TcpLayerAcceptable (ok_of_spec lift_seq_spec lifted)

private theorem flag_eq_of_and_ne {flags bit : U8} (h : (flags &&& bit) ≠ 0#u8) :
    ((flags &&& bit) != 0#u8) = true := bne_iff_ne.mpr h

private theorem flag_eq_of_and_zero {flags bit : U8} (h : (flags &&& bit) = 0#u8) :
    ((flags &&& bit) != 0#u8) = false := by simp [h]

private theorem ack_flag_true {sg : arrive.Seg} {x : TcpProtoSpec.Rx}
    (hf : x.seg.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val)
    (h : (sg.flags &&& arrive.ACK) ≠ 0#u8) : x.seg.header.flags.ack = true := by
  rw [hf]
  exact ok_inj ((has_ack sg.flags).symm.trans (by rw [TcpLayerHas.has_eq, flag_eq_of_and_ne h]))

private theorem ack_flag_false {sg : arrive.Seg} {x : TcpProtoSpec.Rx}
    (hf : x.seg.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val)
    (h : (sg.flags &&& arrive.ACK) = 0#u8) : x.seg.header.flags.ack = false := by
  rw [hf]
  exact ok_inj ((has_ack sg.flags).symm.trans (by rw [TcpLayerHas.has_eq, flag_eq_of_and_zero h]))

private theorem rst_flag_true {sg : arrive.Seg} {x : TcpProtoSpec.Rx}
    (hf : x.seg.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val)
    (h : (sg.flags &&& arrive.RST) ≠ 0#u8) : x.seg.header.flags.rst = true := by
  rw [hf]
  exact ok_inj ((has_rst sg.flags).symm.trans (by rw [TcpLayerHas.has_eq, flag_eq_of_and_ne h]))

private theorem rst_flag_false {sg : arrive.Seg} {x : TcpProtoSpec.Rx}
    (hf : x.seg.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val)
    (h : (sg.flags &&& arrive.RST) = 0#u8) : x.seg.header.flags.rst = false := by
  rw [hf]
  exact ok_inj ((has_rst sg.flags).symm.trans (by rw [TcpLayerHas.has_eq, flag_eq_of_and_zero h]))

private theorem syn_flag_true {sg : arrive.Seg} {x : TcpProtoSpec.Rx}
    (hf : x.seg.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val)
    (h : (sg.flags &&& arrive.SYN) ≠ 0#u8) : x.seg.header.flags.syn = true := by
  rw [hf]
  exact ok_inj ((has_syn sg.flags).symm.trans (by rw [TcpLayerHas.has_eq, flag_eq_of_and_ne h]))

private theorem syn_flag_false {sg : arrive.Seg} {x : TcpProtoSpec.Rx}
    (hf : x.seg.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val)
    (h : (sg.flags &&& arrive.SYN) = 0#u8) : x.seg.header.flags.syn = false := by
  rw [hf]
  exact ok_inj ((has_syn sg.flags).symm.trans (by rw [TcpLayerHas.has_eq, flag_eq_of_and_zero h]))

private theorem spec_good_of_bounds {B E : Type} {c : conn.Conn B E} {sg : arrive.Seg} {ack : U64}
    (hiss_ge : 4294967296 ≤ c.incarnation.send.iss.val)
    (hiss_lt : c.incarnation.send.iss.val < 2 ^ 62)
    (huna : c.incarnation.send.una = c.incarnation.send.iss)
    (hmax : c.incarnation.send.max.val = c.incarnation.send.iss.val + 1)
    (hlift : seq.lift_seq c.incarnation.send.una sg.ack = ok ack)
    (hgt : c.incarnation.send.iss < ack) (hle : ack ≤ c.incarnation.send.max) :
    ¬ (TcpProtoSpec.le32 (UInt32.ofNat sg.ack.val) (UInt32.ofNat c.incarnation.send.iss.val) = true ∨
      TcpProtoSpec.lt32 (UInt32.ofNat (c.incarnation.send.iss.val + 1)) (UInt32.ofNat sg.ack.val) = true) := by
  obtain ⟨ack', hl', hv'⟩ := ok_of_spec (lift_seq_spec c.incarnation.send.una sg.ack (by rw [huna]; exact hiss_lt))
  obtain rfl := ok_inj (hlift.symm.trans hl')
  rw [huna] at hv'
  have hbad := bad_ack_iff c.incarnation.send.iss.val sg.ack.val hiss_ge (by have := sg.ack.hBounds; simpa using this)
  intro hs
  have hp := hbad.mpr hs
  have hgt' : c.incarnation.send.iss.val < ack.val := hgt
  have hle' : ack.val ≤ c.incarnation.send.max.val := hle
  omega

/-- RFC 9293 §3.10.7.3 (`ActionOk` in `SYN-SENT`, `demandedReply`) and RFC 7323 §2.2
(unscaled window on SYN / SYN,ACK): `arrive.Conn.arrive_syn_sent` executes the
exact action `TcpProtoSpec.ActionOk` requires in `Phase.synSent`, answers with the
required reset on unacceptable ACKs or unsent timestamp echoes, closes on acceptable
RST, and enters `ESTABLISHED` or `SYN-RECEIVED` with unscaled `send.window` on SYN. -/
theorem arrive_syn_sent_rfc {net : TcpProtoSpec.Network} {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E)
    (d : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg) (bytes : Slice U8) (shift : U8)
    (rep : arrive.Reply)
    (cfg : TcpProtoSpec.LocalConfig) (a : TcpProtoSpec.Agreed)
    (p : List TcpProtoSpec.Event) (x : TcpProtoSpec.Rx)
    (hphase : TcpProtoSpec.phase a p = .synSent)
    (hecho : TcpProtoSpec.rstEchoAccepted cfg a p x = true)
    (hst : c.incarnation.state = .SynSent)
    (hearly : c.early.len = 0#usize)
    (hfin0 : c.incarnation.recv.fin = false)
    (hiss_ge : 4294967296 ≤ c.incarnation.send.iss.val)
    (hiss_lt : c.incarnation.send.iss.val < 2 ^ 62)
    (huna : c.incarnation.send.una = c.incarnation.send.iss)
    (hmax : c.incarnation.send.max.val = c.incarnation.send.iss.val + 1)
    (hiss_w : (TcpProtoSpec.sndState a p).iss = some (UInt32.ofNat c.incarnation.send.iss.val))
    (hnxt_w : (TcpProtoSpec.sndState a p).nxt = UInt32.ofNat c.incarnation.send.max.val)
    (hseq : x.seg.header.seq = UInt32.ofNat sg.seq.val)
    (hack : x.seg.header.ack = UInt32.ofNat sg.ack.val)
    (hf : x.seg.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val)
    (htext : sg.text.val = x.seg.data.length)
    (hlt : sg.text.val < 4294967296)
    (len : Usize)
    (hoptions :
      d.options.mss.map (·.val) = x.seg.mssValues.head? ∧
      d.options.window_scale.map (·.val) = x.seg.wsValues.head? ∧
      d.options.timestamps.map (fun t => (UInt32.ofNat t.value.val, UInt32.ofNat t.echo.val)) =
        x.seg.tsValues.head? ∧
      (match d.options.sack_permitted with | .Yes => true | .No => false) = x.seg.hasSackPermitted ∧
      d.options.sack_len.val ≤ 4 ∧
      (d.options.sack.val.take d.options.sack_len.val).map (fun b =>
        { left := UInt32.ofNat b.left.val, right := UInt32.ofNat b.right.val }) =
        x.seg.sackValues.flatten)
    (hsg : arrive.seg_of d len = ok sg)
    (hmms : TcpProtoSpec.pathLimit (cfg.pathVersion net.version) p ≤
      c.incarnation.agreed.receive_mss.val + 20)
    (hpath : 12 < c.incarnation.send_cold.path_mss.val)
    (hours : conn.Conn.syn_timestamp_offer iR iM eR eM c = ok true → TcpProtoSpec.ourTsOffered p = true)
    (hechoUnsent : x.seg.header.flags.ack = true →
      arrive.Conn.echoes_unsent iR iM eR eM c sg.stamps =
        ok (cfg.checkSynSentTsEcho && TcpProtoSpec.synSentUnsentEcho cfg p x))
    (h : arrive.Conn.arrive_syn_sent iR iM eR eM c d.options.mss d.options.window_scale
      d.options.sack_permitted sg bytes shift = ok (rep, c')) :
    ∃ act : TcpProtoSpec.RxAction,
      TcpProtoSpec.ActionOk net cfg a p { x with d := { x.d with action := act } } ∧
      (act = .dropSilent → rep = .None ∧ c' = { c with owes := true }) ∧
      (act = .replyRst → arrive.reset_for sg = ok rep ∧
        (c' = { c with owes := true } ∨
          (c'.incarnation.state = .Closed ∧
            TcpProtoSpec.synSentNoRoomAbort net cfg a p { x with d := { x.d with action := .replyRst } }))) ∧
      (act = .reset → rep = .None ∧ c'.incarnation.state = .Closed) ∧
      (act = .process →
        rep = .None ∧
        c'.incarnation.ack_owed = true ∧
        c'.incarnation.send.window.val = sg.window.val ∧
        (x.seg.header.flags.ack = true →
          c'.incarnation.state = .Established ∨ (x.seg.header.flags.fin = true ∧ c'.incarnation.state = .CloseWait)) ∧
        (x.seg.header.flags.ack = false →
          c'.incarnation.state = .SynReceived ∧
          c'.incarnation.send.next = c.incarnation.send.iss ∧
          TcpProtoSpec.demandedReply a p { x with d := { x.d with action := act } } =
            some .synAck)) := by
  obtain ⟨mss, ws, ts, sackPermitted, sackLen, sack⟩ := hoptions
  have hrep : TcpSegmentRfc.Rep d.options x.seg.options := ⟨mss, ws, ts, sackPermitted, sackLen, sack⟩
  have hoursSpec : TcpLayerUser.connSynTimestampOffer c = true → TcpProtoSpec.ourTsOffered p = true :=
    fun offered => hours (by rw [TcpLayerUser.syn_timestamp_offer_readback, offered])
  have hechoUnsentSpec : x.seg.header.flags.ack = true →
      TcpEffect.echoesUnsent c sg.stamps =
        (cfg.checkSynSentTsEcho && TcpProtoSpec.synSentUnsentEcho cfg p x) :=
    fun hack_t =>
      Result.ok_injective
        ((TcpEffect.echoes_unsent_eq iR iM eR eM c sg.stamps).symm.trans (hechoUnsent hack_t))
  have hecho_eq : ∀ act, TcpProtoSpec.rstEchoAccepted cfg a p
      { x with d := { x.d with action := act } } = TcpProtoSpec.rstEchoAccepted cfg a p x := by
    intro act; rfl
  have hunsent_eq : ∀ act, TcpProtoSpec.synSentUnsentEcho cfg p
      { x with d := { x.d with action := act } } = TcpProtoSpec.synSentUnsentEcho cfg p x := by
    intro act; rfl
  have hnot_unsent : ∀ {b : Bool}, TcpEffect.SynSentAckStatus c sg.flags sg.ack sg.stamps b →
      ¬ (cfg.checkSynSentTsEcho = true ∧ x.seg.header.flags.ack = true ∧
          TcpProtoSpec.synSentUnsentEcho cfg p x = true) := by
    intro b hst_ack ⟨hchk, hack_t, huns⟩
    cases hst_ack with
    | no_ack hna => exact absurd (ack_flag_false hf hna) (by simp [hack_t])
    | ack _ _ _ _ echo_ok =>
      have hu := hechoUnsentSpec hack_t
      rw [hchk, huns] at hu
      rw [echo_ok] at hu
      cases hu
  have hnot_bad : ∀ {b : Bool}, TcpEffect.SynSentAckStatus c sg.flags sg.ack sg.stamps b →
      ¬ (x.seg.header.flags.ack = true ∧
          (TcpProtoSpec.le32 (UInt32.ofNat sg.ack.val) (UInt32.ofNat c.incarnation.send.iss.val) = true ∨
            TcpProtoSpec.lt32 (UInt32.ofNat (c.incarnation.send.iss.val + 1)) (UInt32.ofNat sg.ack.val) = true)) := by
    intro b hst_ack ⟨hack_t, hbad⟩
    cases hst_ack with
    | no_ack hna => exact absurd (ack_flag_false hf hna) (by simp [hack_t])
    | ack _ hlift hgt hle _ => exact spec_good_of_bounds hiss_ge hiss_lt huna hmax hlift hgt hle hbad
  have hrun := (TcpEffect.arrive_syn_sent_effect iR iM eR eM c d.options.mss
    d.options.window_scale d.options.sack_permitted sg bytes shift (rep, c')).mp h
  cases hrun with
  | @unacceptable_ack ack _ is_ack lift_ok out_of_range reset_for_ok =>
    have hackf := ack_flag_true hf is_ack
    obtain ⟨ack', hl', hv'⟩ := ok_of_spec (lift_seq_spec c.incarnation.send.una sg.ack (by rw [huna]; exact hiss_lt))
    obtain rfl := ok_inj (lift_ok.symm.trans hl')
    rw [huna] at hv'
    have hbad := bad_ack_iff c.incarnation.send.iss.val sg.ack.val hiss_ge (by have := sg.ack.hBounds; simpa using this)
    have hbad_p : lifted c.incarnation.send.iss.val sg.ack.val ≤ c.incarnation.send.iss.val ∨
        c.incarnation.send.iss.val + 1 < lifted c.incarnation.send.iss.val sg.ack.val := by
      rcases out_of_range with h1 | h2
      · left; rw [← hv']; exact h1
      · right; rw [← hv', ← hmax]; exact h2
    have hspec_bad := hbad.mp hbad_p
    obtain ⟨r', hr', hrf_rst, -, -⟩ := TcpLayerDispatch.reset_for_spec sg x.seg hseq hf htext hlt
    rw [reset_for_ok] at hr'
    obtain rfl := ok_inj hr'
    cases hrst : x.seg.header.flags.rst with
    | true =>
      refine ⟨.dropSilent, ?_, fun _ => ⟨hrf_rst hrst, rfl⟩, by simp, by simp, by simp⟩
      unfold TcpProtoSpec.ActionOk
      rw [hecho_eq, hecho]
      simp only [TcpProtoSpec.Rx.seg, Bool.not_true, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte, hphase, hiss_w, hnxt_w, hmax, Option.getD_some, hack, hackf, hrst, true_and]
      rw [ite_eq_left hspec_bad]
      trivial
    | false =>
      refine ⟨.replyRst, ?_, by simp, fun _ => ⟨reset_for_ok, Or.inl rfl⟩, by simp, by simp⟩
      unfold TcpProtoSpec.ActionOk
      rw [hecho_eq, hecho]
      simp only [TcpProtoSpec.Rx.seg, Bool.not_true, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte, hphase, hiss_w, hnxt_w, hmax, Option.getD_some, hack, hackf, hrst, true_and]
      rw [ite_eq_left hspec_bad]
      trivial
  | @unsent_echo ack _ is_ack lift_ok gt_iss le_max unsent reset_for_ok =>
    have hackf := ack_flag_true hf is_ack
    have hspec_good := spec_good_of_bounds hiss_ge hiss_lt huna hmax lift_ok gt_iss le_max
    have hu := hechoUnsentSpec hackf
    rw [unsent] at hu
    obtain ⟨hchk, huns⟩ := Bool.and_eq_true_iff.mp hu.symm
    obtain ⟨r', hr', resetDrops, -, -⟩ := TcpLayerDispatch.reset_for_spec sg x.seg hseq hf htext hlt
    rw [reset_for_ok] at hr'
    obtain rfl := ok_inj hr'
    have actionOk (rst : Bool) (hrst : x.seg.header.flags.rst = rst) :
        TcpProtoSpec.ActionOk net cfg a p
          { x with d := { x.d with action := if rst then .dropSilent else .replyRst } } := by
      unfold TcpProtoSpec.ActionOk
      rw [hecho_eq, hecho, hunsent_eq]
      cases rst <;>
        simp only [TcpProtoSpec.Rx.seg, Bool.not_true, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte, hphase, hiss_w, hnxt_w, hmax, Option.getD_some, hack, hackf, hrst, hchk, huns,
          true_and] <;>
        rw [ite_eq_right hspec_good] <;> simp
    cases hrst : x.seg.header.flags.rst with
    | false =>
      exact ⟨.replyRst, actionOk false hrst, by simp, fun _ => ⟨reset_for_ok, Or.inl rfl⟩,
        by simp, by simp⟩
    | true =>
      exact ⟨.dropSilent, actionOk true hrst, fun _ => ⟨resetDrops hrst, rfl⟩, by simp, by simp,
        by simp⟩
  | @rst_reset _ ack_status is_rst reset_ok =>
    have hrst := rst_flag_true hf is_rst
    have hcl := reset_closes iR iM eR eM { c with owes := true } c' hst reset_ok
    have hackf : x.seg.header.flags.ack = true := by
      rcases TcpEffect.synSentAckStatus_cases ack_status with ⟨_, hf'⟩ | ⟨_, is_ack, _⟩
      · cases hf'
      · exact ack_flag_true hf is_ack
    have hnb := hnot_bad ack_status
    have hnu := hnot_unsent ack_status
    refine ⟨.reset, ?_, by simp, by simp, fun _ => ⟨rfl, hcl⟩, by simp⟩
    unfold TcpProtoSpec.ActionOk
    rw [hecho_eq, hecho, hunsent_eq]
    simp only [TcpProtoSpec.Rx.seg, Bool.not_true, Bool.and_false, Bool.false_eq_true,
      ↓reduceIte, hphase, hiss_w, hnxt_w, hmax, Option.getD_some, hack]
    rw [ite_eq_right hnb, ite_eq_right hnu]
    simp [hrst, hackf]
  | @rst_ignored ack_status is_rst =>
    have hrst := rst_flag_true hf is_rst
    have hackf : x.seg.header.flags.ack = false := by
      rcases TcpEffect.synSentAckStatus_cases ack_status with ⟨hna, _⟩ | ⟨ack, _, _, gt_iss, _, _, hdec⟩
      · exact ack_flag_false hf hna
      · exfalso
        have hgt_una : c.incarnation.send.una < ack := by rw [huna]; exact gt_iss
        rw [decide_eq_true hgt_una] at hdec
        cases hdec
    have hnb := hnot_bad ack_status
    have hnu := hnot_unsent ack_status
    refine ⟨.dropSilent, ?_, fun _ => ⟨rfl, rfl⟩, by simp, by simp, by simp⟩
    unfold TcpProtoSpec.ActionOk
    rw [hecho_eq, hecho, hunsent_eq]
    simp only [TcpProtoSpec.Rx.seg, Bool.not_true, Bool.and_false, Bool.false_eq_true,
      ↓reduceIte, hphase, hiss_w, hnxt_w, hmax, Option.getD_some, hack]
    rw [ite_eq_right hnb, ite_eq_right hnu]
    simp [hrst, hackf]
  | @no_syn _ ack_status no_rst no_syn =>
    have hrst := rst_flag_false hf no_rst
    have hsyn := syn_flag_false hf no_syn
    have hnb := hnot_bad ack_status
    have hnu := hnot_unsent ack_status
    refine ⟨.dropSilent, ?_, fun _ => ⟨rfl, rfl⟩, by simp, by simp, by simp⟩
    unfold TcpProtoSpec.ActionOk
    rw [hecho_eq, hecho, hunsent_eq]
    simp only [TcpProtoSpec.Rx.seg, Bool.not_true, Bool.and_false, Bool.false_eq_true,
      ↓reduceIte, hphase, hiss_w, hnxt_w, hmax, Option.getD_some, hack]
    rw [ite_eq_right hnb, ite_eq_right hnu]
    simp [hrst, hsyn]
  | @zero_mss_reset _ _ ack_status no_rst is_syn mss_ok reset_ok reset_for_ok =>
    have hrst := rst_flag_false hf no_rst
    have hsyn := syn_flag_true hf is_syn
    have hackf : x.seg.header.flags.ack = true := by
      rcases TcpEffect.synSentAckStatus_cases ack_status with ⟨_, hf'⟩ | ⟨_, is_ack, _⟩
      · cases hf'
      · exact ack_flag_true hf is_ack
    have hnb := hnot_bad ack_status
    have hnu := hnot_unsent ack_status
    have hcl := reset_closes iR iM eR eM { c with owes := true } c' hst reset_ok
    have hroom : TcpProtoSpec.noSendRoom (TcpProtoSpec.pathLimit (cfg.pathVersion net.version) p)
        (TcpProtoSpec.tsUsedWith (TcpProtoSpec.ourTsOffered p) x.seg) x.seg = true :=
      TcpLayerDispatch.noSendRoom_of_send_mss_zero iR iM eR eM { c with owes := true } d x.seg
        len sg _ _ hrep hsg (by rwa [← Library.option_is_some]) hmms hpath rfl hoursSpec
    have hact : TcpProtoSpec.ActionOk net cfg a p { x with d := { x.d with action := .replyRst } } := by
      unfold TcpProtoSpec.ActionOk
      rw [hecho_eq, hecho, hunsent_eq]
      simp only [TcpProtoSpec.Rx.seg, Bool.not_true, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte, hphase, hiss_w, hnxt_w, hmax, Option.getD_some, hack]
      rw [ite_eq_right hnb, ite_eq_right hnu]
      simp only [TcpProtoSpec.Rx.seg] at hroom
      simp [hrst, hsyn, hroom]
    refine ⟨.replyRst, hact, by simp, fun _ => ⟨reset_for_ok, Or.inr ⟨hcl, ?_⟩⟩, by simp, by simp⟩
    unfold TcpProtoSpec.synSentNoRoomAbort
    simp only [TcpProtoSpec.Rx.seg] at hroom ⊢
    refine ⟨hphase, hsyn, hackf, hrst, ?_, ?_, hroom, trivial⟩
    · rw [hiss_w, Option.getD_some, hack]
      cases hle : TcpProtoSpec.le32 (UInt32.ofNat sg.ack.val) (UInt32.ofNat c.incarnation.send.iss.val)
      · rfl
      · exact absurd ⟨hackf, Or.inl hle⟩ hnb
    · rw [hnxt_w, hmax, hack]
      cases hlt' : TcpProtoSpec.lt32 (UInt32.ofNat (c.incarnation.send.iss.val + 1)) (UInt32.ofNat sg.ack.val)
      · rfl
      · exact absurd ⟨hackf, Or.inr hlt'⟩ hnb
  | @zero_mss_keep _ ack_status no_rst is_syn mss_ok reset_for_ok =>
    have hrst := rst_flag_false hf no_rst
    have hsyn := syn_flag_true hf is_syn
    have hnb := hnot_bad ack_status
    have hnu := hnot_unsent ack_status
    have hroom : TcpProtoSpec.noSendRoom (TcpProtoSpec.pathLimit (cfg.pathVersion net.version) p)
        (TcpProtoSpec.tsUsedWith (TcpProtoSpec.ourTsOffered p) x.seg) x.seg = true :=
      TcpLayerDispatch.noSendRoom_of_send_mss_zero iR iM eR eM { c with owes := true } d x.seg
        len sg _ _ hrep hsg (by rwa [← Library.option_is_some]) hmms hpath rfl hoursSpec
    refine ⟨.replyRst, ?_, by simp, fun _ => ⟨reset_for_ok, Or.inl rfl⟩, by simp, by simp⟩
    unfold TcpProtoSpec.ActionOk
    rw [hecho_eq, hecho, hunsent_eq]
    simp only [TcpProtoSpec.Rx.seg, Bool.not_true, Bool.and_false, Bool.false_eq_true,
      ↓reduceIte, hphase, hiss_w, hnxt_w, hmax, Option.getD_some, hack]
    rw [ite_eq_right hnb, ite_eq_right hnu]
    simp only [TcpProtoSpec.Rx.seg] at hroom
    simp [hrst, hsyn, hroom]
  | @established _ self4 ack1 self5 waited _ ack_status no_rst is_syn _ _ handshake _ syn_acked_ok wait
      offer_window_ok _ _ _ =>
    obtain rfl := wait
    have hrst := rst_flag_false hf no_rst
    have hsyn := syn_flag_true hf is_syn
    have hackf : x.seg.header.flags.ack = true := by
      rcases TcpEffect.synSentAckStatus_cases ack_status with ⟨_, hf'⟩ | ⟨_, is_ack, _⟩
      · cases hf'
      · exact ack_flag_true hf is_ack
    have hnb := hnot_bad ack_status
    have hnu := hnot_unsent ack_status
    have p3 := syn_acked_preserves iR iM eR eM _ self5 sg syn_acked_ok
    have p4 := offer_window_preserves iR iM eR eM _ c' offer_window_ok
    have hwv4 : c'.incarnation.send.window.val = sg.window.val := by
      rw [p4.1]
      dsimp only
      rw [p3.1]
      simp only [TcpEffect.synSentSynAckedInput, core.convert.num.FromU64U16.from, UScalar.val,
        BitVec.toNat_setWidth, UScalarTy.numBits]
      exact Nat.mod_eq_of_lt (by have := sg.window.hBounds; simp at this; omega)
    refine ⟨.process, ?_, by simp, by simp, by simp, fun _ =>
      ⟨rfl, p4.2.2.1, hwv4, fun _ => Or.inl (p4.2.1.trans p3.2.1),
        fun hf' => absurd hf' (by simp [hackf])⟩⟩
    unfold TcpProtoSpec.ActionOk
    rw [hecho_eq, hecho, hunsent_eq]
    simp only [TcpProtoSpec.Rx.seg, Bool.not_true, Bool.and_false, Bool.false_eq_true,
      ↓reduceIte, hphase, hiss_w, hnxt_w, hmax, Option.getD_some, hack]
    rw [ite_eq_right hnb, ite_eq_right hnu]
    simp [hrst, hsyn]
  | @established_text _ self4 ack1 self5 waited self6 _ ack_status no_rst is_syn _ _ handshake _
      syn_acked_ok wait offer_window_ok _ arrive_text_ok =>
    obtain rfl := wait
    have hrst := rst_flag_false hf no_rst
    have hsyn := syn_flag_true hf is_syn
    have hackf : x.seg.header.flags.ack = true := by
      rcases TcpEffect.synSentAckStatus_cases ack_status with ⟨_, hf'⟩ | ⟨_, is_ack, _⟩
      · cases hf'
      · exact ack_flag_true hf is_ack
    have hnb := hnot_bad ack_status
    have hnu := hnot_unsent ack_status
    cases handshake with
    | @intro s0 irs nxt s1 hs0 hi1 hi2 hs1 hs2m =>
      have p0 := heard_preserves iR iM eR eM _ s0 _ hs0
      have p1 := agree_preserves_send iR iM eR eM _ s1 d.options.mss d.options.window_scale
        sg.stamps d.options.sack_permitted shift hs1
      have p2 := refresh_cold_mask_preserves iR iM eR eM _ self4 hs2m
      have p3 := syn_acked_preserves iR iM eR eM _ self5 sg syn_acked_ok
      have p4 := offer_window_preserves iR iM eR eM _ self6 offer_window_ok
      have hi2v : nxt.val = seq.CYCLE.val + sg.seq.val + 1 := by
        have ha1 := TcpLayerArrive.add_ok seq.CYCLE (core.convert.num.FromU64U32.from sg.seq) irs hi1
        have ha2 := TcpLayerArrive.add_ok irs 1#u64 nxt hi2
        have hsc : (core.convert.num.FromU64U32.from sg.seq).val = sg.seq.val := by
          simp only [core.convert.num.FromU64U32.from, UScalar.val, BitVec.toNat_setWidth, UScalarTy.numBits]
          exact Nat.mod_eq_of_lt (by have := sg.seq.hBounds; simp at this; omega)
        have h1v : (1#u64).val = 1 := rfl
        omega
      have hs4_next : self6.incarnation.recv.next.val = seq.CYCLE.val + sg.seq.val + 1 := by
        rw [p4.2.2.2.1]
        dsimp only
        rw [(Prod.mk.inj p3.2.2.2).1]
        dsimp only [TcpEffect.synSentSynAckedInput]
        rw [(Prod.mk.inj p2.2.2.2).1]
        dsimp only [TcpEffect.synSentEcnInput]
        show (TcpEffect.synSentAfterAgree s0 s1 true).incarnation.recv.next.val = _
        simp only [TcpEffect.synSentAfterAgree, not_true_eq_false, decide_false, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte]
        rw [(Prod.mk.inj p1.2).1]
        exact hi2v
      have hs4_early : self6.early.len = 0#usize := by
        rw [p4.2.2.2.2.1]
        dsimp only
        rw [(Prod.mk.inj p3.2.2.2).2]
        dsimp only [TcpEffect.synSentSynAckedInput]
        rw [(Prod.mk.inj p2.2.2.2).2]
        dsimp only [TcpEffect.synSentEcnInput]
        show (TcpEffect.synSentAfterAgree s0 s1 true).early.len = 0#usize
        simp only [TcpEffect.synSentAfterAgree, not_true_eq_false, decide_false, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte]
        rw [(Prod.mk.inj p1.2).2]
        dsimp only [TcpEffect.synSentAgreeInput]
        exact (congrArg (·.len) (Prod.mk.inj p0.2.2.2).2).trans hearly
      have hs4_fin : self6.incarnation.recv.fin = false := by
        rw [p4.2.2.2.2.2, (Prod.mk.inj p3.2.2.2).1]
        dsimp only [TcpEffect.synSentSynAckedInput]
        rw [(Prod.mk.inj p2.2.2.2).1]
        dsimp only [TcpEffect.synSentEcnInput]
        show (TcpEffect.synSentAfterAgree s0 s1 true).incarnation.recv.fin = false
        simp only [TcpEffect.synSentAfterAgree, not_true_eq_false, decide_false, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte]
        rw [(Prod.mk.inj p1.2).1]
        dsimp only [TcpEffect.synSentAgreeInput]
        exact (congrArg (·.fin) (Prod.mk.inj p0.2.2.2).1).trans hfin0
      have hwv4 : self6.incarnation.send.window.val = sg.window.val := by
        rw [p4.1]
        dsimp only
        rw [p3.1]
        simp only [TcpEffect.synSentSynAckedInput, core.convert.num.FromU64U16.from, UScalar.val,
          BitVec.toNat_setWidth, UScalarTy.numBits]
        exact Nat.mod_eq_of_lt (by have := sg.window.hBounds; simp at this; omega)
      obtain ⟨a1, a2, a3, -⟩ := arrive_text_syn_ack iR iM eR eM self6 c' sg bytes
        (p4.2.1.trans p3.2.1) p4.2.2.1 hs4_early hs4_fin hs4_next
        (by rw [← hf]; exact hsyn) hlt arrive_text_ok
      refine ⟨.process, ?_, by simp, by simp, by simp, fun _ =>
        ⟨rfl, a2, by rw [a1]; exact hwv4, fun _ => by rw [hf]; exact a3,
          fun hf' => absurd hf' (by simp [hackf])⟩⟩
      unfold TcpProtoSpec.ActionOk
      rw [hecho_eq, hecho, hunsent_eq]
      simp only [TcpProtoSpec.Rx.seg, Bool.not_true, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte, hphase, hiss_w, hnxt_w, hmax, Option.getD_some, hack]
      rw [ite_eq_right hnb, ite_eq_right hnu]
      simp [hrst, hsyn]
  | @syn_received _ self4 self5 wl2' ack_status no_rst is_syn _ _ handshake refresh2_ok _ =>
    have hrst := rst_flag_false hf no_rst
    have hsyn := syn_flag_true hf is_syn
    have hackf : x.seg.header.flags.ack = false := by
      rcases TcpEffect.synSentAckStatus_cases ack_status with ⟨hna, _⟩ | ⟨ack, _, _, gt_iss, _, _, hdec⟩
      · exact ack_flag_false hf hna
      · exfalso
        have hgt_una : c.incarnation.send.una < ack := by rw [huna]; exact gt_iss
        rw [decide_eq_true hgt_una] at hdec
        cases hdec
    have hnb := hnot_bad ack_status
    have hnu := hnot_unsent ack_status
    cases handshake with
    | @intro s0 irs nxt s1 hs0 _ _ hs1 hs2 =>
      have hsend0 := (heard_preserves iR iM eR eM _ s0 _ hs0).1
      have hsend1 := (agree_preserves_send iR iM eR eM _ s1 d.options.mss d.options.window_scale
        sg.stamps d.options.sack_permitted shift hs1).1
      have hsend1' : (TcpEffect.synSentAfterAgree s0 s1 false).incarnation.send = s1.incarnation.send := by
        unfold TcpEffect.synSentAfterAgree
        split <;> rfl
      have hsend2 := (refresh_cold_mask_preserves iR iM eR eM _ self4 hs2).1
      have ⟨hsend3, hst3, _, _⟩ := refresh_cold_mask_preserves iR iM eR eM _ self5 refresh2_ok
      have hwv : (TcpEffect.synSentSynReceivedOutput self5 wl2').incarnation.send.window.val = sg.window.val := by
        show self5.incarnation.send.window.val = sg.window.val
        rw [hsend3]
        simp only [TcpEffect.synSentSynReceivedInput, core.convert.num.FromU64U16.from, UScalar.val,
          BitVec.toNat_setWidth, UScalarTy.numBits]
        exact Nat.mod_eq_of_lt (by have := sg.window.hBounds; simp at this; omega)
      refine ⟨.process, ?_, by simp, by simp, by simp, fun _ =>
        ⟨rfl, rfl, hwv, fun hf' => absurd hf' (by simp [hackf]), fun _ =>
          ⟨hst3, by
            show self5.incarnation.send.iss = c.incarnation.send.iss
            rw [hsend3]
            dsimp only [TcpEffect.synSentSynReceivedInput]
            show self4.incarnation.send.iss = c.incarnation.send.iss
            rw [hsend2]
            dsimp only [TcpEffect.synSentEcnInput]
            show (TcpEffect.synSentAfterAgree s0 s1 false).incarnation.send.iss = c.incarnation.send.iss
            rw [hsend1', hsend1]
            dsimp only [TcpEffect.synSentAgreeInput]
            rw [hsend0],
           by simp [TcpProtoSpec.demandedReply, TcpProtoSpec.Rx.seg, hphase, hackf]⟩⟩⟩
      unfold TcpProtoSpec.ActionOk
      rw [hecho_eq, hecho, hunsent_eq]
      simp only [TcpProtoSpec.Rx.seg, Bool.not_true, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte, hphase, hiss_w, hnxt_w, hmax, Option.getD_some, hack]
      rw [ite_eq_right hnb, ite_eq_right hnu]
      simp [hrst, hsyn]

#print axioms arrive_syn_sent_rfc

end TcpLayerSynSent
