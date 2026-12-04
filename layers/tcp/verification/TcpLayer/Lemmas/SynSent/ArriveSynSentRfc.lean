import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import FictionetInterfaceDatagrams.Groups.DatagramSharedASliceU8_addresses
import LayerRfc
import AddressOctets
import RfcFormTcpHost
import Pool
import TcpProtoSpec.SackRecovery
import RttProofs
import Sockets.Spec.Core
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

open TcpLayerArrive (bind_ok_inv ok_inj has_rst has_syn has_ack)
open TcpLayerAcceptable (ok_of_spec lift_seq_spec lifted dist)

/-- RFC 9293 §3.10.7.3 (`ActionOk` in `SYN-SENT`, `demandedReply`) and RFC 7323 §2.2
(unscaled window on SYN / SYN,ACK): `arrive.Conn.arrive_syn_sent` executes the
exact action `TcpProtoSpec.ActionOk` requires in `Phase.synSent`, answers with the
required reset on unacceptable ACKs, closes on acceptable RST, and enters
`ESTABLISHED` or `SYN-RECEIVED` with unscaled `send.window` on SYN. -/
theorem arrive_syn_sent_rfc {B E : Type} (iR : core.convert.AsRef B (Slice U8))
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
    (hpath : 12 < c.incarnation.send_cold.path_mss.val)
    (hours : conn.Conn.syn_timestamp_offer iR iM eR eM c = ok true → TcpProtoSpec.ourTsOffered p = true)
    (h : arrive.Conn.arrive_syn_sent iR iM eR eM c d.options.mss d.options.window_scale
      d.options.sack_permitted sg bytes shift = ok (rep, c')) :
    ∃ act : TcpProtoSpec.RxAction,
      TcpProtoSpec.ActionOk cfg a p { x with d := { x.d with action := act } } ∧
      (act = .dropSilent → rep = .None ∧ c' = { c with owes := true }) ∧
      (act = .replyRst → arrive.reset_for sg = ok rep ∧
        (c' = { c with owes := true } ∨
          (c'.incarnation.state = .Closed ∧
            TcpProtoSpec.synSentNoRoomAbort a p { x with d := { x.d with action := .replyRst } }))) ∧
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
  have hecho_eq : ∀ act, TcpProtoSpec.rstEchoAccepted cfg a p
      { x with d := { x.d with action := act } } = TcpProtoSpec.rstEchoAccepted cfg a p x := by
    intro act
    unfold TcpProtoSpec.rstEchoAccepted
    rfl
  unfold arrive.Conn.arrive_syn_sent at h
  rw [has_ack, bind_ok, ← hf] at h
  cases hackf : x.seg.header.flags.ack with
  | true =>
    rw [hackf] at h
    simp only [↓reduceIte, bind_ok, uncurry_apply_pair] at h
    obtain ⟨ack, hack_lift, hlift_v⟩ := ok_of_spec (lift_seq_spec c.incarnation.send.una sg.ack (by rw [huna]; exact hiss_lt))
    rw [hack_lift, bind_ok] at h
    rw [huna] at hlift_v
    have hbad := bad_ack_iff c.incarnation.send.iss.val sg.ack.val hiss_ge (by have := sg.ack.hBounds; simpa using this)
    by_cases hbad_b : (ack <= c.incarnation.send.iss) || (ack > c.incarnation.send.max)
    · rw [hbad_b] at h
      simp only [↓reduceIte] at h
      obtain ⟨r, hr, h⟩ := bind_ok_inv h
      obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj h)
      subst e1 e2
      have hbad_p : lifted c.incarnation.send.iss.val sg.ack.val ≤ c.incarnation.send.iss.val ∨
          c.incarnation.send.iss.val + 1 < lifted c.incarnation.send.iss.val sg.ack.val := by
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad_b
        rcases hbad_b with h1 | h2
        · left; rw [← hlift_v]; exact h1
        · right; rw [← hlift_v, ← hmax]; exact h2
      have hspec_bad := hbad.mp hbad_p
      obtain ⟨r', hr', hrf_rst, hrf_ack, -⟩ := TcpLayerDispatch.reset_for_spec sg x.seg hseq hf htext hlt
      rw [hr] at hr'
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
        refine ⟨.replyRst, ?_, by simp, fun _ => ⟨hr, Or.inl rfl⟩, by simp, by simp⟩
        unfold TcpProtoSpec.ActionOk
        rw [hecho_eq, hecho]
        simp only [TcpProtoSpec.Rx.seg, Bool.not_true, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte, hphase, hiss_w, hnxt_w, hmax, Option.getD_some, hack, hackf, hrst, true_and]
        rw [ite_eq_left hspec_bad]
        trivial
    · have hbad_f : ((ack <= c.incarnation.send.iss) || (ack > c.incarnation.send.max)) = false := by
        cases hc : ((ack <= c.incarnation.send.iss) || (ack > c.incarnation.send.max)) with
        | false => rfl
        | true => exact absurd hc hbad_b
      rw [hbad_f] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hgood_p : ¬ (lifted c.incarnation.send.iss.val sg.ack.val ≤ c.incarnation.send.iss.val ∨
          c.incarnation.send.iss.val + 1 < lifted c.incarnation.send.iss.val sg.ack.val) := by
        intro hc
        apply hbad_b
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        rcases hc with h1 | h2
        · left; show ack.val ≤ c.incarnation.send.iss.val; omega
        · right; show c.incarnation.send.max.val < ack.val; omega
      have hspec_good : ¬ (TcpProtoSpec.le32 (UInt32.ofNat sg.ack.val) (UInt32.ofNat c.incarnation.send.iss.val) = true ∨
          TcpProtoSpec.lt32 (UInt32.ofNat (c.incarnation.send.iss.val + 1)) (UInt32.ofNat sg.ack.val) = true) :=
        fun hs => hgood_p (hbad.mpr hs)
      have hrange : ((c.incarnation.send.una < ack) && (ack <= c.incarnation.send.max)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        rw [huna]
        have h1 : ¬ (ack.val ≤ c.incarnation.send.iss.val) := fun h1 => hgood_p (Or.inl (by omega))
        have h2 : ¬ (c.incarnation.send.max.val < ack.val) := fun h2 => hgood_p (Or.inr (by omega))
        exact ⟨by show c.incarnation.send.iss.val < ack.val; omega, by show ack.val ≤ c.incarnation.send.max.val; omega⟩
      rw [has_rst, bind_ok, ← hf] at h
      cases hrst : x.seg.header.flags.rst with
      | true =>
        rw [hrst] at h
        simp only [↓reduceIte, hrange] at h
        obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
        obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj h)
        subst e1 e2
        have hcl := reset_closes iR iM eR eM { c with owes := true } s1 hst hs1
        refine ⟨.reset, ?_, by simp, by simp, fun _ => ⟨rfl, hcl⟩, by simp⟩
        unfold TcpProtoSpec.ActionOk
        rw [hecho_eq, hecho]
        simp only [TcpProtoSpec.Rx.seg, Bool.not_true, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte, hphase, hiss_w, hnxt_w, hmax, Option.getD_some, hack, hackf, hrst, true_and]
        rw [ite_eq_right hspec_good]
        simp
      | false =>
        rw [hrst] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        rw [has_syn, bind_ok, ← hf] at h
        cases hsyn : x.seg.header.flags.syn with
        | true =>
          rw [hsyn] at h
          simp only [↓reduceIte, lift, bind_ok] at h
          obtain ⟨room, hroom_eq, h⟩ := bind_ok_inv h
          by_cases hz : room = 0#u64
          · -- No room for data (RFC 9293 section 3.7.1): the SYN,ACK, whose ACK is
            -- acceptable, is answered with a reset and the connection reset.
            simp only [hz, ↓reduceIte, hrange] at h
            obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
            obtain ⟨r, hr, h⟩ := bind_ok_inv h
            obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj h)
            subst e1 e2
            have hcl := reset_closes iR iM eR eM { c with owes := true } s1 hst hs1
            have hroom : TcpProtoSpec.noSendRoom
                (TcpProtoSpec.tsUsedWith (TcpProtoSpec.ourTsOffered p) x.seg) x.seg = true := by
              rw [hz] at hroom_eq
              exact TcpLayerDispatch.noSendRoom_of_send_mss_zero iR iM eR eM { c with owes := true } d x.seg
                len sg _ _ hrep hsg hroom_eq hpath rfl hoursSpec
            have hact : TcpProtoSpec.ActionOk cfg a p { x with d := { x.d with action := .replyRst } } := by
              unfold TcpProtoSpec.ActionOk
              rw [hecho_eq, hecho]
              simp only [TcpProtoSpec.Rx.seg, Bool.not_true, Bool.and_false, Bool.false_eq_true,
                ↓reduceIte, hphase, hiss_w, hnxt_w, hmax, Option.getD_some, hack, hackf, hrst, hsyn,
                true_and]
              rw [ite_eq_right hspec_good]
              simp only [TcpProtoSpec.Rx.seg] at hroom
              simp [hroom]
            refine ⟨.replyRst, hact, by simp, fun _ => ⟨hr, Or.inr ⟨hcl, ?_⟩⟩, by simp, by simp⟩
            unfold TcpProtoSpec.synSentNoRoomAbort
            simp only [TcpProtoSpec.Rx.seg] at hroom ⊢
            refine ⟨hphase, hsyn, hackf, hrst, ?_, ?_, hroom, trivial⟩
            · rw [hiss_w, Option.getD_some, hack]
              cases hle : TcpProtoSpec.le32 (UInt32.ofNat sg.ack.val) (UInt32.ofNat c.incarnation.send.iss.val)
              · rfl
              · exact absurd (Or.inl hle) hspec_good
            · rw [hnxt_w, hmax, hack]
              cases hlt' : TcpProtoSpec.lt32 (UInt32.ofNat (c.incarnation.send.iss.val + 1)) (UInt32.ofNat sg.ack.val)
              · rfl
              · exact absurd (Or.inr hlt') hspec_good
          simp only [hz, ↓reduceIte] at h
          obtain ⟨s0, hs0, h⟩ := bind_ok_inv h
          obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
          obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
          obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
          simp only [uncurry_apply_pair] at h
          obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
          obtain ⟨s1', hs1', h⟩ := bind_ok_inv h
          rw [hrange] at hs1'
          simp at hs1'
          subst hs1'
          obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨s2, hs2m, h⟩ := bind_ok_inv h
          rw [hrange] at h
          simp only [↓reduceIte] at h
          obtain ⟨ack1, _, h⟩ := bind_ok_inv h
          obtain ⟨i5, _, h⟩ := bind_ok_inv h
          obtain ⟨s3, hs3, h⟩ := bind_ok_inv h
          obtain ⟨s4, hs4, h⟩ := bind_ok_inv h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          have p0 := heard_preserves iR iM eR eM _ s0 _ hs0
          have p1 := agree_preserves_send iR iM eR eM _ s1 d.options.mss d.options.window_scale
            sg.stamps d.options.sack_permitted shift hs1
          have p2 := refresh_cold_mask_preserves iR iM eR eM _ s2 hs2m
          have p3 := syn_acked_preserves iR iM eR eM _ s3 sg hs3
          have p4 := offer_window_preserves iR iM eR eM _ s4 hs4
          have hi2v : i2.val = seq.CYCLE.val + sg.seq.val + 1 := by
            have ha1 := TcpLayerArrive.add_ok seq.CYCLE (core.convert.num.FromU64U32.from sg.seq) i1 hi1
            have ha2 := TcpLayerArrive.add_ok i1 1#u64 i2 hi2
            have hsc : (core.convert.num.FromU64U32.from sg.seq).val = sg.seq.val := by
              simp only [core.convert.num.FromU64U32.from, UScalar.val, BitVec.toNat_setWidth, UScalarTy.numBits]
              exact Nat.mod_eq_of_lt (by have := sg.seq.hBounds; simp at this; omega)
            have h1v : (1#u64).val = 1 := rfl
            omega
          have hs4_next : s4.incarnation.recv.next.val = seq.CYCLE.val + sg.seq.val + 1 := by
            rw [p4.2.2.2.1, (Prod.mk.inj p3.2.2.2).1, (Prod.mk.inj p2.2.2.2).1,
              (Prod.mk.inj p1.2).1]
            exact hi2v
          have hs4_early : s4.early.len = 0#usize := by
            rw [p4.2.2.2.2.1, (Prod.mk.inj p3.2.2.2).2, (Prod.mk.inj p2.2.2.2).2,
              (Prod.mk.inj p1.2).2]
            dsimp only
            rwa [(Prod.mk.inj p0.2.2.2).2]
          have hs4_fin : s4.incarnation.recv.fin = false := by
            rw [p4.2.2.2.2.2, (Prod.mk.inj p3.2.2.2).1, (Prod.mk.inj p2.2.2.2).1,
              (Prod.mk.inj p1.2).1]
            dsimp only
            rwa [(Prod.mk.inj p0.2.2.2).1]
          have hwv4 : s4.incarnation.send.window.val = sg.window.val := by
            rw [p4.1, p3.1]
            simp only [core.convert.num.FromU64U16.from, UScalar.val, BitVec.toNat_setWidth,
              UScalarTy.numBits]
            exact Nat.mod_eq_of_lt (by have := sg.window.hBounds; simp at this; omega)
          have hfin_res : rep = .None ∧ c'.incarnation.ack_owed = true ∧ c'.incarnation.send.window.val = sg.window.val ∧
              (c'.incarnation.state = .Established ∨ (x.seg.header.flags.fin = true ∧ c'.incarnation.state = .CloseWait)) := by
            split at h
            · obtain ⟨s5, hs5, h⟩ := bind_ok_inv h
              obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj h)
              subst e1 e2
              obtain ⟨a1, a2, a3, -⟩ := arrive_text_syn_ack iR iM eR eM s4 s5 sg bytes
                (p4.2.1.trans p3.2.1) p4.2.2.1 hs4_early hs4_fin hs4_next
                (by rw [← hf]; exact hsyn) hlt hs5
              exact ⟨rfl, a2, by rw [a1]; exact hwv4, by rw [hf]; exact a3⟩
            · obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj h)
              subst e1 e2
              exact ⟨rfl, p4.2.2.1, hwv4, Or.inl (p4.2.1.trans p3.2.1)⟩
          refine ⟨.process, ?_, by simp, by simp, by simp, fun _ =>
            ⟨hfin_res.1, hfin_res.2.1, hfin_res.2.2.1, fun _ => hfin_res.2.2.2,
              fun hf' => absurd hf' (by simp [hackf])⟩⟩
          unfold TcpProtoSpec.ActionOk
          rw [hecho_eq, hecho]
          simp only [TcpProtoSpec.Rx.seg, Bool.not_true, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte, hphase, hiss_w, hnxt_w, hmax, Option.getD_some, hack, hackf, hrst, hsyn,
            true_and]
          rw [ite_eq_right hspec_good]
          simp
        | false =>
          rw [hsyn] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj h)
          subst e1 e2
          refine ⟨.dropSilent, ?_, fun _ => ⟨rfl, rfl⟩, by simp, by simp, by simp⟩
          unfold TcpProtoSpec.ActionOk
          rw [hecho_eq, hecho]
          simp only [TcpProtoSpec.Rx.seg, Bool.not_true, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte, hphase, hiss_w, hnxt_w, hmax, Option.getD_some, hack, hackf, hrst, hsyn,
            true_and]
          rw [ite_eq_right hspec_good]
          simp
  | false =>
    rw [hackf] at h
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair] at h
    rw [has_rst, bind_ok, ← hf] at h
    cases hrst : x.seg.header.flags.rst with
    | true =>
      rw [hrst] at h
      simp only [↓reduceIte] at h
      obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj h)
      subst e1 e2
      refine ⟨.dropSilent, ?_, fun _ => ⟨rfl, rfl⟩, by simp, by simp, by simp⟩
      unfold TcpProtoSpec.ActionOk
      rw [hecho_eq, hecho]
      simp [TcpProtoSpec.Rx.seg, hphase, hackf, hrst]
    | false =>
      rw [hrst] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [has_syn, bind_ok, ← hf] at h
      cases hsyn : x.seg.header.flags.syn with
      | true =>
        rw [hsyn] at h
        simp only [↓reduceIte, lift, bind_ok] at h
        obtain ⟨room, hroom_eq, h⟩ := bind_ok_inv h
        by_cases hz : room = 0#u64
        · -- No room for data (RFC 9293 section 3.7.1): the SYN without ACK is
          -- answered with a reset; the connection stays in SYN-SENT as it was.
          simp only [hz, ↓reduceIte] at h
          obtain ⟨r, hr, h⟩ := bind_ok_inv h
          obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj h)
          subst e1 e2
          have hroom : TcpProtoSpec.noSendRoom
              (TcpProtoSpec.tsUsedWith (TcpProtoSpec.ourTsOffered p) x.seg) x.seg = true := by
            rw [hz] at hroom_eq
            exact TcpLayerDispatch.noSendRoom_of_send_mss_zero iR iM eR eM { c with owes := true } d x.seg
              len sg _ _ hrep hsg hroom_eq hpath rfl hoursSpec
          refine ⟨.replyRst, ?_, by simp, fun _ => ⟨hr, Or.inl rfl⟩, by simp, by simp⟩
          unfold TcpProtoSpec.ActionOk
          rw [hecho_eq, hecho]
          simp only [TcpProtoSpec.Rx.seg] at hroom
          simp [TcpProtoSpec.Rx.seg, hphase, hackf, hrst, hsyn, hroom]
        simp only [hz, ↓reduceIte] at h
        obtain ⟨s0, hs0, h⟩ := bind_ok_inv h
        obtain ⟨i1, _, h⟩ := bind_ok_inv h
        obtain ⟨i2, _, h⟩ := bind_ok_inv h
        obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
        simp only [uncurry_apply_pair] at h
        obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
        obtain ⟨s1', hs1', h⟩ := bind_ok_inv h
        have hsend1' : s1'.incarnation.send = s1.incarnation.send := by
          split at hs1' <;> rw [← ok_inj hs1']
        obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨s2, hs2, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨s3, hs3, h⟩ := bind_ok_inv h
        obtain ⟨i4, _, h⟩ := bind_ok_inv h
        obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj h)
        subst e1 e2
        have hsend0 := (heard_preserves iR iM eR eM _ s0 _ hs0).1
        have hsend1 := (agree_preserves_send iR iM eR eM _ s1 d.options.mss d.options.window_scale
          sg.stamps d.options.sack_permitted shift hs1).1
        have hsend2 := (refresh_cold_mask_preserves iR iM eR eM _ s2 hs2).1
        have ⟨hsend3, hst3, _, _⟩ := refresh_cold_mask_preserves iR iM eR eM _ s3 hs3
        have hwv : s3.incarnation.send.window.val = sg.window.val := by
          rw [hsend3]
          simp only [core.convert.num.FromU64U16.from, UScalar.val, BitVec.toNat_setWidth,
            UScalarTy.numBits]
          exact Nat.mod_eq_of_lt (by have := sg.window.hBounds; simp at this; omega)
        refine ⟨.process, ?_, by simp, by simp, by simp, fun _ =>
          ⟨rfl, rfl, hwv, fun hf' => absurd hf' (by simp [hackf]), fun _ =>
            ⟨hst3, by show s3.incarnation.send.iss = c.incarnation.send.iss; rw [hsend3]; show s2.incarnation.send.iss = c.incarnation.send.iss; rw [hsend2]; show s1'.incarnation.send.iss = c.incarnation.send.iss; rw [hsend1', hsend1, hsend0],
             by simp [TcpProtoSpec.demandedReply, TcpProtoSpec.Rx.seg, hphase, hackf]⟩⟩⟩
        unfold TcpProtoSpec.ActionOk
        rw [hecho_eq, hecho]
        simp [TcpProtoSpec.Rx.seg, hphase, hackf, hrst, hsyn]
      | false =>
        rw [hsyn] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj h)
        subst e1 e2
        refine ⟨.dropSilent, ?_, fun _ => ⟨rfl, rfl⟩, by simp, by simp, by simp⟩
        unfold TcpProtoSpec.ActionOk
        rw [hecho_eq, hecho]
        simp [TcpProtoSpec.Rx.seg, hphase, hackf, hrst, hsyn]

#print axioms arrive_syn_sent_rfc

end TcpLayerSynSent
