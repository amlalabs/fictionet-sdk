import TcpLayerTopHandshakeSynSentProcessStep

/-! # SYN-SENT `<SYN,ACK>` with an acceptable ACK: the native steps to ESTABLISHED

RFC 9293 section 3.10.7.3, SYN-SENT, fourth check: a SYN whose ACK is
acceptable, without RST, sets RCV.NXT to SEG.SEQ+1 and IRS to SEG.SEQ,
advances SND.UNA to SEG.ACK, enters ESTABLISHED and owes
`<SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK>`; other text or controls are processed
from the sixth step on. `arrive.Conn.arrive_syn_sent` does this, when the
segment leaves a nonzero effective send MSS (section 3.7.1), in seven native
steps:

1. `alive.Conn.heard` on the row marked as owing a pull;
2. `arrive.Conn.agree` on the row with IRS, RCV.NXT, RCV.UP, the receive
   edge, the consumed point and Last.ACK.sent set from SEG.SEQ;
3. the ECN agreement (RFC 3168 section 6.1.1: an ECN-setup `<SYN,ACK>` has
   ECE set and CWR clear);
4. `conn.Conn.refresh_cold_mask`;
5. `arrive.Conn.syn_acked` on the row in ESTABLISHED with SND.UNA, SND.NXT,
   SND.WND (unscaled, RFC 7323 section 2.2), SND.WL1, SND.WL2 and the
   largest window set;
6. `arrive.Conn.offer_window` on the row owing an ACK;
7. `arrive.Conn.arrive_text` when the segment carries URG, text or FIN.

`arrive_syn_sent_synAck_steps` gives these steps from a run of
`arrive_syn_sent`, with the reply `Reply.None`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerArrive (bind_ok_inv ok_inj)

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynSentEstRow

open TcpLayerTopHandshakeSynSentTake (has_spec)

/-- The ECN agreement of a `<SYN,ACK>` whose ACK is acceptable: ECN is agreed
when the row offered it and the segment is an ECN-setup `<SYN,ACK>` (ECE set,
CWR clear, RFC 3168 section 6.1.1). -/
def synAckAgreed (a : conn.Agreed) (enabled : conn.Ecn) (flags : U8) : conn.Agreed :=
  if (match enabled with | .On => true | .Off => false) &&
      (((flags &&& arrive.ECE) != 0#u8) && !((flags &&& arrive.CWR) != 0#u8))
  then { a with ecn := conn.Ecn.On } else a

/-- The native steps of `arrive_syn_sent` for a `<SYN,ACK>` with an acceptable
ACK, no RST and a nonzero effective send MSS. -/
theorem arrive_syn_sent_synAck_steps {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (bytes : Slice U8) (shift : U8) (ack : U64)
    {rep : arrive.Reply} {after : conn.Conn B E}
    (ackSet : ((seg.flags &&& arrive.ACK) != 0#u8) = true)
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack)
    (good : ((ack <= c.send.iss) || (ack > c.send.max)) = false)
    (accepts : ((c.send.una < ack) && (ack <= c.send.max)) = true)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : ∀ v, arrive.Conn.send_mss_for bR bM eR eM { c with owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok v → v ≠ 0#u64)
    (h : arrive.Conn.arrive_syn_sent bR bM eR eM c mss ws sack_perm seg bytes shift =
      ok (rep, after)) :
    rep = .None ∧
    ∃ (heardRow agreedRow masked acked offered : conn.Conn B E) (irs nxt ack1 next : U64),
      alive.Conn.heard bR bM eR eM { c with owes := true } c.now = ok heardRow ∧
      irs.val = seq.CYCLE.val + seg.seq.val ∧ nxt.val = irs.val + 1 ∧
      arrive.Conn.agree bR bM eR eM
        { heardRow with
          incarnation :=
            { heardRow.incarnation with
              last_ack_sent := nxt,
              recv := { heardRow.incarnation.recv with
                next := nxt, edge := nxt, irs := irs, urgent := nxt },
              recv_cold := { heardRow.incarnation.recv_cold with consumed := nxt } } }
        mss ws seg.stamps sack_perm shift = ok agreedRow ∧
      conn.Conn.refresh_cold_mask bR bM eR eM
        { agreedRow with
          incarnation :=
            { agreedRow.incarnation with
              agreed := synAckAgreed agreedRow.incarnation.agreed
                agreedRow.incarnation.ecn.enabled seg.flags } } = ok masked ∧
      seq.lift_seq masked.incarnation.send.una seg.ack = ok ack1 ∧
      next = (if masked.incarnation.send.next < ack1 then ack1 else masked.incarnation.send.next) ∧
      arrive.Conn.syn_acked bR bM eR eM
        { masked with
          incarnation :=
            { masked.incarnation with
              state := conn.State.Established,
              has_rx_ack_window := true,
              last_rx_ack_window := seg.window,
              send := { masked.incarnation.send with
                una := ack1,
                next := next,
                window := core.convert.num.FromU64U16.from seg.window,
                wl1 := masked.incarnation.recv.irs,
                wl2 := ack1,
                max_window := core.convert.num.FromU64U16.from seg.window } } } seg = ok acked ∧
      arrive.Conn.offer_window bR bM eR eM
        { acked with incarnation := { acked.incarnation with ack_owed := true }, changed := true } =
        ok offered ∧
      (if (((seg.flags &&& arrive.URG) != 0#u8) || (seg.text > 0#usize)) ||
          ((seg.flags &&& arrive.FIN) != 0#u8)
        then arrive.Conn.arrive_text bR bM eR eM offered seg bytes = ok after
        else after = offered) := by
  unfold arrive.Conn.arrive_syn_sent at h
  simp only [has_spec, lift, bind_ok] at h
  simp only [ackSet, ↓reduceIte] at h
  rw [lifted, bind_ok] at h
  simp only [good, Bool.false_eq_true, ↓reduceIte] at h
  simp only [noRst, Bool.false_eq_true, ↓reduceIte] at h
  simp only [synSet, ↓reduceIte] at h
  obtain ⟨v, hv, h⟩ := bind_ok_inv h
  simp only [room v hv, ↓reduceIte] at h
  obtain ⟨heardRow, hheard, h⟩ := bind_ok_inv h
  obtain ⟨irs, hirs, h⟩ := bind_ok_inv h
  obtain ⟨nxt, hnxt, h⟩ := bind_ok_inv h
  obtain ⟨agreedRow, hagree, h⟩ := bind_ok_inv h
  obtain ⟨⟨e, en⟩, hpair, h⟩ := bind_ok_inv h
  have hen : e = agreedRow.incarnation.ecn.enabled ∧
      en = (match agreedRow.incarnation.ecn.enabled with | .On => true | .Off => false) := by
    cases hst : agreedRow.incarnation.ecn.enabled <;> rw [hst] at hpair <;>
      simp only [ok.injEq, Prod.mk.injEq] at hpair <;> exact ⟨hpair.1.symm, hpair.2.symm⟩
  obtain ⟨rfl, rfl⟩ := hen
  obtain ⟨agreed, hagreed, h⟩ := bind_ok_inv h
  have hagreed' : agreed = synAckAgreed agreedRow.incarnation.agreed
      agreedRow.incarnation.ecn.enabled seg.flags := by
    unfold synAckAgreed
    cases hen : agreedRow.incarnation.ecn.enabled <;>
      cases hb4 : ((seg.flags &&& arrive.ECE) != 0#u8) <;>
      cases hb5 : ((seg.flags &&& arrive.CWR) != 0#u8) <;>
      simp only [hen, hb4, hb5, accepts] at hagreed ⊢ <;>
      simp at hagreed ⊢ <;>
      exact hagreed.symm
  subst hagreed'
  obtain ⟨masked, hmasked, h⟩ := bind_ok_inv h
  simp only [accepts, ↓reduceIte] at h
  obtain ⟨ack1, hack1, h⟩ := bind_ok_inv h
  obtain ⟨next, hnext, h⟩ := bind_ok_inv h
  obtain ⟨acked, hacked, h⟩ := bind_ok_inv h
  obtain ⟨offered, hoffered, h⟩ := bind_ok_inv h
  have hirs_val : irs.val = seq.CYCLE.val + seg.seq.val := by
    rw [TcpLayerArrive.add_ok _ _ _ hirs, core.convert.num.FromU64U32.from_val_eq]
  have hnxt_val : nxt.val = irs.val + 1 := TcpLayerArrive.add_ok _ _ _ hnxt
  have hnext' : next = (if masked.incarnation.send.next < ack1 then ack1
      else masked.incarnation.send.next) := by
    split at hnext <;> rename_i hc <;> simp only [hc, ↓reduceIte] <;> exact (ok_inj hnext).symm
  have hmasked' := hmasked
  have hecn : ({ agreedRow.incarnation.ecn with enabled := agreedRow.incarnation.ecn.enabled } :
      conn.EcnState) = agreedRow.incarnation.ecn := rfl
  rw [hecn] at hmasked'
  split at h
  · rename_i htext
    obtain ⟨final, hfinal, h⟩ := bind_ok_inv h
    obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj h)
    subst e1 e2
    refine ⟨rfl, heardRow, agreedRow, masked, acked, offered, irs, nxt, ack1, next, hheard,
      hirs_val, hnxt_val, hagree, hmasked', hack1, hnext', hacked, hoffered, ?_⟩
    simp only [htext, ↓reduceIte]
    exact hfinal
  · rename_i htext
    obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj h)
    subst e1 e2
    refine ⟨rfl, heardRow, agreedRow, masked, acked, offered, irs, nxt, ack1, next, hheard,
      hirs_val, hnxt_val, hagree, hmasked', hack1, hnext', hacked, hoffered, ?_⟩
    split
    · rename_i hyes
      exact absurd hyes htext
    · rfl

#print axioms arrive_syn_sent_synAck_steps

end TcpLayerTopHandshakeSynSentEstRow
