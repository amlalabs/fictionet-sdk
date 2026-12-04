import TcpLayer.Lemmas.Handshake.SynSent.Process.Step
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
open Machines (callTime)
open TcpLayerArrive (bind_ok_inv ok_inj)
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopInv TcpLayerTopAssembly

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

theorem ite_ecn_fields (p : Prop) [Decidable p] (a : conn.Agreed) :
    (if p then { a with ecn := conn.Ecn.On } else a).send_mss = a.send_mss ∧
    (if p then { a with ecn := conn.Ecn.On } else a).send_shift = a.send_shift ∧
    (if p then { a with ecn := conn.Ecn.On } else a).receive_shift = a.receive_shift := by
  split <;> exact ⟨rfl, rfl, rfl⟩

theorem synAckAgreed_receive_shift (a : conn.Agreed) (e : conn.Ecn) (f : U8) :
    (synAckAgreed a e f).receive_shift = a.receive_shift := by
  unfold synAckAgreed
  exact (ite_ecn_fields _ _).2.2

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
  obtain ⟨recovery, nativeRecovery, h⟩ := bind_ok_inv h
  have readback : recovery = (heardRow.incarnation.congestion.recovery,
      decide (heardRow.incarnation.congestion.recovery = congestion.Recovery.Timeout)) := by
    cases hRecovery : heardRow.incarnation.congestion.recovery <;>
      simpa [hRecovery] using nativeRecovery.symm
  subst recovery
  obtain ⟨agreedRow, hagree, h⟩ := bind_ok_inv h
  simp only [accepts, not_true_eq_false, decide_false, Bool.and_false, Bool.false_eq_true,
    ↓reduceIte, bind_ok] at h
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
      simp only [hen, hb4, hb5] at hagreed ⊢ <;>
      simp at hagreed ⊢ <;>
      exact hagreed.symm
  subst hagreed'
  obtain ⟨masked, hmasked, h⟩ := bind_ok_inv h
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

/-! ## The row after the steps -/

/-- The fields the timer, RTT and idle bookkeeping of the steps leave as they were. -/
structure Kept {B E : Type} (x d : conn.Conn B E) : Prop where
  send : d.incarnation.send = x.incarnation.send
  state : d.incarnation.state = x.incarnation.state
  ack_owed : d.incarnation.ack_owed = x.incarnation.ack_owed
  recv : d.incarnation.recv = x.incarnation.recv
  agreed : d.incarnation.agreed = x.incarnation.agreed
  ends : d.incarnation.ends = x.incarnation.ends
  has_rx_ack_window : d.incarnation.has_rx_ack_window = x.incarnation.has_rx_ack_window
  last_rx_ack_window : d.incarnation.last_rx_ack_window = x.incarnation.last_rx_ack_window
  early : d.early = x.early
  recv_buffer : d.recv_buffer = x.recv_buffer
  send_buffer : d.send_buffer = x.send_buffer
  generation : d.generation = x.generation
  bound : d.bound = x.bound
  reset : d.reset = x.reset
  reports : d.reports = x.reports
  owes : d.owes = x.owes
  changed : d.changed = x.changed

theorem Kept.trans {B E : Type} {x y z : conn.Conn B E} (h1 : Kept x y) (h2 : Kept y z) :
    Kept x z :=
  ⟨h2.send.trans h1.send, h2.state.trans h1.state, h2.ack_owed.trans h1.ack_owed,
    h2.recv.trans h1.recv, h2.agreed.trans h1.agreed, h2.ends.trans h1.ends,
    h2.has_rx_ack_window.trans h1.has_rx_ack_window,
    h2.last_rx_ack_window.trans h1.last_rx_ack_window, h2.early.trans h1.early,
    h2.recv_buffer.trans h1.recv_buffer, h2.send_buffer.trans h1.send_buffer,
    h2.generation.trans h1.generation, h2.bound.trans h1.bound, h2.reset.trans h1.reset,
    h2.reports.trans h1.reports, h2.owes.trans h1.owes, h2.changed.trans h1.changed⟩

/-- Every row is `Kept` from itself; record updates of other fields close the
same way. -/
macro "kept_rfl" : tactic =>
  `(tactic| exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl⟩)

private theorem refresh_kept {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E)
    (h : conn.Conn.refresh_cold_mask iR iM eR eM c = ok c') : Kept c c' := by
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM c c' h
  kept_rfl

private theorem sample_kept {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E) (echo : U32)
    (h : arrive.Conn.sample iR iM eR eM c echo = ok c') : Kept c c' := by
  unfold arrive.Conn.sample at h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · rw [← ok_inj h]; kept_rfl
  · obtain ⟨_, _, rfl⟩ := TcpLayerArrive.observe_rtt_result iR iM eR eM _ _ _ h
    kept_rfl

private theorem sample_from_ack_kept {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E)
    (stamps : Option (U32 × U32)) (ack : U64)
    (h : arrive.Conn.sample_from_ack iR iM eR eM c stamps ack = ok c') : Kept c c' := by
  unfold arrive.Conn.sample_from_ack at h
  obtain ⟨⟨s, on⟩, hp, h⟩ := bind_ok_inv h
  have hs : s = c.incarnation.agreed.stamps := by
    cases hst : c.incarnation.agreed.stamps <;> rw [hst] at hp <;>
      simp only [ok.injEq, Prod.mk.injEq] at hp <;> exact hp.1.symm
  subst hs
  simp only [uncurry_apply_pair] at h
  cases on
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · unfold arrive.Conn.sample_karn at h
      split at h
      · rw [← ok_inj h]; kept_rfl
      · obtain ⟨_, _, rfl⟩ := TcpLayerArrive.observe_rtt_result iR iM eR eM _ _ _ h
        kept_rfl
    · rw [← ok_inj h]; kept_rfl
  · simp only [↓reduceIte] at h
    cases hsg : stamps with
    | none => rw [hsg] at h; dsimp only at h; rw [← ok_inj h]; kept_rfl
    | some p =>
      rcases p with ⟨_, echo⟩
      rw [hsg] at h; simp only at h
      refine Kept.trans ?_ (sample_kept iR iM eR eM _ c' echo h)
      kept_rfl

private theorem set_retransmit_kept {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E) (t : U64)
    (h : conn.Conn.set_retransmit iR iM eR eM c t = ok c') : Kept c c' := by
  unfold conn.Conn.set_retransmit at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  rw [← ok_inj h]
  kept_rfl

private theorem arm_idle_kept {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E)
    (h : alive.Conn.arm_idle iR iM eR eM c = ok c') : Kept c c' := by
  unfold alive.Conn.arm_idle at h
  cases hst : c.incarnation.state <;> rw [hst] at h <;> dsimp only at h <;>
  · obtain ⟨w, hw, h⟩ := bind_ok_inv h
    rw [← ok_inj hw] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    rw [← ok_inj h]
    exact ⟨rfl, hst.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl⟩

/-- `alive.Conn.heard` keeps the fields of `Kept`. -/
theorem heard_kept {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E) (now : U64)
    (h : alive.Conn.heard iR iM eR eM c now = ok c') : Kept c c' := by
  unfold alive.Conn.heard at h
  obtain ⟨b, _, h⟩ := bind_ok_inv h
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [← ok_inj h]; kept_rfl
  · simp only [↓reduceIte] at h
    refine Kept.trans ?_ (arm_idle_kept iR iM eR eM _ c' h)
    kept_rfl

/-- `arrive.Conn.syn_acked` keeps the fields of `Kept`. -/
theorem syn_acked_kept {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E) (sg : arrive.Seg)
    (h : arrive.Conn.syn_acked iR iM eR eM c sg = ok c') : Kept c c' := by
  unfold arrive.Conn.syn_acked at h
  obtain ⟨t, _, h⟩ := bind_ok_inv h
  obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨s1b, hs1b, h⟩ := bind_ok_inv h
  obtain ⟨s2, hs2, h⟩ := bind_ok_inv h
  obtain ⟨b, _, h⟩ := bind_ok_inv h
  have p1 : Kept c s1 := by
    refine Kept.trans ?_ (sample_from_ack_kept iR iM eR eM _ s1 sg.stamps c.incarnation.send.una hs1)
    kept_rfl
  have p1b : Kept s1 s1b := by
    refine Kept.trans ?_ (refresh_kept iR iM eR eM _ s1b hs1b)
    kept_rfl
  have p2 : Kept s1b s2 := by
    split at hs2
    · exact set_retransmit_kept iR iM eR eM _ s2 _ hs2
    · obtain ⟨_, _, hs2⟩ := bind_ok_inv hs2
      obtain ⟨_, _, hs2⟩ := bind_ok_inv hs2
      refine Kept.trans ?_ (set_retransmit_kept iR iM eR eM _ s2 _ hs2)
      kept_rfl
  have p3 : Kept s2 c' := by
    split at h
    · exact arm_idle_kept iR iM eR eM s2 c' h
    · rw [← ok_inj h]; kept_rfl
  exact p1.trans (p1b.trans (p2.trans p3))

/-- `arrive.Conn.offer_window` sets only the receive edge. -/
theorem offer_window_shape {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E)
    (h : arrive.Conn.offer_window iR iM eR eM c = ok c') :
    ∃ edge : U64, c' = { c with incarnation :=
      { c.incarnation with recv := { c.incarnation.recv with edge := edge } } } := by
  unfold arrive.Conn.offer_window at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  exact ⟨_, (ok_inj h).symm⟩

/-- The row the steps of `arrive_syn_sent_synAck_steps` leave before the
segment's text is processed: ESTABLISHED, with SND.UNA = SEG.ACK,
SND.NXT = max(SND.NXT, SEG.ACK), SND.WND the unscaled SEG.WND, SND.WL1 = IRS,
SND.WL2 = SEG.ACK, IRS = SEG.SEQ and RCV.NXT = RCV.UP = SEG.SEQ+1, an ACK
owed, and the options `agree` read with the ECN agreement of the
`<SYN,ACK>`. -/
theorem synAck_offered_facts {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (shift : U8) (ack : U64)
    {heardRow agreedRow masked acked offered : conn.Conn B E} {irs nxt ack1 next : U64}
    (shiftOk : shift.val ≤ 14)
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack)
    (hheard : alive.Conn.heard bR bM eR eM { c with owes := true } c.now = ok heardRow)
    (hagree : arrive.Conn.agree bR bM eR eM
        { heardRow with
          incarnation :=
            { heardRow.incarnation with
              last_ack_sent := nxt,
              recv := { heardRow.incarnation.recv with
                next := nxt, edge := nxt, irs := irs, urgent := nxt },
              recv_cold := { heardRow.incarnation.recv_cold with consumed := nxt } } }
        mss ws seg.stamps sack_perm shift = ok agreedRow)
    (hmasked : conn.Conn.refresh_cold_mask bR bM eR eM
        { agreedRow with
          incarnation :=
            { agreedRow.incarnation with
              agreed := synAckAgreed agreedRow.incarnation.agreed
                agreedRow.incarnation.ecn.enabled seg.flags } } = ok masked)
    (hack1 : seq.lift_seq masked.incarnation.send.una seg.ack = ok ack1)
    (hnext : next = (if masked.incarnation.send.next < ack1 then ack1
      else masked.incarnation.send.next))
    (hacked : arrive.Conn.syn_acked bR bM eR eM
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
                max_window := core.convert.num.FromU64U16.from seg.window } } } seg = ok acked)
    (hoffered : arrive.Conn.offer_window bR bM eR eM
        { acked with incarnation := { acked.incarnation with ack_owed := true }, changed := true } =
        ok offered) :
    ack1 = ack ∧
    ∃ edge : U64,
      offered.incarnation.state = .Established ∧
      offered.incarnation.send = { c.incarnation.send with
        una := ack,
        next := (if c.incarnation.send.next < ack then ack else c.incarnation.send.next),
        window := core.convert.num.FromU64U16.from seg.window,
        wl1 := irs,
        wl2 := ack,
        max_window := core.convert.num.FromU64U16.from seg.window } ∧
      offered.incarnation.recv = { c.incarnation.recv with
        next := nxt, edge := edge, irs := irs, urgent := nxt } ∧
      offered.incarnation.ack_owed = true ∧
      offered.changed = true ∧
      offered.owes = true ∧
      offered.incarnation.has_rx_ack_window = true ∧
      offered.incarnation.last_rx_ack_window = seg.window ∧
      offered.incarnation.agreed = synAckAgreed agreedRow.incarnation.agreed
        agreedRow.incarnation.ecn.enabled seg.flags ∧
      offered.incarnation.agreed.send_mss.val ≤ 1460 ∧
      offered.incarnation.agreed.send_shift.val ≤ 14 ∧
      offered.incarnation.agreed.receive_shift.val ≤ 14 ∧
      offered.incarnation.ends = c.incarnation.ends ∧
      offered.early = c.early ∧
      offered.recv_buffer = c.recv_buffer ∧
      offered.send_buffer = c.send_buffer ∧
      offered.generation = c.generation ∧
      offered.bound = c.bound ∧
      offered.reset = c.reset ∧
      offered.reports = c.reports := by
  have k0 : Kept { c with owes := true } heardRow := heard_kept bR bM eR eM _ _ _ hheard
  obtain ⟨a, ha, a_st, a_gen, a_ends, a_bound, -, -, -, a_owes, -, -, a_ackow, -, a_reset,
      a_send, a_recv, -, -, a_reports, -, a_mss, -, a_ss, a_rs, -, -, -, -, a_sbuf, a_rbuf,
      a_early⟩ :=
    TcpLayerTopHandshakeConnOps.agree_spec bR bM eR eM _ mss ws seg.stamps sack_perm shift shiftOk
  rw [hagree] at ha
  obtain rfl := ok_inj ha
  obtain ⟨mask, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result bR bM eR eM _ masked hmasked
  have sendEq : agreedRow.incarnation.send = c.incarnation.send := a_send.trans k0.send
  have ackEq : ack1 = ack := by
    have : seq.lift_seq c.send.una seg.ack = ok ack1 := by
      rw [← hack1]; exact congrArg (fun u => seq.lift_seq u seg.ack) (congrArg conn.Sending.una sendEq).symm
    exact ok_inj (this.symm.trans lifted)
  subst ackEq
  have k3 := syn_acked_kept bR bM eR eM _ _ seg hacked
  obtain ⟨edge, rfl⟩ := offer_window_shape bR bM eR eM _ _ hoffered
  have recvA : agreedRow.incarnation.recv = { c.incarnation.recv with
      next := nxt, edge := nxt, irs := irs, urgent := nxt } := by
    have hr : heardRow.incarnation.recv = c.incarnation.recv := k0.recv
    refine a_recv.trans ?_
    dsimp only
    rw [hr]
  have agreedEq : acked.incarnation.agreed = synAckAgreed agreedRow.incarnation.agreed
      agreedRow.incarnation.ecn.enabled seg.flags := k3.agreed
  have agreedBounds : (synAckAgreed agreedRow.incarnation.agreed
      agreedRow.incarnation.ecn.enabled seg.flags).send_mss = agreedRow.incarnation.agreed.send_mss ∧
      (synAckAgreed agreedRow.incarnation.agreed
      agreedRow.incarnation.ecn.enabled seg.flags).send_shift = agreedRow.incarnation.agreed.send_shift ∧
      (synAckAgreed agreedRow.incarnation.agreed
      agreedRow.incarnation.ecn.enabled seg.flags).receive_shift =
        agreedRow.incarnation.agreed.receive_shift := by
    exact ite_ecn_fields _ _
  refine ⟨rfl, edge, k3.state, ?_, ?_, rfl, rfl, k3.owes.trans (a_owes.trans k0.owes),
    k3.has_rx_ack_window, k3.last_rx_ack_window, agreedEq,
    by rw [agreedEq, agreedBounds.1]; exact a_mss,
    by rw [agreedEq, agreedBounds.2.1]; exact a_ss,
    by rw [agreedEq, agreedBounds.2.2]; exact a_rs,
    k3.ends.trans (a_ends.trans k0.ends), k3.early.trans (a_early.trans k0.early),
    k3.recv_buffer.trans (a_rbuf.trans k0.recv_buffer),
    k3.send_buffer.trans (a_sbuf.trans k0.send_buffer),
    k3.generation.trans (a_gen.trans k0.generation),
    k3.bound.trans (a_bound.trans k0.bound), k3.reset.trans (a_reset.trans k0.reset),
    k3.reports.trans (a_reports.trans k0.reports)⟩
  · show acked.incarnation.send = _
    rw [k3.send]
    show ({ agreedRow.incarnation.send with
      una := ack1, next := next, window := core.convert.num.FromU64U16.from seg.window,
      wl1 := agreedRow.incarnation.recv.irs, wl2 := ack1,
      max_window := core.convert.num.FromU64U16.from seg.window } : conn.Sending) = _
    rw [hnext, recvA]
    simp only [sendEq]
  · show ({ acked.incarnation.recv with edge := edge } : conn.Receiving) = _
    rw [k3.recv]
    show ({ agreedRow.incarnation.recv with edge := edge } : conn.Receiving) = _
    rw [recvA]

#print axioms synAck_offered_facts

/-! ## The run exists -/

private theorem arm_idle_rtt {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E)
    (h : alive.Conn.arm_idle iR iM eR eM c = ok c') :
    c'.incarnation.rtt = c.incarnation.rtt ∧ c'.incarnation.rtt_config = c.incarnation.rtt_config := by
  unfold alive.Conn.arm_idle at h
  cases hst : c.incarnation.state <;> rw [hst] at h <;> dsimp only at h <;>
  · obtain ⟨w, hw, h⟩ := bind_ok_inv h
    rw [← ok_inj hw] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    rw [← ok_inj h]
    exact ⟨rfl, rfl⟩

/-- `alive.Conn.heard` keeps the RTT estimator and its configuration. -/
theorem heard_rtt {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E) (now : U64)
    (h : alive.Conn.heard iR iM eR eM c now = ok c') :
    c'.incarnation.rtt = c.incarnation.rtt ∧ c'.incarnation.rtt_config = c.incarnation.rtt_config := by
  unfold alive.Conn.heard at h
  obtain ⟨b, _, h⟩ := bind_ok_inv h
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [← ok_inj h]; exact ⟨rfl, rfl⟩
  · simp only [↓reduceIte] at h
    have k := arm_idle_rtt iR iM eR eM _ c' h
    exact k

/-- `arrive.Conn.agree` keeps the RTT estimator and its configuration. -/
theorem agree_rtt {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c c' : conn.Conn B E)
    (mss : Option U16) (ws : Option U8) (stamps : Option (U32 × U32))
    (sack_perm : fictionet_proto_tcp.segment.Permitted) (shift : U8)
    (h : arrive.Conn.agree iR iM eR eM c mss ws stamps sack_perm shift = ok c') :
    c'.incarnation.rtt = c.incarnation.rtt ∧ c'.incarnation.rtt_config = c.incarnation.rtt_config := by
  unfold arrive.Conn.agree at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _, _⟩, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _, _, _, _⟩, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ c' h
  exact ⟨rfl, rfl⟩

private theorem bind_eq_of_ok {α β : Type} {m : Result α} {f : α → Result β} {v : α}
    (h : m = ok v) : (do let x ← m; f x) = f v := by
  rw [h, bind_ok]

/-- `arrive_syn_sent` runs for a `<SYN,ACK>` with an acceptable ACK, no RST and
a nonzero effective send MSS, through the native steps, up to the text of the
segment: the result is `Reply.None` with the row `offered`, or with what
`arrive_text` makes of it when the segment carries URG, text or FIN. -/
theorem arrive_syn_sent_synAck_run {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM)
    (c : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (bytes : Slice U8) (shift : U8) (ack v : U64)
    (ackSet : ((seg.flags &&& arrive.ACK) != 0#u8) = true)
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack)
    (good : ((ack <= c.send.iss) || (ack > c.send.max)) = false)
    (accepts : ((c.send.una < ack) && (ack <= c.send.max)) = true)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (mssv : arrive.Conn.send_mss_for bR bM eR eM { c with owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok v)
    (nonzero : v ≠ 0#u64)
    (shiftOk : shift.val ≤ 14)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbnd : (RttProofs.tcp c.rtt).Bounded)
    (bufLe : c.recv_buffer.len.val ≤ (lw.view c.recv_buffer.storage).length) :
    ∃ offered : conn.Conn B E,
      arrive.Conn.arrive_syn_sent bR bM eR eM c mss ws sack_perm seg bytes shift =
        (if (((seg.flags &&& arrive.URG) != 0#u8) || (seg.text > 0#usize)) ||
            ((seg.flags &&& arrive.FIN) != 0#u8)
          then (do
            let final ← arrive.Conn.arrive_text bR bM eR eM offered seg bytes
            ok (arrive.Reply.None, final))
          else ok (arrive.Reply.None, offered)) := by
  obtain ⟨heardRow, hheard, -⟩ := TcpLayerTopHandshakeConnSpecs.heard_spec bR bM eR eM
    { c with owes := true } c.now
  have k0 : Kept { c with owes := true } heardRow := heard_kept bR bM eR eM _ _ _ hheard
  have r0 := heard_rtt bR bM eR eM _ _ _ hheard
  have hcast : (core.convert.num.FromU64U32.from seg.seq).val = seg.seq.val :=
    core.convert.num.FromU64U32.from_val_eq seg.seq
  have hseqb : seg.seq.val < 4294967296 := by have := seg.seq.hBounds; simpa using this
  have hcyc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
  obtain ⟨irs, hirs, hirsv⟩ := ok_of_spec
    (UScalar.add_spec (x := seq.CYCLE) (y := core.convert.num.FromU64U32.from seg.seq)
      (by rw [hcast, hcyc]; simp only [UScalar.max, UScalarTy.numBits]; omega))
  obtain ⟨nxt, hnxt, hnxtv⟩ := ok_of_spec
    (UScalar.add_spec (x := irs) (y := 1#u64)
      (by rw [hirsv, hcast, hcyc]; simp only [UScalar.max, UScalarTy.numBits]; scalar_tac))
  obtain ⟨agreedRow, hagree, -, -, -, -, -, -, -, -, -, -, -, -, -, a_send, a_recv, -, -, -, -,
      -, -, -, a_rs, -, -, -, -, -, a_rbuf, -⟩ :=
    TcpLayerTopHandshakeConnOps.agree_spec bR bM eR eM
      { heardRow with
        incarnation :=
          { heardRow.incarnation with
            last_ack_sent := nxt,
            recv := { heardRow.incarnation.recv with
              next := nxt, edge := nxt, irs := irs, urgent := nxt },
            recv_cold := { heardRow.incarnation.recv_cold with consumed := nxt } } }
      mss ws seg.stamps sack_perm shift shiftOk
  have r1 := agree_rtt bR bM eR eM _ _ _ _ _ _ _ hagree
  obtain ⟨mask, hmasked, -⟩ := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_spec bR bM eR eM
    { agreedRow with
      incarnation :=
        { agreedRow.incarnation with
          agreed := synAckAgreed agreedRow.incarnation.agreed
            agreedRow.incarnation.ecn.enabled seg.flags,
          ecn := { agreedRow.incarnation.ecn with enabled := agreedRow.incarnation.ecn.enabled } } }
  have sendEq : agreedRow.incarnation.send = c.incarnation.send := a_send.trans k0.send
  have hack1 : seq.lift_seq agreedRow.incarnation.send.una seg.ack = ok ack := by
    rw [sendEq]; exact lifted
  let next : U64 := if agreedRow.incarnation.send.next < ack then ack
    else agreedRow.incarnation.send.next
  let synRow : conn.Conn B E :=
    { agreedRow with
      incarnation :=
        { agreedRow.incarnation with
          agreed := synAckAgreed agreedRow.incarnation.agreed
            agreedRow.incarnation.ecn.enabled seg.flags,
          cold_mask := mask,
          state := conn.State.Established,
          has_rx_ack_window := true,
          last_rx_ack_window := seg.window,
          send := { agreedRow.incarnation.send with
            una := ack,
            next := next,
            window := core.convert.num.FromU64U16.from seg.window,
            wl1 := agreedRow.incarnation.recv.irs,
            wl2 := ack,
            max_window := core.convert.num.FromU64U16.from seg.window } } }
  have cfgEq : synRow.incarnation.rtt_config = c.incarnation.rtt_config := r1.2.trans r0.2
  have rttEq : synRow.incarnation.rtt = c.incarnation.rtt := r1.1.trans r0.1
  obtain ⟨acked, hacked, -⟩ := TcpLayerTopHandshakeSynSentSpecs.syn_acked_spec bR bM eR eM
    synRow seg
    (by show (RttProofs.config synRow.incarnation.rtt_config).Valid; rw [cfgEq]; exact hvalid)
    (by show (RttProofs.tcp synRow.incarnation.rtt).Bounded; rw [rttEq]; exact hbnd)
  have k3 := syn_acked_kept bR bM eR eM _ _ seg hacked
  have recvA : acked.incarnation.recv = { c.incarnation.recv with
      next := nxt, edge := nxt, irs := irs, urgent := nxt } := by
    refine k3.recv.trans (a_recv.trans ?_)
    dsimp only
    rw [k0.recv]
  have rsA : acked.incarnation.agreed.receive_shift.val ≤ 14 := by
    rw [k3.agreed]
    show (synAckAgreed agreedRow.incarnation.agreed agreedRow.incarnation.ecn.enabled
      seg.flags).receive_shift.val ≤ 14
    rw [synAckAgreed_receive_shift]
    exact a_rs
  have one : (1#u64 : U64).val = 1 := rfl
  have nxtBound : nxt.val < 2 ^ 34 := by rw [hnxtv, hirsv, hcast, hcyc, one]; omega
  obtain ⟨edge, hoffered, -⟩ := TcpLayerTopHandshakeConnOps.offer_window_spec bR bM eR eM lw
    { acked with incarnation := { acked.incarnation with ack_owed := true }, changed := true }
    (by
      show acked.recv_buffer.len.val ≤ (lw.view acked.recv_buffer.storage).length
      rw [k3.recv_buffer, a_rbuf, k0.recv_buffer]; exact bufLe)
    rsA
    (by
      show (acked.incarnation.recv.edge.val - acked.incarnation.recv.next.val) +
        acked.incarnation.agreed.send_mss.val ≤ U64.max
      rw [recvA]
      have := acked.incarnation.agreed.send_mss.hBounds
      simp only [Nat.sub_self, Nat.zero_add]
      scalar_tac)
    (by
      show acked.incarnation.recv.next.val + 65535 * 2 ^ 14 ≤ U64.max
      rw [recvA]; scalar_tac)
    (by
      show acked.incarnation.recv.next.val ≤ seq.LIMIT.val - 2
      rw [recvA]
      have hlim : seq.LIMIT.val = 4611686018427387904 := by simp [seq.LIMIT]
      dsimp only
      omega)
  refine ⟨{ acked with
    incarnation := { acked.incarnation with
      ack_owed := true, recv := { acked.incarnation.recv with edge := edge } },
    changed := true }, ?_⟩
  unfold arrive.Conn.arrive_syn_sent
  simp only [has_spec, lift, bind_ok]
  simp only [ackSet, ↓reduceIte]
  rw [lifted, bind_ok]
  simp only [good, Bool.false_eq_true, ↓reduceIte]
  simp only [noRst, Bool.false_eq_true, ↓reduceIte]
  simp only [synSet, ↓reduceIte]
  rw [mssv, bind_ok]
  simp only [nonzero, ↓reduceIte]
  have accLt : c.incarnation.send.una.val < ack.val := by
    have a := accepts; simp only [Bool.and_eq_true, decide_eq_true_eq] at a; scalar_tac
  have accLe : ack.val ≤ c.incarnation.send.max.val := by
    have a := accepts; simp only [Bool.and_eq_true, decide_eq_true_eq] at a; scalar_tac
  refine (bind_eq_of_ok hheard).trans ?_
  refine (bind_eq_of_ok hirs).trans ?_
  refine (bind_eq_of_ok hnxt).trans ?_
  refine (bind_eq_of_ok
    (v := (heardRow.incarnation.congestion.recovery,
      decide (heardRow.incarnation.congestion.recovery = congestion.Recovery.Timeout))) ?_).trans ?_
  · cases heardRow.incarnation.congestion.recovery <;> rfl
  refine (bind_eq_of_ok hagree).trans ?_
  simp only [accepts, not_true_eq_false, decide_false, Bool.and_false, Bool.false_eq_true,
    ↓reduceIte, bind_ok]
  refine (bind_eq_of_ok (v := (agreedRow.incarnation.ecn.enabled,
    match agreedRow.incarnation.ecn.enabled with | .On => true | .Off => false)) ?_).trans ?_
  · cases agreedRow.incarnation.ecn.enabled <;> rfl
  refine (bind_eq_of_ok (v := synAckAgreed agreedRow.incarnation.agreed
    agreedRow.incarnation.ecn.enabled seg.flags) ?_).trans ?_
  · unfold synAckAgreed
    cases agreedRow.incarnation.ecn.enabled <;>
      cases ((seg.flags &&& arrive.ECE) != 0#u8) <;>
      cases ((seg.flags &&& arrive.CWR) != 0#u8) <;>
      simp
  refine (bind_eq_of_ok hmasked).trans ?_
  refine (bind_eq_of_ok (v := ack) hack1).trans ?_
  refine (bind_eq_of_ok (v := next) ?_).trans ?_
  · by_cases hc : agreedRow.incarnation.send.next < ack <;> simp [next, hc]
  refine (bind_eq_of_ok hacked).trans ?_
  refine (bind_eq_of_ok hoffered).trans ?_
  rfl

#print axioms arrive_syn_sent_synAck_run

/-! ## The host step for a bare `<SYN,ACK>` -/

/-- The host's `take_general` for a quiet SYN-SENT row with a sent SYN and a
`<SYN,ACK>` with an acceptable ACK, no RST, a nonzero effective send MSS, and
no URG, text or FIN: the row `arrive_syn_sent` returns (in ESTABLISHED, by
`arrive_syn_sent_synAck_steps` and `synAck_offered_facts`) is written back
with no reply. -/
theorem take_general_synSent_synAck_bare {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool) (now : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {i : Usize} {row : conn.Conn Bf Rn} {clock ack v : U64}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hfind : Tcp.find_for mem { s with clock := clock } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i))
    (hslot : SlotSome mem s i row) (hst : row.state = .SynSent)
    (sent : row.send.iss.val < row.send.max.val)
    (hnow : clock.val = max (callTime now) s.clock.val) (oldClock : row.now.val ≤ clock.val)
    (hwake : ¬ (row.timers.wake ≤ clock ∧ row.timers.wake < seq.FAR))
    (htw : ¬ (clock = seq.FAR ∧ row.incarnation.tw_at_far = true))
    (huna : row.send.una.val < 2 ^ 62)
    (ackSet : ((sg.flags &&& arrive.ACK) != 0#u8) = true)
    (lifted : seq.lift_seq row.send.una sg.ack = ok ack)
    (good : ((ack <= row.send.iss) || (ack > row.send.max)) = false)
    (accepts : ((row.send.una < ack) && (ack <= row.send.max)) = true)
    (noRst : ((sg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((sg.flags &&& arrive.SYN) != 0#u8) = true)
    (mssv : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := clock, owes := true }
      decoded.options.mss (core.option.Option.is_some sg.stamps) = ok v)
    (nonzero : v ≠ 0#u64)
    (shiftOk : row.agreed.receive_shift.val ≤ 14)
    (hvalid : (RttProofs.config row.rtt_config).Valid)
    (hbnd : (RttProofs.tcp row.rtt).Bounded)
    (bufLe : row.recv_buffer.len.val ≤ (lw.view row.recv_buffer.storage).length)
    (bare : ((((sg.flags &&& arrive.URG) != 0#u8) || (sg.text > 0#usize)) ||
      ((sg.flags &&& arrive.FIN) != 0#u8)) = false) :
    ∃ (after : conn.Conn Bf Rn) (rows_final : Rw),
      arrive.Conn.arrive_syn_sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := clock } decoded.options.mss
        decoded.options.window_scale decoded.options.sack_permitted sg bytes
        row.agreed.receive_shift = ok (.None, after) ∧
      Tcp.take_general mem s net bytes sy ce now =
        ok (.Row i, { s with
          clock := clock
          rows := rows_final
          reports_owed := after.reports.pending || (row.reports.pending || s.reports_owed)
          advice_owed := row.retrans.negative_advice_owed || s.advice_owed }) ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count rows_final =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final i = ok (some after) ∧
      ∀ j, j ≠ i → mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j := by
  obtain ⟨after, run⟩ := arrive_syn_sent_synAck_run mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst lw { row with now := clock } decoded.options.mss
    decoded.options.window_scale decoded.options.sack_permitted sg bytes row.agreed.receive_shift
    ack v ackSet lifted good accepts noRst synSet mssv nonzero shiftOk hvalid hbnd bufLe
  rw [bare] at run
  simp only [Bool.false_eq_true, ↓reduceIte] at run
  obtain ⟨rows_final, take, count, slot, others⟩ :=
    TcpLayerTopHandshakeSynSentProcessStep.take_general_synSent_process mem laws s net bytes sy ce
      now hdec hseg hign hfind hslot hst sent hnow oldClock hwake htw huna noRst
      (fun _ picked native => by
        rw [lifted] at native
        obtain rfl := ok_inj native
        exact good)
      mssv nonzero run
  exact ⟨after, rows_final, run, take, count, slot, others⟩

#print axioms take_general_synSent_synAck_bare

end TcpLayerTopHandshakeSynSentEstRow
