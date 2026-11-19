import TcpEngineRefines.Send.AckLeaves
import TcpEngineRefines.Send.SackBlocks
import TcpEngineRefines.Congestion
import TcpEngineRefines.Contracts

/-! # The acknowledgment (RFC 9293 section 3.10.7.4, fifth step), unit T9

`ack_advance` is `TcpSpec.ackAdvance` and `receive_ack` is
`TcpSpec.receiveAck`, in the middle of an event, over the leaves of
`Send/AckLeaves.lean` and `Send/SackBlocks.lean` and the contracts of the
functions `receive_ack` calls (`retransmit_head`, `dispatch`).

- `mid_peer`: the relation moves to a new scoreboard that views new
  reported ranges.
- `ack_advance_mid`: `ack_advance` is `ackAdvance`, from a TCB that holds
  sequence space, with the facts the contract's `Inside` does not carry yet
  named as hypotheses (T9's ledger line of 03:00): `stale` (`Ready.stale`),
  `Scoreboard.Sep` of the scoreboard, and `CongestionFits`.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}


/-- The congestion counters inside the words `new_ack` and `duplicate_ack`
compute with (`new_ack_spec`, `duplicate_ack_spec`). -/
def CongestionFits (c : TcpSpec.Congestion) : Prop :=
  c.mss < 2 ^ 31 ∧ c.cwnd < 2 ^ 62 ∧ c.bytesAcked < 2 ^ 62 ∧ c.duplicateAcks < 2 ^ 62 ∧
    c.limitedAllowance < 2 ^ 62

/-- The relation in the middle of an event moves to a scoreboard `sb` that
views the spec TCB with reported ranges `x`. -/
theorem mid_peer {W : World B S}
    {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} (mid : Mid W s a t rel fx)
    (x : List (Int × Int)) {sb : send.Scoreboard SACK_WORDS}
    (bv : BoardView sb { t with peerSacks := x }) :
    Mid W { s with peer := sb } a { t with peerSacks := x } rel fx := by
  have b := mid.body
  have o := mid.outlets
  have f := mid.frame
  have w := b.window
  have r := b.tcb
  obtain ⟨base, text, rv, sv, hu, hu2, htext, c⟩ := b.send
  exact
    { body := ⟨{ r with sndUna := r.sndUna }, ⟨w.shape, w.runs, w.next, w.ready, w.held⟩,
        ⟨base, text, rv, sv, hu, hu2, htext,
          ⟨c.cursor, c.packed, c.fin, c.quiet⟩⟩, b.gather, bv, b.deferredLen,
        b.deferredFull, b.deferred, b.retained, b.retainedExact, b.options, b.sentCapacity,
        b.clock, b.recvFits, b.sackFits⟩
      outlets := ⟨o.ip, o.user⟩
      frame := ⟨f.pair, f.ipCapacity, f.userCapacity, f.batchReserve, f.choice, f.serves,
        f.recv, f.deferFits⟩
      staged := mid.staged
      releasing := mid.releasing
      released := mid.released
      owed := mid.owed }

/-- RFC 9293 section 3.10.7.4, fifth step: on an ACK that does not advance
SND.UNA, `ackAdvance` records the reported SACK blocks, counts a duplicate
ACK, and notes a SACK option. -/
theorem ackAdvance_stays (t : TcpSpec.Tcb) (c : TcpSpec.Choice) (p : TcpSpec.Segment)
    (ack : Int) (stay : ¬ (t.sndUna < ack ∧ ack ≤ t.sndNext)) :
    TcpSpec.ackAdvance t c p ack =
      { recorded t p with
        congestion := if TcpSpec.isDuplicateAck t p ack then
            TcpSpec.duplicateAck t.congestion c (t.sndNext - t.sndUna).toNat
              (!t.sackEnabled ||
                TcpSpec.newSackInfo (TcpSpec.currentBoard t) (TcpSpec.peerSackBlocks t p) ||
                (!t.sackPeer && !(t.sackReported || TcpSpec.sackOption p)))
          else t.congestion,
        sackReported := t.sackReported || TcpSpec.sackOption p } := by
  unfold TcpSpec.ackAdvance recorded
  simp only [stay, ↓reduceIte]

/-- The SACK length test of the translation. -/
theorem sack_len_ne (x : U8) : (x != 0#u8) = decide (x.val ≠ 0) := by
  by_cases h : x = 0#u8
  · subst h; rfl
  · have hv : x.val ≠ 0 := fun e => h (UScalar.eq_of_val_eq (by rw [e]; rfl))
    simp [h, hv]

/-- RFC 9293 section 3.10.7.4, fifth step, RFC 5681 section 3.2 and RFC
6675 section 3: `ack_advance` is `ackAdvance`, from a TCB that holds
sequence space. -/
theorem ack_advance_mid (W : World B S)
    {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {n : Nat} {t : TcpSpec.Tcb} {fx : List TcpSpec.Effect} (mid : Mid W s a t [] fx)
    (ins : Inside a.choice n t) (p : types.Segment B) (ack : U64)
    (exact : PayloadExact W.view p.payload)
    (holds : TcpSpec.holdsSequence t.state = true)
    (stale : ∀ h ∈ t.tsHistory, h.2.2 ≤ t.sndUna → t.sndUna = t.sndNext)
    (sep : TcpSpec.Scoreboard.Sep t.peerSacks) (fits : CongestionFits t.congestion) :
    ∃ s', rules.Tcp.ack_advance W.asRef W.asMut W.clone W.services s p ack = ok s' ∧
      Mid W s' a (TcpSpec.ackAdvance t a.choice (segment W.view p) ack.val) [] fx := by
  have r := mid.body.tcb
  have bv := mid.body.board
  have hW : 0 < SACK_WORDS.val := by have := mid.body.sackFits; omega
  obtain ⟨S', Y, D, side⟩ := ins.2
  have hok : TcpSpec.SendReach.Ok S' Y D (TcpSpec.SendReach.view t) := side
  have chain : TcpSpec.SendReach.Chain t.sndUna t.sndNext t.outstanding := hok.chain holds
  have flight : (t.sndNext - t.sndUna).toNat ≤ S' + 2 := hok.flight
  have cap : t.sendCapacity = S' := hok.cap
  have capB : t.sendCapacity < 2 ^ 40 := ins.1.capacity
  obtain ⟨issLo, issLe⟩ := ins.1.iss holds
  have order : t.sndUna ≤ t.sndNext := ins.1.wf.2.1.1
  have high : t.sndNext < 2 ^ 63 := by
    have w := ins.1.within.1
    rw [TcpSpec.horizon_margin] at w
    have few := ins.1.few
    unfold TcpSpec.innerSlack at few
    have spread : (n : Int) * 2 ^ 32 ≤ 6 * 2 ^ 32 :=
      Int.mul_le_mul_of_nonneg_right (by exact_mod_cast few) (by norm_num)
    omega
  have una0 : (s.tcb.snd_una.val : Int) = t.sndUna := r.sndUna
  have next0 : (s.tcb.snd_next.val : Int) = t.sndNext := r.sndNext
  have hc := r.congestion
  have hch : choice s.choice = a.choice := mid.frame.choice
  have fmss : s.tcb.congestion.mss.val < 2 ^ 31 := by
    have := fits.1; rw [← hc] at this; exact this
  have fcwnd : s.tcb.congestion.cwnd.val < 2 ^ 62 := by
    have := fits.2.1; rw [← hc] at this; exact this
  have facked : s.tcb.congestion.bytes_acked.val < 2 ^ 62 := by
    have := fits.2.2.1; rw [← hc] at this; exact this
  have fdup : s.tcb.congestion.duplicate_acks.val < 2 ^ 62 := by
    have := fits.2.2.2.1; rw [← hc] at this; exact this
  have flim : s.tcb.congestion.limited_allowance.val < 2 ^ 62 := by
    have := fits.2.2.2.2; rw [← hc] at this; exact this
  -- The reported blocks, the duplicate test and the recorded scoreboard.
  obtain ⟨blocks, count, fresh, hsb, hcount, hbl, hfr⟩ :=
    sack_blocks_spec W s r bv hW sep (by omega) (by omega) p
  have hdup := is_duplicate_ack_spec W mid p exact ack
  obtain ⟨sb', hloop, bv'⟩ := add_blocks_spec hW bv blocks count hcount _ hbl
    (peerSackBlocks_inside t _) (by omega)
  have mid1 := mid_peer mid _ bv'
  have hrep : (s.tcb.sack_reported || (p.options.sack_len != 0#u8)) =
      (t.sackReported || TcpSpec.sackOption (segment W.view p)) := by
    rw [sack_len_ne, sackOption_segment, r.sackReported]
  by_cases adv : t.sndUna < (ack.val : Int) ∧ (ack.val : Int) ≤ t.sndNext
  · -- The ACK advances SND.UNA.
    have adv' : s.tcb.snd_una.val < ack.val ∧ ack.val ≤ s.tcb.snd_next.val := by omega
    obtain ⟨i, hi, hiv⟩ := acked_text_spec W s r (by omega) ack
    have ibound : i.val < 2 ^ 62 := by
      have e : (i.val : Int) = ((min (ack.val : Int) (t.finSeq.getD ack.val) -
          max t.sndUna (t.iss + 1)).toNat : Int) := by rw [hiv]; rfl
      have m1 : min (ack.val : Int) (t.finSeq.getD ack.val) ≤ ack.val := min_le_left _ _
      have m2 : t.sndUna ≤ max t.sndUna (t.iss + 1) := le_max_left _ _
      have := flight
      omega
    obtain ⟨c, hcn, hcv⟩ := TableProofs.ok_of_spec
      (new_ack_spec s.tcb.congestion s.choice s.tcb.byte_counting i fmss fcwnd facked ibound)
    obtain ⟨s2, h2, mid2⟩ := take_ack_mid W mid1 chain holds
      (show t.sndNext < 2 ^ 64 by omega) stale p ack adv.1 adv.2
    have h2' : rules.Tcp.take_ack W.asRef W.asMut W.clone W.services { s with peer := sb' } p
        s.tcb.snd_una ack = ok s2 := h2
    let tc' : control.Tcb := { s2.tcb with
      congestion := c, sack_reported := (s.tcb.sack_reported || (p.options.sack_len != 0#u8)) }
    refine ⟨{ s2 with tcb := tc' }, ?_, ?_⟩
    · unfold rules.Tcp.ack_advance
      simp [hsb]
      rw [hdup]
      simp only [adv'.1, adv'.2, and_self, ↓reduceIte, hi, hcn, hloop, h2', bind_ok]
      rfl
    · rw [ackAdvance_advanced t a.choice (segment W.view p) ack.val adv]
      have r2 := mid2.body.tcb
      have r' : TcbRel tc' { takeAck (recorded t (segment W.view p)) (segment W.view p) ack.val with
          congestion := TcpSpec.newAck t.congestion a.choice t.byteCounting
            (TcpSpec.ackedText t ack.val),
          sackReported := t.sackReported || TcpSpec.sackOption (segment W.view p) } :=
        { r2 with
          congestion := by
            show cong c = _
            rw [hcv, hc, hch, r.byteCounting, hiv]
          sackReported := hrep }
      have k : Keeps (takeAck (recorded t (segment W.view p)) (segment W.view p) ack.val)
          { takeAck (recorded t (segment W.view p)) (segment W.view p) ack.val with
            congestion := TcpSpec.newAck t.congestion a.choice t.byteCounting
              (TcpSpec.ackedText t ack.val),
            sackReported := t.sackReported || TcpSpec.sackOption (segment W.view p) } := by
        constructor <;> rfl
      exact mid_tcb mid2 r' k (SendShape.keep k rfl)
  · -- The ACK does not advance SND.UNA.
    have adv' : ¬ (s.tcb.snd_una.val < ack.val ∧ ack.val ≤ s.tcb.snd_next.val) := by
      rintro ⟨h1, h2⟩
      exact adv ⟨by omega, by omega⟩
    have hallow : (!s.tcb.sack_enabled || fresh ||
        !s.tcb.sack_peer && (!s.tcb.sack_reported && decide (p.options.sack_len.val = 0))) =
        (!t.sackEnabled ||
          TcpSpec.newSackInfo (TcpSpec.currentBoard t) (TcpSpec.peerSackBlocks t (segment W.view p)) ||
          (!t.sackPeer && !(t.sackReported || TcpSpec.sackOption (segment W.view p)))) := by
      rw [sackOption_segment, ← r.sackEnabled, ← r.sackPeer, ← r.sackReported, ← hfr]
      generalize p.options.sack_len.val = k
      generalize s.tcb.sack_enabled = e1
      generalize s.tcb.sack_peer = e2
      generalize s.tcb.sack_reported = e3
      by_cases hk : k = 0 <;> cases e1 <;> cases e2 <;> cases e3 <;> cases fresh <;> simp [hk]
    obtain ⟨c, hcn, hcv⟩ : ∃ c, (if TcpSpec.isDuplicateAck t (segment W.view p) ack.val = true then
          (do
            let i ← control.sub0 s.tcb.snd_next s.tcb.snd_una
            control.duplicate_ack s.tcb.congestion s.choice i (!s.tcb.sack_enabled || fresh ||
              !s.tcb.sack_peer && (!s.tcb.sack_reported && decide (p.options.sack_len.val = 0))))
        else ok s.tcb.congestion) = ok c ∧
        cong c = if TcpSpec.isDuplicateAck t (segment W.view p) ack.val then
            TcpSpec.duplicateAck t.congestion a.choice (t.sndNext - t.sndUna).toNat
              (!t.sackEnabled ||
                TcpSpec.newSackInfo (TcpSpec.currentBoard t)
                  (TcpSpec.peerSackBlocks t (segment W.view p)) ||
                (!t.sackPeer && !(t.sackReported || TcpSpec.sackOption (segment W.view p))))
          else t.congestion := by
      by_cases d : TcpSpec.isDuplicateAck t (segment W.view p) ack.val = true
      · obtain ⟨i, hi, hiv⟩ := TableProofs.ok_of_spec (sub0_spec s.tcb.snd_next s.tcb.snd_una)
        obtain ⟨c, hcn, hcv⟩ := TableProofs.ok_of_spec
          (duplicate_ack_spec s.tcb.congestion s.choice i (!s.tcb.sack_enabled || fresh ||
              !s.tcb.sack_peer && (!s.tcb.sack_reported && decide (p.options.sack_len.val = 0)))
            fmss fcwnd fdup flim)
        refine ⟨c, by simp only [d, ↓reduceIte, hi, hcn, bind_ok], ?_⟩
        simp only [d, ↓reduceIte]
        rw [hcv, hc, hch, hallow]
        congr 1
        omega
      · simp only [d, Bool.false_eq_true, ↓reduceIte]
        exact ⟨_, rfl, hc⟩
    let tc' : control.Tcb := { s.tcb with
      congestion := c, sack_reported := (s.tcb.sack_reported || (p.options.sack_len != 0#u8)) }
    refine ⟨{ s with tcb := tc', peer := sb' }, ?_, ?_⟩
    · unfold rules.Tcp.ack_advance
      simp [hsb]
      rw [hdup]
      simp only [adv', ↓reduceIte, bind_ok]
      rw [hcn]
      simp only [bind_ok, hloop]
      rfl
    · rw [ackAdvance_stays t a.choice (segment W.view p) ack.val adv]
      have r1 := mid1.body.tcb
      have r' : TcbRel tc' { recorded t (segment W.view p) with
          congestion := if TcpSpec.isDuplicateAck t (segment W.view p) ack.val then
              TcpSpec.duplicateAck t.congestion a.choice (t.sndNext - t.sndUna).toNat
                (!t.sackEnabled ||
                  TcpSpec.newSackInfo (TcpSpec.currentBoard t)
                    (TcpSpec.peerSackBlocks t (segment W.view p)) ||
                  (!t.sackPeer && !(t.sackReported || TcpSpec.sackOption (segment W.view p))))
            else t.congestion,
          sackReported := t.sackReported || TcpSpec.sackOption (segment W.view p) } :=
        { r1 with congestion := hcv, sackReported := hrep }
      have k : Keeps (recorded t (segment W.view p))
          { recorded t (segment W.view p) with
            congestion := if TcpSpec.isDuplicateAck t (segment W.view p) ack.val then
                TcpSpec.duplicateAck t.congestion a.choice (t.sndNext - t.sndUna).toNat
                  (!t.sackEnabled ||
                    TcpSpec.newSackInfo (TcpSpec.currentBoard t)
                      (TcpSpec.peerSackBlocks t (segment W.view p)) ||
                    (!t.sackPeer && !(t.sackReported || TcpSpec.sackOption (segment W.view p))))
              else t.congestion,
            sackReported := t.sackReported || TcpSpec.sackOption (segment W.view p) } := by
        constructor <;> rfl
      exact mid_tcb mid1 r' k (SendShape.keep k rfl)

#print axioms mid_peer
#print axioms ackAdvance_stays
#print axioms sack_len_ne
#print axioms ack_advance_mid

end TcpEngineRefines
