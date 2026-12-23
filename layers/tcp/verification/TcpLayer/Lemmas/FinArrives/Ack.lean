import TcpLayer.Effect.Arrive.ArriveOpenGeneralWith
import TcpLayer.Effect.Arrive.ArriveAckWith
import TcpLayer.Effect.Arrive.AcceptAck
import TcpLayer.Effect.Arrive.AfterAck
import TcpLayer.Effect.Arrive.TakeWindow
import TcpLayer.Effect.Arrive.UpdateWindowScaled
import TcpLayer.Effect.Arrive.Acceptable
import TcpLayer.Effect.Arrive.PawsRejects
import TcpLayer.Effect.Arrive.PawsRejectsFields
import TcpLayer.Effect.Alive.Heard
import TcpLayer.Effect.Alive.IdleOn
import TcpLayer.Effect.User.SynAckUnsent
import TcpLayer.Effect.Seq.Sub0

/-! # The general path on a FIN-WAIT-2 row, up to the text

`general_takes_fin`: `arrive_open_general_with`, with no SACK blocks and no CE mark, on a
FIN-WAIT-2 row for a segment with FIN and ACK (neither SYN, RST, URG nor CWR), at RCV.NXT,
acknowledging SND.UNA, with no text. The checks pass (RFC 9293 3.10.7.4: acceptable, no
RST, no SYN, ACK set); `arrive_ack_with` takes the ACK of SND.UNA: no `ack_of_syn` (our SYN
is acknowledged), nothing acknowledged, not a duplicate ACK (it carries a FIN), the send
window updated by `take_window` (`windowed`), the idle probe off, no state change in
`after_ack`; `heard` with keep-alives off and none outstanding keeps the row; then the text
step `arrive_text` on `windowed`, and what the row owes. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerFinArrives

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The row with the segment's window noted (`accept_ack`'s first steps): MAX.SND.WND raised
to `offered`, `recovery_exit` cleared, the received window recorded. -/
abbrev noted (c : conn.Conn B E) (offered : U64) (window : U16) : conn.Conn B E :=
  TcpEffect.acceptAckRxWindow (TcpEffect.acceptAckStart c offered) window

/-- The row after `take_window` for an ACK of SND.UNA at RCV.NXT. -/
abbrev windowed (c : conn.Conn B E) (offered : U64) (window : U16) : conn.Conn B E :=
  TcpEffect.updateWindowScaled (noted c offered window) c.incarnation.recv.next
    c.incarnation.send.una offered

/-- `take_window` for an ACK that acknowledges nothing: the window update, nothing more. -/
theorem take_window_same (x : conn.Conn B E) (position una window : U64)
    (open_ : x.incarnation.send.window ≠ 0#u64) :
    arrive.Conn.take_window iR iM eR eM x position una una window =
      ok (TcpEffect.updateWindowScaled x position una window) := by
  have update := TcpEffect.update_window_scaled_eq iR iM eR eM x position una window
  apply (TcpEffect.take_window_effect iR iM eR eM x position una una window _).mpr
  cases newer : TcpEffect.updateWindowNewer x position una with
  | true =>
    exact .matched update (by simp only [TcpEffect.updateWindowScaled, newer, ↓reduceIte])
      (by simp only [TcpEffect.updateWindowScaled, newer, ↓reduceIte])
  | false =>
    have kept : TcpEffect.updateWindowScaled x position una window = x := by
      simp only [TcpEffect.updateWindowScaled, newer, Bool.false_eq_true, ↓reduceIte]
    rw [kept] at update ⊢
    by_cases same : x.incarnation.send.wl1 = position ∧ x.incarnation.send.wl2 = una
    · exact .matched update same.1 same.2
    · have stale : x.incarnation.send.wl1 ≠ position ∨ x.incarnation.send.wl2 ≠ una := by
        by_cases h : x.incarnation.send.wl1 = position
        · exact Or.inr (fun h' => same ⟨h, h'⟩)
        · exact Or.inl h
      have diff : una - una = ok 0#u64 := by
        obtain ⟨d, run, value, -⟩ := Library.ok_of_spec (UScalar.sub_spec (x := una) (y := una) (Nat.le_refl _))
        rw [run]
        exact congrArg ok (UScalar.eq_of_val_eq (by rw [value]; simp))
      have sub0 : seq.sub0 x.incarnation.send.window 0#u64 = ok x.incarnation.send.window := by
        rw [TcpEffect.sub0_eq]
        exact congrArg ok (UScalar.eq_of_val_eq (by rw [Library.u64_saturating_sub_val]; simp))
      exact .shrunk_nonzero update stale diff sub0 open_

/-- `arrive_open_general_with` on a FIN-WAIT-2 row for a FIN with ACK of SND.UNA at RCV.NXT and
no text, up to `arrive_text`: the row it answers is what `arrive_text` makes of `windowed`, with
`owes` raised when that row owes a segment. -/
theorem general_takes_fin {c row5 : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    {offered u : U64}
    (state : c.incarnation.state = .FinWait2) (idle : c.incarnation.idle = .Off)
    (keepAlive : c.incarnation.last_keep_alive = seq.FAR)
    (stamps : c.incarnation.agreed.stamps = .Off) (ecn : c.incarnation.agreed.ecn = .Off)
    (unaMax : c.incarnation.send.una.val ≤ c.incarnation.send.max.val)
    (room : c.incarnation.recv.next.val < c.incarnation.recv.edge.val)
    (sending : c.incarnation.send.window ≠ 0#u64)
    (rst : arrive.has sg.flags arrive.RST = ok false) (syn : arrive.has sg.flags arrive.SYN = ok false)
    (ack : arrive.has sg.flags arrive.ACK = ok true) (urg : arrive.has sg.flags arrive.URG = ok false)
    (fin : arrive.has sg.flags arrive.FIN = ok true) (cwr : arrive.has sg.flags arrive.CWR = ok false)
    (empty : sg.text = 0#usize)
    (atSeq : seq.lift_seq c.incarnation.recv.next sg.seq = ok c.incarnation.recv.next)
    (atAck : seq.lift_seq c.incarnation.send.una sg.ack = ok c.incarnation.send.una)
    (shifted : core.convert.num.FromU64U16.from sg.window <<< c.incarnation.agreed.send_shift =
      ok offered)
    (opened : offered ≠ 0#u64)
    (text : arrive.Conn.arrive_text iR iM eR eM (windowed c offered sg.window) sg bytes = ok row5)
    (live : row5.incarnation.state ≠ .Closed)
    (unsent : conn.Conn.unsent iR iM eR eM row5 = ok u) :
    arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes
        (Array.repeat 4#usize { left := 0#u32, right := 0#u32 }) 0#u8 false =
      ok (.None, if TcpEffect.moreOwed row5 u then { row5 with owes := true } else row5) := by
  -- the checks
  have length : arrive.segment_length sg = ok 1#u64 := by
    unfold arrive.segment_length
    rw [syn, fin]
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, lift, empty]
    obtain ⟨s, sRun, sVal⟩ := Library.ok_of_spec
      (UScalar.add_spec (x := UScalar.cast .U64 (0#usize)) (y := 0#u64) (by scalar_tac))
    rw [sRun, bind_ok]
    obtain ⟨t, tRun, tVal⟩ := Library.ok_of_spec
      (UScalar.add_spec (x := s) (y := 1#u64) (by scalar_tac))
    rw [tRun]
    exact congrArg ok (UScalar.eq_of_val_eq (by rw [tVal, sVal]; simp))
  set wn := core.num.U64.saturating_sub c.incarnation.recv.edge c.incarnation.recv.next with hwn
  have wnPos : 0 < wn.val := by rw [hwn, Library.u64_saturating_sub_val]; omega
  have accepted : arrive.acceptable c.incarnation.recv.next wn sg.seq 1#u64 = ok true := by
    rw [TcpEffect.acceptable_eq, atSeq, bind_ok]
    have one : (1#u64 = 0#u64) = False := by simp
    have zero : core.num.U64.saturating_sub c.incarnation.recv.next c.incarnation.recv.next = 0#u64 :=
      UScalar.eq_of_val_eq (by rw [Library.u64_saturating_sub_val]; simp)
    simp only [one, ↓reduceIte, zero]
    have a : (0#u64 < wn) = True := by simp only [eq_iff_iff, iff_true]; exact wnPos
    have b : (0#u64 < 1#u64) = True := by simp only [eq_iff_iff, iff_true]; decide
    simp only [a, b, decide_true, Bool.and_self]
  have checks : TcpEffect.OpenChecks iR iM eR eM c sg
      ⟨false, 1#u64, false, wn, true, c.incarnation.recv.next, false, true, false⟩ :=
    { readRst := rst
      synAckUnsent := by
        rw [TcpEffect.syn_ack_unsent_eq]
        unfold TcpEffect.synAckUnsent
        rw [state]
      segmentLength := length
      pawsRejects := (TcpEffect.paws_rejects_eq iR iM eR eM c sg).trans
        (TcpEffect.paws_rejects_fields_of_run iR iM eR eM (.off rst stamps))
      receiveWindow := rfl
      acceptable := accepted
      liftSeq := atSeq
      readSyn := syn
      readAck := ack
      readUrg := urg }
  -- `arrive_ack_with`: `accept_ack` on the row as it came
  have notTw : c.incarnation.state ≠ .TimeWait := by rw [state]; exact conn.State.noConfusion
  have finBit : (sg.flags &&& arrive.FIN) ≠ 0#u8 := by
    intro zero
    rw [TcpLayerHas.has_eq, zero] at fin
    cases Library.ok_inj fin
  have windowRun : arrive.Conn.take_window iR iM eR eM
      (TcpEffect.acceptAckRxWindow (TcpEffect.acceptAckStart c offered) sg.window)
      c.incarnation.recv.next c.incarnation.send.una c.incarnation.send.una offered =
      ok (windowed c offered sg.window) :=
    take_window_same iR iM eR eM _ _ _ _ sending
  have windowOpen : (windowed c offered sg.window).incarnation.send.window ≠ 0#u64 := by
    unfold windowed TcpEffect.updateWindowScaled
    split
    · exact opened
    · exact sending
  have idleOff : alive.Conn.idle_on iR iM eR eM (windowed c offered sg.window) = ok false :=
    TcpLayerIdleOn.idle_on_of_off iR iM eR eM (by
      unfold windowed TcpEffect.updateWindowScaled; split <;> exact idle)
  have afterAck : arrive.Conn.after_ack iR iM eR eM (windowed c offered sg.window) =
      ok (.Go, windowed c offered sg.window) :=
    TcpEffect.after_ack_of_run iR iM eR eM (.unchanged (Or.inr (by
      have s : (windowed c offered sg.window).incarnation.state = .FinWait2 := by
        unfold windowed TcpEffect.updateWindowScaled; split <;> exact state
      rw [s]
      exact ⟨conn.State.noConfusion, conn.State.noConfusion, conn.State.noConfusion⟩)))
  have acceptRun : arrive.Conn.accept_ack iR iM eR eM c sg
      (Array.repeat 4#usize { left := 0#u32, right := 0#u32 }) 0#u8 c.incarnation.send.una =
      ok (.Go, windowed c offered sg.window) :=
    TcpEffect.accept_ack_of_run iR iM eR eM (.active ((TcpEffect.offeredBy_of_no_syn c sg
      (Library.ok_inj ((TcpLayerHas.has_eq _ _).symm.trans syn))).trans shifted) notTw (.skip (Or.inl rfl))
      (.plain (Or.inl ecn)) (.keep (Or.inl (Nat.le_refl _)) (Or.inr (Or.inr (Or.inl finBit))))
      (.keep (Or.inl rfl)) (.take (Nat.le_refl _) unaMax atSeq windowRun)
      (.keep ⟨sending, windowOpen⟩) (.off idleOff) afterAck)
  have ackRun : arrive.Conn.arrive_ack_with iR iM eR eM c sg
      (Array.repeat 4#usize { left := 0#u32, right := 0#u32 }) 0#u8 =
      ok (.Go, windowed c offered sg.window) :=
    TcpEffect.arrive_ack_with_of_run iR iM eR eM (.accept atAck
      (TcpEffect.AckInside.of_una_le (Nat.le_refl _) unaMax)
      (fun h => by rw [state] at h; cases h.1)
      (.kept (fun due => Nat.lt_irrefl _ due.2)) acceptRun)
  -- the `Go` tail
  have heard : alive.Conn.heard iR iM eR eM (windowed c offered sg.window)
      (windowed c offered sg.window).now = ok (windowed c offered sg.window) :=
    TcpLayerHeard.heard_off_far iR iM eR eM _ _
      (by unfold windowed TcpEffect.updateWindowScaled; split <;> exact idle)
      (by unfold windowed TcpEffect.updateWindowScaled; split <;> exact keepAlive)
  have mark : TcpEffect.GoMark iR iM eR eM (windowed c offered sg.window) false true false
      (windowed c offered sg.window) := by
    have m := TcpEffect.GoMark.unmarked (iR := iR) (iM := iM) (eR := eR) (eM := eM)
      (row3 := windowed c offered sg.window) (ce := false) (acc := true) (cwr := false) (Or.inl rfl)
    rwa [TcpEffect.ecnCleared_no_cwr] at m
  apply (TcpEffect.arrive_open_general_with_effect iR iM eR eM c sg bytes _ _ false _ _).mpr
  exact .go checks rfl rfl rfl rfl ackRun
    (.run heard (.kept (Or.inr (by
        unfold windowed TcpEffect.updateWindowScaled; split <;> exact stamps)))
      cwr mark syn rfl text (.live live unsent))

end TcpLayerFinArrives
