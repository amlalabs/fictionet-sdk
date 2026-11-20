import TcpEngineRefines.Receive.ReceiveFin
import TcpEngineRefines.Receive.ReceiveText
import TcpEngineRefines.Receive.Urgent
import TcpEngineSpec.Window
import TcpEngineSpec.ReassemblyWork
import TcpEngineRefines.FinishScan
import TcpEngineRefines.Receive.AckNeed
import TcpEngineRefines.Contracts

/-! # Receiving a segment's data (`receive_data`, `TcpSpec.receiveData`)

RFC 9293 section 3.10.7.4, sixth to eighth steps: the urgent pointer, then
the text, then the FIN. A FIN inside the honored window first cuts the held
text at its position (text past the FIN is not part of the stream) and is
held at the lower of its position and an earlier held FIN. The effects keep
the spec's order: the urgent notice, then the end-of-stream notice.

`receive_data_mid` composes `receive_urgent_mid`, the FIN cut
(`drop_from_refines`), `receive_text_mid` and `receive_fin_mid`. The text
step moves RCV.NXT by at most the honored window, so the FIN step needs one
more window of room below the engine's word than `Positions` gives
(`slack`).
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open fictionet_engine_tcp

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- `receiveUrgent` changes RCV.UP and nothing else of the TCB. -/
theorem receiveUrgent_form (t : TcpSpec.Tcb) (p : TcpSpec.Segment) :
    ∃ q, (TcpSpec.receiveUrgent t p).1 = { t with rcvUp := q } := by
  unfold TcpSpec.receiveUrgent
  split
  · exact ⟨t.rcvUp, rfl⟩
  · dsimp only
    split
    · exact ⟨t.rcvUp, rfl⟩
    · split
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩

/-- `receiveText` leaves the send side. -/
theorem receiveText_send (t : TcpSpec.Tcb) (p : TcpSpec.Segment) :
    (TcpSpec.receiveText t p).1.sndNext = t.sndNext ∧ (TcpSpec.receiveText t p).1.sndUna = t.sndUna ∧
      (TcpSpec.receiveText t p).1.sndWindow = t.sndWindow ∧
      (TcpSpec.receiveText t p).1.sendCapacity = t.sendCapacity := by
  unfold TcpSpec.receiveText
  split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩

/-- The positions after the text step: RCV.NXT moves right inside the
honored window, which only shrinks, and the send side stays. -/
theorem receiveText_positions (t : TcpSpec.Tcb) (p : TcpSpec.Segment) (pos : Positions t)
    (slack : t.rcvNext + 2 ^ 33 < 2 ^ 63) (wf : t.WindowWf) :
    Positions (TcpSpec.receiveText t p).1 := by
  obtain ⟨-, -, fits, held⟩ := wf
  obtain ⟨-, -, edge, ge, le, -⟩ := TcpSpec.receiveText_window t p fits held
  obtain ⟨-, -, -, -, scale, -⟩ := TcpSpec.receiveText_frame t p
  obtain ⟨snd, una, wnd, cap⟩ := receiveText_send t p
  have e1 := TcpSpec.honoredWindow_edge t
  have e2 := TcpSpec.honoredWindow_edge (TcpSpec.receiveText t p).1
  rw [edge] at e2
  have w := pos.window
  refine ⟨by have := pos.base; omega, by omega, ?_, by rw [scale]; exact pos.scale,
    by rw [cap]; exact pos.sendCapacity, by rw [snd, cap]; exact pos.sendEnd,
    by rw [una, wnd]; exact pos.sendWindow, by rw [wnd]; exact pos.peerWindow⟩
  have : TcpSpec.honoredWindow (TcpSpec.receiveText t p).1 ≤ TcpSpec.honoredWindow t := by
    omega
  omega

/-- The ACK need of `join` is the spec's. -/
theorem join_spec (x y : rules.AckNeed) :
    ∃ z, rules.join x y = ok z ∧ ackNeed z = (ackNeed x).join (ackNeed y) := by
  cases x <;> cases y <;> exact ⟨_, rfl, rfl⟩

/-- The FIN cut keeps the held text well formed: what is kept lies below
the FIN, and so below the lower of it and an earlier held FIN. -/
theorem cut_heldWf (t : TcpSpec.Tcb) (q : Option Int) (P : Int) (wf : t.HeldWf) :
    ({ t with
        rcvUp := q,
        heldFin := some (min P (t.heldFin.getD P)),
        held := t.held.filter (fun e => decide (e.1 < P)) } : TcpSpec.Tcb).HeldWf := by
  obtain ⟨nodup, inside, below⟩ := wf
  refine ⟨((List.filter_sublist).map Prod.fst).nodup nodup, ?_, ?_⟩
  · intro e he
    exact inside e (List.mem_of_mem_filter he)
  · intro f hf e he
    simp only [Option.some.injEq] at hf
    have hP : e.1 < P := by simpa using (List.mem_filter.mp he).2
    subst hf
    cases hh : t.heldFin with
    | none => simp only [Option.getD_none, min_self]; exact hP
    | some g =>
      have := below g hh e (List.mem_of_mem_filter he)
      simp only [Option.getD_some]
      omega

/-- `receive_urgent` of a segment without URG leaves the engine as it is,
so `receive_data` calls it only with URG. -/
theorem receive_urgent_plain (W : World B S)
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (p : types.Segment B)
    (h : p.flags.val.testBit 5 = false) :
    rules.TcpConnection.receive_urgent W.asRef W.asMut W.clone W.services s p = ok s := by
  unfold rules.TcpConnection.receive_urgent
  rw [has_urg]
  simp [h]

/-- RFC 9293 section 3.10.7.4, eighth step: a segment without FIN, with no
FIN held, changes nothing and needs no ACK, so `receive_data` runs the FIN
step only for a FIN arriving or held. -/
theorem receiveFin_quiet (t : TcpSpec.Tcb) (p : TcpSpec.Segment) (hf : p.fin = false)
    (hh : t.heldFin = none) : TcpSpec.receiveFin t p = (t, [], .none) := by
  unfold TcpSpec.receiveFin
  simp [hf, hh]

theorem join_none (x : TcpSpec.AckNeed) : x.join .none = x := by
  cases x <;> rfl

/-- RFC 9293 section 3.10.7.4, sixth to eighth steps
(`TcpSpec.receiveData`), both sides: `receive_data` returns normally, its
ACK need is the spec's, and the engine after it is the spec TCB after it,
with the urgent notice and then the end-of-stream notice staged when the
spec emits them.

The premises are those of the parts it runs: the positions, with one more
honored window of room for RCV.NXT (`slack`: the text step moves it by at
most that before the FIN step lifts the segment's sequence number around
it); the receive window well formed; the readable states before the
peer's FIN; the delayed-ACK counts inside the word; the segment's slices
formed with their lengths exact; and room for the notices it stages. -/
theorem receive_data_room (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} (mid : Mid W s a t rel fx)
    (pos : Positions t) (slack : t.rcvNext + 2 ^ 33 < 2 ^ 63) (wf : t.WindowWf)
    (opened : TcpSpec.readable t.state = true → t.peerFin = false)
    (counts : t.unackedBytes < 2 ^ 62 ∧ t.localMss < 2 ^ 62)
    (p : types.Segment B) (f : Formed W.view (payloadOctets p.payload))
    (exact : PayloadExact W.view p.payload)
    (room : (fx ++ (TcpSpec.receiveData t (segment W.view p)).2.1).length ≤ 24) :
    ∃ need s', rules.TcpConnection.receive_data W.asRef W.asMut W.clone W.services s p = ok (need, s') ∧
      ackNeed need = (TcpSpec.receiveData t (segment W.view p)).2.2 ∧
      Mid W s' a (TcpSpec.receiveData t (segment W.view p)).1 rel
        (fx ++ (TcpSpec.receiveData t (segment W.view p)).2.1) := by
  have r := mid.body.tcb
  set seg := segment W.view p with hseg
  have hsyn : seg.syn = p.flags.val.testBit 1 := rfl
  have hfin : seg.fin = p.flags.val.testBit 0 := rfl
  have hseq : seg.seq = seq p.seq := rfl
  have hlen : seg.data.length = (payload W.view p.payload).length := rfl
  have hrn : (s.tcb.rcv_next.val : Int) = t.rcvNext + 2 ^ 32 := r.rcvNext
  have hb := pos.base
  have hrh := pos.rcvHigh
  have hwin := pos.window
  -- The FIN's position, as `receive_fin` computes it.
  obtain ⟨honored, hw, hwv⟩ := honored_window_spec r
  obtain ⟨i, hi, hiv⟩ := rcv_lift_rpos_spec W s r ⟨pos.base, pos.rcvHigh⟩ p.seq
  unfold rpos at hiv
  have range := TcpSpec.liftSeq_range t.rcvNext (seq p.seq)
  obtain ⟨n, hn, hnv⟩ := text_length_spec W p exact
  have hnlt := longText_lt (payload W.view p.payload).length
  obtain ⟨first, hf, hfv⟩ := add_ok i (if p.flags.val.testBit 1 then 1#u64 else 0#u64)
    (by rw [bit_val]; split <;> omega)
  obtain ⟨finPos, hp, hpv⟩ := add_ok first n (by rw [hfv, hnv, bit_val]; split <;> omega)
  set P : Int := TcpSpec.liftSeq t.rcvNext seg.seq + (if seg.syn then 1 else 0) + seg.data.length
    with hP
  have hwindow : (s.tcb.rcv_next.val ≤ finPos.val ∧
      finPos.val < s.tcb.rcv_next.val + honored.val) ↔
      TcpSpec.inWindow t.rcvNext (TcpSpec.honoredWindow t) P := by
    unfold TcpSpec.inWindow
    rw [hP, hseq, hsyn, hlen]
    rcases longText_cases (payload W.view p.payload).length with h | ⟨h1, h2, h3⟩
    · rw [hpv, hfv, hnv, h, bit_val, hwv]
      split <;> omega
    · rw [hpv, hfv, hnv, bit_val, hwv]
      split <;> omega
  have hprecise : TcpSpec.inWindow t.rcvNext (TcpSpec.honoredWindow t) P → rpos finPos P := by
    intro h
    unfold TcpSpec.inWindow at h
    rw [hP, hseq, hsyn, hlen] at h
    unfold rpos
    rw [hP, hseq, hsyn, hlen, hpv, hfv, hnv, bit_val]
    rcases longText_cases (payload W.view p.payload).length with e | ⟨h1, h2, h3⟩
    · rw [e]; split <;> omega
    · split at h <;> omega
  -- The urgent pointer.
  obtain ⟨s1, h1, m1⟩ := receive_urgent_room W mid pos p (by
    obtain ⟨rest, hrest⟩ : ∃ rest, (TcpSpec.receiveData t seg).2.1 =
        (TcpSpec.receiveUrgent t seg).2 ++ rest := ⟨_, rfl⟩
    rw [hrest] at room
    rw [← hseg]
    simp only [List.length_append] at room ⊢
    omega)
  obtain ⟨q, hq⟩ := receiveUrgent_form t seg
  set u := TcpSpec.receiveUrgent t seg with hu
  have hu2 : u.2.length ≤ 1 := (TcpSpec.Work.receiveUrgent_receive t seg).2.2.2
  have r1 := m1.body.tcb
  have wv1 := m1.body.window
  have hst1 : state s1.tcb.state = t.state := by rw [r1.state, hq]
  -- The FIN cut.
  set cut : Bool := seg.fin && TcpSpec.readable t.state &&
    decide (TcpSpec.inWindow t.rcvNext (TcpSpec.honoredWindow t) P) with hcut
  set primed : TcpSpec.Tcb := if cut then
      { u.1 with
        heldFin := some (min P (t.heldFin.getD P)),
        held := u.1.held.filter (fun e => decide (e.1 < P)) }
    else u.1 with hprimed
  have hD : TcpSpec.receiveData t seg =
      ((TcpSpec.receiveFin (TcpSpec.receiveText primed seg).1 seg).1,
        u.2 ++ (TcpSpec.receiveFin (TcpSpec.receiveText primed seg).1 seg).2.1,
        (TcpSpec.receiveText primed seg).2.join
          (TcpSpec.receiveFin (TcpSpec.receiveText primed seg).1 seg).2.2) := rfl
  have hcond : ((p.flags.val.testBit 0 && TcpSpec.readable (state s1.tcb.state)) &&
      decide (s.tcb.rcv_next.val ≤ finPos.val ∧
        finPos.val < s.tcb.rcv_next.val + honored.val)) = cut := by
    rw [hst1, ← hfin, hcut, Bool.eq_iff_iff]
    simp [hwindow, Bool.and_assoc]
  -- The engine after the cut is the primed spec TCB, which agrees with `t`
  -- on everything but RCV.UP, the held FIN and the held text.
  obtain ⟨o, w, hkeep, hcutR, mp⟩ : ∃ (o : Option U64) (w : receive.Window RECV RECV_WORDS),
      (cut = false → o = s1.tcb.held_fin ∧ w = s1.window) ∧
      (cut = true → ∃ i3, o = some i3 ∧ receive.Window.drop_from s1.window finPos = ok w ∧
        (s.tcb.held_fin = none → i3 = finPos) ∧
        (∀ f, s.tcb.held_fin = some f → control.min64 finPos f = ok i3)) ∧
      Mid W { s1 with tcb := { s1.tcb with held_fin := o }, window := w } a primed rel
        (fx ++ u.2) := by
    cases hc : cut
    · refine ⟨s1.tcb.held_fin, s1.window, fun _ => ⟨rfl, rfl⟩, (fun h => nomatch h), ?_⟩
      have e : primed = u.1 := by rw [hprimed, hc]; rfl
      rw [e]
      exact m1
    · have hparts := hc
      rw [hcut] at hparts
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hparts
      have hrd : TcpSpec.readable t.state = true := hparts.1.2
      have hpos : rpos finPos P := hprecise hparts.2
      have pf : t.peerFin = false := opened hrd
      -- The held FIN's new engine value.
      have held := fin_option_view r.heldFin
      obtain ⟨i3, hnone, hsome, hi3v⟩ : ∃ i3 : U64,
          (s.tcb.held_fin = none → i3 = finPos) ∧
          (∀ f, s.tcb.held_fin = some f → control.min64 finPos f = ok i3) ∧
          rpos i3 (min P (t.heldFin.getD P)) := by
        cases he : s.tcb.held_fin with
        | none =>
          have ht : t.heldFin = none := by rw [held, he]; rfl
          refine ⟨finPos, fun _ => rfl, (fun f hf => nomatch hf), ?_⟩
          rw [ht, Option.getD_none, min_self]
          exact hpos
        | some old =>
          have ht : t.heldFin = some ((old.val : Int) - 2 ^ 32) := by rw [held, he]; rfl
          obtain ⟨m, hm, hmv⟩ := TableProofs.ok_of_spec (min64_spec finPos old)
          refine ⟨m, (fun h => nomatch h), fun f hf => by
            simp only [Option.some.injEq] at hf; rw [← hf]; exact hm, ?_⟩
          rw [ht, Option.getD_some]
          unfold rpos at hpos ⊢
          rw [hmv]
          push_cast
          omega
      -- The window's cut.
      have hnext := wv1.next
      have hready := wv1.ready
      rw [hq] at hnext hready
      simp only [pf, Bool.false_eq_true, ↓reduceIte, add_zero] at hnext
      have hrl : s1.window.ready.val = t.ready.length := by
        rw [← hready]; simp [readyList]
      have fits := wf.2.2.1
      unfold TcpSpec.Tcb.WindowFits at fits
      have recvFits := mid.body.recvFits
      unfold nextPos at hnext
      have hfrom : finPos.val ≤ s1.window.start.val + RECV.val := by
        unfold rpos at hpos
        have := hparts.2
        unfold TcpSpec.inWindow at this
        omega
      obtain ⟨w', hd, sh', re', hr', hn', hh'⟩ :=
        drop_from_refines s1.window wv1.shape wv1.runs finPos hfrom
      refine ⟨some i3, w', (fun h => nomatch h), fun _ => ⟨i3, rfl, hd, hnone, hsome⟩, ?_⟩
      · have ep : primed = { u.1 with
            heldFin := some (min P (t.heldFin.getD P)),
            held := u.1.held.filter (fun e => decide (e.1 < P)) } := by
          rw [hprimed, hc]; rfl
        rw [ep]
        have rt : TcbRel { s1.tcb with held_fin := some i3 }
            { u.1 with
              heldFin := some (min P (t.heldFin.getD P)),
              held := u.1.held.filter (fun e => decide (e.1 < P)) } :=
          { r1 with
            heldFin := fun z => by
              simp only [Option.some.injEq, exists_eq_left']
              unfold rpos at hi3v ⊢
              omega }
        have pred : (fun e : Int × UInt8 => decide (e.1 < ((finPos.val : Nat) : Int) - 2 ^ 32)) =
            (fun e => decide (e.1 < P)) := by
          funext e
          unfold rpos at hpos
          rw [hpos]
          congr 1
          simp only [add_sub_cancel_right]
        have wv : WindowView w'
            { u.1 with
              heldFin := some (min P (t.heldFin.getD P)),
              held := u.1.held.filter (fun e => decide (e.1 < P)) } :=
          ⟨sh', re', by rw [hn']; exact wv1.next, by rw [hr']; exact wv1.ready,
            by rw [hh', pred]; exact wv1.held.filter _⟩
        have k : KeepsRecv u.1
            { u.1 with
              heldFin := some (min P (t.heldFin.getD P)),
              held := u.1.held.filter (fun e => decide (e.1 < P)) } := by
          constructor <;> rfl
        exact mid_recv m1 rt wv k (SendShape.keepRecv k rfl)
  -- What the text step reads of the primed TCB.
  have hform : primed = { t with
      rcvUp := q,
      heldFin := primed.heldFin,
      held := primed.held } := by
    rw [hprimed]
    cases cut <;> simp [hq]
  have posP : Positions primed := by
    rw [hform]
    exact ⟨pos.base, pos.rcvHigh, pos.window, pos.scale, pos.sendCapacity, pos.sendEnd,
      pos.sendWindow, pos.peerWindow⟩
  have wfP : primed.WindowWf := by
    obtain ⟨scale, honoredLe, fitsT, heldT⟩ := wf
    have heldP : primed.HeldWf := by
      cases hc : cut
      · have e : primed = { t with rcvUp := q } := by rw [hprimed, hc, hq]; rfl
        rw [e]
        exact heldT
      · have e : primed = { t with
            rcvUp := q,
            heldFin := some (min P (t.heldFin.getD P)),
            held := t.held.filter (fun e => decide (e.1 < P)) } := by
          rw [hprimed, hc, hq]; rfl
        rw [e]
        exact cut_heldWf t q P heldT
    rw [hform] at heldP ⊢
    exact ⟨scale, honoredLe, fitsT, heldP⟩
  have openedP : TcpSpec.readable primed.state = true → primed.peerFin = false := by
    rw [hform]; exact opened
  have countsP : primed.unackedBytes < 2 ^ 62 ∧ primed.localMss < 2 ^ 62 := by
    rw [hform]; exact counts
  have slackP : primed.rcvNext + 2 ^ 33 < 2 ^ 63 := by
    rw [hform]; exact slack
  -- The text, then the FIN.
  obtain ⟨need1, s2, h2, hn1, m2⟩ := receive_text_mid W mp posP wfP openedP countsP p f exact
  have posV := receiveText_positions primed seg posP slackP wfP
  obtain ⟨need2, s3, h3, hn2, m3⟩ :=
    receive_fin_room W m2 posV p exact (by
      rw [hD] at room
      rw [← hseg]
      simp only [List.length_append] at room ⊢
      omega)
  obtain ⟨need, hj, hjv⟩ := join_spec need1 need2
  have hheld := fin_option_view m2.body.tcb.heldFin
  cases hfb : p.flags.val.testBit 0
  · -- No FIN: no cut, the urgent step only with URG, and the FIN step only
    -- with a FIN held.
    have hc : cut = false := by
      rw [hcut, hfin, hfb, Bool.false_and, Bool.false_and]
    obtain ⟨ho, hw'⟩ := hkeep hc
    subst ho hw'
    have hU : (if p.flags.val.testBit 5 = true then
        rules.TcpConnection.receive_urgent W.asRef W.asMut W.clone W.services s p else ok s) = ok s1 := by
      cases hu : p.flags.val.testBit 5
      · rw [receive_urgent_plain W s p hu] at h1
        simpa using h1
      · simpa using h1
    cases hhf : s2.tcb.held_fin with
    | some f =>
      refine ⟨need, s3, ?_, ?_, ?_⟩
      · unfold rules.TcpConnection.receive_data
        simp only [has_fin, has_urg, hfb, bind_ok, Bool.false_eq_true, ↓reduceIte]
        rw [hU, bind_ok, bind_pair_ok h2]
        simp only [hhf, core.option.Option.is_some, Bool.false_or, Option.isSome_some,
          ↓reduceIte]
        rw [bind_pair_ok h3, hj, bind_ok]
      · rw [hD, hjv, hn1, hn2]
      · rw [hD, ← List.append_assoc]
        exact m3
    | none =>
      have hq : (TcpSpec.receiveText primed seg).1.heldFin = none := by
        rw [hheld, hhf]; rfl
      have hq2 := receiveFin_quiet _ seg (by rw [hfin, hfb]) hq
      refine ⟨need1, s2, ?_, ?_, ?_⟩
      · unfold rules.TcpConnection.receive_data
        simp only [has_fin, has_urg, hfb, bind_ok, Bool.false_eq_true, ↓reduceIte]
        rw [hU, bind_ok, bind_pair_ok h2]
        simp only [hhf, core.option.Option.is_some, Bool.false_or, Option.isSome_none,
          Bool.false_eq_true, ↓reduceIte]
      · rw [hD, hq2, hn1]
        exact (join_none _).symm
      · rw [hD, hq2, List.append_nil]
        exact m2
  · -- A FIN: the urgent step and the cut (`urgent_then_cut`), the text,
    -- then the FIN step.
    have hcond' : (TcpSpec.readable (state s1.tcb.state) &&
        decide (s.tcb.rcv_next.val ≤ finPos.val ∧
          finPos.val < s.tcb.rcv_next.val + honored.val)) = cut := by
      rw [← hcond, hfb, Bool.true_and]
    refine ⟨need, s3, ?_, ?_, ?_⟩
    · unfold rules.TcpConnection.receive_data rules.TcpConnection.urgent_then_cut
      simp only [has_fin, hfb, ↓reduceIte, hw, has_syn, bit_ok, hi, hf, hn, hp, h1,
        readable_state, bind_ok, in_window_ok s.tcb.rcv_next honored finPos (by omega), hcond',
        Bool.true_or]
      cases hc : cut
      · obtain ⟨ho, hw'⟩ := hkeep hc
        subst ho hw'
        simp only [Bool.false_eq_true, ↓reduceIte]
        have h2s : rules.TcpConnection.receive_text W.asRef W.asMut W.clone W.services s1 p =
            ok (need1, s2) := h2
        rw [bind_ok, bind_pair_ok h2s]
        rw [bind_pair_ok h3]
        rw [hj, bind_ok]
      · obtain ⟨i3, ho, hd, hnone, hsome⟩ := hcutR hc
        subst ho
        simp only [↓reduceIte]
        cases he : s.tcb.held_fin with
        | none =>
          rw [hnone he] at h2
          simp only [hd]
          rw [bind_ok, bind_ok, bind_ok]
          rw [bind_pair_ok h2]
          rw [bind_pair_ok h3]
          rw [hj, bind_ok]
        | some f =>
          simp only [hsome f he, hd]
          rw [bind_ok, bind_ok, bind_ok]
          rw [bind_pair_ok h2]
          rw [bind_pair_ok h3]
          rw [hj, bind_ok]
    · rw [hD, hjv, hn1, hn2]
    · rw [hD, ← List.append_assoc]
      exact m3

/-- `receive_data_room` with room for two staged notices. -/
theorem receive_data_mid (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} (mid : Mid W s a t rel fx)
    (pos : Positions t) (slack : t.rcvNext + 2 ^ 33 < 2 ^ 63) (wf : t.WindowWf)
    (opened : TcpSpec.readable t.state = true → t.peerFin = false)
    (counts : t.unackedBytes < 2 ^ 62 ∧ t.localMss < 2 ^ 62) (room : fx.length + 2 ≤ 24)
    (p : types.Segment B) (f : Formed W.view (payloadOctets p.payload))
    (exact : PayloadExact W.view p.payload) :
    ∃ need s', rules.TcpConnection.receive_data W.asRef W.asMut W.clone W.services s p = ok (need, s') ∧
      ackNeed need = (TcpSpec.receiveData t (segment W.view p)).2.2 ∧
      Mid W s' a (TcpSpec.receiveData t (segment W.view p)).1 rel
        (fx ++ (TcpSpec.receiveData t (segment W.view p)).2.1) :=
  receive_data_room W mid pos slack wf opened counts p f exact (by
    have h1 := (TcpSpec.Work.receiveUrgent_receive t (segment W.view p)).2.2.2
    obtain ⟨rest, hrest, h2⟩ : ∃ rest, (TcpSpec.receiveData t (segment W.view p)).2.1 =
        (TcpSpec.receiveUrgent t (segment W.view p)).2 ++ rest ∧ rest.length ≤ 1 :=
      ⟨_, rfl, receiveFin_effects _ _⟩
    rw [hrest]
    simp only [List.length_append]
    omega)

/-- Unit T11: `ReceiveDataContract`. `Inside` gives the positions, the
receive window well formed, the readable states before the peer's FIN and
the delayed-ACK counts; one more cycle of margin gives the room RCV.NXT
needs below the word (`slack`). -/
theorem receive_data_of (W : World B S) :
    ReceiveDataContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER := by
  intro s a n t fx p mid ins few clip room
  have i := ins.1
  have slack : t.rcvNext + 2 ^ 33 < 2 ^ 63 := by
    have w := i.within.2
    rw [TcpSpec.horizon_margin] at w
    have f := i.few
    unfold TcpSpec.innerSlack at f
    have spread : (n : Int) * 2 ^ 32 ≤ 6 * 2 ^ 32 :=
      Int.mul_le_mul_of_nonneg_right (by exact_mod_cast f) (by norm_num)
    omega
  have counts := i.counts
  exact receive_data_room W mid i.positions slack i.wf.2.2.1 i.readable
    ⟨counts.1, by have := counts.2.2; omega⟩ p clip.1 clip.2
    (by simp only [List.length_append]; exact room)

#print axioms receive_data_room
#print axioms receive_data_mid
#print axioms receive_data_of

/-! ## Holding a batch's ACKs (`hold_acks(true)`, `TcpSpec.holdAcks true`)

RFC 9293 section 3.10.7.4: while more arrivals of the batch wait, a bare
ACK is not sent but coalesced into the ACK_DUE deadline (due now), and a
segment that carries an ACK with text, SYN or FIN waits for the batch's
end. Everything else stays staged in order. -/

/-- `TcpSpec.holdAcks true` keeps an effect staged: anything but a segment
carrying an ACK and no RST. -/
def heldKeep : TcpSpec.Effect → Bool
  | .segment p => !p.ack.isSome || p.rst
  | _ => true

/-- The segment `TcpSpec.holdAcks true` defers, if any: one carrying an
ACK, no RST, and text, SYN or FIN. -/
def heldSegment : TcpSpec.Effect → Option TcpSpec.Segment
  | .segment p => if p.ack.isSome && !p.rst && !TcpSpec.bareAck (.segment p) then some p else none
  | _ => none

/-- The engine segment `hold_acks(true)` defers from a staged effect. -/
def heldDefer (view : B → Slice U8) : rules.Fx B → Option (types.Segment B)
  | .Segment p =>
    if heldKeep (.segment (segment view p)) || TcpSpec.bareAck (.segment (segment view p)) then none
    else some p
  | _ => none

/-- `held_class` of an effect: kept, a bare ACK, or deferred. -/
def heldCode (e : TcpSpec.Effect) : U8 :=
  if heldKeep e then rules.HOLD_KEEP
  else if TcpSpec.bareAck e then rules.HOLD_BARE else rules.HOLD_DEFER

theorem holdAcks_more (r : TcpSpec.Tcb × List TcpSpec.Effect × Bool) :
    TcpSpec.holdAcks true r =
      ({ r.1 with
          batchPending := true,
          deferredSegments := r.1.deferredSegments ++ r.2.1.filterMap heldSegment,
          ackDue := if r.2.1.any TcpSpec.bareAck then some r.1.now else r.1.ackDue },
        r.2.1.filter heldKeep, r.2.2) := rfl

theorem heldDefer_map (view : B → Slice U8) (L : List (rules.Fx B)) :
    (L.filterMap (heldDefer view)).map (segment view) = (L.map (effect view)).filterMap heldSegment := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    cases x with
    | Segment p =>
      simp only [List.filterMap_cons, List.map_cons, effect, heldDefer, heldSegment, heldKeep]
      by_cases ha : (segment view p).ack.isSome = true <;> by_cases hr : (segment view p).rst = true <;>
        by_cases hb : TcpSpec.bareAck (.segment (segment view p)) = true <;> simp [ha, hr, hb, ih]
    | Notice n => cases n <;> exact ih
    | _ => exact ih

theorem filter_heldKeep (view : B → Slice U8) (L : List (rules.Fx B)) :
    (L.filter (fun x => heldKeep (effect view x))).map (effect view) =
      (L.map (effect view)).filter heldKeep := by
  rw [List.filter_map]
  rfl

theorem keep_ne_bare : (rules.HOLD_BARE = rules.HOLD_KEEP) = False := by
  unfold rules.HOLD_BARE rules.HOLD_KEEP; simp

theorem keep_ne_defer : (rules.HOLD_DEFER = rules.HOLD_KEEP) = False := by
  unfold rules.HOLD_DEFER rules.HOLD_KEEP; simp

theorem bare_ne_defer : (rules.HOLD_DEFER = rules.HOLD_BARE) = False := by
  unfold rules.HOLD_DEFER rules.HOLD_BARE; simp

/-- One staged effect's class is `heldCode` of its view. -/
theorem held_class_spec (W : World B S)
    (X : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (i : Usize) (x : rules.Fx B)
    (hi : X.fx.val[i.val]? = some (some x))
    (exact : ∀ p, x = .Segment p → PayloadExact W.view p.payload) :
    rules.TcpConnection.held_class W.asRef W.asMut W.clone W.services X i = ok (heldCode (effect W.view x)) := by
  have lt : i.val < X.fx.val.length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hi
    cases hi
  obtain ⟨y, hy, hyv⟩ := TableProofs.ok_of_spec (Array.index_usize_spec X.fx i lt)
  have hyx : y = some x := by
    rw [List.getElem?_eq_getElem lt] at hi
    rw [hyv]; exact Option.some.inj hi
  subst hyx
  unfold rules.TcpConnection.held_class
  simp only [hy, bind_ok]
  cases x with
  | Segment p =>
    simp only [has_ack, has_rst, bind_ok, bare_ack_spec W p (exact p rfl)]
    simp only [effect, heldCode, heldKeep, segment_ack, segment_rst]
    by_cases h4 : p.flags.val.testBit 4 = true <;> by_cases h2 : p.flags.val.testBit 2 = true <;>
      by_cases hb : TcpSpec.bareAck (.segment (segment W.view p)) = true <;>
      simp [h4, h2, hb]
  | Notice n => cases n <;> rfl
  | _ => rfl

theorem take_set_le {α : Type} (l : List α) (k m : Nat) (v : α) (h : m ≤ k) :
    (l.set k v).take m = l.take m := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_take, List.getElem?_take, List.getElem?_set]
  by_cases hi : i < m
  · simp [hi, show k ≠ i by omega]
  · simp [hi]

theorem heldKeep_defer (view : B → Slice U8) (x : rules.Fx B) (h : heldKeep (effect view x) = true) :
    heldDefer view x = none := by
  cases x with
  | Segment p => simp only [effect] at h; simp [heldDefer, h]
  | _ => rfl

theorem heldKeep_bare (e : TcpSpec.Effect) (h : heldKeep e = true) : TcpSpec.bareAck e = false := by
  cases e with
  | segment p =>
    simp only [heldKeep, Bool.or_eq_true, Bool.not_eq_true'] at h
    simp only [TcpSpec.bareAck]
    rcases h with h | h
    · simp only [h, Bool.false_and]
    · simp only [h, Bool.not_true, Bool.and_false, Bool.false_and]
  | _ => rfl

theorem filterMap_take_le {α β : Type} (f : α → Option β) (L : List α) (m : Nat) :
    ((L.take m).filterMap f).length ≤ (L.filterMap f).length := by
  conv => rhs; rw [← List.take_append_drop m L]
  rw [List.filterMap_append, List.length_append]
  omega


/-- The loop of `hold_acks(true)` on the engine `s`, with the staged slots
`a1`, the deferred slots `a2` and their count `d` as they stand. -/
def loopFrom (W : World B S) (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (a1 : Array (Option (rules.Fx B)) 24#usize) (a2 : Array (Option (types.Segment B)) DEFER)
    (d : Usize) (bare : Bool) (kept j : Usize) :
    Result (Array (Option (rules.Fx B)) 24#usize × Array (Option (types.Segment B)) DEFER × Usize ×
      Bool × Usize) :=
  rules.TcpConnection.hold_acks_loop0 W.asRef W.asMut W.clone W.services
    s.tcb.snd_una s.tcb.snd_next s.tcb.rcv_next s.tcb.now s.tcb.snd_window s.tcb.rcv_window
    s.tcb.max_rcv_right s.tcb.last_ack_sent s.tcb.snd_wl1 s.tcb.snd_wl2 s.tcb.congestion
    s.tcb.state s.tcb.passive s.tcb.scaling s.tcb.timestamps_active s.tcb.sack_peer
    s.tcb.sack_reported s.tcb.ecn_active s.tcb.peer_fin s.tcb.end_sent s.tcb.close_queued
    s.tcb.syn_retransmitted s.tcb.send_scale s.tcb.receive_scale s.tcb.iss s.tcb.max_window
    s.tcb.peer_mss s.tcb.snd_up s.tcb.rcv_up s.tcb.held_fin s.tcb.fin_seq s.tcb.delivered
    s.tcb.last_sent_at s.tcb.user_deadline s.tcb.timers s.tcb.probe_interval
    s.tcb.unacked_bytes s.tcb.unacked_segments s.tcb.timing s.tcb.challenge_start
    s.tcb.challenge_count s.tcb.rtt s.tcb.rtt_config s.tcb.ceiling s.tcb.ts_recent
    s.tcb.last_peer_timestamp s.tcb.ts_last_sent s.tcb.ts_clock_start s.tcb.echo_ce
    s.tcb.cwr_pending s.tcb.congestion_end s.tcb.ecn_blocked_until s.tcb.sack_trigger
    s.tcb.sack_history s.tcb.sack_history_len s.tcb.keep_probes s.tcb.last_received
    s.tcb.quiet_until s.tcb.source_route s.tcb.nagle s.tcb.hold_window s.tcb.keep_alive
    s.tcb.report_errors s.tcb.report_delivery s.tcb.route_from_user s.tcb.byte_counting
    s.tcb.ipv6 s.tcb.scale_enabled s.tcb.timestamps_enabled s.tcb.ecn_enabled
    s.tcb.sack_enabled s.tcb.ack_mitigation s.tcb.diffserv s.tcb.ttl s.tcb.offered_scale
    s.tcb.override_timeout s.tcb.r1 s.tcb.r2 s.tcb.r2_syn s.tcb.challenge_limit
    s.tcb.challenge_interval s.tcb.send_capacity s.tcb.receive_capacity s.tcb.delivery_limit
    s.tcb.local_mss s.tcb.mms_r s.tcb.send_fraction s.tcb.receive_fraction s.tcb.timer_slack
    s.tcb.initial_rto s.tcb.path_mtu s.tcb.ts_offset s.tcb.keep_idle s.tcb.keep_interval
    s.tcb.keep_limit s.unsent s.sent s.ranges s.window s.peer s.ip s.user a1 s.fx_len a2 d
    s.releasing s.retained_syn s.services s.choice s.batch_reserve s.owed s.spent_cached bare kept
    j

/-- One step of the loop of `hold_acks(true)`, as the translation runs it. -/
theorem loopFrom_step (W : World B S)
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (a1 : Array (Option (rules.Fx B)) 24#usize) (a2 : Array (Option (types.Segment B)) DEFER)
    (d : Usize) (bare : Bool) (kept j : Usize) (hlt : j < s.fx_len) :
    loopFrom W s a1 a2 d bare kept j = (do
      let c ← rules.TcpConnection.held_class W.asRef W.asMut W.clone W.services
        { s with
          tcb := { s.tcb with batch_pending := true }
          fx := a1
          deferred := a2
          deferred_len := d } j
      let p ← Array.index_mut_usize a1 j
      massert ((¬ (c = rules.HOLD_KEEP)) || (kept < 24#usize))
      let r ←
        if c = rules.HOLD_KEEP then do
          let q ← Array.index_mut_usize (p.2 (core.option.Option.take p.1).2) kept
          let a7 ← Array.update (q.2 q.1) kept (core.option.Option.take p.1).1
          let kept2 ← kept + 1#usize
          ok (a7, a2, d, bare, kept2)
        else do
          let r5 ←
            if c = rules.HOLD_BARE then ok (a2, d, true, (core.option.Option.take p.1).2)
            else do
              let r3 ←
                if d < DEFER then
                  match (core.option.Option.take p.1).1 with
                  | none => ok (a2, d, (core.option.Option.take p.1).2)
                  | some f => do
                    let r2 ←
                      match f with
                      | rules.Fx.Segment s2 => do
                        massert (d < DEFER)
                        let q ← Array.index_mut_usize a2 d
                        let a9 ← Array.update (q.2 q.1) d (some s2)
                        let i57 ← d + 1#usize
                        ok (a9, i57)
                      | rules.Fx.Notice _ => ok (a2, d)
                      | rules.Fx.NegativeAdvice => ok (a2, d)
                      | rules.Fx.PathDiscovery => ok (a2, d)
                      | rules.Fx.PathAck _ => ok (a2, d)
                    ok (r2.1, r2.2, (core.option.Option.take p.1).2)
                else ok (a2, d, (core.option.Option.take p.1).2)
              ok (r3.1, r3.2.1, bare, r3.2.2)
          ok (p.2 r5.2.2.2, r5.1, r5.2.1, r5.2.2.1, kept)
      let i54 ← j + 1#usize
      loopFrom W s r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 i54) := by
  conv_lhs => unfold loopFrom; rw [rules.TcpConnection.hold_acks_loop0]
  simp only [hlt, ↓reduceIte]
  rfl

/-- The loop of `hold_acks(true)` at its end. -/
theorem loopFrom_done (W : World B S)
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (a1 : Array (Option (rules.Fx B)) 24#usize) (a2 : Array (Option (types.Segment B)) DEFER)
    (d : Usize) (bare : Bool) (kept j : Usize) (hge : ¬ j < s.fx_len) :
    loopFrom W s a1 a2 d bare kept j = ok (a1, a2, d, bare, kept) := by
  unfold loopFrom
  rw [rules.TcpConnection.hold_acks_loop0]
  simp only [hge, ↓reduceIte]

/-- The loop of `hold_acks(true)` over the staged effects from `j` on:
each kept effect moves down to the next kept slot, a bare ACK only marks
the batch, and a deferred segment goes to the next deferred slot. The
staged effects are `L`, the deferred segments before the batch `D0`, and
the deferred slots have room for every segment the batch defers. -/
theorem loopFrom_spec (W : World B S)
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (L : List (rules.Fx B))
    (hL : s.fx.val.take s.fx_len.val = L.map some) (hlen : s.fx_len.val ≤ 24)
    (exact : ∀ x ∈ L, ∀ p, x = .Segment p → PayloadExact W.view p.payload)
    (D0 : List (types.Segment B))
    (room : D0.length + (L.filterMap (heldDefer W.view)).length ≤ DEFER.val) :
    ∀ (n : Nat) (a1 : Array (Option (rules.Fx B)) 24#usize)
      (a2 : Array (Option (types.Segment B)) DEFER) (d : Usize) (bare : Bool) (kept j : Usize),
      s.fx_len.val - j.val = n → j.val ≤ s.fx_len.val →
      kept.val = ((L.take j.val).filter (fun x => heldKeep (effect W.view x))).length →
      a1.val.take kept.val = ((L.take j.val).filter (fun x => heldKeep (effect W.view x))).map some →
      (∀ k, j.val ≤ k → a1.val[k]? = s.fx.val[k]?) →
      d.val = D0.length + ((L.take j.val).filterMap (heldDefer W.view)).length →
      a2.val.take d.val = (D0 ++ (L.take j.val).filterMap (heldDefer W.view)).map some →
      bare = (L.take j.val).any (fun x => TcpSpec.bareAck (effect W.view x)) →
      ∃ (a1' : Array (Option (rules.Fx B)) 24#usize) (a2' : Array (Option (types.Segment B)) DEFER)
        (d' kept' : Usize),
        loopFrom W s a1 a2 d bare kept j =
          ok (a1', a2', d', L.any (fun x => TcpSpec.bareAck (effect W.view x)), kept') ∧
        kept'.val = (L.filter (fun x => heldKeep (effect W.view x))).length ∧
        a1'.val.take kept'.val = (L.filter (fun x => heldKeep (effect W.view x))).map some ∧
        d'.val = D0.length + (L.filterMap (heldDefer W.view)).length ∧
        a2'.val.take d'.val = (D0 ++ L.filterMap (heldDefer W.view)).map some := by
  have hLlen : L.length = s.fx_len.val := by
    have h := congrArg List.length hL
    have l24 : s.fx.val.length = 24 := by simp [s.fx.property]
    simp only [List.length_take, List.length_map, l24] at h
    omega
  intro n
  induction n with
  | zero =>
    intro a1 a2 d bare kept j hn hj hk h1 hrest hd h2 hb
    have hjl : j.val = s.fx_len.val := by omega
    have ht : L.take j.val = L := List.take_of_length_le (by omega)
    rw [ht] at hk h1 hd h2 hb
    rw [loopFrom_done W s a1 a2 d bare kept j (fun h => by have : j.val < s.fx_len.val := h; omega)]
    exact ⟨a1, a2, d, kept, by rw [hb], hk, h1, hd, h2⟩
  | succ n ih =>
    intro a1 a2 d bare kept j hn hj hk h1 hrest hd h2 hb
    have hlt : j.val < s.fx_len.val := by omega
    have hjL : j.val < L.length := by omega
    set x := L[j.val] with hxdef
    have hmem : x ∈ L := List.getElem_mem hjL
    have l24 : a1.val.length = 24 := by simp [a1.property]
    have ldef : a2.val.length = DEFER.val := by simp [a2.property]
    have hx : a1.val[j.val]? = some (some x) := by
      rw [hrest j.val (le_refl _)]
      have : s.fx.val[j.val]? = (s.fx.val.take s.fx_len.val)[j.val]? := by
        rw [List.getElem?_take]; simp [hlt]
      rw [this, hL, List.getElem?_map, List.getElem?_eq_getElem hjL]
      rfl
    have hsucc : L.take (j.val + 1) = L.take j.val ++ [x] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hjL]; rfl
    have hkj : kept.val ≤ j.val := by
      rw [hk]
      exact (List.length_filter_le _ _).trans (by simp only [List.length_take]; omega)
    obtain ⟨j1, hj1, hj1v⟩ := TableProofs.ok_of_spec (Usize.add_spec (x := j) (y := 1#usize)
      (by scalar_tac))
    have j1v : j1.val = j.val + 1 := by rw [hj1v]; rfl
    obtain ⟨p0, hm, ho, hbk⟩ := TableProofs.ok_of_spec
      (Array.index_mut_usize_spec a1 j (by show j.val < a1.val.length; rw [l24]; omega))
    obtain ⟨o, back⟩ := p0
    simp only at ho hbk
    have hos : o = some x := by
      rw [ho]; rw [List.getElem?_eq_getElem (by omega)] at hx; exact Option.some.inj hx
    subst hos hbk
    rw [loopFrom_step W s a1 a2 d bare kept j hlt]
    rw [held_class_spec W (i := j) (x := x) (exact := exact x hmem)]
    rotate_left
    · exact hx
    simp only [bind_ok, hm, core.option.Option.take]
    have hk24 : kept < 24#usize := by show kept.val < 24; omega
    have hsj : ∀ k, j1.val ≤ k → (a1.set j none).val[k]? = s.fx.val[k]? := by
      intro k hk
      rw [j1v] at hk
      rw [Array.set_val_eq, List.getElem?_set_ne (by omega)]
      exact hrest k (by omega)
    have hsk : (a1.set j none).val.take kept.val = a1.val.take kept.val := by
      rw [Array.set_val_eq]; exact take_set_le _ _ _ _ hkj
    have hFx : (L.take j1.val).filter (fun x => heldKeep (effect W.view x)) =
        (L.take j.val).filter (fun x => heldKeep (effect W.view x)) ++
          (if heldKeep (effect W.view x) then [x] else []) := by
      rw [j1v, hsucc, List.filter_append]
      by_cases h : heldKeep (effect W.view x) = true <;> simp [h]
    have hDx : (L.take j1.val).filterMap (heldDefer W.view) =
        (L.take j.val).filterMap (heldDefer W.view) ++ (heldDefer W.view x).toList := by
      rw [j1v, hsucc, List.filterMap_append]
      cases h : heldDefer W.view x <;> simp [h]
    have hBx : (L.take j1.val).any (fun x => TcpSpec.bareAck (effect W.view x)) =
        ((L.take j.val).any (fun x => TcpSpec.bareAck (effect W.view x)) ||
          TcpSpec.bareAck (effect W.view x)) := by
      rw [j1v, hsucc, List.any_append]
      simp
    by_cases hK : heldKeep (effect W.view x) = true
    · -- Kept: the effect moves to the next kept slot.
      have hc : heldCode (effect W.view x) = rules.HOLD_KEEP := by simp [heldCode, hK]
      have hB : TcpSpec.bareAck (effect W.view x) = false := heldKeep_bare _ hK
      have l1 : (a1.set j none).val.length = 24 := by rw [Array.set_val_eq, List.length_set, l24]
      obtain ⟨q0, hq, hq1, hq2⟩ := TableProofs.ok_of_spec
        (Array.index_mut_usize_spec (a1.set j none) kept
          (by show kept.val < (a1.set j none).val.length; rw [l1]; omega))
      have hself : q0.2 q0.1 = a1.set j none := by
        rw [hq1, hq2, Array.eq_iff, Array.set_val_eq]
        exact List.set_getElem_self _
      obtain ⟨a7, ha7, ha7v⟩ := TableProofs.ok_of_spec
        (Array.update_spec (q0.2 q0.1) kept (some x)
          (by show kept.val < (q0.2 q0.1).val.length; rw [hself, l1]; omega))
      obtain ⟨k2, hk2, hk2v⟩ := TableProofs.ok_of_spec (Usize.add_spec (x := kept) (y := 1#usize)
        (by scalar_tac))
      have k2v : k2.val = kept.val + 1 := by rw [hk2v]; rfl
      have a7v : a7.val = (a1.val.set j.val none).set kept.val (some x) := by
        rw [ha7v, hself, Array.set_val_eq, Array.set_val_eq]
      simp only [hc, massert, hk24, decide_true, Bool.or_true, ↓reduceIte, bind_ok, hq, ha7, hk2,
        hj1]
      obtain ⟨a1', a2', d', kept', hl, r1, r2, r3, r4⟩ := ih a7 a2 d bare k2 j1 (by omega) (by omega)
        (by rw [k2v, hFx, hK, hk]; simp)
        (by
          rw [k2v, hFx, a7v, take_set_succ _ _ _ (by rw [List.length_set, l24]; omega),
            take_set_le _ _ _ _ hkj, h1, hK]
          simp)
        (fun k hk => by
          rw [a7v, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
          exact hrest k (by omega))
        (by rw [hDx, heldKeep_defer _ _ hK]; simpa using hd)
        (by rw [hDx, heldKeep_defer _ _ hK]; simpa using h2)
        (by rw [hBx, hB, hb]; simp)
      exact ⟨a1', a2', d', kept', hl, r1, r2, r3, r4⟩
    by_cases hB : TcpSpec.bareAck (effect W.view x) = true
    · -- A bare ACK: only the batch's mark.
      have hc : heldCode (effect W.view x) = rules.HOLD_BARE := by simp [heldCode, hK, hB]
      have hD : heldDefer W.view x = none := by
        cases hxs : x with
        | Segment p =>
          rw [hxs] at hB
          simp only [effect] at hB
          simp only [heldDefer, hB, Bool.or_true, ↓reduceIte]
        | _ => rfl
      simp only [hc, keep_ne_bare, massert, not_false_eq_true, decide_true, Bool.true_or, ↓reduceIte,
        bind_ok, hj1]
      obtain ⟨a1', a2', d', kept', hl, r1, r2, r3, r4⟩ :=
        ih (a1.set j none) a2 d true kept j1 (by omega) (by omega)
        (by rw [hFx]; simp [hK, hk])
        (by rw [hFx, hsk, h1]; simp [hK])
        hsj
        (by rw [hDx, hD]; simpa using hd)
        (by rw [hDx, hD]; simpa using h2)
        (by rw [hBx, hB]; simp)
      exact ⟨a1', a2', d', kept', hl, r1, r2, r3, r4⟩
    · -- Deferred: the segment goes to the next deferred slot.
      have hK0 : heldKeep (effect W.view x) = false := by simpa using hK
      have hB0 : TcpSpec.bareAck (effect W.view x) = false := by simpa using hB
      clear hK hB
      have hK := hK0
      have hB := hB0
      have hc : heldCode (effect W.view x) = rules.HOLD_DEFER := by simp [heldCode, hK, hB]
      cases hxs : x with
      | Segment p =>
        rw [hxs] at hK hB hc
        have hD : heldDefer W.view (.Segment p) = some p := by
          simp only [effect] at hK hB
          simp [heldDefer, hK, hB]
        rw [hxs] at hDx
        rw [hD] at hDx
        have hdlt : d.val < DEFER.val := by
          have le := filterMap_take_le (heldDefer W.view) L j1.val
          rw [hDx] at le
          simp only [Option.toList_some, List.length_append, List.length_singleton] at le
          omega
        have hdlt' : d < DEFER := hdlt
        obtain ⟨q0, hq, hq1, hq2⟩ := TableProofs.ok_of_spec
          (Array.index_mut_usize_spec a2 d (by show d.val < a2.val.length; rw [ldef]; omega))
        have hself : q0.2 q0.1 = a2 := by
          rw [hq1, hq2, Array.eq_iff, Array.set_val_eq]
          exact List.set_getElem_self _
        obtain ⟨a9, ha9, ha9v⟩ := TableProofs.ok_of_spec
          (Array.update_spec (q0.2 q0.1) d (some p)
            (by show d.val < (q0.2 q0.1).val.length; rw [hself, ldef]; omega))
        obtain ⟨d2, hd2, hd2v⟩ := TableProofs.ok_of_spec (Usize.add_spec (x := d) (y := 1#usize)
          (by have := DEFER.hBounds; scalar_tac))
        have d2v : d2.val = d.val + 1 := by rw [hd2v]; rfl
        have a9v : a9.val = a2.val.set d.val (some p) := by
          rw [ha9v, hself, Array.set_val_eq]
        simp only [hc, keep_ne_defer, bare_ne_defer, massert,
          not_false_eq_true, decide_true, Bool.true_or, ↓reduceIte, bind_ok, hdlt', hq, ha9, hd2, hj1]
        obtain ⟨a1', a2', d', kept', hl, r1, r2, r3, r4⟩ :=
          ih (a1.set j none) a9 d2 bare kept j1 (by omega) (by omega)
          (by rw [hFx]; simp [hxs, hK, hk])
          (by rw [hFx, hsk, h1]; simp [hxs, hK])
          hsj
          (by rw [hDx, d2v, hd]; simp; omega)
          (by
            rw [hDx, d2v, a9v, take_set_succ _ _ _ (by rw [ldef]; omega), h2]
            simp)
          (by rw [hBx, hxs, hB, hb]; simp)
        exact ⟨a1', a2', d', kept', hl, r1, r2, r3, r4⟩
      | Notice n =>
        rw [hxs] at hK
        cases n <;> simp [effect, notice, heldKeep] at hK
      | NegativeAdvice => rw [hxs] at hK; simp [effect, heldKeep] at hK
      | PathDiscovery => rw [hxs] at hK; simp [effect, heldKeep] at hK
      | PathAck q => rw [hxs] at hK; simp [effect, heldKeep] at hK

/-- `hold_acks(true)` as the translation runs it: the loop from the first
staged effect, then the batch mark and, after a bare ACK, ACK_DUE now. -/
theorem hold_acks_more_eq (W : World B S)
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) :
    rules.TcpConnection.hold_acks W.asRef W.asMut W.clone W.services s true = (do
      let r ← loopFrom W s s.fx s.deferred s.deferred_len false 0#usize 0#usize
      if r.2.2.2.1 then do
        let tc ← control.Tcb.set_deadline { s.tcb with batch_pending := true } control.ACK_DUE
          (some s.tcb.now)
        ok { s with
          tcb := tc
          fx := r.1
          fx_len := r.2.2.2.2
          deferred := r.2.1
          deferred_len := r.2.2.1 }
      else
        ok { s with
          tcb := { s.tcb with batch_pending := true }
          fx := r.1
          fx_len := r.2.2.2.2
          deferred := r.2.1
          deferred_len := r.2.2.1 }) := by
  unfold rules.TcpConnection.hold_acks loopFrom
  rfl

/-- A deferred segment comes from a staged segment. -/
theorem heldDefer_some (view : B → Slice U8) (x : rules.Fx B) (p : types.Segment B)
    (h : heldDefer view x = some p) : x = .Segment p := by
  cases x with
  | Segment q =>
    by_cases c : (heldKeep (.segment (segment view q)) ||
        TcpSpec.bareAck (.segment (segment view q))) = true
    · simp [heldDefer, c] at h
    · simp only [heldDefer, c, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      rw [h]
  | _ => cases h

/-- A list whose entries are all present is its present items. -/
theorem all_some {α : Type} (l : List (Option α)) (h : ∀ o ∈ l, o.isSome) :
    l = (l.filterMap id).map some := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    cases o with
    | none => simp at h
    | some y =>
      simp only [List.filterMap_cons, id, List.map_cons]
      congr 1
      exact ih (fun o ho => h o (List.mem_cons_of_mem _ ho))

/-- RFC 9293 section 3.10.7.4 (`TcpSpec.holdAcks true`), both sides: with
more arrivals of the batch waiting, `hold_acks(true)` keeps the effects the
spec keeps, in order, moves the segments the spec defers to the deferred
slots after the earlier ones, and sets ACK_DUE to now after a bare ACK.

Premises: each staged segment's payload exact (`bare_ack` reads its
length), and room in the deferred slots for every segment the spec has
deferred after the step (`room`). Nothing is released yet in the event
(`Mid.releasing_zero`). -/
theorem hold_more_mid (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {fx : List TcpSpec.Effect} (mid : Mid W s a t [] fx)
    (exactFx : ∀ x ∈ taken s.fx s.fx_len, ∀ p, x = .Segment p → PayloadExact W.view p.payload)
    (b : Bool) (room : (TcpSpec.holdAcks true (t, fx, b)).1.deferredSegments.length ≤ DEFER.val) :
    ∃ s', rules.TcpConnection.hold_acks W.asRef W.asMut W.clone W.services s true = ok s' ∧
      Mid W s' a (TcpSpec.holdAcks true (t, fx, b)).1 [] (TcpSpec.holdAcks true (t, fx, b)).2.1 := by
  have bd := mid.body
  have quiet := mid.releasing_zero
  have r := bd.tcb
  obtain ⟨hlen, hall, hfx, hbuilt⟩ := mid.staged
  set L := taken s.fx s.fx_len with hLdef
  have hL : s.fx.val.take s.fx_len.val = L.map some := all_some _ hall
  set D0 := taken s.deferred s.deferred_len with hD0
  have hD : s.deferred.val.take s.deferred_len.val = D0.map some := all_some _ (bd.deferredFull quiet)
  have hdl : s.deferred_len.val = D0.length := by
    have h := congrArg List.length hD
    have ld : s.deferred.val.length = DEFER.val := by simp [s.deferred.property]
    simp only [List.length_take, List.length_map, ld] at h
    have := bd.deferredLen
    omega
  have tdef : t.deferredSegments = D0.map (segment W.view) := by
    have h := bd.deferred
    simp only [quiet, ↓reduceIte] at h
    exact h
  rw [holdAcks_more] at room ⊢
  simp only at room ⊢
  have hseg : fx.filterMap heldSegment = (L.filterMap (heldDefer W.view)).map (segment W.view) := by
    rw [hfx, heldDefer_map]
  have room' : D0.length + (L.filterMap (heldDefer W.view)).length ≤ DEFER.val := by
    rw [tdef, hseg] at room
    simpa using room
  have hLlen : L.length = s.fx_len.val := by
    have h := congrArg List.length hL
    have l24 : s.fx.val.length = 24 := by simp [s.fx.property]
    simp only [List.length_take, List.length_map, l24] at h
    omega
  obtain ⟨a1', a2', d', kept', hloop, hk', h1', hd', h2'⟩ :=
    loopFrom_spec W s L hL hlen exactFx D0 room' s.fx_len.val s.fx s.deferred s.deferred_len false
      0#usize 0#usize (by simp) (by simp) (by simp) (by simp) (fun k _ => rfl)
      (by simpa using hdl) (by simpa using hD) (by simp)
  have hany : L.any (fun x => TcpSpec.bareAck (effect W.view x)) = fx.any TcpSpec.bareAck := by
    rw [hfx, List.any_map]; rfl
  have hkeep : fx.filter heldKeep = (taken a1' kept').map (effect W.view) := by
    rw [hfx, ← filter_heldKeep]
    unfold taken
    rw [h1', List.filterMap_map]
    simp
  have hdef : t.deferredSegments ++ fx.filterMap heldSegment =
      (taken a2' d').map (segment W.view) := by
    unfold taken
    rw [h2', tdef, hseg, List.filterMap_map]
    simp
  have htk : taken a1' kept' = L.filter (fun x => heldKeep (effect W.view x)) := by
    unfold taken; rw [h1']; simp
  have htd : taken a2' d' = D0 ++ L.filterMap (heldDefer W.view) := by
    unfold taken; rw [h2']; simp
  have hkept24 : kept'.val ≤ 24 := by
    rw [hk']
    exact (List.length_filter_le _ _).trans (by omega)
  have hd'le : d'.val ≤ DEFER.val := by rw [hd']; exact room'
  have hfull1 : ∀ o ∈ a1'.val.take kept'.val, o.isSome := by
    intro o ho
    rw [h1'] at ho
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp ho
    rfl
  have hfull2 : ∀ o ∈ a2'.val.take d'.val, o.isSome := by
    intro o ho
    rw [h2'] at ho
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp ho
    rfl
  rw [hold_acks_more_eq W s, hloop, bind_ok]
  simp only
  rw [hany]
  -- The engine after the batch mark (and the deadline) is the spec's.
  have build : ∀ (tc : control.Tcb) (due : Option TcpSpec.Tick),
      TcbRel tc { t with
          batchPending := true
          deferredSegments := t.deferredSegments ++ fx.filterMap heldSegment
          ackDue := due } →
      Mid W { s with
          tcb := tc
          fx := a1'
          fx_len := kept'
          deferred := a2'
          deferred_len := d' } a
        { t with
          batchPending := true
          deferredSegments := t.deferredSegments ++ fx.filterMap heldSegment
          ackDue := due } [] (fx.filter heldKeep) := by
    intro tc due rt
    have o := mid.outlets
    have f := mid.frame
    exact
      { body := ⟨rt,
          ⟨bd.window.shape, bd.window.runs, bd.window.next, bd.window.ready, bd.window.held⟩,
          (by
            obtain ⟨base, text, rv, sv, hu, hu2, htext, c⟩ := bd.send
            exact ⟨base, text, rv, sv, hu, hu2, htext, ⟨c.cursor, c.packed, c.fin, c.quiet⟩⟩),
          bd.gather,
          ⟨bd.board.words, bd.board.span, bd.board.una, bd.board.marked, bd.board.clear,
            bd.board.count⟩,
          hd'le, fun _ => hfull2,
          by simp only [quiet, ↓reduceIte]; exact hdef,
          (by
            intro p hp
            rw [htd] at hp
            rcases List.mem_append.mp hp with h | h
            · exact bd.deferredExact p h
            · obtain ⟨x, hx, hxp⟩ := List.mem_filterMap.mp h
              rw [heldDefer_some W.view x p hxp] at hx
              exact hbuilt p hx),
          bd.retained, bd.retainedExact, bd.retainedFormed, bd.options, bd.sentCapacity, bd.clock, bd.recvFits,
          bd.sackFits⟩
        outlets := ⟨o.ip, o.user⟩
        frame := ⟨f.pair, f.ipCapacity, f.userCapacity, f.batchReserve, f.choice, f.serves,
          f.recv, f.deferFits⟩
        staged := ⟨hkept24, hfull1, hkeep, fun p hp => by
          rw [htk] at hp
          exact hbuilt p (List.mem_of_mem_filter hp)⟩
        releasing := Or.inl quiet
        released := by simp [releasedFx, taken, quiet]
        owed := mid.owed }
  cases hb : fx.any TcpSpec.bareAck
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨_, rfl, build _ t.ackDue { r with batchPending := rfl }⟩
  · simp only [↓reduceIte]
    obtain ⟨tt, hset, inv, rows⟩ := set_deadline_spec { s.tcb with batch_pending := true } r.table
      control.ACK_DUE (by rw [ack_due_val]; omega) (some s.tcb.now)
    rw [hset, bind_ok]
    refine ⟨_, rfl, build _ (some t.now) ?_⟩
    have now : s.tcb.now.val = t.now := r.now
    exact
      { r with
        batchPending := rfl
        table := inv
        pending := by
          have h := r.pending
          unfold storedRow row at h ⊢
          rw [pending_val] at h ⊢
          rw [rows, ack_due_val]; exact h
        application := by
          have h := r.application
          unfold storedRow row at h ⊢
          rw [application_val] at h ⊢
          rw [rows, ack_due_val]; exact h
        timeWait := by
          have h := r.timeWait
          unfold storedRow row at h ⊢
          rw [time_wait_val] at h ⊢
          rw [rows, ack_due_val]; exact h
        retransmit := by
          have h := r.retransmit
          unfold storedRow row at h ⊢
          rw [retransmit_val] at h ⊢
          rw [rows, ack_due_val]; exact h
        ackDue := by
          have hf : t.now < far := by
            have hc : t.now < TcpSpec.horizon := bd.clock
            have hh : TcpSpec.horizon < far := by unfold TcpSpec.horizon far; norm_num
            exact lt_trans hc hh
          unfold storedRow row
          rw [rows]
          simp [ack_due_val, now, Nat.min_eq_left (le_of_lt hf)]
        probe := by
          have h := r.probe
          unfold storedRow row at h ⊢
          rw [probe_val] at h ⊢
          rw [rows, ack_due_val]; exact h
        override := by
          have h := r.override
          unfold storedRow row at h ⊢
          rw [override_val] at h ⊢
          rw [rows, ack_due_val]; exact h
        keep := by
          have h := r.keep
          unfold storedRow row at h ⊢
          rw [keep_val] at h ⊢
          rw [rows, ack_due_val]; exact h }

/-- Unit T11: `HoldAcksMoreContract`. Every staged segment is `Built`
(`Mid.staged`), so its payload is exact. -/
theorem hold_acks_of (W : World B S) :
    HoldAcksMoreContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER := by
  intro s a n t fx refresh mid _ room
  exact hold_more_mid W mid
    (fun x hx p hp => (mid.staged.2.2.2 p (hp ▸ hx)).1) refresh room

#print axioms held_class_spec
#print axioms loopFrom_step
#print axioms loopFrom_spec
#print axioms hold_acks_more_eq
#print axioms hold_more_mid
#print axioms hold_acks_of

end TcpEngineRefines
