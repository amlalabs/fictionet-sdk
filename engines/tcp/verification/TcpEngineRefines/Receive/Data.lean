import TcpEngineRefines.Receive.ReceiveFin
import TcpEngineRefines.Receive.ReceiveText
import TcpEngineRefines.Receive.Urgent
import TcpEngineSpec.Window
import TcpEngineSpec.ReassemblyWork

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

/-- RFC 9293 section 3.10.7.4, sixth to eighth steps
(`TcpSpec.receiveData`), both sides: `receive_data` returns normally, its
ACK need is the spec's, and the engine after it is the spec TCB after it,
with the urgent notice and then the end-of-stream notice staged when the
spec emits them.

The premises are those of the parts it runs: the positions, with one more
honored window of room for RCV.NXT (`slack`: the text step moves it by at
most that before the FIN step lifts the segment's sequence number around
it); the receive window well formed; the readable states before the
peer's FIN; the delayed-ACK counts inside the word; room for two staged
notices; and the segment's slices formed with their lengths exact. -/
theorem receive_data_mid (W : World B S)
    {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} (mid : Mid W s a t rel fx)
    (pos : Positions t) (slack : t.rcvNext + 2 ^ 33 < 2 ^ 63) (wf : t.WindowWf)
    (opened : TcpSpec.readable t.state = true → t.peerFin = false)
    (counts : t.unackedBytes < 2 ^ 62 ∧ t.localMss < 2 ^ 62) (room : fx.length + 2 ≤ 24)
    (p : types.Segment B) (f1 : Formed W.view p.payload.first) (f2 : Formed W.view p.payload.second)
    (exact : PayloadExact W.view p.payload) :
    ∃ need s', rules.Tcp.receive_data W.asRef W.asMut W.clone W.services s p = ok (need, s') ∧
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
  obtain ⟨s1, h1, m1⟩ := receive_urgent_mid W mid pos (by omega) p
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
  obtain ⟨need1, s2, h2, hn1, m2⟩ := receive_text_mid W mp posP wfP openedP countsP p f1 f2 exact
  have posV := receiveText_positions primed seg posP slackP wfP
  obtain ⟨need2, s3, h3, hn2, m3⟩ :=
    receive_fin_mid W m2 posV (by simp only [List.length_append]; omega) p exact
  obtain ⟨need, hj, hjv⟩ := join_spec need1 need2
  refine ⟨need, s3, ?_, ?_, ?_⟩
  · unfold rules.Tcp.receive_data
    simp only [hw, has_syn, bit_ok, hi, hf, hn, hp, h1, has_fin, readable_state, bind_ok,
      in_window_ok s.tcb.rcv_next honored finPos (by omega), hcond]
    cases hc : cut
    · obtain ⟨ho, hw'⟩ := hkeep hc
      subst ho hw'
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [bind_pair_ok rfl]
      rw [bind_pair_ok h2]
      rw [bind_pair_ok h3]
      rw [hj, bind_ok]
    · obtain ⟨i3, ho, hd, hnone, hsome⟩ := hcutR hc
      subst ho
      simp only [↓reduceIte]
      cases he : s.tcb.held_fin with
      | none =>
        rw [hnone he] at h2
        simp only [hd]
        rw [bind_ok, bind_ok, bind_pair_ok rfl]
        rw [bind_pair_ok h2]
        rw [bind_pair_ok h3]
        rw [hj, bind_ok]
      | some f =>
        simp only [hsome f he, hd]
        rw [bind_ok, bind_ok, bind_pair_ok rfl]
        rw [bind_pair_ok h2]
        rw [bind_pair_ok h3]
        rw [hj, bind_ok]
  · rw [hD, hjv, hn1, hn2]
  · rw [hD, ← List.append_assoc]
    exact m3

#print axioms receive_data_mid

end TcpEngineRefines
