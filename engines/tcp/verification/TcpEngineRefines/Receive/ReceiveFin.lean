import TcpEngineRefines.Receive.Fin
import TcpEngineRefines.Events.Abort

/-! # Receiving the peer's FIN (`receive_fin`, `TcpSpec.receiveFin`)

RFC 9293 section 3.10.7.4, eighth step: retain an out-of-order FIN,
take it when RCV.NXT reaches it, and signal the end of the byte stream.
A repeated FIN in TIME-WAIT restarts the 2 MSL timer.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open fictionet_engine_tcp

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

theorem synchronized_state (x : types.State) :
    control.synchronized x = ok (TcpSpec.synchronized (state x)) := by
  cases x <;> rfl

theorem fin_option_view {o : Option U64} {q : Option Int}
    (h : ∀ z, q = some z ↔ ∃ x, o = some x ∧ rpos x z) :
    q = o.map (fun x => (x.val : Int) - 2 ^ 32) := by
  cases ho : o with
  | none =>
    cases hq : q with
    | none => rfl
    | some z => obtain ⟨x, hx, -⟩ := (h z).mp hq; simp [ho] at hx
  | some x =>
    exact (h _).mpr ⟨x, ho, by unfold rpos; dsimp only; omega⟩

theorem fin_option_at {o : Option U64} {q : Option Int} (next : U64) (n : Int)
    (hn : rpos next n) (h : ∀ z, q = some z ↔ ∃ x, o = some x ∧ rpos x z) :
    Option.casesOn o (ok false) (fun f => ok (decide (f = next))) =
      ok (decide (q = some n)) := by
  have hq := fin_option_view h
  cases o with
  | none => simp only [Option.map_none] at hq; rw [hq]; rfl
  | some f =>
    simp only [Option.map_some] at hq
    rw [hq]
    simp only [Option.some.injEq]
    change ok (decide (f = next)) = ok (decide ((f.val : Int) - 2 ^ 32 = n))
    congr 1
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    unfold rpos at hn
    constructor
    · intro h; rw [h]; omega
    · intro h; apply UScalar.eq_of_val_eq; omega

theorem fin_held_mid (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} (mid : Mid W s a t rel fx)
    (o : Option U64) (q : Option Int)
    (h : ∀ z, q = some z ↔ ∃ x, o = some x ∧ rpos x z) :
    Mid W { s with tcb := { s.tcb with held_fin := o } } a { t with heldFin := q } rel fx := by
  have r : TcbRel { s.tcb with held_fin := o } { t with heldFin := q } :=
    { mid.body.tcb with heldFin := h }
  have k : Keeps t { t with heldFin := q } := by constructor <;> rfl
  exact mid_tcb mid r k (SendShape.keep k rfl)

theorem fin_end_mid (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} (mid : Mid W s a t rel fx) :
    Mid W { s with tcb := { s.tcb with end_sent := true } } a { t with endSent := true } rel fx := by
  have r : TcbRel { s.tcb with end_sent := true } { t with endSent := true } :=
    { mid.body.tcb with endSent := rfl }
  have k : Keeps t { t with endSent := true } := by constructor <;> rfl
  exact mid_tcb mid r k (SendShape.keep k rfl)

/-- RFC 9293 section 3.10.7.4, eighth step (`TcpSpec.receiveFin`), both
sides: `receive_fin` returns normally, its ACK need is the spec's, and the
engine after it is the spec TCB after it, with the end-of-stream notice
staged when the spec emits it, for every segment. -/
theorem receive_fin_room (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} (mid : Mid W s a t rel fx)
    (pos : Positions t) (p : types.Segment B)
    (exact : PayloadExact W.view p.payload)
    (room : (fx ++ (TcpSpec.receiveFin t (segment W.view p)).2.1).length ≤ 24) :
    ∃ need s', rules.TcpConnection.receive_fin W.asRef W.asMut W.clone W.services s p = ok (need, s') ∧
      ackNeed need = (TcpSpec.receiveFin t (segment W.view p)).2.2 ∧
      Mid W s' a (TcpSpec.receiveFin t (segment W.view p)).1 rel
        (fx ++ (TcpSpec.receiveFin t (segment W.view p)).2.1) := by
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
  obtain ⟨i, hi, hiv⟩ := rcv_lift_rpos_spec W s r ⟨pos.base, pos.rcvHigh⟩ p.seq
  unfold rpos at hiv
  have range := TcpSpec.liftSeq_range t.rcvNext (seq p.seq)
  obtain ⟨n, hn, hnv⟩ := text_length_spec W p exact
  have hnlt := longText_lt (payload W.view p.payload).length
  obtain ⟨first, hf, hfv⟩ := add_ok i (if p.flags.val.testBit 1 then 1#u64 else 0#u64)
    (by rw [bit_val]; split <;> omega)
  obtain ⟨position, hp, hpv⟩ := add_ok first n (by rw [hfv, hnv, bit_val]; split <;> omega)
  obtain ⟨honored, hw, hwv⟩ := honored_window_spec r
  set P : Int := TcpSpec.liftSeq t.rcvNext seg.seq + (if seg.syn then 1 else 0) + seg.data.length
  have hwindow : (s.tcb.rcv_next.val ≤ position.val ∧
      position.val < s.tcb.rcv_next.val + honored.val) ↔
      TcpSpec.inWindow t.rcvNext (TcpSpec.honoredWindow t) P := by
    unfold TcpSpec.inWindow P
    rw [hseq, hsyn, hlen]
    rcases longText_cases (payload W.view p.payload).length with h | ⟨h1, h2, h3⟩
    · rw [hpv, hfv, hnv, h, bit_val, hwv]
      split <;> omega
    · rw [hpv, hfv, hnv, bit_val, hwv]
      split <;> omega
  have hprecise : TcpSpec.inWindow t.rcvNext (TcpSpec.honoredWindow t) P →
      rpos position P := by
    intro h
    unfold TcpSpec.inWindow P at h
    rw [hseq, hsyn, hlen] at h
    unfold rpos P
    rw [hseq, hsyn, hlen, hpv, hfv, hnv, bit_val]
    rcases longText_cases (payload W.view p.payload).length with e | ⟨h1, h2, h3⟩
    · rw [e]; split <;> omega
    · split at h <;> omega
  set fresh : Bool := seg.fin && TcpSpec.readable t.state && !t.peerFin &&
    decide (TcpSpec.inWindow t.rcvNext (TcpSpec.honoredWindow t) P) with hfresh
  have hcond : ((p.flags.val.testBit 0 && (TcpSpec.readable t.state && (¬ s.tcb.peer_fin))) &&
      decide (s.tcb.rcv_next.val ≤ position.val ∧
        position.val < s.tcb.rcv_next.val + honored.val)) = fresh := by
    rw [← hfin, r.peerFin, hfresh, Bool.eq_iff_iff]
    cases t.peerFin <;> simp [hwindow, Bool.and_assoc]
  set finAt := if fresh then some (min P (t.heldFin.getD P)) else t.heldFin with hfinAt
  have held := fin_option_view r.heldFin
  let read : Result (Option U64 × Option U64) :=
      if fresh then do
          let (o1, i3) ← Option.casesOn (motive := fun _ => Result (Option U64 × U64))
            s.tcb.held_fin (ok (none, position))
            (fun old => do
              let m ← control.min64 position old
              ok (s.tcb.held_fin, m))
          ok (o1, some i3)
        else ok (s.tcb.held_fin, s.tcb.held_fin)
  obtain ⟨o, ho, hov⟩ : ∃ o : Option U64,
      read = ok (s.tcb.held_fin, o) ∧
      (∀ q, finAt = some q ↔ ∃ x, o = some x ∧ rpos x q) := by
    dsimp only [read]
    cases hh : fresh
    · refine ⟨s.tcb.held_fin, rfl, ?_⟩
      simpa [hfinAt, hh] using r.heldFin
    · have hpos : rpos position P := hprecise (by
        rw [hfresh] at hh
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
        exact hh.2)
      cases he : s.tcb.held_fin with
      | none =>
        have ht : t.heldFin = none := by rw [held, he]; rfl
        refine ⟨some position, by simp only [↓reduceIte, bind_ok]; rfl, ?_⟩
        intro q
        simp only [hfinAt, hh, ↓reduceIte, ht, Option.getD_none, min_self,
          Option.some.injEq, exists_eq_left']
        unfold rpos at hpos ⊢
        omega
      | some old =>
        have ht : t.heldFin = some ((old.val : Int) - 2 ^ 32) := by rw [held, he]; rfl
        obtain ⟨m, hm, hmv⟩ := TableProofs.ok_of_spec (min64_spec position old)
        refine ⟨some m, by simp only [hm, bind_ok]; rfl, ?_⟩
        intro q
        simp only [hfinAt, hh, ↓reduceIte, ht, Option.getD_some,
          Option.some.injEq, exists_eq_left']
        unfold rpos at hpos ⊢
        rw [hmv]
        push_cast
        omega
  have hat := fin_option_at s.tcb.rcv_next t.rcvNext r.rcvNext hov
  have hpos : (honored > 0#u64) ↔ TcpSpec.honoredWindow t > 0 := by
    show (0#u64 : U64).val < honored.val ↔ _
    rw [hwv]; rfl
  have htake : (((TcpSpec.readable t.state && (¬ s.tcb.peer_fin)) &&
      decide (finAt = some t.rcvNext)) && decide (honored > 0#u64)) =
      (TcpSpec.readable t.state && !t.peerFin && (finAt == some t.rcvNext) &&
        decide (TcpSpec.honoredWindow t > 0)) := by
    rw [r.peerFin, Bool.eq_iff_iff]
    cases t.peerFin <;> simp [hpos]
  have hready : (s.window.ready = 0#u64) ↔ t.ready.isEmpty = true := by
    have hl : t.ready.length = s.window.ready.val := by
      rw [← mid.body.window.ready]; simp [readyList]
    rw [List.isEmpty_iff, ← List.length_eq_zero_iff, hl]
    constructor
    · intro h; rw [h]; rfl
    · intro h; apply UScalar.eq_of_val_eq; exact h
  unfold rules.TcpConnection.receive_fin
  simp only [has_syn, has_fin, bind_ok, bit_ok, hi, hf, hn, hp, hw, readable_state,
    r.state, in_window_ok s.tcb.rcv_next honored position (by omega), hcond]
  conv in (if fresh = true then _ else _) =>
    equals read =>
      dsimp only [read]
      cases he : s.tcb.held_fin <;> rfl
  rw [bind_pair_ok ho]
  conv in (Aeneas.Std.bind _ _) =>
    arg 1
    equals Option.casesOn o (ok false) (fun f => ok (decide (f = s.tcb.rcv_next))) =>
      cases o <;> rfl
  rw [hat]
  rw [bind_ok, htake]
  change ∃ need s', _ = ok (need, s') ∧ ackNeed need = (TcpSpec.receiveFin t seg).2.2 ∧
    Mid W s' a (TcpSpec.receiveFin t seg).1 rel (fx ++ (TcpSpec.receiveFin t seg).2.1)
  have hs : TcpSpec.receiveFin t seg =
      if TcpSpec.readable t.state && !t.peerFin && (finAt == some t.rcvNext) &&
          decide (TcpSpec.honoredWindow t > 0) then
        if t.ready.isEmpty && !t.endSent then
          ({ TcpSpec.takeFin t with endSent := true }, [.endOfStream], .immediate)
        else (TcpSpec.takeFin t, [], .immediate)
      else if fresh then ({ t with heldFin := finAt }, [], .immediate)
      else if seg.fin && t.state == .timeWait then (TcpSpec.enterTimeWait t, [], .immediate)
      else if seg.fin && TcpSpec.synchronized t.state then (t, [], .immediate)
      else (t, [], .none) := rfl
  rw [hs] at room ⊢
  by_cases ht : (TcpSpec.readable t.state && !t.peerFin && (finAt == some t.rcvNext) &&
      decide (TcpSpec.honoredWindow t > 0)) = true
  · simp only [ht, ↓reduceIte, receive.Window.impl.ready, bind_ok]
    have hparts := ht
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hparts
    have hrd : TcpSpec.readable t.state = true := hparts.1.1.1
    have pf : t.peerFin = false := hparts.1.1.2
    obtain ⟨s1, h1, m1⟩ := take_fin_mid W mid pos hrd pf
    simp only [h1, bind_ok]
    by_cases he : t.ready.isEmpty = true ∧ t.endSent = false
    · have hc : ((decide (s.window.ready = 0#u64)) && (¬ s.tcb.end_sent)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, hready, r.endSent]
        exact ⟨he.1, by simp [he.2]⟩
      simp only [hc, he.1, he.2, Bool.not_false, Bool.true_and, ↓reduceIte]
      obtain ⟨s2, h2, -, m2⟩ := tell_mid W (fin_end_mid W m1) .EndOfStream
        (by simp [ht, he.1, he.2] at room; omega)
      exact ⟨.Immediate, s2, by simp only [h2, bind_ok], rfl, by simpa [notice] using m2⟩
    · have hc : ((decide (s.window.ready = 0#u64)) && (¬ s.tcb.end_sent)) = false := by
        rw [Bool.eq_false_iff]
        simp only [ne_eq, Bool.and_eq_true, decide_eq_true_eq, hready, r.endSent]
        simpa using he
      have hc' : (t.ready.isEmpty && !t.endSent) = false := by
        simpa only [Bool.eq_false_iff, ne_eq, Bool.and_eq_true, Bool.not_eq_true'] using he
      simp only [hc, hc', Bool.false_eq_true, ↓reduceIte, List.append_nil]
      exact ⟨_, _, rfl, rfl, m1⟩
  · simp only [ht, Bool.false_eq_true, ↓reduceIte]
    cases hh : fresh
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have tw : state types.State.TimeWait = TcpSpec.State.timeWait := rfl
      simp only [state_eq_spec, r.state, tw, bind_ok]
      by_cases hw : (seg.fin && (t.state == .timeWait)) = true
      · have hw' : (p.flags.val.testBit 0 && decide (t.state = .timeWait)) = true := by
          simpa only [hfin, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] using hw
        have st : TcpSpec.holdsSequence t.state = true := by
          have hh := hw
          simp only [Bool.and_eq_true, beq_iff_eq] at hh
          have : t.state = .timeWait := hh.2
          rw [this]; rfl
        obtain ⟨s1, h1, m1⟩ := enter_time_wait_mid W mid st
        simp only [hw, hw', ↓reduceIte, h1, bind_ok, List.append_nil]
        exact ⟨.Immediate, s1, rfl, rfl, m1⟩
      · have hw' : (p.flags.val.testBit 0 && decide (t.state = .timeWait)) = false := by
          simpa only [Bool.eq_false_iff, ne_eq, hfin, Bool.and_eq_true, beq_iff_eq,
            decide_eq_true_eq] using hw
        simp only [hw, hw', Bool.false_eq_true, ↓reduceIte, synchronized_state, r.state, bind_ok]
        rw [← hfin]
        cases seg.fin && TcpSpec.synchronized t.state
        · simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
          exact ⟨.None, s, rfl, rfl, mid⟩
        · simp only [↓reduceIte, List.append_nil]
          exact ⟨.Immediate, s, rfl, rfl, mid⟩
    · simp only [↓reduceIte, List.append_nil]
      exact ⟨_, _, rfl, rfl, fin_held_mid W mid o finAt hov⟩

/-- `receiveFin` stages at most the end-of-stream notice. -/
theorem receiveFin_effects (t : TcpSpec.Tcb) (p : TcpSpec.Segment) :
    (TcpSpec.receiveFin t p).2.1.length ≤ 1 := by
  unfold TcpSpec.receiveFin
  dsimp only
  split_ifs <;> simp

/-- `receive_fin_room` with room for one staged effect. -/
theorem receive_fin_mid (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} (mid : Mid W s a t rel fx)
    (pos : Positions t) (room : fx.length < 24) (p : types.Segment B)
    (exact : PayloadExact W.view p.payload) :
    ∃ need s', rules.TcpConnection.receive_fin W.asRef W.asMut W.clone W.services s p = ok (need, s') ∧
      ackNeed need = (TcpSpec.receiveFin t (segment W.view p)).2.2 ∧
      Mid W s' a (TcpSpec.receiveFin t (segment W.view p)).1 rel
        (fx ++ (TcpSpec.receiveFin t (segment W.view p)).2.1) :=
  receive_fin_room W mid pos p exact (by
    have := receiveFin_effects t (segment W.view p)
    simp only [List.length_append]; omega)

#print axioms receive_fin_room
#print axioms receive_fin_mid

end TcpEngineRefines
