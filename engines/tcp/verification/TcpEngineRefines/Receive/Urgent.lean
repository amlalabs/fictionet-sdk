import TcpEngineRefines.Receive.ReceiveText
import TcpEngineRefines.Receive.Accept
import TcpEngineSpec.ReassemblyWork

/-! # The urgent pointer on receipt (`receive_urgent`, `TcpSpec.receiveUrgent`)

RFC 9293 sections 3.8.5 and 3.10.7.4, sixth step. A segment with URG in a
readable state moves RCV.UP to the larger of the old pointer and its own
(SEG.SEQ + SEG.UP), and the user is told, with the amount of urgent data
not yet consumed, whenever the pointer moves past what the user has read
(MUST-32, MUST-33).
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open fictionet_engine_tcp

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

theorem urg_bit : ∀ x : Fin 256, ((x.val &&& 32) != 0) = x.val.testBit 5 := by decide +kernel

/-- `has(flags, URG)` reads the URG bit (bit 5). -/
theorem has_urg (f : U8) : rules.has f fictionet_proto_tcp.tcp.flags.URG = ok (f.val.testBit 5) := by
  have e : fictionet_proto_tcp.tcp.flags.URG = 32#u8 := by
    unfold fictionet_proto_tcp.tcp.flags.URG; rfl
  rw [e, has_and]
  have hf : f.val < 256 := by have := f.hBounds; simp only [UScalarTy.numBits] at this; omega
  have key := urg_bit ⟨f.val, hf⟩
  simp only at key
  rw [← key]
  rfl

/-- RFC 9293 section 3.1: the urgent field is read only with URG. -/
theorem segment_urgent (view : B → Slice U8) (p : types.Segment B) :
    (segment view p).urgent = if p.flags.val.testBit 5 then some p.urgent.val else none := by
  have h : (half p.urgent).toNat = p.urgent.val := by
    unfold half
    have := p.urgent.hBounds
    simp only [UScalarTy.numBits] at this
    rw [UInt16.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  simp only [TcpSpec.Segment.urgent, segment, flags, h]

/-- RFC 9293 sections 3.8.5 and 3.10.7.4, sixth step, both sides:
`receive_urgent` returns normally, and the engine after it is
`TcpSpec.receiveUrgent` of the spec TCB, with its notice staged. -/
theorem receive_urgent_room (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} (mid : Mid W s a t rel fx)
    (pos : Positions t) (p : types.Segment B)
    (room : (fx ++ (TcpSpec.receiveUrgent t (segment W.view p)).2).length ≤ 24) :
    ∃ s', rules.TcpConnection.receive_urgent W.asRef W.asMut W.clone W.services s p = ok s' ∧
      Mid W s' a (TcpSpec.receiveUrgent t (segment W.view p)).1 rel
        (fx ++ (TcpSpec.receiveUrgent t (segment W.view p)).2) := by
  have b := mid.body
  have r := b.tcb
  have wv := b.window
  set seg := segment W.view p with hseg
  have hurg := segment_urgent W.view p
  rw [← hseg] at hurg
  -- RCV.UP set to a related pointer.
  have up : ∀ (x : U64) (q : Int), rpos x q →
      Mid W { s with tcb := { s.tcb with rcv_up := some x } } a { t with rcvUp := some q } rel fx := by
    intro x q hx
    have rt : TcbRel { s.tcb with rcv_up := some x } { t with rcvUp := some q } :=
      { r with rcvUp := fun z => by simp; constructor <;> intro h <;> simp_all [rpos] }
    have k : Keeps t { t with rcvUp := some q } :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact mid_tcb mid rt k (fun base text c => SendShape.keep k rfl base text c)
  unfold rules.TcpConnection.receive_urgent
  rw [has_urg]
  simp only [bind_ok]
  cases hu : p.flags.val.testBit 5
  · rw [hu] at hurg
    simp only [Bool.false_eq_true, ↓reduceIte]
    have e : TcpSpec.receiveUrgent t seg = (t, []) := by
      unfold TcpSpec.receiveUrgent; rw [hurg]; simp
    exact ⟨s, rfl, by rw [e, List.append_nil]; exact mid⟩
  rw [hu] at hurg
  simp only [↓reduceIte]
  rw [readable_state, r.state]
  simp only [bind_ok]
  cases hrd : TcpSpec.readable t.state
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have e : TcpSpec.receiveUrgent t seg = (t, []) := by
      unfold TcpSpec.receiveUrgent; rw [hurg]; simp [hrd]
    exact ⟨s, rfl, by rw [e, List.append_nil]; exact mid⟩
  simp only [↓reduceIte]
  have hrn : (s.tcb.rcv_next.val : Int) = t.rcvNext + 2 ^ 32 := r.rcvNext
  have hb := pos.base
  have hrh := pos.rcvHigh
  have hrecv := mid.frame.recv
  have hrl := wv.shape.ready_le
  have hready : t.ready.length = s.window.ready.val := by
    rw [← wv.ready]; simp [readyList]
  obtain ⟨i, hi, hiv⟩ := rcv_lift_rpos_spec W s r ⟨pos.base, pos.rcvHigh⟩ p.seq
  unfold rpos at hiv
  have range := TcpSpec.liftSeq_range t.rcvNext (seq p.seq)
  have hu16 : (UScalar.cast .U64 p.urgent).val = p.urgent.val := by
    apply UScalar.cast_val_mod_pow_greater_numBits_eq
    simp only [UScalarTy.numBits]; omega
  have hub := p.urgent.hBounds
  simp only [UScalarTy.numBits] at hub
  obtain ⟨ptr, hptr, hptrv⟩ := add_ok i (UScalar.cast .U64 p.urgent) (by omega)
  obtain ⟨cons, hcons, hconsv⟩ := TableProofs.ok_of_spec
    (U64.sub_spec (x := s.tcb.rcv_next) (y := s.window.ready) (by omega))
  simp only [hi, lift, hptr, bind_ok, receive.Window.impl.ready, hcons]
  -- The spec's pointer and consumed position.
  set P : Int := TcpSpec.liftSeq t.rcvNext (seq p.seq) + (p.urgent.val : Int) with hP
  set C : Int := t.rcvNext - t.ready.length with hC
  have hPv : (ptr.val : Int) = P + 2 ^ 32 := by rw [hptrv, hu16]; push_cast; omega
  have hCv : (cons.val : Int) = C + 2 ^ 32 := by rw [hconsv.1]; push_cast; omega
  have hseq : seg.seq = seq p.seq := rfl
  have lt_iff : cons < ptr ↔ C < P := by
    have : cons < ptr ↔ cons.val < ptr.val := by scalar_tac
    rw [this]; omega
  have spec_hit : t.rcvUp.all (fun old => decide (old < P)) = true → C < P →
      TcpSpec.receiveUrgent t seg =
        ({ t with rcvUp := some P }, if t.reportErrors then [.urgent (P - C).toNat] else []) := by
    intro h1 h2
    unfold TcpSpec.receiveUrgent
    rw [hurg]
    simp only [hrd, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hseq, ← hP, ← hC, h1,
      Bool.true_and, decide_eq_true_eq, h2]
  have spec_miss : ¬ (t.rcvUp.all (fun old => decide (old < P)) = true ∧ C < P) →
      TcpSpec.receiveUrgent t seg = ({ t with rcvUp := some (max P (t.rcvUp.getD P)) }, []) := by
    intro h
    unfold TcpSpec.receiveUrgent
    rw [hurg]
    simp only [hrd, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hseq, ← hP, ← hC]
    rw [ite_eq_right_iff.mpr (fun h1 => absurd h1 (by simpa using h))]
  -- The pointer moved past what the user read: RCV.UP set and, with
  -- error reports on, the notice.
  have hit : C < P →
      (fx ++ if t.reportErrors then [TcpSpec.Effect.urgent (P - C).toNat] else []).length ≤ 24 →
      ∃ s',
      (if s.tcb.report_errors then do
          let i3 ← ptr - cons
          rules.TcpConnection.tell W.asRef W.asMut W.clone W.services
            { s with tcb := { s.tcb with rcv_up := some ptr } } (types.Notice.Urgent i3)
        else ok { s with tcb := { s.tcb with rcv_up := some ptr } }) = ok s' ∧
      Mid W s' a { t with rcvUp := some P } rel
        (fx ++ if t.reportErrors then [.urgent (P - C).toNat] else []) := by
    intro h2 hroom
    have m := up ptr P hPv
    by_cases hre : s.tcb.report_errors = true
    swap
    · have hre' : s.tcb.report_errors = false := by simpa using hre
      have : t.reportErrors = false := by rw [← r.reportErrors, hre']
      rw [ite_eq_right_of_eq_false _ _ (eq_false hre), ite_eq_right_of_eq_false _ _ (eq_false (by rw [this]; simp)),
        List.append_nil]
      exact ⟨_, rfl, m⟩
    · have : t.reportErrors = true := by rw [← r.reportErrors, hre]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hre), ite_eq_left_of_eq_true _ _ (eq_true this)]
      obtain ⟨i3, hi3, hi3v⟩ := TableProofs.ok_of_spec
        (U64.sub_spec (x := ptr) (y := cons) (by omega))
      obtain ⟨s', hp, -, m'⟩ := push_fx_mid W m (.Notice (.Urgent i3))
        (by rw [this] at hroom; simp at hroom; omega)
        (by intro p h; cases h)
      refine ⟨s', by simp only [hi3, bind_ok, rules.TcpConnection.tell]; exact hp, ?_⟩
      have : (P - C).toNat = i3.val := by rw [hi3v.1]; omega
      rw [this]
      simpa [effect, notice] using m'
  have hup := r.rcvUp
  cases hu' : s.tcb.rcv_up with
  | none =>
    have tu : t.rcvUp = none := by
      cases e : t.rcvUp with
      | none => rfl
      | some q => obtain ⟨x, hx, -⟩ := (hup q).mp e; rw [hu'] at hx; cases hx
    rw [bind_pair_ok (m := (ok (none, true) : Result (Option U64 × Bool))) rfl]
    by_cases hlt : C < P
    · have hc : (true && decide (cons < ptr)) = true := by simpa using lt_iff.mpr hlt
      simp only [hc, ↓reduceIte]
      rw [spec_hit (by rw [tu]; rfl) hlt] at room ⊢
      exact hit hlt room
    · have hc : (true && decide (cons < ptr)) = false := by simpa [lt_iff] using hlt
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      rw [spec_miss (by simp [hlt]), tu]
      simp only [Option.getD_none, max_self, List.append_nil]
      exact ⟨_, rfl, up ptr P hPv⟩
  | some old =>
    have tu : t.rcvUp = some ((old.val : Int) - 2 ^ 32) := by
      cases e : t.rcvUp with
      | none =>
        have := (hup ((old.val : Int) - 2 ^ 32)).mpr ⟨old, hu', by unfold rpos; ring⟩
        rw [e] at this; cases this
      | some g =>
        obtain ⟨x, hx, hxv⟩ := (hup g).mp e
        rw [hu'] at hx; cases hx
        unfold rpos at hxv
        congr 1; omega
    set O : Int := (old.val : Int) - 2 ^ 32 with hO
    have old_lt : old < ptr ↔ O < P := by
      have : old < ptr ↔ old.val < ptr.val := by scalar_tac
      rw [this]; omega
    rw [bind_pair_ok (m := (ok (some old, decide (old < ptr)) : Result (Option U64 × Bool))) rfl]
    by_cases hh : O < P ∧ C < P
    · have hc : (decide (old < ptr) && decide (cons < ptr)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨old_lt.mpr hh.1, lt_iff.mpr hh.2⟩
      simp only [hc, ↓reduceIte]
      rw [spec_hit (by rw [tu]; simp [hh.1]) hh.2] at room ⊢
      exact hit hh.2 room
    · have hc : (decide (old < ptr) && decide (cons < ptr)) = false := by
        rw [Bool.eq_false_iff]
        simp only [ne_eq, Bool.and_eq_true, decide_eq_true_eq]
        rw [old_lt, lt_iff]
        exact hh
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨m, hm, hmv⟩ := TableProofs.ok_of_spec (max64_spec ptr old)
      simp only [hm, bind_ok]
      rw [spec_miss (by rw [tu]; simpa using hh), tu]
      simp only [Option.getD_some, List.append_nil]
      exact ⟨_, rfl, up m (max P O) (by unfold rpos; rw [hmv]; push_cast; omega)⟩

#print axioms has_urg
/-- `receive_urgent_room` with room for one staged effect. -/
theorem receive_urgent_mid (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} (mid : Mid W s a t rel fx)
    (pos : Positions t) (room : fx.length < 24) (p : types.Segment B) :
    ∃ s', rules.TcpConnection.receive_urgent W.asRef W.asMut W.clone W.services s p = ok s' ∧
      Mid W s' a (TcpSpec.receiveUrgent t (segment W.view p)).1 rel
        (fx ++ (TcpSpec.receiveUrgent t (segment W.view p)).2) :=
  receive_urgent_room W mid pos p (by
    have := (TcpSpec.Work.receiveUrgent_receive t (segment W.view p)).2.2.2
    simp only [List.length_append]; omega)

#print axioms receive_urgent_room
#print axioms receive_urgent_mid

end TcpEngineRefines
