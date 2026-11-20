import TcpEngineRefines.Receive.ReceiveText
import TcpEngineRefines.Events.TimeWait

/-! # Taking the peer's FIN (`take_fin`, `TcpSpec.takeFin`)

RFC 9293 section 3.10.7.4, eighth step: a FIN taken in sequence advances
RCV.NXT over it, records that the peer has closed (the receive window's
cursor stays where the text ended: `WindowView.next` counts the FIN), and
moves ESTABLISHED to CLOSE-WAIT, FIN-WAIT-1 to CLOSING and FIN-WAIT-2 to
TIME-WAIT, which starts the 2 MSL timer (`settleFin`).
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open fictionet_engine_tcp

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- The engine TCB after `take_fin`, before TIME-WAIT. -/
def finTcb (tc : control.Tcb) (i i1 : U64) (x : types.State) : control.Tcb :=
  { tc with rcv_next := i, rcv_window := i1, state := x, peer_fin := true, held_fin := none }

/-- `takeFin`'s TCB before `settleFin`. -/
def finSpec (t : TcpSpec.Tcb) (st : TcpSpec.State) : TcpSpec.Tcb :=
  { t with peerFin := true, heldFin := none, rcvNext := t.rcvNext + 1, rcvWindow := t.rcvWindow - 1, state := st }

/-- RFC 9293 section 3.10.7.4, eighth step, both sides: in a readable state
before the peer's FIN, `take_fin` returns normally and the engine after it
is `TcpSpec.takeFin` of the spec TCB, TIME-WAIT's timers included. -/
theorem take_fin_mid (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} (mid : Mid W s a t rel fx)
    (pos : Positions t) (hrd : TcpSpec.readable t.state = true) (pf : t.peerFin = false) :
    ∃ s', rules.TcpConnection.take_fin W.asRef W.asMut W.clone W.services s = ok s' ∧
      Mid W s' a (TcpSpec.takeFin t) rel fx := by
  have b := mid.body
  have r := b.tcb
  have wv := b.window
  have hrn : (s.tcb.rcv_next.val : Int) = t.rcvNext + 2 ^ 32 := r.rcvNext
  have hrh := pos.rcvHigh
  have one : (1#u64 : U64).val = 1 := rfl
  obtain ⟨i, hi, hiv⟩ := add_ok s.tcb.rcv_next 1#u64 (by omega)
  obtain ⟨i1, hi1, hi1v⟩ := TableProofs.ok_of_spec (sub0_spec s.tcb.rcv_window 1#u64)
  -- The engine and the spec after the FIN, for an arm's new state `x`.
  have arm : ∀ x : types.State,
      TcpSpec.holdsSequence (state x) = TcpSpec.holdsSequence t.state →
      ¬ (state x = .synSent ∨ state x = .synReceived) →
      Mid W { s with tcb := finTcb s.tcb i i1 x } a
        (finSpec t (state x)) rel fx := by
    intro x hs _ho
    have rt : TcbRel (finTcb s.tcb i i1 x)
        (finSpec t (state x)) :=
      { r with
        rcvNext := by show (i.val : Int) = t.rcvNext + 1 + 2 ^ 32; rw [hiv, one]; push_cast; omega
        rcvWindow := by show i1.val = t.rcvWindow - 1; rw [hi1v, r.rcvWindow, one]
        state := rfl
        peerFin := rfl
        heldFin := fun q => by simp [finSpec, finTcb]
        rtt := r.rtt.leave }
    have wt : WindowView s.window
        (finSpec t (state x)) :=
      { shape := wv.shape
        runs := wv.runs
        next := by
          have := wv.next
          simp only [pf, Bool.false_eq_true, ↓reduceIte, Int.add_zero] at this
          show nextPos s.window + (if true = true then 1 else 0) = t.rcvNext + 1
          rw [this]; rfl
        ready := wv.ready
        held := wv.held }
    have kt : KeepsRecv t
        (finSpec t (state x)) :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact mid_recv mid rt wt kt (fun base text c => SendShape.keepRecv kt hs base text c)
  have hst := r.state
  unfold rules.TcpConnection.take_fin
  simp only [hi, hi1, bind_ok]
  unfold TcpSpec.takeFin TcpSpec.settleFin
  cases hs : s.tcb.state <;> rw [hs] at hst <;> simp only [state] at hst <;> rw [← hst] at hrd ⊢ <;>
    simp only [TcpSpec.readable, Bool.false_eq_true] at hrd <;>
    simp only [state_eq_spec, state, bind_ok, reduceCtorEq, decide_false, decide_true,
      Bool.false_eq_true, ↓reduceIte]
  · exact ⟨_, rfl, arm .CloseWait (by rw [← hst]; rfl) (by simp [state])⟩
  · exact ⟨_, rfl, arm .Closing (by rw [← hst]; rfl) (by simp [state])⟩
  · exact enter_time_wait_mid W (arm .TimeWait (by rw [← hst]; rfl) (by simp [state])) rfl

#print axioms take_fin_mid

end TcpEngineRefines
