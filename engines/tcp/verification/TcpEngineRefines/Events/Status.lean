import TcpEngineRefines.Events.Keeps

/-! # Status queries (RFC 9293 sections 3.10.6 and 3.8.5)

The STATUS and urgent-status command cores against `TcpSpec.stepCore`,
from `Mid` with nothing released or staged, with their answers staged.

STATUS reports a nonexistent connection in CLOSED, and otherwise reports
the connection state and the exact unsent and ready byte counts (section
3.10.6). The urgent query reports the octets below RCV.UP that the user
has not consumed (section 3.8.5). Receiving positions are stored plus
`2^32`; that offset cancels in the urgent count. The window cursor
establishes that subtracting the FIN and the ready count cannot underflow.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

theorem status_core (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} (c : TcpSpec.Choice) (mid : Mid W s a t [] []) :
    ∃ s', rules.TcpConnection.command_core W.asRef W.asMut W.clone W.services s .Status =
        ok ((TcpSpec.stepCore t c .status).2.2, s') ∧
      Mid W s' a (TcpSpec.stepCore t c .status).1 (TcpSpec.releasedBy t c .status)
        (TcpSpec.stepCore t c .status).2.1 := by
  have r := mid.body.tcb
  have hst := state_is (y := .Closed) r.state
  by_cases closed : t.state = .closed
  · obtain ⟨s', hp, -, m⟩ := push_fx_mid W mid (.Notice (.Error .Nonexistent)) (by simp) (by intro p h; cases h)
    refine ⟨s', ?_, ?_⟩
    · simp only [rules.TcpConnection.command_core, rules.TcpConnection.status, hst, state, closed,
        decide_true, ↓reduceIte, bind_ok, rules.TcpConnection.fail, rules.TcpConnection.tell, hp, TcpSpec.stepCore]
    · simpa only [TcpSpec.stepCore, closed, ↓reduceIte, TcpSpec.releasedBy,
        List.nil_append, effect, notice, error] using m
  · have ready : s.window.ready.val = t.ready.length := by
      rw [← mid.body.window.ready]; simp [readyList]
    obtain ⟨base, text, rv, sv, unsent, rest⟩ := mid.body.send
    obtain ⟨s', hp, -, m⟩ := push_fx_mid W mid
      (.Notice (.Status s.tcb.state s.unsent s.window.ready)) (by simp) (by intro p h; cases h)
    refine ⟨s', ?_, ?_⟩
    · simp only [rules.TcpConnection.command_core, rules.TcpConnection.status, hst, state, closed,
        decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok, receive.Window.impl.ready,
        rules.TcpConnection.tell, hp, TcpSpec.stepCore]
    · simpa only [TcpSpec.stepCore, closed, ↓reduceIte, TcpSpec.releasedBy,
        List.nil_append, effect, notice, r.state, unsent, ready] using m

theorem urgent_status_core (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} (c : TcpSpec.Choice) (mid : Mid W s a t [] []) :
    ∃ s', rules.TcpConnection.command_core W.asRef W.asMut W.clone W.services s .UrgentStatus =
        ok ((TcpSpec.stepCore t c .urgentStatus).2.2, s') ∧
      Mid W s' a (TcpSpec.stepCore t c .urgentStatus).1 (TcpSpec.releasedBy t c .urgentStatus)
        (TcpSpec.stepCore t c .urgentStatus).2.1 := by
  have r := mid.body.tcb
  have w := mid.body.window
  cases hu : s.tcb.rcv_up with
  | none =>
    have absent : t.rcvUp = none := by
      cases h : t.rcvUp with
      | none => rfl
      | some p =>
        obtain ⟨x, hx, -⟩ := (r.rcvUp p).mp h
        rw [hu] at hx
        cases hx
    obtain ⟨s', hp, -, m⟩ := push_fx_mid W mid (.Notice (.Urgent 0#u64)) (by simp) (by intro p h; cases h)
    refine ⟨s', ?_, ?_⟩
    · simp only [rules.TcpConnection.command_core, rules.TcpConnection.urgent_status, hu, bind_ok]
      change (do
        let s1 ← rules.TcpConnection.tell W.asRef W.asMut W.clone W.services
          { s with tcb := { s.tcb with rcv_up := none } } (.Urgent 0#u64)
        ok (false, s1)) = _
      have same : { s with tcb := { s.tcb with rcv_up := none } } = s := by rw [← hu]
      simp only [same, rules.TcpConnection.tell, hp, TcpSpec.stepCore, absent,
        Option.map_none, Option.getD_none, bind_tc_ok]
    · simpa [TcpSpec.stepCore, absent,
        TcpSpec.releasedBy, List.nil_append, effect, notice] using m
  | some up =>
    have pointer : t.rcvUp = some ((up.val : Int) - 2 ^ 32) :=
      (r.rcvUp _).mpr ⟨up, hu, by unfold rpos; omega⟩
    have ready : s.window.ready.val = t.ready.length := by
      rw [← w.ready]; simp [readyList]
    let fin : U64 := if s.tcb.peer_fin then 1#u64 else 0#u64
    have finval : fin.val = if t.peerFin then 1 else 0 := by
      simp only [fin, r.peerFin]
      cases t.peerFin <;> rfl
    have next := w.next
    have rn := r.rcvNext
    unfold rpos at rn
    unfold nextPos at next
    push_cast at next
    have no_underflow : fin.val + s.window.ready.val ≤ s.tcb.rcv_next.val := by
      rw [finval]
      split <;> simp_all <;> omega
    obtain ⟨i, hi, hiv⟩ := TableProofs.ok_of_spec
      (U64.sub_spec (x := s.tcb.rcv_next) (y := fin) (by omega))
    obtain ⟨consumed, hc, hcv⟩ := TableProofs.ok_of_spec
      (U64.sub_spec (x := i) (y := s.window.ready) (by have := hiv.1; omega))
    obtain ⟨left, hl, hlv⟩ := TableProofs.ok_of_spec (sub0_spec up consumed)
    have count : left.val =
        (((up.val : Int) - 2 ^ 32) -
          (t.rcvNext - (if t.peerFin then 1 else 0) - t.ready.length)).toNat := by
      have h1 := hiv.1
      have h2 := hcv.1
      rw [hlv]
      rw [finval] at h1
      split at h1 <;> simp_all <;> omega
    obtain ⟨s', hp, -, m⟩ := push_fx_mid W mid (.Notice (.Urgent left)) (by simp) (by intro p h; cases h)
    refine ⟨s', ?_, ?_⟩
    · simp only [rules.TcpConnection.command_core, rules.TcpConnection.urgent_status, hu]
      have hfin : (if s.tcb.peer_fin then ok (1#u64) else ok (0#u64)) = ok fin := by
        cases h : s.tcb.peer_fin <;> simp only [fin, h, Bool.false_eq_true, ↓reduceIte]
      simp only [hfin, bind_ok, hi, receive.Window.impl.ready, hc, hl]
      change (do
        let s1 ← rules.TcpConnection.tell W.asRef W.asMut W.clone W.services
          { s with tcb := { s.tcb with rcv_up := some up } } (.Urgent left)
        ok (false, s1)) = _
      have same : { s with tcb := { s.tcb with rcv_up := some up } } = s := by rw [← hu]
      simp only [same, rules.TcpConnection.tell, hp, TcpSpec.stepCore, bind_tc_ok]
    · simpa only [TcpSpec.stepCore, pointer, Option.map_some, Option.getD_some,
        TcpSpec.releasedBy, List.nil_append, effect, notice, count] using m

#print axioms status_core
#print axioms urgent_status_core

end TcpEngineRefines

