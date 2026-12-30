import DhcpEngine.Effect.Returns.LeaseTimes
import DhcpEngine.Effect.Client.Nak
import DhcpEngine.Effect.Client.NakBackoffNext
import DhcpEngine.Effect.Client.Rebooting
import DhcpEngine.Effect.Client.BindAck
import DhcpEngine.Effect.Client.HoldCandidate
import DhcpEngine.Effect.Client.AwaitsCheck
import DhcpEngine.Effect.Client.AckFor
import DhcpEngine.Effect.Client.AcceptAck
import DhcpEngine.Effect.Client.Answer

/-! # Positive and negative replies preserve the clock bounds -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpEffect

set_option autoImplicit false

namespace DhcpReturns

variable {A B M O Q V W S E : Type} {read : core.convert.AsRef B (Slice U8)}
    {cl : core.clone.Clone B} {inst : Memory M B O Q V W S} {source : Entropy E}

local notation "State" => Client B M O Q V W S

variable {c : Client B M O Q V W S} {n : Nat}

theorem nak_returns (ops : Supplied read cl inst) (draws : Draws source)
    (h : Bounds c n) (hn : n ≤ 70) (e : E) :
    Finishes (n+1) (Client.nak read cl inst source c e) := by
  rw [Client.nak, rebooting_eq, bind_ok]
  cases c.lease <;> simp only [bind_ok, uncurry_apply_pair]
  · obtain ⟨s, ran, hs⟩ := restart_returns ops draws
      (c := { c with lease := none, reboot_rejected := c.reboot_rejected ||
        DhcpClientRecv.isRebooting c.phase }) (n := n) (by exact h) (by omega) e _ h.delay
    simp only [ran, bind_ok, nak_backoff_next_eq]
    exact ⟨_, rfl, { hs with delay := (nakBackoffNext_le _ _).trans hs.maximum }⟩
  · refine Finishes.bind (notice_returns ops (n := n) ?_ _) ?_
    · exact h
    intro s hs
    obtain ⟨t, ran, ht⟩ := restart_returns ops draws hs (by omega) e _ hs.delay
    simp only [ran, bind_ok, nak_backoff_next_eq]
    exact ⟨_, rfl, { ht with delay := (nakBackoffNext_le _ _).trans ht.maximum }⟩

private theorem install_returns (ops : Supplied read cl inst) (h : Bounds c n) (l : Lease B) :
    Finishes n (Client.hold_candidate read cl inst c l) ∧
    Finishes n (Client.bind_ack read cl inst c l) := by
  obtain ⟨cfg, copy⟩ := clone_configuration ops.clone l.configuration
  constructor
  · rw [Client.hold_candidate]
    exact output_returns ops (by exact h) _
  · rw [Client.bind_ack, copy, bind_ok]
    exact notice_returns ops (by exact h) _

theorem ack_returns (ops : Supplied read cl inst) (draws : Draws source)
    (h : Bounds c n) (hn : n ≤ 70) (e : E) (m : Received B) (f : Facts) (t : Times) :
    Finishes (n+1) (Client.accept_ack read cl inst source c e m f t) := by
  let clean : State := { c with nak_backoff_ms := 0#u64 }
  have b : Bounds clean n := { h with delay := by dsimp only [clean]; scalar_tac }
  rw [Client.accept_ack, DhcpClientTimers.reached_eq, bind_ok]
  split
  · cases c.lease <;> simp only [bind_ok, uncurry_apply_pair]
    · exact restart_returns ops draws (by exact b) (by omega) e _ (by scalar_tac)
    · exact expire_returns ops draws (by exact b) (by omega) e _
  · obtain ⟨new, fuzz⟩ := fuzz_returns read cl inst draws clean e f t
    obtain ⟨⟨cfg, s⟩, ran, hs⟩ := configure_returns ops (c := clean) b m
      (DhcpAddress.addr m.reading.header.yiaddr)
    have count := hs.draws
    obtain ⟨i, add, iv⟩ := ok_of_spec
      (U64.add_spec (x := s.entropy_index) (y := 1#u64) (by scalar_tac))
    have inc : Bounds ({ s with entropy_index := i } : State) (n+1) :=
      { Bounds.more hs (Nat.le_succ n) with draws := by dsimp only; scalar_tac }
    obtain ⟨u, check, hu⟩ := vendor_returns ops (c := { s with entropy_index := i }) inc m
    unfold clean at fuzz ran
    simp only [DhcpAddress.from_bits_eq, fuzz, ran, add, check, bind_ok, uncurry_apply_pair,
      awaits_check_eq]
    split
    · exact (install_returns ops hu _).1
    · exact (install_returns ops hu _).2

theorem answer_returns (ops : Supplied read cl inst) (draws : Draws source)
    (h : Bounds c n) (hn : n ≤ 70) (e : E) (m : Received B) :
    Finishes (n+1) (Client.answer read cl inst source c e m) := by
  unfold Client.answer
  have skip := Bounds.more h (Nat.le_succ n)
  cases m.reading.kind <;> try exact ⟨_, rfl, skip⟩
  · cases c.candidate with
    | some l => simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]; exact ⟨_, rfl, by exact skip⟩
    | none =>
      obtain ⟨⟨f, s⟩, run, hs⟩ := facts_returns ops (c := { c with candidate := none })
        (n := n) (by exact h) m
      obtain ⟨o, times⟩ := times_returns read cl inst (c := s) hs.toTimesFit m.reading.header.yiaddr f
      have idle := Bounds.more hs (Nat.le_succ n)
      simp only [run, times, ack_for_eq, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
      split
      · cases o
        · exact ⟨_, rfl, idle⟩
        · exact ack_returns ops draws hs hn e m f _
      · exact ⟨_, rfl, idle⟩
  · exact nak_returns ops draws h hn e

end DhcpReturns
