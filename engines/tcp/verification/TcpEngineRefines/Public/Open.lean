import TcpEngineRefines.Trunk.Wrap
import TcpEngineRefines.Finalize
import TcpEngineRefines.Events.Syn
import TcpEngineRefines.Receive.Segment

/-! # The two opens that draw an ISS: cores and public step theorems

An OPEN with a remote socket (`.activeOpen`, RFC 9293 section 3.10.1) and
the acceptance of a pending connection (`.accept`, section 3.10.1 with the
PENDING state) each draw an ISS from the world (section 3.4.1) and send a
first SYN. Each core meets `CommandCore` from what the machine carries:

- `active_open_contract`: `active_open_core` (Events/Syn.lean), with
  `Tcb.Opened` and `Tcb.UpQueued` from `Inner`'s `carried`;
- `accept_contract`: `accept_of` (Receive/Segment.lean) over
  `listen_syn_of` (Events/Syn.lean), at the ISS the world draws
  (`drawn_fresh`), with `Ready.stale` as the timestamp records' freshness.

`command_event_of_core` then gives each its public step theorem.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- RFC 9293 section 3.4.1: the ISS the world draws for the connection
(`drawnIss`) is the source's value on the wire, in the engine's cycle. -/
theorem drawn_fresh (W : World B S) (a : TcpSpec.Shell) (t : TcpSpec.Tcb)
    (pair : a.engine.pair = W.pair) :
    TcpSpec.wireSeq (drawnIss W t) = TcpSpec.wireSeq ((W.source.forPair a.engine.pair).at t.now) ∧
      2 ^ 32 ≤ drawnIss W t ∧ drawnIss W t < 2 ^ 33 := by
  rw [pair]
  have h := (TcpSpec.wireSeq ((W.source.forPair W.pair).at t.now)).toNat_lt
  unfold drawnIss
  refine ⟨?_, by omega, by omega⟩
  apply UInt32.toNat.inj
  rw [TcpSpec.wireSeq_toNat]
  omega

/-- The core of an OPEN with a remote socket meets the contract. -/
theorem active_open_contract (W : World B S) (b : Bool) :
    CommandCore W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER (.ActiveOpen b) := by
  intro s a t mid _ ready inner
  exact active_open_core W mid ready inner.carried.1 inner.sendFacts.upQueued b

/-- The core of accepting a pending connection meets the contract, at the
ISS the world draws. Accepting releases no deferred segment. -/
theorem accept_contract (W : World B S) :
    CommandCore W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER .Accept := by
  intro s a t mid _ ready inner
  obtain ⟨fresh, lo, hi⟩ := drawn_fresh W a t mid.frame.pair
  refine ⟨drawnIss W t, fresh, ⟨lo, hi⟩, ?_⟩
  obtain ⟨S0, Y, D, side⟩ := ready.side
  obtain ⟨s', hs, m⟩ := accept_of W (listen_syn_of W) s a 1 t mid ⟨inner, S0, Y, D, side⟩
    (by simp [TcpSpec.innerSlack]) ready.stale
  have none : TcpSpec.guardedRelease t a.choice (.accept (drawnIss W t)) = [] := by
    unfold TcpSpec.guardedRelease
    split <;> rfl
  refine ⟨s', (TcpSpec.guardedCore t a.choice (.accept (drawnIss W t))).2.1, ?_, ?_, ?_⟩
  · exact hs
  · show _ = TcpSpec.guardedRelease t a.choice (.accept (drawnIss W t)) ++ _
    rw [none, List.nil_append]
    rfl
  · show Mid W s' a _ (TcpSpec.guardedRelease t a.choice (.accept (drawnIss W t))) _
    rw [none]
    exact m

/-- RFC 9293 section 3.10.1: the translated OPEN with a remote socket is
the machine's step for it. -/
theorem active_open_event (W : World B S) (b : Bool) :
    CommandEventAt W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER (.ActiveOpen b) :=
  command_event_of_core W _ (finalize_of W) (active_open_contract W b)

/-- RFC 9293 section 3.10.1 with the PENDING state: the translated
acceptance of a pending connection is the machine's step for it. -/
theorem accept_event (W : World B S) :
    CommandEventAt W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER .Accept :=
  command_event_of_core W _ (finalize_of W) (accept_contract W)

#print axioms drawn_fresh
#print axioms active_open_contract
#print axioms accept_contract
#print axioms active_open_event
#print axioms accept_event

end TcpEngineRefines
