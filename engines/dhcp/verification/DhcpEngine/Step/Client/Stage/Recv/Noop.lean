import DhcpEngine.Lemmas.Client.Stage.Recv.Frame

/-! # A received message the client does not act on

Reading a message rebuilds the option index and may reuse the scratch
arena; neither is part of the client's state as the RFC reads it
(`stateOf`). A receive that changes nothing else keeps the invariant
(`inv_frame`): from a stopped client it is no step (`recv_stopped`), from
any other it is the spec step that takes the message for an offer received,
or leaves the state as it was, a discard (`recv_noop`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)

namespace DhcpClientRecv

open DhcpClientView DhcpClientTimers

section Noop

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- A stopped client takes no step: the receive keeps the invariant. -/
theorem recv_stopped {config : ClientConfig} {vals : Slice U8} {entropy : E}
    (c : Client B M V D W S OFFERS OUT) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT))) (i : dhcp.Index) (scr : S)
    (hinv : Inv asRef inst EInst config vals entropy c g T) (hfl : Floor inst scr) :
    StageConcl asRef inst EInst config vals entropy g T ⟨c, none, reread c i scr⟩ ∧
      Grow c (reread c i scr) ∧ Settles asRef cl inst EInst entropy 3 (reread c i scr) := by
  refine ⟨⟨?_, fun j hj hle => ?_⟩, ⟨rfl, Nat.le_add_right _ _, Nat.le_add_right _ _⟩,
    settles3 asRef cl inst EInst entropy _ ⟨hinv.shape.started_le, hinv.now_le⟩⟩
  · simp only [stepsOf, List.append_nil]
    exact inv_frame asRef inst EInst c g T i scr hinv hfl
  · simp only [stepsOf, List.append_nil] at hj
    omega

/-- A receive the client does not act on, from a client that is not
stopped, is the spec step that collects the message, for a selectable
DHCPOFFER its preferences refuse, else the one that discards it. -/
theorem recv_noop {config : ClientConfig} {vals : Slice U8} {entropy : E}
    (c : Client B M V D W S OFFERS OUT) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT))) (i : dhcp.Index) (scr : S)
    (msg : Dhcp.Message)
    (hinv : Inv asRef inst EInst config vals entropy c g T) (hfl : Floor inst scr)
    (hp : c.phase ≠ .Stopped)
    (hlease : ∀ l, c.lease = some l → rch c.now l.expires = false ∧
      (c.phase = .Bound → rch c.now l.t1 = false) ∧ (c.phase = .Renewing → rch c.now l.t2 = false))
    (hnext : c.candidate = none → retryOf c ≠ none → rch c.now c.next_at = false)
    (hstep : ¬ ((stateOf asRef inst c g).phase = .selecting ∧
        (stateOf asRef inst c g).matches msg ∧ Dhcp.selectableOffer msg) →
      Dhcp.ClientStep (stateOf asRef inst c g) (.recv msg false c.now.val)
        (stateOf asRef inst c g) []) :
    StageConcl asRef inst EInst config vals entropy g T
        ⟨c, some (.recv msg false c.now.val), reread c i scr⟩ ∧
      Grow c (reread c i scr) ∧ Settles asRef cl inst EInst entropy 3 (reread c i scr) := by
  have hnt : T ≠ [] := fun h => hp (hinv.start h).1
  have hg := ghost_recv_offers g (stateOf asRef inst c g) msg c.now.val (reread c i scr) (by
    rintro ⟨h1, h2, -⟩
    exact absurd (h1.symm.trans h2) (by decide))
  have hstate : Dhcp.ClientStep (stateOf asRef inst c g) (.recv msg false c.now.val)
      (stateOf asRef inst (reread c i scr)
        (ghostNext g (stateOf asRef inst c g) (.recv msg false c.now.val) (reread c i scr) [])) []
      ∧ ∀ x ∈ g.offers, x ∈ (ghostNext g (stateOf asRef inst c g) (.recv msg false c.now.val)
        (reread c i scr) []).offers := by
    by_cases hc : (stateOf asRef inst c g).phase = .selecting ∧
        (stateOf asRef inst c g).matches msg ∧ Dhcp.selectableOffer msg
    · have hkeep : holdsOffers c.phase = true := by
        have h1 : phaseOf c.phase = .selecting := hc.1
        cases h : c.phase <;> rw [h] at h1 <;> first | rfl | cases h1
      have hs := Dhcp.ClientStep.collect (stateOf asRef inst c g) msg false c.now.val hc.1 hc.2.1 hc.2.2
      rw [hg]
      simp only [ghostNext, hc, and_self, ↓reduceIte]
      refine ⟨?_, fun x hx => List.mem_append_left _ hx⟩
      rw [show (stateOf asRef inst c g).offers = g.offers from ite_eq_left hkeep] at hs
      show Dhcp.ClientStep _ _ { stateOf asRef inst c g with
        offers := if holdsOffers c.phase then g.offers ++ [msg] else [] } []
      rwa [ite_eq_left hkeep]
    · rw [hg]
      simp only [ghostNext, hc, ↓reduceIte]
      exact ⟨hstep hc, fun x hx => hx⟩
  have hinv' := inv_frame asRef inst EInst c g T i scr hinv hfl
  refine ⟨?_, ⟨rfl, Nat.le_add_right _ _, Nat.le_add_right _ _⟩,
    settles3 asRef cl inst EInst entropy _ ⟨hinv.shape.started_le, hinv.now_le⟩⟩
  apply recv_round asRef inst EInst config vals entropy g T c (reread c i scr) msg hinv hnt
  · simp [sendsIn]
  · rfl
  · exact hstate.1
  · exact quiet_expiry asRef inst c g _ rfl (fun l hl => (hlease l hl).1)
  · exact quiet_timers asRef inst c g _ _ rfl (fun l hl => (hlease l hl).2)
  · exact quiet_deadline asRef inst EInst c g T hinv hnext
  · intro hw
    exact ⟨hw, rfl, (state_waiting asRef inst c g hw).1, rfl⟩
  · rfl
  · exact hinv'.config_eq
  · exact hinv'.values
  · exact hinv'.queue
  · exact hinv'.queue_room
  · exact hinv'.shape
  · exact hinv'.scratch_room
  · rw [hg]; exact hinv.no_reuse
  · rw [hg]; exact hinv.tried
  · exact fun hp k hk o ho => hstate.2 _ (hinv.collected hp k hk o ho)

end Noop

end DhcpClientRecv
