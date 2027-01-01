import DhcpEngine.Lemmas.Client.Stage.Quiet
import DhcpEngine.Inv.Client.Frame

/-! # An INFORM given up is the spec's `informGiveUp` step

With no DHCPACK to its DHCPINFORM by the retransmission moment after 60
seconds or four tries, once the exchange has broadcast, the client goes to
INFORMED with suitable defaults (RFC 2131 §4.4.3, §4.4.4,
`Dhcp.ClientStep.informGiveUp`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)
open DhcpClientView

namespace DhcpClientStart

section GiveUpInform

variable {B M O Q V W S E : Type} {OUT : Nat}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S) (EInst : Entropy E)

/-- `Client.give_up_inform`'s stage is the spec's `informGiveUp` step, which
meets `StepOk`, and the invariant holds after it. -/
theorem give_up_inform_step (vals : Slice U8) (entropy : E)
    (c c₁ : Client B M O Q V W S) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M O Q V W S)))
    (hI : Inv asRef inst OUT EInst c.config vals entropy c g T)
    (hp : c.phase = .Informing) (hcand : c.candidate = none)
    (hnext : ∃ x, c.next_at = some x ∧ x.val ≤ c.now.val) (htried : triedOf c = true)
    (hroom : (itemsOf inst c.outputs).length + 6 ≤ OUT)
    (h : Client.give_up_inform asRef cl inst c = ok c₁) :
    StageConcl asRef inst OUT EInst c.config vals entropy g T ⟨c, some (.giveUp c.now.val), c₁⟩ ∧
      Grow c c₁ := by
  obtain ⟨q, n, hq, hc₁⟩ := give_up_inform_ok asRef cl inst c c₁ h (itemsOf inst c.outputs) hI.queue
    (room_lt _ _ hroom)
  have hl : c.lease = none := by
    cases hl : c.lease with
    | none => rfl
    | some _ =>
      have := hI.shape.lease_phase (by rw [hl]; rfl)
      rw [hp] at this; cases this
  have f_phase : c₁.phase = .Informed := by subst hc₁; rfl
  have f_out : c₁.outputs = q := by subst hc₁; rfl
  have f_next : c₁.next_at = none := by subst hc₁; rfl
  have hT := run_nonempty asRef inst EInst hI (by rw [hp]; exact fun h => by cases h)
  have hsends := sendsIn_notice inst c c₁ q n hq f_out
  have hvals := valsOf_eq inst c vals hI.values
  have hout : outsOf inst c (valsOf inst c) (stateOf asRef inst c g) (.giveUp c.now.val)
      (sendsIn inst c c₁) = [] := by rw [hsends]; rfl
  have hg' : ghostNext g (stateOf asRef inst c g) (.giveUp c.now.val) c₁ [] = g := rfl
  have hstate : stateOf asRef inst c₁ g = { stateOf asRef inst c g with phase := .informed } := by
    subst hc₁
    simp [stateOf, hp, phaseOf, usesLease, holdsOffers, valsOf]
  let r : Dhcp.ClientRunStep := ⟨stateOf asRef inst c g, .giveUp c.now.val,
    stateOf asRef inst c₁ g, []⟩
  let st : Stage (Client B M O Q V W S) := ⟨c, some (.giveUp c.now.val), c₁⟩
  have hrw : r.s'.retryWaiting = false := by
    show (stateOf asRef inst c₁ g).retryWaiting = false
    rw [hstate]; simp [Dhcp.ClientState.retryWaiting]
  have hctx : Dhcp.clientRetryContext ((T ++ [(r, st)]).map (·.1)) = none := by
    rw [List.map_append]; exact ctx_none _ r hrw
  have hlast : ((T ++ [(r, st)]).map (·.1)).getLast? = some r := by simp
  have hsl : (stateOf asRef inst c g).lease = none := by
    show c.lease.map leaseOf = none
    rw [hl]; rfl
  have hsp : (stateOf asRef inst c g).phase = .informing := by
    show phaseOf c.phase = _
    rw [hp]; rfl
  have hbt : (stateOf asRef inst c g).broadcastTried = true := by
    show g.broadcastTried = true
    rw [hI.tried (Or.inr (Or.inr (Or.inr hp))), htried]
  refine ⟨?_, ⟨by subst hc₁; rfl, by subst hc₁; exact Nat.le_add_right _ _,
    by subst hc₁; exact Nat.le_add_right _ _⟩⟩
  unfold StageConcl
  rw [stepsOf_mk, hout, hg']
  show Inv asRef inst OUT EInst c.config vals entropy c₁ g (T ++ [(r, st)]) ∧
    ∀ i (hi : i < (T ++ [(r, st)]).length), T.length ≤ i →
      StepOk EInst c.config vals entropy (T ++ [(r, st)]) i hi
  refine ⟨?_, ?_⟩
  · refine
      DhcpClientInvFrame.inv_frame_with_shape asRef inst EInst hI
        [.nextAt, .phase, .outputs]
        (by intro p hp; cases p <;> first | exact absurd (by decide) hp | (rw [hc₁]; rfl))
        true (fun _ => rfl) false (fun h => by cases h)
        (by
          intro sf hsf
          cases sf with
            | leasePhase => exact fun h => by subst hc₁; rw [hl] at h; cases h
            | candidatePhase => exact fun h => by subst hc₁; rw [hcand] at h; cases h
            | initClean => exact fun h => by rw [f_phase] at h; rcases h with h | h <;> cases h
            | rebootOffers => exact fun h => by rw [f_phase] at h; cases h
            | leaseClean => exact fun h => by rw [f_phase] at h; cases h
            | stoppedClean => exact fun h => by rw [f_phase] at h; cases h
            | requestingChosen => exact fun h => by rw [f_phase] at h; cases h
            | rebootingRemembered => exact fun h => by rw [f_phase] at h; cases h
            | renewingLease => exact fun h => by rw [f_phase] at h; rcases h with h | h <;> cases h
            | informingAddress => exact fun h => by rw [f_phase] at h; cases h
            | informPhase => exact fun _ => Or.inr f_phase
            | rebootOk => exact fun h => by rw [f_phase] at h; rcases h with h | h <;> cases h
            | knownDst => exact fun h => by rw [f_phase] at h; cases h
            | xidLast =>
              exact (fun h => by
                rw [f_phase] at h
                rcases h with h | h | h | h | h | h <;> cases h)
            | offerRows => exact fun h => by rw [f_phase] at h; cases h
            | _ => exact absurd hsf (by decide))
        (by
          intro f hf
          cases f with
            | queue =>
              dsimp only [DhcpClientInvFrame.Fld.holds]
              rw [f_out, itemsOf_of_queued hq]; exact hq
            | queueRoom =>
              dsimp only [DhcpClientInvFrame.Fld.holds]
              have hu : unchecked c₁ = 0 := by unfold unchecked; subst hc₁; simp [hl]
              rw [f_out, itemsOf_of_queued hq, List.length_append, List.length_singleton, hu]
              exact room_one _ _ hroom
            | start => exact fun h => by simp at h
            | lastState =>
              dsimp only [DhcpClientInvFrame.Fld.holds]
              intro r' hr'
              rw [hlast, Option.mem_def, Option.some.injEq] at hr'
              subst hr'
              exact ⟨rfl, by subst hc₁; exact le_refl _⟩
            | lastXid =>
              dsimp only [DhcpClientInvFrame.Fld.holds]
              rw [List.map_append, List.map_cons, List.map_nil, lastXid_quiet _ r rfl rfl, hI.last_xid]
              subst hc₁; rfl
            | retry =>
              dsimp only [DhcpClientInvFrame.Fld.holds]
              intro start count sent h
              rw [hctx] at h; cases h
            | due =>
              dsimp only [DhcpClientInvFrame.Fld.holds]
              intro r' hr'
              rw [hlast, Option.mem_def, Option.some.injEq] at hr'
              subst hr'
              refine ⟨fun l hl' => ?_, fun l _ hc' => ?_, fun hw => ?_⟩
              · change c₁.lease.map leaseOf = some l at hl'
                subst hc₁; rw [hl] at hl'; cases hl'
              · change c₁.candidate.map leaseOf = some l at hc'
                subst hc₁; rw [hcand] at hc'; cases hc'
              · rw [hrw] at hw; cases hw
            | tried =>
              exact (fun h => by
                rw [f_phase] at h
                rcases h with h | h | h | h <;> cases h)
            | collected => exact fun h => by rw [f_phase] at h; cases h
            | ctxSome =>
              exact (fun hw => by
                have : r.s'.retryWaiting = true := hw
                rw [hrw] at this; cases this)
            | waits => exact ⟨by simp [f_phase], by simp [f_phase]⟩
            | _ => exact absurd hf (by decide))
  · intro i hi hge
    have hile : i ≤ T.length := by
      rw [List.length_append, List.length_singleton] at hi
      exact Nat.lt_succ_iff.1 hi
    obtain rfl : i = T.length := Nat.le_antisymm hile hge
    refine stepOk_snoc EInst c.config vals entropy T r st hi ?_ ?_ ?_ ?_ ?_ ?_
    · refine ⟨?_, ⟨rfl, rfl⟩, ?_, ⟨?_, ?_⟩⟩
      · show Dhcp.ClientStep (stateOf asRef inst c g) (.giveUp c.now.val)
          (stateOf asRef inst c₁ g) []
        rw [hstate]
        exact Dhcp.ClientStep.informGiveUp _ c.now.val hsp hbt
      · intro l _ hu
        have : (stateOf asRef inst c g).usesAddress = false := by
          simp [Dhcp.ClientState.usesAddress, hsp]
        rw [this] at hu; cases hu
      · exact ⟨(fun _ _ h => by rw [hsp] at h; cases h), (fun _ _ h => by rw [hsp] at h; cases h)⟩
      · intro x hx; cases hx
    · intro x hx; cases hx
    · intro x hx; cases hx
    · exact retry_at_moment asRef inst EInst entropy hI hT hnext r st rfl rfl hrw
    · intro h0
      exact absurd (List.length_eq_zero_iff.1 h0) hT
    · exact link_no_lease asRef inst EInst hI r rfl hsl rfl

end GiveUpInform

end DhcpClientStart
