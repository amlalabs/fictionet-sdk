import DhcpEngine.Lemmas.Client.Stage.Quiet
import DhcpEngine.Inv.Client.Frame

/-! # A request given up is the spec's `giveUp` step

With no DHCPACK or DHCPNAK by the retransmission moment after the
configured attempts, once the exchange has broadcast, a REQUESTING or
REBOOTING client goes back to INIT (RFC 2131 §3.1 step 5, §3.2 step 3,
§4.4.4, `Dhcp.ClientStep.giveUp`) and restarts after one to ten seconds. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)
open DhcpClientView

namespace DhcpClientStart

section GiveUpFail

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- `Client.fail`'s stage from REQUESTING or REBOOTING is the spec's `giveUp`
step, which meets `StepOk`, and the invariant holds after it. -/
theorem give_up_fail_step (vals : Slice U8) (entropy : E)
    (c c₁ : Client B M V D W S OFFERS OUT) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT)))
    (hI : Inv asRef inst EInst c.config vals entropy c g T) (hF : Fresh c)
    (hp : c.phase = .Requesting ∨ c.phase = .Rebooting) (hcand : c.candidate = none)
    (hnext : ∃ x, c.next_at = some x ∧ x.val ≤ c.now.val) (htried : triedOf c = true)
    (hroom : (itemsOf c.outputs).length + 6 ≤ OUT.val)
    (h : Client.fail asRef cl inst EInst c entropy = ok c₁) :
    StageConcl asRef inst EInst c.config vals entropy g T ⟨c, some (.giveUp c.now.val), c₁⟩ ∧
      Grow c c₁ := by
  obtain ⟨q, hq, hr⟩ := fail_ok asRef cl inst EInst entropy c c₁ h (itemsOf c.outputs) hI.queue
    (room_lt _ _ hroom)
  obtain ⟨x, t, ei, ⟨a, -, -, ⟨hei, hc₁⟩⟩⟩ := restart_ok asRef cl inst EInst entropy _ c₁ 0#u64 hr
    (show c.now.val ≤ 2 ^ 62 from hF.1) (show c.entropy_index.val < 2 ^ 63 by have := hF.2.1; omega)
    (by decide)
  have hl : c.lease = none := by
    cases hl : c.lease with
    | none => rfl
    | some _ =>
      have := hI.shape.lease_phase (by rw [hl]; rfl)
      rcases hp with h' | h' <;> rw [h'] at this <;> cases this
  have hinf : c.inform_address = none := by
    cases hi : c.inform_address with
    | none => rfl
    | some _ =>
      rcases hI.shape.inform_phase (by rw [hi]; rfl) with h' | h' <;>
        rcases hp with h'' | h'' <;> rw [h''] at h' <;> cases h'
  have f_phase : c₁.phase = .Init := by subst hc₁; rfl
  have f_out : c₁.outputs = q := by subst hc₁; rfl
  have f_ei : c₁.entropy_index = ei := by subst hc₁; rfl
  have hT := run_nonempty asRef inst EInst hI (by rcases hp with h' | h' <;> rw [h'] <;> exact fun h => by cases h)
  have hsends := sendsIn_notice c c₁ q .FailedAndRestarting hq f_out
  have hout : outsOf c.config (valsOf inst c) (stateOf asRef inst c g) (.giveUp c.now.val)
      (sendsIn c c₁) = [] := by rw [hsends]; rfl
  have hg' : ghostNext g (stateOf asRef inst c g) (.giveUp c.now.val) c₁ [] = g := rfl
  have hstate : stateOf asRef inst c₁ g =
      { stateOf asRef inst c g with
        phase := .init, lease := none, remembered := none, chosen := none, offers := [] } := by
    subst hc₁
    rcases hp with hp | hp <;>
      simp [stateOf, hp, hl, hinf, hcand, phaseOf, usesLease, holdsOffers, valsOf]
  let r : Dhcp.ClientRunStep := ⟨stateOf asRef inst c g, .giveUp c.now.val,
    stateOf asRef inst c₁ g, []⟩
  let st : Stage (Client B M V D W S OFFERS OUT) := ⟨c, some (.giveUp c.now.val), c₁⟩
  have hrw : r.s'.retryWaiting = false := by
    show (stateOf asRef inst c₁ g).retryWaiting = false
    rw [hstate]; simp [Dhcp.ClientState.retryWaiting]
  have hctx : Dhcp.clientRetryContext ((T ++ [(r, st)]).map (·.1)) = none := by
    rw [List.map_append]; exact ctx_none _ r hrw
  have hlast : ((T ++ [(r, st)]).map (·.1)).getLast? = some r := by simp
  have hsl : (stateOf asRef inst c g).lease = none := by
    show c.lease.map leaseOf = none
    rw [hl]; rfl
  have hsp : (stateOf asRef inst c g).phase = .requesting ∨
      (stateOf asRef inst c g).phase = .rebooting := by
    show phaseOf c.phase = _ ∨ phaseOf c.phase = _
    rcases hp with hp | hp <;> rw [hp] <;> simp [phaseOf]
  have hsc : (stateOf asRef inst c g).checking = none := by
    show c.candidate.map leaseOf = none
    rw [hcand]; rfl
  have hbt : (stateOf asRef inst c g).broadcastTried = true := by
    show g.broadcastTried = true
    rcases hp with hp | hp
    · rw [hI.tried (Or.inr (Or.inl hp)), htried]
    · rw [hI.tried (Or.inr (Or.inr (Or.inl hp))), htried]
  refine ⟨?_, ⟨by subst hc₁; rfl, by rw [f_ei]; exact grow_one _ _ hei,
    by subst hc₁; exact Nat.zero_le _⟩⟩
  unfold StageConcl
  rw [stepsOf_mk, hout, hg']
  show Inv asRef inst EInst c.config vals entropy c₁ g (T ++ [(r, st)]) ∧
    ∀ i (hi : i < (T ++ [(r, st)]).length), T.length ≤ i →
      StepOk EInst c.config vals entropy (T ++ [(r, st)]) i hi
  refine ⟨?_, ?_⟩
  · refine
      DhcpClientInvFrame.inv_frame_with_shape asRef inst EInst hI
        [.outputs, .nextAt, .phase, .entropyIndex, .lease, .candidate, .chosen, .remembered, .offerCount, .offers, .chooseAt, .tries, .knownTried, .informAddress]
        (by intro p hp; cases p <;> first | exact absurd (by decide) hp | (rw [hc₁]; rfl))
        true (fun _ => rfl) false (fun h => by cases h)
        (by
          intro sf hsf
          cases sf with
            | leasePhase => exact fun h => by subst hc₁; cases h
            | candidatePhase => exact fun h => by subst hc₁; cases h
            | offerCountLe =>
              dsimp only [DhcpClientInvFrame.ShapeFld.holds]
              subst hc₁; exact Nat.zero_le _
            | leaseTimes => exact fun _ h => by subst hc₁; cases h
            | candidateTimes => exact fun _ h => by subst hc₁; cases h
            | rememberedTimes => exact fun _ h => by subst hc₁; cases h
            | initClean => exact fun _ => by subst hc₁; exact ⟨rfl, rfl, rfl, rfl⟩
            | rebootOffers => exact fun h => by rw [f_phase] at h; cases h
            | leaseClean => exact fun h => by rw [f_phase] at h; cases h
            | stoppedClean => exact fun h => by rw [f_phase] at h; cases h
            | requestingChosen => exact fun h => by rw [f_phase] at h; cases h
            | rebootingRemembered => exact fun h => by rw [f_phase] at h; cases h
            | renewingLease => exact fun h => by rw [f_phase] at h; rcases h with h | h <;> cases h
            | informingAddress => exact fun h => by rw [f_phase] at h; cases h
            | informPhase => exact fun h => by subst hc₁; cases h
            | rebootOk => exact fun h => by rw [f_phase] at h; rcases h with h | h <;> cases h
            | knownDst => exact fun h => by rw [f_phase] at h; cases h
            | serverHost =>
              exact (fun _ h => by
                subst hc₁
                rcases h with h | h | h <;> cases h)
            | xidLast =>
              exact (fun h => by
                rw [f_phase] at h
                rcases h with h | h | h | h | h | h <;> cases h)
            | offerRows => exact fun h => by rw [f_phase] at h; cases h
            | chosenOk => exact fun _ h => by subst hc₁; cases h
            | _ => exact absurd hsf (by decide))
        (by
          intro f hf
          cases f with
            | queue =>
              dsimp only [DhcpClientInvFrame.Fld.holds]
              rw [f_out, itemsOf_of_holds q _ hq]; exact hq
            | queueRoom =>
              dsimp only [DhcpClientInvFrame.Fld.holds]
              have hu : unchecked c₁ = 0 := by unfold unchecked; subst hc₁; rfl
              rw [f_out, itemsOf_of_holds q _ hq, List.length_append, List.length_singleton, hu]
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
              refine ⟨fun l' hl' => ?_, fun l' _ hc' => ?_, fun hw => ?_⟩
              · change c₁.lease.map leaseOf = some l' at hl'
                subst hc₁; cases hl'
              · change c₁.candidate.map leaseOf = some l' at hc'
                subst hc₁; cases hc'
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
        exact Dhcp.ClientStep.giveUp _ c.now.val hsp hbt hsc
      · intro l' _ hu
        have : (stateOf asRef inst c g).usesAddress = false := by
          rcases hsp with h' | h' <;> simp [Dhcp.ClientState.usesAddress, h']
        rw [this] at hu; cases hu
      · exact ⟨(fun _ _ h => by rcases hsp with h' | h' <;> rw [h'] at h <;> cases h),
          (fun _ _ h => by rcases hsp with h' | h' <;> rw [h'] at h <;> cases h)⟩
      · intro x hx; cases hx
    · intro x hx; cases hx
    · intro x hx; cases hx
    · exact retry_at_moment asRef inst EInst entropy hI hT hnext r st rfl rfl hrw
    · intro h0
      exact absurd (List.length_eq_zero_iff.1 h0) hT
    · exact link_no_lease asRef inst EInst hI r rfl hsl rfl

end GiveUpFail

end DhcpClientStart
