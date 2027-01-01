import DhcpEngine.Lemmas.Client.Stage.Quiet
import DhcpEngine.Inv.Client.Frame

/-! # A reboot given up onto the remembered lease is `giveUpKeep`

After REBOOTING gets no answer by its retransmission moment once the
exchange has broadcast, a client whose configuration allows it may keep
using the remembered lease for the rest of its unexpired time (RFC 2131 §3.2
step 3, `Dhcp.ClientStep.giveUpKeep`): BOUND with that lease. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)
open DhcpClientView

namespace DhcpClientStart

section GiveUpKeep

variable {B M O Q V W S E : Type} {OUT : Nat}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S) (EInst : Entropy E)

/-- `Client.fall_back`'s stage is the spec's `giveUpKeep` step, which meets
`StepOk`, and the invariant holds after it. -/
theorem give_up_keep_step (vals : Slice U8) (entropy : E)
    (c c₁ : Client B M O Q V W S) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M O Q V W S)))
    (hI : Inv asRef inst OUT EInst c.config vals entropy c g T)
    (hp : c.phase = .Rebooting) (hcand : c.candidate = none)
    (hnext : ∃ x, c.next_at = some x ∧ x.val ≤ c.now.val) (htried : triedOf c = true)
    (hroom : (itemsOf inst c.outputs).length + 6 ≤ OUT)
    (l : Lease B) (hrem : c.remembered = some l)
    (hlive : Dhcp.ltT (some c.now.val) (l.expires.map (·.val)) = true)
    (h : Client.fall_back asRef cl inst c = ok c₁) :
    StageConcl asRef inst OUT EInst c.config vals entropy g T ⟨c, some (.giveUp c.now.val), c₁⟩ ∧
      Grow c c₁ := by
  obtain ⟨rfb⟩ := fall_back_ok asRef cl inst c c₁ l h hrem
    (itemsOf inst c.outputs) hI.queue (room_lt _ _ hroom)
  have hq := rfb.queue_holds
  have hle := rfb.lease_of
  have hsrv := rfb.server
  have hc₁ := rfb.client_eq
  set q := rfb.outputs
  set n := rfb.notice
  set l1 := rfb.lease'
  have hl : c.lease = none := by
    cases hl : c.lease with
    | none => rfl
    | some _ =>
      have := hI.shape.lease_phase (by rw [hl]; rfl)
      rw [hp] at this; cases this
  have hinf : c.inform_address = none := by
    cases hi : c.inform_address with
    | none => rfl
    | some _ =>
      rcases hI.shape.inform_phase (by rw [hi]; rfl) with h' | h' <;> rw [hp] at h' <;> cases h'
  obtain ⟨hcount, hch⟩ := hI.shape.reboot_offers hp
  have f_phase : c₁.phase = .Bound := by rw [hc₁]
  have f_out : c₁.outputs = q := by rw [hc₁]
  have f_lease : c₁.lease = some l1 := by rw [hc₁]
  have hT := run_nonempty asRef inst EInst hI (by rw [hp]; exact fun h => by cases h)
  have hsends := sendsIn_notice inst c c₁ q n hq f_out
  have hout : outsOf inst c (valsOf inst c) (stateOf asRef inst c g) (.giveUp c.now.val)
      (sendsIn inst c c₁) = [] := by rw [hsends]; rfl
  have hg' : ghostNext g (stateOf asRef inst c g) (.giveUp c.now.val) c₁ [] = g := rfl
  have hstate : stateOf asRef inst c₁ g =
      { stateOf asRef inst c g with phase := .bound, lease := some (leaseOf l) } := by
    rw [hc₁]
    simp [stateOf, hp, hrem, hle, phaseOf, usesLease, holdsOffers, valsOf]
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
  have hsp : (stateOf asRef inst c g).phase = .rebooting := by
    show phaseOf c.phase = _
    rw [hp]; rfl
  have hsr : (stateOf asRef inst c g).remembered = some (leaseOf l) := by
    show (if usesLease c.phase then c.lease.map leaseOf else c.remembered.map leaseOf) = _
    rw [hp, hrem]; rfl
  have hsc : (stateOf asRef inst c g).checking = none := by
    show c.candidate.map leaseOf = none
    rw [hcand]; rfl
  have hbt : (stateOf asRef inst c g).broadcastTried = true := by
    show g.broadcastTried = true
    rw [hI.tried (Or.inr (Or.inr (Or.inl hp))), htried]
  have hrl : (stateOf asRef inst c₁ g).lease = some (leaseOf l) := by rw [hstate]
  have htimes : TimesOk l1 := by
    unfold TimesOk; rw [hle]; exact hI.shape.remembered_times l hrem
  refine ⟨?_, ⟨by rw [hc₁], by rw [hc₁]; exact Nat.le_add_right _ _,
    by rw [hc₁]; exact Nat.le_add_right _ _⟩⟩
  unfold StageConcl
  rw [stepsOf_mk, hout, hg']
  show Inv asRef inst OUT EInst c.config vals entropy c₁ g (T ++ [(r, st)]) ∧
    ∀ i (hi : i < (T ++ [(r, st)]).length), T.length ≤ i →
      StepOk EInst c.config vals entropy (T ++ [(r, st)]) i hi
  refine ⟨?_, ?_⟩
  · refine
      DhcpClientInvFrame.inv_frame_with_shape asRef inst EInst hI
        [.nextAt, .phase, .outputs, .lease]
        (by intro p hp; cases p <;> first | exact absurd (by decide) hp | (rw [hc₁]; rfl))
        true (fun _ => rfl) false (fun h => by cases h)
        (by
          intro sf hsf
          cases sf with
            | leasePhase => exact fun _ => by rw [f_phase]; rfl
            | candidatePhase => exact fun h => by rw [hc₁] at h; rw [hcand] at h; cases h
            | leaseTimes =>
              exact (fun l' h => by
                rw [f_lease, Option.some.injEq] at h; subst h; exact htimes)
            | initClean => exact fun h => by rw [f_phase] at h; rcases h with h | h <;> cases h
            | rebootOffers => exact fun h => by rw [f_phase] at h; cases h
            | leaseClean => exact fun _ => by rw [hc₁]; exact ⟨hcount, hch⟩
            | stoppedClean => exact fun h => by rw [f_phase] at h; cases h
            | requestingChosen => exact fun h => by rw [f_phase] at h; cases h
            | rebootingRemembered => exact fun h => by rw [f_phase] at h; cases h
            | renewingLease => exact fun h => by rw [f_phase] at h; rcases h with h | h <;> cases h
            | informingAddress => exact fun h => by rw [f_phase] at h; cases h
            | informPhase => exact fun h => by rw [hc₁] at h; rw [hinf] at h; cases h
            | rebootOk => exact fun h => by rw [f_phase] at h; rcases h with h | h <;> cases h
            | knownDst => exact fun h => by rw [f_phase] at h; cases h
            | serverHost =>
              exact (fun l' h => by
                rcases h with h | h | h
                · rw [f_lease, Option.some.injEq] at h
                  subst h
                  rw [hsrv]
                  exact hI.shape.server_host l (Or.inr (Or.inl hrem))
                · rw [hc₁] at h; exact hI.shape.server_host l' (Or.inr (Or.inl h))
                · rw [hc₁] at h; rw [hcand] at h; cases h)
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
              have hu : unchecked c₁ = 3 := by unfold unchecked; rw [f_lease, f_phase]
              rw [f_out, itemsOf_of_queued hq, List.length_append, List.length_singleton, hu]
              exact room_four _ _ hroom
            | start => exact fun h => by simp at h
            | lastState =>
              dsimp only [DhcpClientInvFrame.Fld.holds]
              intro r' hr'
              rw [hlast, Option.mem_def, Option.some.injEq] at hr'
              subst hr'
              exact ⟨rfl, by rw [hc₁]; exact le_refl _⟩
            | lastXid =>
              dsimp only [DhcpClientInvFrame.Fld.holds]
              rw [List.map_append, List.map_cons, List.map_nil, lastXid_quiet _ r rfl rfl, hI.last_xid]
              rw [hc₁]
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
              · have : r.s'.lease = some (leaseOf l) := hrl
                rw [this, Option.some.injEq] at hl'
                subst hl'
                refine ⟨fun _ t _ => ?_, fun _ t _ => ?_, fun _ t _ => ?_⟩ <;>
                  (rw [hc₁]; exact le_max_left _ _)
              · change c₁.candidate.map leaseOf = some l' at hc'
                rw [hc₁] at hc'; rw [hcand] at hc'; cases hc'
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
        exact Dhcp.ClientStep.giveUpKeep _ (leaseOf l) c.now.val hsp hsr hlive hbt hsc
      · intro l' _ hu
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

end GiveUpKeep

end DhcpClientStart
