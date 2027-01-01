import DhcpEngine.Lemmas.Client.Stage.Recv.Restart

/-! # The receive steps that finish an INFORM or send the client back to INIT

* `recv_inform`: INFORMING takes a matching DHCPACK
  (`Dhcp.ClientStep.informAck`);
* `recv_nak`: a matching DHCPNAK in REQUESTING, REBOOTING, RENEWING or
  REBINDING (`Dhcp.ClientStep.nak`);
* `recv_expired`: a matching DHCPACK whose lease has already ended
  (`Dhcp.ClientStep.expiredAck`).

The last two end in `Client.restart` from a client `X` that differs from
the one before the receive only in what the RFC does not read (the index,
the scratch arena, the address the client last held, the output queue) and
in `reboot_restricted`; `restart_state` reads the state they leave. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)

namespace DhcpClientRecv

open DhcpClientView DhcpClientTimers

section Back

variable {B M O Q V W S E : Type} {OUT : Nat}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S) (EInst : Entropy E)

/-- INFORMING takes a matching DHCPACK and is configured. -/
theorem recv_inform {config : ClientConfig} {vals : Slice U8} {entropy : E}
    (c : Client B M O Q V W S) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M O Q V W S))) (m : Received B)
    (i : dhcp.Index) (scr : S) (q : fictionet_core.queue.Ring (Output B) Q) (ns : List (Output B))
    (hpre : Pre (OUT := OUT) asRef inst EInst config vals entropy c g T m) (hfl : Floor inst scr)
    (hp : c.phase = .Informing)
    (hm : (stateOf asRef inst c g).matches (msgOf asRef m))
    (hack : (msgOf asRef m).msgType = some .ack)
    (hq : Queued inst OUT q (itemsOf inst c.outputs ++ ns)) (hns : ns.length ≤ 2)
    (hnot : ∀ o ∈ ns, NotSend o) :
    StageConcl asRef inst OUT EInst config vals entropy g T
        ⟨c, some (.recv (msgOf asRef m) false c.now.val),
          { reread c i scr with
            next_at := none, phase := .Informed, nak_backoff_ms := 0#u64, outputs := q }⟩ ∧
      Grow c { reread c i scr with
        next_at := none, phase := .Informed, nak_backoff_ms := 0#u64, outputs := q } ∧
      Settles asRef cl inst EInst entropy 3
        { reread c i scr with
          next_at := none, phase := .Informed, nak_backoff_ms := 0#u64, outputs := q } := by
  set c₁ : Client B M O Q V W S :=
    { reread c i scr with
      next_at := none, phase := .Informed, nak_backoff_ms := 0#u64, outputs := q } with hc₁
  have hinv := hpre.inv
  set s := stateOf asRef inst c g with hs
  set msg := msgOf asRef m with hmsg
  have hlnone : c.lease = none := by
    cases hl : c.lease with
    | none => rfl
    | some _ =>
      have := hinv.shape.lease_phase (by rw [hl]; rfl)
      rw [hp] at this; cases this
  have hcnone : c.candidate = none := by
    cases hl : c.candidate with
    | none => rfl
    | some _ =>
      have := (hinv.shape.candidate_phase (by rw [hl]; rfl)).1
      rw [hp] at this; rcases this with h | h <;> cases h
  have hg : ghostNext g s (.recv msg false c.now.val) c₁ [] = g := by
    apply ghost_recv_keep _ _ _ _ _ (by simp [hs, stateOf, hp, phaseOf])
    rintro ⟨h1, -, -⟩
    rw [hs] at h1
    simp only [stateOf, hp, phaseOf] at h1
    cases h1
  have hst : stateOf asRef inst c₁ g = { s with phase := .informed } := by
    rw [hs]
    unfold stateOf
    rw [hp]
    rfl
  obtain ⟨hsend, hitems⟩ := queue_after inst c c₁ ns hq hnot
  have hshape : Shape asRef inst c₁ :=
    DhcpClientInvFrame.shape_frame asRef inst hinv.shape
      [.index, .scratch, .nextAt, .phase, .nakBackoffMs, .outputs]
      (by intro p hp; cases p <;> first | exact absurd (by decide) hp | rfl)
      (by
        intro sf hsf
        cases sf with
        | leasePhase =>
          intro h
          have := hinv.shape.lease_phase h
          rw [hp] at this; cases this
        | candidatePhase =>
          intro h
          have := (hinv.shape.candidate_phase h).1
          rw [hp] at this; rcases this with h | h <;> cases h
        | initClean => intro h; simp [c₁] at h
        | rebootOffers => intro h; simp [c₁] at h
        | leaseClean => intro h; simp [c₁, usesLease] at h
        | stoppedClean => intro h; simp [c₁] at h
        | requestingChosen => intro h; simp [c₁] at h
        | rebootingRemembered => intro h; simp [c₁] at h
        | renewingLease => intro h; simp [c₁] at h
        | informingAddress => intro h; simp [c₁] at h
        | informPhase => exact fun _ => Or.inr rfl
        | rebootOk => intro h; simp [c₁] at h
        | knownDst => intro h; simp [c₁] at h
        | xidLast => intro h; simp [c₁] at h
        | offerRows => intro h; simp [c₁] at h
        | _ => exact absurd hsf (by decide))
  refine ⟨?_, ⟨rfl, Nat.le_add_right _ _, Nat.le_add_right _ _⟩,
    settles3 asRef cl inst EInst entropy _ ⟨hinv.shape.started_le, hinv.now_le⟩⟩
  apply recv_round asRef inst EInst config vals entropy g T c c₁ msg hinv hpre.nonempty hsend rfl
  · rw [hg, hst]
    exact Dhcp.ClientStep.informAck s msg false c.now.val (by simp [hs, stateOf, hp, phaseOf]) hm hack
  · exact quiet_expiry asRef inst c g _ rfl (fun l hl => (hpre.lease l hl).1)
  · exact quiet_timers asRef inst c g _ _ rfl (fun l hl => (hpre.lease l hl).2)
  · exact quiet_deadline asRef inst EInst c g T hinv hpre.next
  · rw [hg, hst]
    intro hw
    rw [waiting_false _ (Or.inr (Or.inl rfl))] at hw
    cases hw
  · rfl
  · exact hinv.config_eq
  · exact hinv.values
  · rw [hitems]; exact hq
  · have h1 := unchecked_le c₁
    have h2 := hpre.room
    rw [hitems, List.length_append]
    omega
  · exact hshape
  · exact hfl
  · rw [hg]; exact hinv.no_reuse
  · intro h
    simp [c₁] at h
  · intro h
    simp [c₁] at h
  · exact ⟨by simp [c₁], by simp [c₁]⟩

end Back

end DhcpClientRecv
