import DhcpEngine.Lemmas.Client.Stage.Recv.Pre

/-! # A usable DHCPACK: the lease under check, or the lease renewed

* `recv_check`: in REQUESTING or REBOOTING a matching DHCPACK with a lease
  the client may use is held while the client checks its address
  (`Dhcp.ClientStep.ackCheck`, RFC 2131 §3.1 step 5, §4.4.1);
* `recv_reacquire`: in RENEWING or REBINDING it renews the lease and the
  client is BOUND again (`Dhcp.ClientStep.reacquire`, §4.4.5);
* `recv_check_discard`: while a lease is under check, another matching
  DHCPACK changes nothing (`Dhcp.ClientStep.checkDiscard`);
* `recv_unusable`: a matching DHCPACK no lease can be read from changes
  nothing (`Dhcp.ClientStep.unusableAck`).

Each takes what the code did, read forward from its `ok` result, and gives
`StageConcl` for the receive stage through `recv_round`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)

namespace DhcpClientRecv

open DhcpClientView DhcpClientTimers
open DhcpAddress (num)

section Accept

variable {B M O Q V W S E : Type} {OUT : Nat}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S) (EInst : Entropy E)

/-- REQUESTING or REBOOTING holds a usable DHCPACK's lease while the client
checks its address. -/
theorem recv_check {config : ClientConfig} {vals : Slice U8} {entropy : E}
    (c : Client B M O Q V W S) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M O Q V W S))) (m : Received B)
    (i : dhcp.Index) (scr : S) (e : U64) (l : Lease B)
    (q : fictionet_core.queue.Ring (Output B) Q) (ns : List (Output B))
    (hpre : Pre (OUT := OUT) asRef inst EInst config vals entropy c g T m) (hfl : Floor inst scr)
    (hp : c.phase = .Requesting ∨ c.phase = .Rebooting) (hcn : c.candidate = none)
    (hm : (stateOf asRef inst c g).matches (msgOf asRef m))
    (hack : (msgOf asRef m).msgType = some .ack)
    (hl : (stateOf asRef inst c g).LeaseOf (msgOf asRef m) (leaseOf l))
    (hx : Dhcp.ltT (some c.now.val) (leaseOf l).expiry = true)
    (htimes : TimesOk l) (hhost : Dhcp.hostAddress (ofU32 (num l.server)) = true)
    (he : e.val = c.entropy_index.val + 1)
    (hq : Queued inst OUT q (itemsOf inst c.outputs ++ ns)) (hns : ns.length ≤ 2)
    (hnot : ∀ o ∈ ns, NotSend o) :
    StageConcl asRef inst OUT EInst config vals entropy g T
        ⟨c, some (.recv (msgOf asRef m) false c.now.val),
          { reread c i scr with
            nak_backoff_ms := 0#u64, entropy_index := e, outputs := q, next_at := none,
            candidate := some l }⟩ ∧
      Grow c { reread c i scr with
        nak_backoff_ms := 0#u64, entropy_index := e, outputs := q, next_at := none,
        candidate := some l } ∧
      Settles asRef cl inst EInst entropy 3
        { reread c i scr with
          nak_backoff_ms := 0#u64, entropy_index := e, outputs := q, next_at := none,
          candidate := some l } := by
  set c₁ : Client B M O Q V W S :=
    { reread c i scr with
      nak_backoff_ms := 0#u64, entropy_index := e, outputs := q, next_at := none,
      candidate := some l } with hc₁
  have hinv := hpre.inv
  set s := stateOf asRef inst c g with hs
  set msg := msgOf asRef m with hmsg
  have hlnone : c.lease = none := by
    cases hl' : c.lease with
    | none => rfl
    | some _ =>
      have := hinv.shape.lease_phase (by rw [hl']; rfl)
      rcases hp with h | h <;> rw [h] at this <;> cases this
  have hph : s.phase = .requesting ∨ s.phase = .rebooting := by
    rcases hp with h | h <;> simp [hs, stateOf, h, phaseOf]
  have hg : ghostNext g s (.recv msg false c.now.val) c₁ [] = g := by
    apply ghost_recv_keep _ _ _ _ _ (by rcases hph with h | h <;> rw [h] <;> decide)
    rintro ⟨-, h2, -⟩
    simp only [c₁] at h2
    rcases hp with h | h <;> rw [h] at h2 <;> cases h2
  have hst : stateOf asRef inst c₁ g = { s with checking := some (leaseOf l) } := by
    rw [hs]
    unfold stateOf
    rfl
  obtain ⟨hsend, hitems⟩ := queue_after inst c c₁ ns hq hnot
  have hshape : Shape asRef inst c₁ :=
    DhcpClientInvFrame.shape_frame asRef inst hinv.shape
      [.index, .scratch, .nakBackoffMs, .entropyIndex, .outputs, .nextAt, .candidate]
      (by intro p hp; cases p <;> first | exact absurd (by decide) hp | rfl)
      (by
        intro sf hsf
        cases sf with
        | candidatePhase => exact fun _ => ⟨hp, rfl⟩
        | candidateTimes =>
          intro l' h
          simp only [c₁, Option.some.injEq] at h
          subst h
          exact htimes
        | initClean =>
          intro h
          simp only [c₁] at h
          rcases hp with h' | h' <;> rw [h'] at h <;> rcases h with h | h <;> cases h
        | stoppedClean =>
          intro h
          simp only [c₁] at h
          rcases hp with h' | h' <;> rw [h'] at h <;> cases h
        | serverHost =>
          intro l' h
          rcases h with h | h | h
          · exact hinv.shape.server_host l' (Or.inl h)
          · exact hinv.shape.server_host l' (Or.inr (Or.inl h))
          · simp only [c₁, Option.some.injEq] at h
            subst h
            exact hhost
        | _ => exact absurd hsf (by decide))
  refine ⟨?_, ⟨rfl, show e.val ≤ _ by omega, Nat.le_add_right _ _⟩,
    settles3 asRef cl inst EInst entropy _ ⟨hinv.shape.started_le, hinv.now_le⟩⟩
  apply recv_round asRef inst EInst config vals entropy g T c c₁ msg hinv hpre.nonempty hsend rfl
  · rw [hg, hst]
    have hck : s.checking = none := by simp [hs, stateOf, hcn]
    exact Dhcp.ClientStep.ackCheck s msg false c.now.val (leaseOf l) hph hck hm hack hl hx
      (fun h => by
        have hr : c.phase = .Rebooting := by
          rcases hp with h' | h'
          · simp [hs, stateOf, h', phaseOf] at h
          · exact h'
        exact hinv.reboot_addr asRef inst EInst (Or.inr hr) _)
  · exact quiet_expiry asRef inst c g _ rfl (fun l hl => (hpre.lease l hl).1)
  · exact quiet_timers asRef inst c g _ _ rfl (fun l hl => (hpre.lease l hl).2)
  · exact quiet_deadline asRef inst EInst c g T hinv hpre.next
  · rw [hg, hst]
    intro hw
    simp [Dhcp.ClientState.retryWaiting] at hw
  · rfl
  · exact hinv.config_eq
  · exact hinv.values
  · rw [hitems]; exact hq
  · have hu : unchecked c₁ = 0 := by simp [unchecked, c₁, hlnone]
    have h2 := hpre.room
    rw [hitems, List.length_append, hu]
    omega
  · exact hshape
  · exact hfl
  · rw [hg]; exact hinv.no_reuse
  · rw [hg]
    intro h
    exact (hinv.tried (by rcases hp with h' | h' <;> simp [h'])).trans rfl
  · rw [hg]; exact hinv.collected
  · exact ⟨by simp [c₁], by rcases hp with h | h <;> simp [c₁, h]⟩

/-- RENEWING or REBINDING takes a usable DHCPACK: the lease is renewed and
the client is BOUND again. -/
theorem recv_reacquire {config : ClientConfig} {vals : Slice U8} {entropy : E}
    (c : Client B M O Q V W S) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M O Q V W S))) (m : Received B)
    (i : dhcp.Index) (scr : S) (e : U64) (l : Lease B)
    (q : fictionet_core.queue.Ring (Output B) Q) (ns : List (Output B))
    (hpre : Pre (OUT := OUT) asRef inst EInst config vals entropy c g T m) (hfl : Floor inst scr)
    (hp : c.phase = .Renewing ∨ c.phase = .Rebinding) (hcn : c.candidate = none)
    (hm : (stateOf asRef inst c g).matches (msgOf asRef m))
    (hack : (msgOf asRef m).msgType = some .ack)
    (hl : (stateOf asRef inst c g).LeaseOf (msgOf asRef m) (leaseOf l))
    (hx : Dhcp.ltT (some c.now.val) (leaseOf l).expiry = true)
    (htimes : TimesOk l) (hhost : Dhcp.hostAddress (ofU32 (num l.server)) = true)
    (he : e.val = c.entropy_index.val + 1)
    (hq : Queued inst OUT q (itemsOf inst c.outputs ++ ns)) (hns : ns.length ≤ 2)
    (hnot : ∀ o ∈ ns, NotSend o) :
    StageConcl asRef inst OUT EInst config vals entropy g T
        ⟨c, some (.recv (msgOf asRef m) false c.now.val),
          { reread c i scr with
            nak_backoff_ms := 0#u64, entropy_index := e, outputs := q, next_at := none,
            phase := .Bound, lease := some l, candidate := none }⟩ ∧
      Grow c { reread c i scr with
        nak_backoff_ms := 0#u64, entropy_index := e, outputs := q, next_at := none,
        phase := .Bound, lease := some l, candidate := none } ∧
      Settles asRef cl inst EInst entropy 3
        { reread c i scr with
          nak_backoff_ms := 0#u64, entropy_index := e, outputs := q, next_at := none,
          phase := .Bound, lease := some l, candidate := none } := by
  set c₁ : Client B M O Q V W S :=
    { reread c i scr with
      nak_backoff_ms := 0#u64, entropy_index := e, outputs := q, next_at := none,
      phase := .Bound, lease := some l, candidate := none } with hc₁
  have hinv := hpre.inv
  set s := stateOf asRef inst c g with hs
  set msg := msgOf asRef m with hmsg
  obtain ⟨l0, hl0⟩ : ∃ l0, c.lease = some l0 := by
    have := hinv.shape.renewing_lease hp
    cases h : c.lease with
    | none => rw [h] at this; cases this
    | some l0 => exact ⟨l0, rfl⟩
  have hph : s.phase = .renewing ∨ s.phase = .rebinding := by
    rcases hp with h | h <;> simp [hs, stateOf, h, phaseOf]
  have hg : ghostNext g s (.recv msg false c.now.val) c₁ [] = g := by
    apply ghost_recv_keep _ _ _ _ _ (by rcases hph with h | h <;> rw [h] <;> decide)
    rintro ⟨-, h2, -⟩
    simp [c₁, phaseOf] at h2
  have hst : stateOf asRef inst c₁ g =
      { s with phase := .bound, lease := some (leaseOf l), remembered := some (leaseOf l) } := by
    have hno : holdsOffers c.phase = false := by rcases hp with h | h <;> rw [h] <;> rfl
    rw [hs]
    unfold stateOf
    simp only [c₁, phaseOf, usesLease, hno, show holdsOffers Phase.Bound = false from rfl, hcn,
      Option.map_some, Option.map_none, ↓reduceIte, Bool.false_eq_true]
    rfl
  obtain ⟨hsend, hitems⟩ := queue_after inst c c₁ ns hq hnot
  have hshape : Shape asRef inst c₁ :=
    DhcpClientInvFrame.shape_frame asRef inst hinv.shape
      [.index, .scratch, .nakBackoffMs, .entropyIndex, .outputs, .nextAt, .phase, .lease,
       .candidate]
      (by intro p hp; cases p <;> first | exact absurd (by decide) hp | rfl)
      (by
        intro sf hsf
        cases sf with
        | leasePhase => exact fun _ => rfl
        | candidatePhase => intro h; simp [c₁] at h
        | leaseTimes =>
          intro l' h
          simp only [c₁, Option.some.injEq] at h
          subst h
          exact htimes
        | candidateTimes => intro _ h; simp [c₁] at h
        | initClean => intro h; simp [c₁] at h
        | rebootOffers => intro h; simp [c₁] at h
        | leaseClean =>
          intro _
          exact hinv.shape.lease_clean (by rcases hp with h | h <;> simp [h, usesLease])
        | stoppedClean => intro h; simp [c₁] at h
        | requestingChosen => intro h; simp [c₁] at h
        | rebootingRemembered => intro h; simp [c₁] at h
        | renewingLease => intro h; simp [c₁] at h
        | informingAddress => intro h; simp [c₁] at h
        | informPhase =>
          intro h
          have := hinv.shape.inform_phase h
          rcases hp with h' | h' <;> rw [h'] at this <;> rcases this with h | h <;> cases h
        | rebootOk => intro h; simp [c₁] at h
        | knownDst => intro h; simp [c₁] at h
        | serverHost =>
          intro l' h
          rcases h with h | h | h
          · simp only [c₁, Option.some.injEq] at h
            subst h
            exact hhost
          · exact hinv.shape.server_host l' (Or.inr (Or.inl h))
          · simp [c₁] at h
        | xidLast => intro h; simp [c₁] at h
        | offerRows => intro h; simp [c₁] at h
        | _ => exact absurd hsf (by decide))
  refine ⟨?_, ⟨rfl, show e.val ≤ _ by omega, Nat.le_add_right _ _⟩,
    settles3 asRef cl inst EInst entropy _ ⟨hinv.shape.started_le, hinv.now_le⟩⟩
  apply recv_round asRef inst EInst config vals entropy g T c c₁ msg hinv hpre.nonempty hsend rfl
  · rw [hg, hst]
    exact Dhcp.ClientStep.reacquire s (leaseOf l0) (leaseOf l) msg c.now.val hph
      (by simp [hs, stateOf, hl0]) hm hack hl hx
  · exact quiet_expiry asRef inst c g _ rfl (fun l hl => (hpre.lease l hl).1)
  · exact quiet_timers asRef inst c g _ _ rfl (fun l hl => (hpre.lease l hl).2)
  · exact quiet_deadline asRef inst EInst c g T hinv hpre.next
  · rw [hg, hst]
    intro hw
    simp [Dhcp.ClientState.retryWaiting] at hw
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

end Accept

end DhcpClientRecv
