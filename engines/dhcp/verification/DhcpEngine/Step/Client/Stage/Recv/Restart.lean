import DhcpEngine.Lemmas.Client.Stage.Recv.Restart

/-! # A DHCPNAK, or a DHCPACK whose lease has ended, sends the client to INIT

`recv_back`: a receive in REQUESTING, REBOOTING, RENEWING or REBINDING that
ends in `Client.restart` from a client `X` (the one before the receive with
only what the RFC does not read changed, notices queued, and possibly
`reboot_rejected` set) is the spec step to INIT it is given, and keeps the
invariant. `recv_nak` and `recv_expired` give it the spec step:
`Dhcp.ClientStep.nak` and `Dhcp.ClientStep.expiredAck`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)

namespace DhcpClientRecv

open DhcpClientView DhcpClientTimers

variable {B M V D W S : Type}

theorem ghost_recv_dst {OFFERS OUT : Usize} (g : Ghost) (s : Dhcp.ClientState)
    (msg : Dhcp.Message) (now : Nat) (c₁ : Client B M V D W S OFFERS OUT) :
    (ghostNext g s (.recv msg false now) c₁ []).lastDst = g.lastDst ∧
      (ghostNext g s (.recv msg false now) c₁ []).broadcastTried = g.broadcastTried := by
  unfold ghostNext
  simp

theorem ghost_recv_reuse {OFFERS OUT : Usize} (g : Ghost) (s : Dhcp.ClientState)
    (msg : Dhcp.Message) (now : Nat) (c₁ : Client B M V D W S OFFERS OUT) :
    (ghostNext g s (.recv msg false now) c₁ []).noReuse =
      if s.phase = .rebooting ∧ phaseOf c₁.phase = .init ∧ msg.msgType = some .nak then
        (s.remembered.map (·.addr)).toList ++ g.noReuse
      else g.noReuse := by
  unfold ghostNext
  simp

section Restart

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- See the module comment. -/
theorem recv_back {config : ClientConfig} {vals : Slice U8} {entropy : E}
    (c : Client B M V D W S OFFERS OUT) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT))) (m : Received B)
    (X : Client B M V D W S OFFERS OUT) (t e : U64) (a : Std.Array (Option (Offer B)) OFFERS)
    (ns : List (Output B))
    (hpre : Pre asRef inst EInst config vals entropy c g T m)
    (hp : c.phase = .Requesting ∨ c.phase = .Rebooting ∨ c.phase = .Renewing ∨ c.phase = .Rebinding)
    (hxid : X.xid = c.xid) (hreq : X.request_at = c.request_at) (hst : X.started_at = c.started_at)
    (hds : X.discover_secs = c.discover_secs) (hdd : X.discover_destination = c.discover_destination)
    (hcfg : X.config = c.config) (hval : X.arenas.values = c.arenas.values) (hnow : X.now = c.now)
    (hlx : X.last_xid = c.last_xid) (hei : X.entropy_index = c.entropy_index)
    (he : e.val = X.entropy_index.val + 1) (hfl : Floor inst X.arenas.scratch)
    (hq : QueueProofs.Holds X.outputs (itemsOf c.outputs ++ ns)) (hns : ns.length ≤ 2)
    (hnot : ∀ o ∈ ns, NotSend o)
    (hno : X.reboot_rejected = false →
      (ghostNext g (stateOf asRef inst c g) (.recv (msgOf asRef m) false c.now.val)
        (restarted X t e a) []).noReuse = [])
    (hstep : Dhcp.ClientStep (stateOf asRef inst c g) (.recv (msgOf asRef m) false c.now.val)
      { (stateOf asRef inst c g) with
          phase := .init
          lease := none
          chosen := none
          offers := []
          checking := none
          remembered := none
          noReuse := (ghostNext g (stateOf asRef inst c g) (.recv (msgOf asRef m) false c.now.val)
            (restarted X t e a) []).noReuse } []) :
    StageConcl asRef inst EInst config vals entropy g T
        ⟨c, some (.recv (msgOf asRef m) false c.now.val), restarted X t e a⟩ ∧
      Grow c (restarted X t e a) ∧ Settles asRef cl inst EInst entropy 3 (restarted X t e a) := by
  set c₁ := restarted X t e a with hc₁
  have hinv := hpre.inv
  set s := stateOf asRef inst c g with hs
  set msg := msgOf asRef m with hmsg
  set g' := ghostNext g s (.recv msg false c.now.val) c₁ [] with hg'
  have hia : c.inform_address = none := by
    cases h : c.inform_address with
    | none => rfl
    | some _ =>
      have := hinv.shape.inform_phase (by rw [h]; rfl)
      rcases hp with hp | hp | hp | hp <;> rw [hp] at this <;> rcases this with h' | h' <;> cases h'
  obtain ⟨hld, hbt⟩ := ghost_recv_dst g s msg c.now.val c₁
  have hstate : stateOf asRef inst c₁ g' =
      { s with
          phase := .init
          lease := none
          chosen := none
          offers := []
          checking := none
          remembered := none
          noReuse := g'.noReuse } :=
    restart_state asRef inst c X t e a g g' hxid hreq hst hds hdd hcfg hval hia hld hbt
  obtain ⟨hsend, hitems⟩ := queue_after c c₁ ns hq hnot
  have hc0 : (restarted X t e a).config = config := by
    show X.config = config; rw [hcfg]; exact hinv.config_eq
  refine ⟨?_, ⟨hnow, ?_, by show (0#u64).val ≤ _; simp⟩, ?_⟩
  · apply recv_round asRef inst EInst config vals entropy g T c c₁ msg hinv hpre.nonempty hsend hnow
    · rw [hstate]; exact hstep
    · exact quiet_expiry asRef inst c g _ rfl (fun l hl => (hpre.lease l hl).1)
    · exact quiet_timers asRef inst c g _ _ rfl (fun l hl => (hpre.lease l hl).2)
    · exact quiet_deadline asRef inst EInst c g T hinv hpre.next
    · rw [hstate]
      intro hw
      rw [waiting_false _ (Or.inl rfl)] at hw
      cases hw
    · show X.last_xid = c.last_xid; exact hlx
    · exact hc0
    · show inst.coreconvertAsRefSelf_ValuesSliceU8Inst.as_ref X.arenas.values = ok vals
      rw [hval]; exact hinv.values
    · rw [hitems]; exact hq
    · have h1 := unchecked_le c₁
      have h2 := hpre.room
      rw [hitems, List.length_append]
      omega
    · exact restart_shape asRef c X t e a hinv.shape hst hreq hnow
    · exact hfl
    · exact hno
    · intro h
      simp [c₁] at h
    · intro h
      simp [c₁] at h
  · show e.val ≤ c.entropy_index.val + 4
    rw [he, hei]; omega
  · exact settles3 asRef cl inst EInst entropy _
      ⟨by show X.started_at.val ≤ X.now.val; rw [hst, hnow]; exact hinv.shape.started_le,
        by show X.now.val ≤ 2 ^ 62; rw [hnow]; exact hinv.now_le⟩

/-- A matching DHCPNAK: back to INIT (`Dhcp.ClientStep.nak`); in REBOOTING
the remembered address may not be reused. -/
theorem recv_nak {config : ClientConfig} {vals : Slice U8} {entropy : E}
    (c : Client B M V D W S OFFERS OUT) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT))) (m : Received B)
    (X : Client B M V D W S OFFERS OUT) (t e : U64) (a : Std.Array (Option (Offer B)) OFFERS)
    (ns : List (Output B))
    (hpre : Pre asRef inst EInst config vals entropy c g T m)
    (hp : c.phase = .Requesting ∨ c.phase = .Rebooting ∨ c.phase = .Renewing ∨ c.phase = .Rebinding)
    (hm : (stateOf asRef inst c g).matches (msgOf asRef m))
    (hnak : (msgOf asRef m).msgType = some .nak)
    (hxid : X.xid = c.xid) (hreq : X.request_at = c.request_at) (hst : X.started_at = c.started_at)
    (hds : X.discover_secs = c.discover_secs) (hdd : X.discover_destination = c.discover_destination)
    (hcfg : X.config = c.config) (hval : X.arenas.values = c.arenas.values) (hnow : X.now = c.now)
    (hlx : X.last_xid = c.last_xid) (hei : X.entropy_index = c.entropy_index)
    (hrr : X.reboot_rejected = (c.reboot_rejected || isRebooting c.phase))
    (he : e.val = X.entropy_index.val + 1) (hfl : Floor inst X.arenas.scratch)
    (hq : QueueProofs.Holds X.outputs (itemsOf c.outputs ++ ns)) (hns : ns.length ≤ 2)
    (hnot : ∀ o ∈ ns, NotSend o) :
    StageConcl asRef inst EInst config vals entropy g T
        ⟨c, some (.recv (msgOf asRef m) false c.now.val), restarted X t e a⟩ ∧
      Grow c (restarted X t e a) ∧ Settles asRef cl inst EInst entropy 3 (restarted X t e a) := by
  have hinv := hpre.inv
  have hreuse := ghost_recv_reuse g (stateOf asRef inst c g) (msgOf asRef m) c.now.val
    (restarted X t e a)
  have hph : (stateOf asRef inst c g).phase = phaseOf c.phase := rfl
  have hinit : phaseOf (restarted X t e a).phase = .init := rfl
  apply recv_back asRef cl inst EInst c g T m X t e a ns hpre hp hxid hreq hst hds hdd hcfg hval
    hnow hlx hei he hfl hq hns hnot
  · intro hx
    rw [hrr] at hx
    simp only [Bool.or_eq_false_iff] at hx
    rw [hreuse, hph, hinit]
    have hnr : c.phase ≠ .Rebooting := by
      intro h; rw [h] at hx; simp [isRebooting] at hx
    have hpr : phaseOf c.phase ≠ .rebooting := by
      intro h
      cases hc : c.phase <;> rw [hc] at h <;> simp [phaseOf] at h
      exact hnr hc
    simp only [hpr, false_and, ↓reduceIte]
    exact hinv.no_reuse hx.1
  · rw [hreuse, hinit, hnak]
    have hk := Dhcp.ClientStep.nak (stateOf asRef inst c g) (msgOf asRef m) false c.now.val
      (by rcases hp with h | h | h | h <;> rw [hph, h] <;> simp [phaseOf]) hm hnak
    by_cases hr : (stateOf asRef inst c g).phase = .rebooting
    · simp only [hr, and_self, ↓reduceIte] at hk ⊢
      exact hk
    · simp only [hr, false_and, ↓reduceIte, List.nil_append] at hk ⊢
      exact hk

/-- A matching DHCPACK whose lease has already ended: back to INIT
(`Dhcp.ClientStep.expiredAck`). -/
theorem recv_expired {config : ClientConfig} {vals : Slice U8} {entropy : E}
    (c : Client B M V D W S OFFERS OUT) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT))) (m : Received B)
    (X : Client B M V D W S OFFERS OUT) (t e : U64) (a : Std.Array (Option (Offer B)) OFFERS)
    (ns : List (Output B)) (l : Dhcp.Lease)
    (hpre : Pre asRef inst EInst config vals entropy c g T m)
    (hp : c.phase = .Requesting ∨ c.phase = .Rebooting ∨ c.phase = .Renewing ∨ c.phase = .Rebinding)
    (hcn : c.candidate = none)
    (hm : (stateOf asRef inst c g).matches (msgOf asRef m))
    (hack : (msgOf asRef m).msgType = some .ack)
    (hl : (stateOf asRef inst c g).LeaseOf (msgOf asRef m) l)
    (hx : Dhcp.ltT (some c.now.val) l.expiry = false)
    (hxid : X.xid = c.xid) (hreq : X.request_at = c.request_at) (hst : X.started_at = c.started_at)
    (hds : X.discover_secs = c.discover_secs) (hdd : X.discover_destination = c.discover_destination)
    (hcfg : X.config = c.config) (hval : X.arenas.values = c.arenas.values) (hnow : X.now = c.now)
    (hlx : X.last_xid = c.last_xid) (hei : X.entropy_index = c.entropy_index)
    (hrr : X.reboot_rejected = c.reboot_rejected)
    (he : e.val = X.entropy_index.val + 1) (hfl : Floor inst X.arenas.scratch)
    (hq : QueueProofs.Holds X.outputs (itemsOf c.outputs ++ ns)) (hns : ns.length ≤ 2)
    (hnot : ∀ o ∈ ns, NotSend o) :
    StageConcl asRef inst EInst config vals entropy g T
        ⟨c, some (.recv (msgOf asRef m) false c.now.val), restarted X t e a⟩ ∧
      Grow c (restarted X t e a) ∧ Settles asRef cl inst EInst entropy 3 (restarted X t e a) := by
  have hinv := hpre.inv
  have hreuse := ghost_recv_reuse g (stateOf asRef inst c g) (msgOf asRef m) c.now.val
    (restarted X t e a)
  have hph : (stateOf asRef inst c g).phase = phaseOf c.phase := rfl
  have hkeep : (ghostNext g (stateOf asRef inst c g) (.recv (msgOf asRef m) false c.now.val)
      (restarted X t e a) []).noReuse = g.noReuse := by
    rw [hreuse, hack]
    simp
  apply recv_back asRef cl inst EInst c g T m X t e a ns hpre hp hxid hreq hst hds hdd hcfg hval
    hnow hlx hei he hfl hq hns hnot
  · intro hx'
    rw [hkeep]
    rw [hrr] at hx'
    exact hinv.no_reuse hx'
  · rw [hkeep]
    have hk := Dhcp.ClientStep.expiredAck (stateOf asRef inst c g) (msgOf asRef m) c.now.val l
      (by rcases hp with h | h | h | h <;> rw [hph, h] <;> simp [phaseOf]) hm hack hl hx
    have heq : ({ (stateOf asRef inst c g) with
        phase := .init
        lease := none
        remembered := none
        chosen := none
        offers := [] } : Dhcp.ClientState) =
      { (stateOf asRef inst c g) with
          phase := .init
          lease := none
          chosen := none
          offers := []
          checking := none
          remembered := none
          noReuse := g.noReuse } := by
      simp [stateOf, hcn]
    rw [← heq]
    exact hk

end Restart

end DhcpClientRecv
