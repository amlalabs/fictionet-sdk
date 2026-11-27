import DhcpEngineClientStageRecvAccept

/-! # The receive stage meets its contract (`ReceiveOk`)

`receive_ok` follows `Client.input` (`engines/dhcp/src/lib.rs`) from the
client the pump settled, with room for an output, on a message
`Received::new` built: the transaction test, the option index, the client
identity test (`Client.identified`), then the phase and the message type.
Each branch is one of the receive steps proved in the `StageRecv*`
modules: a discard (`recv_noop`), an offer kept (`recv_collect`), an INFORM
answered (`recv_inform`), a DHCPNAK or an ended lease (`recv_nak`,
`recv_expired`), a lease held for its check (`recv_check`) or renewed
(`recv_reacquire`). A stopped client takes no step (`recv_stopped`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)

namespace DhcpClientRecv

open DhcpClientView DhcpClientTimers

/-! ## Spec steps that leave the state as it was -/

/-- A message that does not match the client's state is discarded, whatever
the phase. -/
theorem step_unmatched (s : Dhcp.ClientState) (msg : Dhcp.Message) (now : Nat)
    (h : ¬ s.matches msg) : Dhcp.ClientStep s (.recv msg false now) s [] := by
  cases hp : s.phase with
  | selecting => exact .selectingDiscard s msg false now hp (fun ⟨hm, _⟩ => h hm)
  | init => exact .discard s msg false now (Or.inr (Or.inr (Or.inl hp)))
  | initReboot => exact .discard s msg false now (Or.inr (Or.inr (Or.inr (Or.inl hp))))
  | bound => exact .discard s msg false now (Or.inl hp)
  | informed => exact .discard s msg false now (Or.inr (Or.inl hp))
  | requesting =>
    exact .discard s msg false now (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨Or.inl hp, fun ⟨hm, _⟩ => h hm⟩)))))
  | rebooting =>
    exact .discard s msg false now (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨Or.inr (Or.inl hp), fun ⟨hm, _⟩ => h hm⟩)))))
  | renewing =>
    exact .discard s msg false now (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨Or.inr (Or.inr (Or.inl hp)), fun ⟨hm, _⟩ => h hm⟩)))))
  | rebinding =>
    exact .discard s msg false now (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨Or.inr (Or.inr (Or.inr hp)), fun ⟨hm, _⟩ => h hm⟩)))))
  | informing =>
    exact .discard s msg false now (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨hp, fun ⟨hm, _⟩ => h hm⟩)))))

/-- In INIT, INIT-REBOOT, BOUND and INFORMED every message is discarded. -/
theorem step_idle (s : Dhcp.ClientState) (msg : Dhcp.Message) (now : Nat)
    (hp : s.phase = .init ∨ s.phase = .initReboot ∨ s.phase = .bound ∨ s.phase = .informed) :
    Dhcp.ClientStep s (.recv msg false now) s [] := by
  rcases hp with hp | hp | hp | hp
  · exact .discard s msg false now (Or.inr (Or.inr (Or.inl hp)))
  · exact .discard s msg false now (Or.inr (Or.inr (Or.inr (Or.inl hp))))
  · exact .discard s msg false now (Or.inl hp)
  · exact .discard s msg false now (Or.inr (Or.inl hp))

/-- In REQUESTING, REBOOTING, RENEWING and REBINDING a message that is
neither a DHCPACK nor a DHCPNAK is discarded. -/
theorem step_waiting_other (s : Dhcp.ClientState) (msg : Dhcp.Message) (now : Nat)
    (hp : s.phase = .requesting ∨ s.phase = .rebooting ∨ s.phase = .renewing ∨
      s.phase = .rebinding)
    (ht : msg.msgType ≠ some .ack ∧ msg.msgType ≠ some .nak) :
    Dhcp.ClientStep s (.recv msg false now) s [] :=
  .discard s msg false now (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨hp, fun ⟨_, h⟩ => by rcases h with h | h; exact ht.1 h; exact ht.2 h⟩)))))

/-- A lease a DHCPACK gives whose expiry is still ahead has its times in
order: only a lease of zero seconds takes its expiry for T1 and T2
(`Dhcp.LeaseTimers`), and that lease has ended at its start. -/
theorem timesOk_of_live {sentAt now : Nat} {ack : Dhcp.Message} {l : Dhcp.Lease}
    (h : Dhcp.LeaseFrom sentAt ack l) (hle : sentAt ≤ now)
    (hlive : Dhcp.ltT (some now) l.expiry = true) : Dhcp.LeaseTimesOk l.t1 l.t2 l.expiry := by
  obtain ⟨-, -, -, hexp, ⟨d, hd, -, -, hord⟩, -⟩ := h
  rcases hord with hok | ⟨hno, -, -⟩
  · exact hok
  · exfalso
    rw [hd] at hexp
    cases d with
    | infinity =>
      apply hno
      rw [hexp]
      exact Or.inr ⟨rfl, rfl, rfl⟩
    | seconds n =>
      rw [hexp] at hlive hno
      by_cases hn : n = 0
      · subst hn
        simp only [Dhcp.ltT, decide_eq_true_eq] at hlive
        omega
      · apply hno
        left
        simp only [Dhcp.defaultTimer, Dhcp.ltT, decide_eq_true_eq]
        omega

/-! ## The stage -/

section Recv

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- The start of `Client.input` on a message of the outstanding transaction:
the payload, the option index, and the identity test, which passes exactly
when the message names this client (the identity part of
`Dhcp.ClientState.matches`). The scratch arena keeps its room. -/
theorem input_prefix (hlaw : Lawful inst) {config : ClientConfig} {vals : Slice U8} {entropy : E}
    (c : Client B M V D W S OFFERS OUT) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT))) (m : Received B)
    (hinv : Inv asRef inst EInst config vals entropy c g T) (hb : Built asRef m) :
    ∃ sl idx scr b,
      asRef.as_ref m.payload = ok sl ∧
      dhcp.Index.build c.index sl m.reading.overload = ok idx ∧
      Client.identified asRef cl inst { c with index := idx } m = ok (b, reread c idx scr) ∧
      Floor inst scr ∧ Indexed asRef inst (reread c idx scr) m sl ∧
      (b = true ↔
        match (msgOf asRef m).opts 61 with
        | some id => (stateOf asRef inst c g).clientId = some id
        | none => (msgOf asRef m).htype = (stateOf asRef inst c g).htype ∧
            (msgOf asRef m).hwAddr = (stateOf asRef inst c g).hw) := by
  obtain ⟨sl, hsl, hdec, -, -, -, -⟩ := built_facts asRef hb
  obtain ⟨-, -, -, h240, hmax⟩ := DhcpRfc.accepted sl m.reading hdec
  obtain ⟨idx, hbuild, -⟩ := DhcpIndex.build_spec c.index sl m.reading.overload h240 hmax
  have hscr : ∀ sc, inst.coreconvertAsRefSelf_ScratchSliceU8Inst.as_ref
      ({ c with index := idx } : Client B M V D W S OFFERS OUT).arenas.scratch = ok sc →
      sl.val.length ≤ sc.val.length := by
    intro sc hsc
    have h1 := hinv.scratch_room sc hsc
    have : sl.val.length ≤ 65507 := by
      have := hmax; scalar_tac
    omega
  obtain ⟨rd, b, scr, hrd, hid, hkeep, hbid⟩ :=
    DhcpEngineClient.identified_spec asRef cl inst { c with index := idx } m sl hsl hdec c.index
      hbuild hlaw.1 hscr vals hinv.values
  have hfl : Floor inst scr := by
    intro sc1 h1
    obtain ⟨sc0, -, h0, -, -⟩ := hlaw.1 c.arenas.scratch
    have := hkeep sc0 sc1 h0 h1
    have := hinv.scratch_room sc0 h0
    omega
  have hmsg : msgOf asRef m = rd.msg := by
    unfold msgOf
    rw [hsl, Result.match.ok]
    simp only [hrd]
  refine ⟨sl, idx, scr, b, hsl, hbuild, hid, hfl, ⟨hsl, hdec, ⟨c.index, hbuild⟩, hfl⟩, ?_⟩
  rw [hmsg, hbid]
  have hcid : (stateOf asRef inst c g).clientId =
      (DhcpEngineSend.clientIdOf c.config vals.val).map ofBytes := by
    simp only [stateOf, valsOf, hinv.values, Result.match.ok]
  rw [hcid]
  rfl

/-- A message of a server type (DHCPOFFER, DHCPACK, DHCPNAK) of the
outstanding transaction that names this client matches the client's state. -/
theorem matches_of (c : Client B M V D W S OFFERS OUT) (g : Ghost) (m : Received B)
    (hb : Built asRef m) (hx : m.reading.header.xid = c.xid)
    (hsrv : fromServer m.reading.kind = true)
    (hid : match (msgOf asRef m).opts 61 with
        | some id => (stateOf asRef inst c g).clientId = some id
        | none => (msgOf asRef m).htype = (stateOf asRef inst c g).htype ∧
            (msgOf asRef m).hwAddr = (stateOf asRef inst c g).hw) :
    (stateOf asRef inst c g).matches (msgOf asRef m) := by
  obtain ⟨-, -, -, -, hmx, -, hop⟩ := built_facts asRef hb
  exact ⟨hop hsrv, by rw [hmx, hx]; rfl, hid⟩

/-- A message of another transaction does not match. -/
theorem unmatched_xid (c : Client B M V D W S OFFERS OUT) (g : Ghost) (m : Received B)
    (hb : Built asRef m) (hx : m.reading.header.xid ≠ c.xid) :
    ¬ (stateOf asRef inst c g).matches (msgOf asRef m) := by
  obtain ⟨-, -, -, -, hmx, -, -⟩ := built_facts asRef hb
  rintro ⟨-, h, -⟩
  rw [hmx] at h
  exact hx (DhcpEngineClient.ofU32_inj h)

/-- `Client.ack_for` in the phases with an outstanding request: whether the
DHCPACK's address is the one `Dhcp.ClientState.requested` names. -/
theorem ack_for_iff (c X : Client B M V D W S OFFERS OUT) (g : Ghost) (yiaddr : U32) (b : Bool)
    (hsh : Shape asRef c)
    (hp : c.phase = .Requesting ∨ c.phase = .Rebooting ∨ c.phase = .Renewing ∨
      c.phase = .Rebinding)
    (hph : X.phase = c.phase) (hch : X.chosen = c.chosen) (hre : X.remembered = c.remembered)
    (hle : X.lease = c.lease)
    (h : Client.ack_for asRef cl inst X yiaddr = ok b) :
    b = true ↔ (stateOf asRef inst c g).requested = some (ofU32 yiaddr) := by
  unfold Client.ack_for at h
  rw [hph] at h
  rcases hp with hp | hp | hp | hp <;> rw [hp] at h <;>
    simp only [Dhcp.ClientState.requested, stateOf, hp, phaseOf, usesLease, Bool.false_eq_true,
      ↓reduceIte]
  · rw [hch] at h
    obtain ⟨o, ho⟩ : ∃ o, c.chosen = some o := by
      have := hsh.requesting_chosen hp
      cases hc : c.chosen with
      | none => rw [hc] at this; cases this
      | some o => exact ⟨o, rfl⟩
    rw [ho] at h
    have hy := ((hsh.chosen_ok o ho).1).2.2.1
    simp only [Result.ok.injEq] at h
    subst h
    simp only [ho, Option.map_some, Option.some.injEq, hy, DhcpEngineClient.ofU32_eq_iff,
      decide_eq_true_eq]
  · rw [hre] at h
    obtain ⟨l, hl⟩ : ∃ l, c.remembered = some l := by
      have := hsh.rebooting_remembered hp
      cases hc : c.remembered with
      | none => rw [hc] at this; cases this
      | some l => exact ⟨l, rfl⟩
    rw [hl] at h
    simp only [Result.ok.injEq] at h
    subst h
    simp only [hl, Option.map_some, Option.some.injEq, DhcpEngineClient.leaseOf,
      DhcpEngineClient.ofU32_eq_iff, decide_eq_true_eq]
  all_goals
    rw [hle] at h
    obtain ⟨l, hl⟩ : ∃ l, c.lease = some l := by
      have := hsh.renewing_lease (by simp [hp])
      cases hc : c.lease with
      | none => rw [hc] at this; cases this
      | some l => exact ⟨l, rfl⟩
    rw [hl] at h
    simp only [Result.ok.injEq] at h
    subst h
    simp only [hl, Option.map_some, Option.some.injEq, DhcpEngineClient.leaseOf,
      DhcpEngineClient.ofU32_eq_iff, decide_eq_true_eq]

end Recv

end DhcpClientRecv
