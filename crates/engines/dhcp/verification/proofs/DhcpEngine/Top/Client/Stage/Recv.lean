import DhcpEngine.Step.Client.Stage.Recv.Noop
import DhcpEngine.Step.Client.Stage.Recv.Step
import DhcpEngine.Step.Client.Stage.Recv.Back
import DhcpEngine.Step.Client.Stage.Recv.Restart
import DhcpEngine.Step.Client.Stage.Recv.Accept
import DhcpEngine.Effect.Client.AcceptAck
import DhcpEngine.Effect.Client.Answer
import DhcpEngine.Effect.Client.ClientInput
import DhcpEngine.Effect.Client.AckFor
import DhcpEngine.Effect.Client.AwaitsCheck

/-! # The receive stage meets its contract (`ReceiveOk`)

`receive_ok` follows `Client.input` (`crates/engines/dhcp/src/lib.rs`) from the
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
open DhcpAddress (num)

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
theorem timesOk_of_live {minLease sentAt now : Nat} {ack : Dhcp.Message} {l : Dhcp.Lease}
    (h : Dhcp.LeaseFromWithMin minLease sentAt ack l) (hle : sentAt ≤ now)
    (hlive : Dhcp.ltT (some now) l.expiry = true) : Dhcp.LeaseTimesOk l.t1 l.t2 l.expiry := by
  obtain ⟨-, -, -, ⟨hexp, ⟨d, hd, -, ⟨-, hord⟩⟩, -⟩⟩ := h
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
      by_cases hn : max n minLease = 0
      · rw [hn] at hlive
        simp only [Dhcp.ltT, decide_eq_true_eq] at hlive
        omega
      · apply hno
        left
        simp only [Dhcp.floorDuration, Dhcp.defaultTimer, Dhcp.ltT, decide_eq_true_eq]
        omega

/-! ## The stage -/

section Recv

variable {B M O Q V W S E : Type} {OUT : Nat}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S) (EInst : Entropy E)

/-- Result of the common prefix of `Client.input`: payload slice, option index,
scratch arena with preserved room, and client identity match. -/
structure InputPrefix (c : Client B M O Q V W S) (g : Ghost) (m : Received B) where
  payload_slice : Slice U8
  index : dhcp.Index
  scratch : S
  matched : Bool
  as_ref : asRef.as_ref m.payload = ok payload_slice
  build : dhcp.Index.build c.index payload_slice m.reading.overload = ok index
  identified : Client.identified asRef cl inst { c with index := index } m =
    ok (matched, reread c index scratch)
  floor : Floor inst scratch
  indexed : Indexed asRef inst (reread c index scratch) m payload_slice
  matched_iff : matched = true ↔
    match (msgOf asRef m).opts 61 with
    | some id => (stateOf asRef inst c g).clientId = some id
    | none => (msgOf asRef m).htype = (stateOf asRef inst c g).htype ∧
        (msgOf asRef m).hwAddr = (stateOf asRef inst c g).hw

/-- The start of `Client.input` on a message of the outstanding transaction:
the payload, the option index, and the identity test, which passes exactly
when the message names this client (the identity part of
`Dhcp.ClientState.matches`). The scratch arena keeps its room. -/
theorem input_prefix (hlaw : Lawful inst) {config : ClientConfig} {vals : Slice U8} {entropy : E}
    (c : Client B M O Q V W S) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M O Q V W S))) (m : Received B)
    (hinv : Inv asRef inst OUT EInst config vals entropy c g T) (hb : Built asRef m) :
    Nonempty (InputPrefix asRef cl inst c g m) := by
  obtain ⟨rb⟩ := built_facts asRef hb
  have hsl := rb.as_ref
  have hdec := rb.decode
  set sl := rb.payload_slice
  obtain ⟨-, -, -, ⟨h240, hmax⟩⟩ := DhcpRfc.accepted sl m.reading hdec
  obtain ⟨idx, hbuild, -⟩ := DhcpIndex.build_spec c.index sl m.reading.overload h240 hmax
  have hscr : ∀ sc, inst.coreconvertAsRefSelf_ScratchSliceU8Inst.as_ref
      ({ c with index := idx } : Client B M O Q V W S).scratch = ok sc →
      sl.val.length ≤ sc.val.length := by
    intro sc hsc
    have h1 := hinv.scratch_room sc hsc
    have : sl.val.length ≤ 65507 := by
      have := hmax; scalar_tac
    omega
  obtain ⟨rd, b, scr, ⟨hrd, hid, hkeep, hbid⟩⟩ :=
    DhcpEngineClient.identified_spec asRef cl inst { c with index := idx } m sl hsl hdec c.index
      hbuild hlaw.2.1 hscr vals hinv.values
  have hfl : Floor inst scr := by
    intro sc1 h1
    obtain ⟨sc0, -, h0, ⟨-, -⟩⟩ := hlaw.2.1 c.scratch
    have := hkeep sc0 sc1 h0 h1
    have := hinv.scratch_room sc0 h0
    omega
  have hmsg : msgOf asRef m = rd.msg := by
    unfold msgOf
    rw [hsl, Result.match.ok]
    simp only [hrd]
  exact ⟨{
    payload_slice := sl
    index := idx
    scratch := scr
    matched := b
    as_ref := hsl
    build := hbuild
    identified := hid
    floor := hfl
    indexed := { as_ref := hsl, decode := hdec, build := ⟨c.index, hbuild⟩, scratch := hfl }
    matched_iff := by
      rw [hmsg, hbid]
      have hcid : (stateOf asRef inst c g).clientId =
          (DhcpEngineSend.clientIdOf c.config vals.val).map ofBytes := by
        simp only [stateOf, valsOf, hinv.values, Result.match.ok]
      rw [hcid]
      rfl
  }⟩

/-- The prefix a run of `Client.input` read is `InputPrefix`'s. -/
theorem prefix_eq {c : Client B M O Q V W S} {g : Ghost} {m : Received B}
    (rp : InputPrefix asRef cl inst c g m) {s : Slice U8} {i : dhcp.Index} {b : Bool}
    {c2 : Client B M O Q V W S} (hs : asRef.as_ref m.payload = ok s)
    (hi : dhcp.Index.build c.index s m.reading.overload = ok i)
    (hid : Client.identified asRef cl inst { c with index := i } m = ok (b, c2)) :
    s = rp.payload_slice ∧ i = rp.index ∧ b = rp.matched ∧ c2 = reread c rp.index rp.scratch := by
  have e1 := DhcpEffect.ok_inj (hs.symm.trans rp.as_ref)
  subst e1
  have e2 := DhcpEffect.ok_inj (hi.symm.trans rp.build)
  subst e2
  have e3 := DhcpEffect.ok_inj (hid.symm.trans rp.identified)
  simp only [Prod.mk.injEq] at e3
  exact ⟨rfl, rfl, e3.1, e3.2⟩

/-- A message of a server type (DHCPOFFER, DHCPACK, DHCPNAK) of the
outstanding transaction that names this client matches the client's state. -/
theorem matches_of (c : Client B M O Q V W S) (g : Ghost) (m : Received B)
    (hb : Built asRef m) (hx : m.reading.header.xid = c.xid)
    (hsrv : fromServer m.reading.kind = true)
    (hid : match (msgOf asRef m).opts 61 with
        | some id => (stateOf asRef inst c g).clientId = some id
        | none => (msgOf asRef m).htype = (stateOf asRef inst c g).htype ∧
            (msgOf asRef m).hwAddr = (stateOf asRef inst c g).hw) :
    (stateOf asRef inst c g).matches (msgOf asRef m) := by
  obtain ⟨rb⟩ := built_facts asRef hb
  exact ⟨rb.server_op hsrv, by rw [rb.xid, hx]; rfl, hid⟩

/-- A message of another transaction does not match. -/
theorem unmatched_xid (c : Client B M O Q V W S) (g : Ghost) (m : Received B)
    (hb : Built asRef m) (hx : m.reading.header.xid ≠ c.xid) :
    ¬ (stateOf asRef inst c g).matches (msgOf asRef m) := by
  obtain ⟨rb⟩ := built_facts asRef hb
  rintro ⟨-, h, -⟩
  rw [rb.xid] at h
  exact hx (DhcpEngineClient.ofU32_inj h)

/-- `Client.ack_for` in the phases with an outstanding request: whether the
DHCPACK's address is the one `Dhcp.ClientState.requested` names. -/
theorem ack_for_iff (c X : Client B M O Q V W S) (g : Ghost) (yiaddr : U32) (b : Bool)
    (hsh : Shape asRef inst c)
    (hp : c.phase = .Requesting ∨ c.phase = .Rebooting ∨ c.phase = .Renewing ∨
      c.phase = .Rebinding)
    (hph : X.phase = c.phase) (hch : X.chosen = c.chosen) (hre : X.remembered = c.remembered)
    (hle : X.lease = c.lease)
    (h : Client.ack_for asRef cl inst X yiaddr = ok b) :
    b = true ↔ (stateOf asRef inst c g).requested = some (ofU32 yiaddr) := by
  rw [DhcpEffect.ack_for_eq, Result.ok.injEq] at h
  unfold DhcpEffect.ackForOf at h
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
    simp only [] at h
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
    simp only [] at h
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
    simp only [] at h
    subst h
    simp only [hl, Option.map_some, Option.some.injEq, DhcpEngineClient.leaseOf,
      DhcpEngineClient.ofU32_eq_iff, decide_eq_true_eq]

/-- `Client.accept_ack` on a DHCPACK that answers the outstanding request
with a lease: an ended lease sends the client back to INIT; a live one is
held for its check (REQUESTING, REBOOTING) or renews the lease (RENEWING,
REBINDING). -/
theorem accept_ok (hlaw : Lawful inst) {config : ClientConfig} {vals : Slice U8} {entropy : E}
    (c c₁ : Client B M O Q V W S) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M O Q V W S))) (m : Received B)
    (idx : dhcp.Index) (scr : S) (sl : Slice U8) (f : Facts) (t : Times)
    (hpre : Pre (OUT := OUT) asRef inst EInst config vals entropy c g T m)
    (hfl : Floor inst scr) (hix : Indexed asRef inst (reread c idx scr) m sl)
    (hp : c.phase = .Requesting ∨ c.phase = .Rebooting ∨ c.phase = .Renewing ∨
      c.phase = .Rebinding)
    (hcn : c.candidate = none)
    (hm : (stateOf asRef inst c g).matches (msgOf asRef m))
    (hack : (msgOf asRef m).msgType = some .ack)
    (hfacts : DhcpEngineValues.FactsMatch f (msgOf asRef m))
    (hfrom : Dhcp.LeaseFromWithMin c.config.lease_seconds_min.val c.request_at.val (msgOf asRef m)
      (DhcpEngineValues.leaseOf m.reading.header.yiaddr t))
    (hreq : (stateOf asRef inst c g).requested = some (ofU32 m.reading.header.yiaddr))
    (h : Client.accept_ack asRef cl inst EInst (reread c idx scr) entropy m f t = ok c₁) :
    StageConcl asRef inst OUT EInst config vals entropy g T
        ⟨c, some (.recv (msgOf asRef m) false c.now.val), c₁⟩ ∧
      Grow c c₁ ∧ Settles asRef cl inst EInst entropy 3 c₁ := by
  have hinv := hpre.inv
  have hroom1 : (itemsOf inst c.outputs).length < OUT := by have := hpre.room; omega
  have hlo : (stateOf asRef inst c g).LeaseOf (msgOf asRef m)
      (DhcpEngineValues.leaseOf m.reading.header.yiaddr t) := ⟨hfrom, hreq⟩
  have hrun := (DhcpEffect.accept_ack_effect asRef cl inst EInst _ entropy m f t c₁).mp h
  clear h
  match hrun with
  | .restarted (ended := hb) (held := hl) (restart := h) =>
    have h1 : (!Dhcp.ltT (some c.now.val) (t.expires.map (·.val))) = true :=
      DhcpEffect.ok_inj ((DhcpEngineClient.reached_iff_ltT _ _).symm.trans hb)
    have hlive : Dhcp.ltT (some c.now.val) (t.expires.map (·.val)) = false := by
      revert h1; cases Dhcp.ltT (some c.now.val) (t.expires.map (·.val)) <;> simp
    have hx : Dhcp.ltT (some c.now.val)
        (DhcpEngineValues.leaseOf m.reading.header.yiaddr t).expiry = false := hlive
    obtain ⟨tt, e, a, ⟨rfl, he, later⟩⟩ := restart_frame asRef cl inst EInst h
    exact recv_expired asRef cl inst EInst c g T m _ tt e a [] _ hpre
      (by rcases hp with h | h | h | h <;> simp [h]) hcn hm hack hlo hx rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl he later hfl (by simpa using hinv.queue) (by simp) (by simp)
  | .expired (ended := hb) (l := l0) (held := hl) (expire := h) =>
    have h1 : (!Dhcp.ltT (some c.now.val) (t.expires.map (·.val))) = true :=
      DhcpEffect.ok_inj ((DhcpEngineClient.reached_iff_ltT _ _).symm.trans hb)
    have hlive : Dhcp.ltT (some c.now.val) (t.expires.map (·.val)) = false := by
      revert h1; cases Dhcp.ltT (some c.now.val) (t.expires.map (·.val)) <;> simp
    have hx : Dhcp.ltT (some c.now.val)
        (DhcpEngineValues.leaseOf m.reading.header.yiaddr t).expiry = false := hlive
    obtain ⟨q, hq, h⟩ := expire_frame asRef cl inst EInst h hinv.queue hroom1
    obtain ⟨tt, e, a, ⟨rfl, he, later⟩⟩ := restart_frame asRef cl inst EInst h
    exact recv_expired asRef cl inst EInst c g T m _ tt e a _ _ hpre
      (by rcases hp with h | h | h | h <;> simp [h]) hcn hm hack hlo hx rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl he later hfl hq (by simp) (by simp [NotSend])
  | .live (live := hb) (fuzzed := fz) (fuzz := hfz) (conf := conf) (configure := hcf)
      (i := i1) (spent := hi1v) (notices := hvn) (awaits := haw) (take := take) =>
    have h1 : (!Dhcp.ltT (some c.now.val) (t.expires.map (·.val))) = false :=
      DhcpEffect.ok_inj ((DhcpEngineClient.reached_iff_ltT _ _).symm.trans hb)
    have hlive : Dhcp.ltT (some c.now.val) (t.expires.map (·.val)) = true := by
      revert h1; cases Dhcp.ltT (some c.now.val) (t.expires.map (·.val)) <;> simp
    have hok : Dhcp.LeaseTimesOk (t.t1.map UScalar.val) (t.t2.map UScalar.val)
        (t.expires.map UScalar.val) :=
      timesOk_of_live hfrom (hinv.shape.request_le.trans (le_refl _)) hlive
    have hff := fuzz_frame asRef cl inst EInst hok hfz
    have hsrv := hff.server
    have hfexp := hff.expires
    have hfok := hff.times_ok
    have hfrom' := fuzz_from asRef cl inst EInst hfacts hfrom hok hfz
    obtain ⟨haddr, scr3, rfl, hix3⟩ :=
      configure_frame asRef cl inst hlaw.2.1 hcf (hix.congr asRef inst rfl rfl)
    obtain ⟨rv⟩ := vendor_notices_frame asRef cl inst hlaw.2.1 hvn
      (Indexed.congr asRef inst hix3 rfl rfl) hinv.queue hroom1
    have hc4 := rv.client_eq
    have hq1 := rv.queue_holds
    have hns1 := rv.added_len
    have hnot1 := rv.not_send
    have hix4 := rv.indexed
    set scr4 := rv.scratch
    set q1 := rv.outputs
    set ns1 := rv.added
    rw [hc4] at haw take
    -- The lease the code makes: the configuration, the fuzzed times and the
    -- request's moment.
    have hlf : ∀ l : Lease B, l.configuration = conf → l.server = fz.server →
        l.origin = c.request_at → l.t1 = fz.t1 → l.t2 = fz.t2 → l.expires = fz.expires →
        (stateOf asRef inst c g).LeaseOf (msgOf asRef m) (DhcpEngineClient.leaseOf l) ∧
          Dhcp.ltT (some c.now.val) (DhcpEngineClient.leaseOf l).expiry = true ∧ TimesOk l := by
      intro l hlc hls hlo hl1 hl2 hle
      have hlease : DhcpEngineClient.leaseOf l =
          DhcpEngineValues.leaseOf m.reading.header.yiaddr fz := by
        simp [DhcpEngineClient.leaseOf, DhcpEngineValues.leaseOf, haddr, hlc, hls, hl1, hl2, hle]
      refine ⟨?_, ?_, ?_⟩
      · rw [hlease]; exact ⟨hfrom', hreq⟩
      · simp only [DhcpEngineClient.leaseOf, hle, hfexp]; exact hlive
      · unfold TimesOk; simpa [DhcpEngineClient.leaseOf, hlc, hls, hlo, hl1, hl2, hle] using hfok
    have hhost : Dhcp.hostAddress (ofU32 (num fz.server)) = true := by
      obtain ⟨-, -, -, hrest⟩ := hfrom
      obtain ⟨-, -, hsrv_host⟩ := hrest
      simpa [DhcpEngineValues.leaseOf, hsrv] using hsrv_host
    have he : i1.val = c.entropy_index.val + 1 := by rw [hi1v]
    have hfl4 : Floor inst scr4 := hix4.scratch
    have hnot2 : ∀ o ∈ ns1 ++ [Output.CheckAddress conf.address], NotSend o := by
      intro o ho
      simp only [List.mem_append, List.mem_singleton] at ho
      rcases ho with ho | ho
      · exact hnot1 o ho
      · subst ho; trivial
    rw [DhcpEffect.awaits_check_eq, Result.ok.injEq] at haw
    unfold DhcpEffect.awaitsOf at haw
    have hph : (({ withScratch (M := M) { withScratch (M := M)
          { reread c idx scr with nak_backoff_ms := 0#u64 } scr3 with entropy_index := i1 } scr4
          with outputs := q1 } :
        Client B M O Q V W S)).phase = c.phase := rfl
    rw [hph] at haw
    rcases hp with hp | hp | hp | hp <;> rw [hp] at haw <;> simp only [] at haw <;> subst haw
    · match take with
      | .hold (hold := h) =>
        obtain ⟨q2, rfl, hq2⟩ := hold_candidate_frame asRef cl inst h hq1 (by have := hpre.room; simp only [List.length_append]; omega)
        rw [List.append_assoc] at hq2
        refine recv_check asRef cl inst EInst c g T m idx scr4 i1 _ q2 _ hpre hfl4 (Or.inl hp) hcn
          hm hack (by exact (hlf _ rfl rfl rfl rfl rfl rfl).1)
          (by exact (hlf _ rfl rfl rfl rfl rfl rfl).2.1) (by exact (hlf _ rfl rfl rfl rfl rfl rfl).2.2)
          hhost he hq2 (by simp; omega) hnot2
    · match take with
      | .hold (hold := h) =>
        obtain ⟨q2, rfl, hq2⟩ := hold_candidate_frame asRef cl inst h hq1 (by have := hpre.room; simp only [List.length_append]; omega)
        rw [List.append_assoc] at hq2
        refine recv_check asRef cl inst EInst c g T m idx scr4 i1 _ q2 _ hpre hfl4 (Or.inr hp) hcn
          hm hack (by exact (hlf _ rfl rfl rfl rfl rfl rfl).1)
          (by exact (hlf _ rfl rfl rfl rfl rfl rfl).2.1) (by exact (hlf _ rfl rfl rfl rfl rfl rfl).2.2)
          hhost he hq2 (by simp; omega) hnot2
    · match take with
      | .bind (bind := h) =>
        obtain ⟨q2, n, rfl, hq2⟩ := bind_ack_frame asRef cl inst h hq1 (by have := hpre.room; simp only [List.length_append]; omega)
        rw [List.append_assoc] at hq2
        refine recv_reacquire asRef cl inst EInst c g T m idx scr4 i1 _ q2 _ hpre hfl4 (Or.inl hp) hcn
          hm hack (by exact (hlf _ rfl rfl rfl rfl rfl rfl).1)
          (by exact (hlf _ rfl rfl rfl rfl rfl rfl).2.1) (by exact (hlf _ rfl rfl rfl rfl rfl rfl).2.2)
          hhost he hq2 (by simp; omega)
          (by intro o ho; simp only [List.mem_append, List.mem_singleton] at ho
              rcases ho with ho | ho
              · exact hnot1 o ho
              · subst ho; trivial)
    · match take with
      | .bind (bind := h) =>
        obtain ⟨q2, n, rfl, hq2⟩ := bind_ack_frame asRef cl inst h hq1 (by have := hpre.room; simp only [List.length_append]; omega)
        rw [List.append_assoc] at hq2
        refine recv_reacquire asRef cl inst EInst c g T m idx scr4 i1 _ q2 _ hpre hfl4 (Or.inr hp) hcn
          hm hack (by exact (hlf _ rfl rfl rfl rfl rfl rfl).1)
          (by exact (hlf _ rfl rfl rfl rfl rfl rfl).2.1) (by exact (hlf _ rfl rfl rfl rfl rfl rfl).2.2)
          hhost he hq2 (by simp; omega)
          (by intro o ho; simp only [List.mem_append, List.mem_singleton] at ho
              rcases ho with ho | ho
              · exact hnot1 o ho
              · subst ho; trivial)

/-- `Client.answer` in REQUESTING, REBOOTING, RENEWING or REBINDING, on a
message of the outstanding transaction that names this client. -/
theorem answer_ok (hlaw : Lawful inst) {config : ClientConfig} {vals : Slice U8} {entropy : E}
    (c c₁ : Client B M O Q V W S) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M O Q V W S))) (m : Received B)
    (idx : dhcp.Index) (scr : S) (sl : Slice U8)
    (hpre : Pre (OUT := OUT) asRef inst EInst config vals entropy c g T m)
    (hfl : Floor inst scr) (hix : Indexed asRef inst (reread c idx scr) m sl)
    (hp : c.phase = .Requesting ∨ c.phase = .Rebooting ∨ c.phase = .Renewing ∨
      c.phase = .Rebinding)
    (hx : m.reading.header.xid = c.xid)
    (hid : match (msgOf asRef m).opts 61 with
        | some id => (stateOf asRef inst c g).clientId = some id
        | none => (msgOf asRef m).htype = (stateOf asRef inst c g).htype ∧
            (msgOf asRef m).hwAddr = (stateOf asRef inst c g).hw)
    (h : Client.answer asRef cl inst EInst (reread c idx scr) entropy m = ok c₁) :
    StageConcl asRef inst OUT EInst config vals entropy g T
        ⟨c, some (.recv (msgOf asRef m) false c.now.val), c₁⟩ ∧
      Grow c c₁ ∧ Settles asRef cl inst EInst entropy 3 c₁ := by
  have hinv := hpre.inv
  obtain ⟨rb⟩ := built_facts asRef hpre.built
  have hmt := rb.msg_type
  have hmy := rb.yiaddr
  have hph4 : (stateOf asRef inst c g).phase = .requesting ∨
      (stateOf asRef inst c g).phase = .rebooting ∨ (stateOf asRef inst c g).phase = .renewing ∨
      (stateOf asRef inst c g).phase = .rebinding := by
    rcases hp with h | h | h | h <;> simp [stateOf, h, phaseOf]
  have noop : ∀ scr', Floor inst scr' →
      Dhcp.ClientStep (stateOf asRef inst c g) (.recv (msgOf asRef m) false c.now.val)
        (stateOf asRef inst c g) [] → c₁ = reread c idx scr' →
      StageConcl asRef inst OUT EInst config vals entropy g T
          ⟨c, some (.recv (msgOf asRef m) false c.now.val), c₁⟩ ∧
        Grow c c₁ ∧ Settles asRef cl inst EInst entropy 3 c₁ := by
    intro scr' hfl' hstep hc
    subst hc
    exact recv_noop asRef cl inst EInst c g T idx scr' _ hinv hfl' hpre.stop hpre.lease hpre.next
      (fun _ => hstep)
  have other : m.reading.kind ≠ .Ack → m.reading.kind ≠ .Nak →
      Dhcp.ClientStep (stateOf asRef inst c g) (.recv (msgOf asRef m) false c.now.val)
        (stateOf asRef inst c g) [] := by
    intro ha hn
    refine step_waiting_other _ _ _ hph4 ⟨fun h' => ha ?_, fun h' => hn ?_⟩ <;>
      rw [hmt] at h' <;> cases hk : m.reading.kind <;> rw [hk] at h' <;> simp [typeOf] at h'
  have hm : ∀ k, m.reading.kind = k → fromServer k = true →
      (stateOf asRef inst c g).matches (msgOf asRef m) := fun k hk hs =>
    matches_of asRef inst c g m hpre.built hx (by rw [hk]; exact hs) hid
  cases (DhcpEffect.answer_effect asRef cl inst EInst _ entropy m c₁).mp h with
  | other hA hN => exact noop scr hfl (other hA hN) rfl
  | nak hk hn =>
    have hroom1 : (itemsOf inst c.outputs).length < OUT := by have := hpre.room; omega
    obtain ⟨q, ns, c₂, nb, hq, ⟨hns, hnot, hres, rfl⟩⟩ :=
      nak_frame asRef cl inst EInst hn hinv.queue hroom1
    obtain ⟨tt, e, a, ⟨rfl, he, later⟩⟩ := restart_frame asRef cl inst EInst hres
    exact recv_nak asRef cl inst EInst c g T m
      { reread c idx scr with
        reboot_rejected := (c.reboot_rejected || isRebooting c.phase),
        previous_address := (c.lease.map (·.configuration.address)).or c.previous_address,
        outputs := q, nak_backoff_ms := nb }
      tt e a ns hpre hp (hm _ hk rfl)
      (by rw [hmt, hk]; rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl he later hfl hq (by omega) hnot
  | waiting hk l hc' =>
    have hc : c.candidate = some l := hc'
    have hack : (msgOf asRef m).msgType = some .ack := by rw [hmt, hk]; rfl
    have hmm := hm _ hk rfl
    refine noop scr hfl ?_ rfl
    have hpr := (hinv.shape.candidate_phase (by rw [hc]; rfl)).1
    exact .checkDiscard _ _ _ _ (by rcases hpr with h | h <;> simp [stateOf, h, phaseOf])
      (by simp [stateOf, hc]) hmm hack
  | read hk hc' _ _ hf b hb take =>
    have hc : c.candidate = none := hc'
    have hack : (msgOf asRef m).msgType = some .ack := by rw [hmt, hk]; rfl
    have hmm := hm _ hk rfl
    obtain ⟨f', scr2, hf', ⟨hix2, hfm⟩⟩ := facts_spec asRef cl inst hlaw.2.1 hix
    rw [hf', Result.ok.injEq, Prod.mk.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    have hbiff := ack_for_iff asRef cl inst c _ g _ b hinv.shape hp rfl rfl rfl rfl hb
    have hfl2 : Floor inst scr2 := hix2.scratch
    have hunus : ¬ (∃ l, (stateOf asRef inst c g).LeaseOf (msgOf asRef m) l) →
        Dhcp.ClientStep (stateOf asRef inst c g) (.recv (msgOf asRef m) false c.now.val)
          (stateOf asRef inst c g) [] := fun hn =>
      .unusableAck _ _ _ _ hph4 hmm hack hn
    have hreq62 : (withScratch (reread c idx scr) scr2).request_at.val ≤ 2 ^ 62 := by
      have h1 := hinv.shape.request_le
      have h2 := hinv.now_le
      show c.request_at.val ≤ _
      omega
    cases take with
    | unasked =>
      refine noop scr2 hfl2 (hunus ?_) rfl
      rintro ⟨l, hlf, hreq⟩
      have : l.addr = ofU32 m.reading.header.yiaddr := by rw [hlf.1, hmy]
      rw [this] at hreq
      exact absurd (hbiff.mpr hreq) (by simp)
    | untimed ht =>
      obtain ⟨r', hr', hspec⟩ := DhcpEngineValues.times_spec asRef cl inst
        (withScratch (reread c idx scr) scr2) m.reading.header.yiaddr f' (msgOf asRef m) hreq62
        hmy.symm hfm
      rw [hr', Result.ok.injEq] at ht
      subst ht
      refine noop scr2 hfl2 (hunus ?_) rfl
      rintro ⟨l, hlf, -⟩
      exact DhcpEngineValues.times_none_no_lease asRef cl inst
        (withScratch (reread c idx scr) scr2) m.reading.header.yiaddr f' (msgOf asRef m) hreq62
        hmy.symm hfm hr' ⟨l, hlf⟩
    | accepted t ht ha =>
      obtain ⟨r', hr', hspec⟩ := DhcpEngineValues.times_spec asRef cl inst
        (withScratch (reread c idx scr) scr2) m.reading.header.yiaddr f' (msgOf asRef m) hreq62
        hmy.symm hfm
      rw [hr', Result.ok.injEq] at ht
      subst ht
      exact accept_ok asRef cl inst EInst hlaw c _ g T m idx scr2 sl f' t hpre hfl2 hix2 hp hc
        hmm hack hfm hspec.1 (hbiff.mp rfl) ha

/-- SELECTING on a message of the outstanding DHCPDISCOVER that names this
client: a selectable DHCPOFFER is kept, any other message discarded. -/
theorem selecting_ok (hlaw : Lawful inst) {config : ClientConfig} {vals : Slice U8} {entropy : E}
    (c c₁ : Client B M O Q V W S) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M O Q V W S))) (m : Received B)
    (idx : dhcp.Index) (scr : S) (sl : Slice U8)
    (hpre : Pre (OUT := OUT) asRef inst EInst config vals entropy c g T m)
    (hfl : Floor inst scr) (hix : Indexed asRef inst (reread c idx scr) m sl)
    (hp : c.phase = .Selecting) (hcount : c.offer_count.val < (rowsOf inst c.offers).length)
    (hx : m.reading.header.xid = c.xid)
    (hid : match (msgOf asRef m).opts 61 with
        | some id => (stateOf asRef inst c g).clientId = some id
        | none => (msgOf asRef m).htype = (stateOf asRef inst c g).htype ∧
            (msgOf asRef m).hwAddr = (stateOf asRef inst c g).hw)
    (h : DhcpEffect.SelectingRun asRef cl inst (reread c idx scr) m c₁) :
    StageConcl asRef inst OUT EInst config vals entropy g T
        ⟨c, some (.recv (msgOf asRef m) false c.now.val), c₁⟩ ∧
      Grow c c₁ ∧ Settles asRef cl inst EInst entropy 3 c₁ := by
  have hinv := hpre.inv
  obtain ⟨rb⟩ := built_facts asRef hpre.built
  have hmt := rb.msg_type
  have hmx := rb.xid
  have hmy := rb.yiaddr
  have hsp : (stateOf asRef inst c g).phase = .selecting := by simp [stateOf, hp, phaseOf]
  have noop : ∀ scr', Floor inst scr' → c₁ = reread c idx scr' →
      StageConcl asRef inst OUT EInst config vals entropy g T
          ⟨c, some (.recv (msgOf asRef m) false c.now.val), c₁⟩ ∧
        Grow c c₁ ∧ Settles asRef cl inst EInst entropy 3 c₁ := by
    intro scr' hfl' hc
    subst hc
    exact recv_noop asRef cl inst EInst c g T idx scr' _ hinv hfl' hpre.stop hpre.lease hpre.next
      (fun h => .selectingDiscard _ _ _ _ hsp (fun h' => h ⟨hsp, h'⟩))
  -- the scratch arena after the option scans of a DHCPOFFER
  have scans : ∀ {s1 : U32} {c2 c3 c4 : Client B M O Q V W S} {ls : Option Duration}
      {acc : Bool}, Client.word asRef cl inst (reread c idx scr) m 54#u8 = ok (some s1, c2) →
      Client.duration_option asRef cl inst c2 m 51#u8 = ok (ls, c3) →
      Client.acceptable asRef cl inst c3 m s1 ls = ok (acc, c4) →
      (msgOf asRef m).serverId = some (ofU32 s1) ∧
        ∃ scr', c4 = reread c idx scr' ∧ Floor inst scr' := by
    intro s1 c2 c3 c4 ls acc hw hd ha
    obtain ⟨r, scr2, hw', ⟨hix2, hr⟩⟩ := word_spec asRef cl inst hlaw.2.1 hix 54#u8
    rw [hw', Result.ok.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    obtain ⟨r3, scr3, hd', ⟨hix3, -⟩⟩ := duration_option_spec asRef cl inst hlaw.2.1 hix2 51#u8
    rw [hd', Result.ok.injEq, Prod.mk.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    obtain ⟨scr4, rfl, hix4⟩ := acceptable_frame asRef cl inst hlaw.2.1 hix3 ha
    exact ⟨(serverId_wordOf _).trans hr.symm, scr4, rfl, hix4.scratch⟩
  cases h with
  | other _ => exact noop scr hfl rfl
  | notHost _ _ => exact noop scr hfl rfl
  | noServer _ _ hw =>
    obtain ⟨r, scr2, hw', ⟨hix2, -⟩⟩ := word_spec asRef cl inst hlaw.2.1 hix 54#u8
    rw [hw', Result.ok.injEq, Prod.mk.injEq] at hw
    exact noop scr2 hix2.scratch hw.2.symm
  | refused _ _ _ _ hw _ _ hd ha =>
    obtain ⟨-, scr', rfl, hfl'⟩ := scans hw hd ha
    exact noop scr' hfl' rfl
  | offered hk hh s1 _ hw _ _ hd _ ha hc =>
    obtain ⟨hsid, scr', rfl, hfl'⟩ := scans hw hd ha
    rw [DhcpEngineValues.host_address_spec, Result.ok.injEq] at hh
    obtain ⟨rc⟩ := collect_frame asRef cl inst hlaw.1 (c := reread c idx scr') hcount hc
    rw [rc.client_eq]
    have hsel : Dhcp.selectableOffer (msgOf asRef m) :=
      ⟨by rw [hmt, hk]; rfl, by rw [hsid]; rfl, by rw [hmy]; exact hh⟩
    exact recv_collect asRef cl inst EInst c g T m idx scr' (DhcpAddress.addr s1)
      rc.offer_count rc.offers rc.choose_at
      (DhcpBuild.offer m (DhcpAddress.addr s1)) hpre hfl' hp hcount
      (matches_of asRef inst c g m hpre.built hx (by rw [hk]; rfl) hid) hsel hx
      (hsid.trans (by rw [DhcpAddress.num_addr])) hmx
      hmy rc.count_val rfl rfl rc.offers_val fun t next =>
        (rc.window t next).elim (fun kept => (hinv.waits.window hp t kept).2) id

/-- The receive stage meets its contract. -/
theorem receive_ok : ReceiveOk (OUT := OUT) asRef cl inst EInst := by
  intro hlaw config vals entropy c c₁ g T m hinv hF hwithin hroom hquiet hbuilt hin
  obtain ⟨hroom6, hor, hselc⟩ := room_facts asRef cl inst hlaw.1 c hinv.queue hroom
  have htn := quiet_timer_none asRef cl inst EInst entropy c
    ⟨hinv.shape.started_le, hinv.now_le⟩ hor hquiet
  obtain ⟨hlease, hcand, hnext⟩ := none_facts c htn
  have hfl0 : Floor inst c.scratch := hinv.scratch_room
  obtain ⟨rb⟩ := built_facts asRef hbuilt
  have hmt := rb.msg_type
  have run := (DhcpEffect.input_effect asRef cl inst EInst c entropy m c₁).mp hin
  by_cases hstop : c.phase = .Stopped
  · rw [hstop]
    have hst2 : ∀ x y, (reread c x y).phase = .Stopped := fun _ _ => hstop
    cases run with
    | otherXid _ =>
      exact recv_stopped asRef cl inst EInst c g T c.index c.scratch hinv hfl0
    | unnamed _ _ hs _ hi _ hid =>
      obtain ⟨rp⟩ := input_prefix asRef cl inst EInst hlaw c g T m hinv hbuilt
      obtain ⟨rfl, rfl, -, rfl⟩ := prefix_eq asRef cl inst rp hs hi hid
      exact recv_stopped asRef cl inst EInst c g T rp.index rp.scratch hinv rp.floor
    | named _ _ hs _ hi _ hid after =>
      obtain ⟨rp⟩ := input_prefix asRef cl inst EInst hlaw c g T m hinv hbuilt
      obtain ⟨rfl, rfl, -, rfl⟩ := prefix_eq asRef cl inst rp hs hi hid
      cases after with
      | idle _ => exact recv_stopped asRef cl inst EInst c g T rp.index rp.scratch hinv rp.floor
      | selecting hp _ => rw [hst2] at hp; cases hp
      | answered hp _ => rw [hst2] at hp; rcases hp with hp | hp | hp | hp <;> cases hp
      | informed hp _ _ => rw [hst2] at hp; cases hp
      | informingOther hp _ => rw [hst2] at hp; cases hp
  · have hpre : Pre (OUT := OUT) asRef inst EInst config vals entropy c g T m := {
      inv := hinv, stop := hstop, lease := hlease, cand := hcand,
      next := hnext, room := hroom6, built := hbuilt }
    split
    next h => exact absurd h hstop
    next =>
      cases run with
      | otherXid hx =>
        exact recv_noop asRef cl inst EInst c g T c.index c.scratch _ hinv hfl0 hstop hlease
          hnext (fun _ => step_unmatched _ _ _ (unmatched_xid asRef inst c g m hbuilt hx))
      | unnamed _ _ hs _ hi _ hid =>
        obtain ⟨rp⟩ := input_prefix asRef cl inst EInst hlaw c g T m hinv hbuilt
        obtain ⟨rfl, rfl, hb, rfl⟩ := prefix_eq asRef cl inst rp hs hi hid
        refine recv_noop asRef cl inst EInst c g T rp.index rp.scratch _ hinv rp.floor hstop hlease hnext
          (fun _ => step_unmatched _ _ _ ?_)
        rintro ⟨-, -, h3⟩
        exact absurd (rp.matched_iff.mpr h3) (by rw [← hb]; simp)
      | named hx _ hs _ hi _ hid after =>
        obtain ⟨rp⟩ := input_prefix asRef cl inst EInst hlaw c g T m hinv hbuilt
        obtain ⟨rfl, rfl, hb, rfl⟩ := prefix_eq asRef cl inst rp hs hi hid
        have hidm := rp.matched_iff.mp hb.symm
        have hph : (reread c rp.index rp.scratch).phase = c.phase := rfl
        cases after with
        | idle hp =>
          rw [hph] at hp
          have hp' : c.phase = .Init ∨ c.phase = .InitReboot ∨ c.phase = .Bound ∨
              c.phase = .Informed := by
            rcases hp with hp | hp | hp | hp | hp
            · exact Or.inl hp
            · exact Or.inr (Or.inl hp)
            · exact Or.inr (Or.inr (Or.inl hp))
            · exact Or.inr (Or.inr (Or.inr hp))
            · exact absurd hp hstop
          exact recv_noop asRef cl inst EInst c g T rp.index rp.scratch _ hinv rp.floor hstop hlease hnext
            (fun _ => step_idle _ _ _ (by rcases hp' with hp | hp | hp | hp <;> simp [stateOf, hp, phaseOf]))
        | selecting hp sel =>
          rw [hph] at hp
          exact selecting_ok asRef cl inst EInst hlaw c _ g T m rp.index rp.scratch
            rp.payload_slice hpre rp.floor rp.indexed hp (hselc hp) hx hidm sel
        | answered hp ha =>
          rw [hph] at hp
          exact answer_ok asRef cl inst EInst hlaw c _ g T m rp.index rp.scratch
            rp.payload_slice hpre rp.floor rp.indexed
            (by rcases hp with hp | hp | hp | hp <;> simp [hp]) hx hidm ha
        | informed hp hk hia =>
          rw [hph] at hp
          obtain ⟨ria⟩ :=
            inform_ack_frame asRef cl inst hlaw.2.1 hia rp.indexed hinv.queue (by omega)
          rw [ria.client_eq]
          exact recv_inform asRef cl inst EInst c g T m rp.index ria.scratch ria.outputs
            ria.added hpre ria.indexed.scratch hp
            (matches_of asRef inst c g m hbuilt hx (by rw [hk]; rfl) hidm)
            (by rw [hmt, hk]; rfl) ria.queue_holds ria.added_len ria.not_send
        | informingOther hp hk =>
          rw [hph] at hp
          refine recv_noop asRef cl inst EInst c g T rp.index rp.scratch _ hinv rp.floor hstop hlease hnext
            (fun _ => .discard _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨by simp [stateOf, hp, phaseOf], fun ⟨_, h⟩ => ?_⟩))))))
          rw [hmt] at h
          cases hk' : m.reading.kind <;> rw [hk'] at h <;>
            first
            | exact absurd hk' hk
            | simp [typeOf] at h

end Recv

end DhcpClientRecv
