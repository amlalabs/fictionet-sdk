import DhcpEngine.Step.Client.Stage.Recv.Noop
import DhcpEngine.Step.Client.Stage.Recv.Step
import DhcpEngine.Step.Client.Stage.Recv.Back
import DhcpEngine.Step.Client.Stage.Recv.Restart
import DhcpEngine.Step.Client.Stage.Recv.Accept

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

/-- Result of the common prefix of `Client.input`: payload slice, option index,
scratch arena with preserved room, and client identity match. -/
structure InputPrefix (c : Client B M V D W S OFFERS OUT) (g : Ghost) (m : Received B) where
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
    (c : Client B M V D W S OFFERS OUT) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT))) (m : Received B)
    (hinv : Inv asRef inst EInst config vals entropy c g T) (hb : Built asRef m) :
    Nonempty (InputPrefix asRef cl inst c g m) := by
  obtain ⟨rb⟩ := built_facts asRef hb
  have hsl := rb.as_ref
  have hdec := rb.decode
  set sl := rb.payload_slice
  obtain ⟨-, -, -, ⟨h240, hmax⟩⟩ := DhcpRfc.accepted sl m.reading hdec
  obtain ⟨idx, hbuild, -⟩ := DhcpIndex.build_spec c.index sl m.reading.overload h240 hmax
  have hscr : ∀ sc, inst.coreconvertAsRefSelf_ScratchSliceU8Inst.as_ref
      ({ c with index := idx } : Client B M V D W S OFFERS OUT).arenas.scratch = ok sc →
      sl.val.length ≤ sc.val.length := by
    intro sc hsc
    have h1 := hinv.scratch_room sc hsc
    have : sl.val.length ≤ 65507 := by
      have := hmax; scalar_tac
    omega
  obtain ⟨rd, b, scr, ⟨hrd, hid, hkeep, hbid⟩⟩ :=
    DhcpEngineClient.identified_spec asRef cl inst { c with index := idx } m sl hsl hdec c.index
      hbuild hlaw.1 hscr vals hinv.values
  have hfl : Floor inst scr := by
    intro sc1 h1
    obtain ⟨sc0, -, h0, ⟨-, -⟩⟩ := hlaw.1 c.arenas.scratch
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
  obtain ⟨rb⟩ := built_facts asRef hb
  exact ⟨rb.server_op hsrv, by rw [rb.xid, hx]; rfl, hid⟩

/-- A message of another transaction does not match. -/
theorem unmatched_xid (c : Client B M V D W S OFFERS OUT) (g : Ghost) (m : Received B)
    (hb : Built asRef m) (hx : m.reading.header.xid ≠ c.xid) :
    ¬ (stateOf asRef inst c g).matches (msgOf asRef m) := by
  obtain ⟨rb⟩ := built_facts asRef hb
  rintro ⟨-, h, -⟩
  rw [rb.xid] at h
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

/-- `Client.accept_ack` on a DHCPACK that answers the outstanding request
with a lease: an ended lease sends the client back to INIT; a live one is
held for its check (REQUESTING, REBOOTING) or renews the lease (RENEWING,
REBINDING). -/
theorem accept_ok (hlaw : Lawful inst) {config : ClientConfig} {vals : Slice U8} {entropy : E}
    (c c₁ : Client B M V D W S OFFERS OUT) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT))) (m : Received B)
    (idx : dhcp.Index) (scr : S) (sl : Slice U8) (f : Facts) (t : Times)
    (hpre : Pre asRef inst EInst config vals entropy c g T m)
    (hfl : Floor inst scr) (hix : Indexed asRef inst (reread c idx scr) m sl)
    (hp : c.phase = .Requesting ∨ c.phase = .Rebooting ∨ c.phase = .Renewing ∨
      c.phase = .Rebinding)
    (hcn : c.candidate = none)
    (hm : (stateOf asRef inst c g).matches (msgOf asRef m))
    (hack : (msgOf asRef m).msgType = some .ack)
    (hfacts : DhcpEngineValues.FactsMatch f (msgOf asRef m))
    (hfrom : Dhcp.LeaseFrom c.request_at.val (msgOf asRef m)
      (DhcpEngineValues.leaseOf m.reading.header.yiaddr t))
    (hreq : (stateOf asRef inst c g).requested = some (ofU32 m.reading.header.yiaddr))
    (h : Client.accept_ack asRef cl inst EInst (reread c idx scr) entropy m f t = ok c₁) :
    StageConcl asRef inst EInst config vals entropy g T
        ⟨c, some (.recv (msgOf asRef m) false c.now.val), c₁⟩ ∧
      Grow c c₁ ∧ Settles asRef cl inst EInst entropy 3 c₁ := by
  have hinv := hpre.inv
  have hroom1 : (itemsOf c.outputs).length < OUT.val := by have := hpre.room; omega
  have hlo : (stateOf asRef inst c g).LeaseOf (msgOf asRef m)
      (DhcpEngineValues.leaseOf m.reading.header.yiaddr t) := ⟨hfrom, hreq⟩
  unfold Client.accept_ack at h
  rw [DhcpEngineClient.reached_iff_ltT, bind_ok] at h
  cases hlive : Dhcp.ltT (some c.now.val) (t.expires.map (·.val)) with
  | false =>
    simp only [hlive, Bool.not_false, ↓reduceIte] at h
    have hx : Dhcp.ltT (some c.now.val)
        (DhcpEngineValues.leaseOf m.reading.header.yiaddr t).expiry = false := hlive
    cases hl : c.lease with
    | none =>
      simp only [hl, bind_ok, uncurry] at h
      obtain ⟨tt, e, a, ⟨rfl, he⟩⟩ := restart_frame asRef cl inst EInst h
      exact recv_expired asRef cl inst EInst c g T m _ tt e a [] _ hpre
        (by rcases hp with h | h | h | h <;> simp [h]) hcn hm hack hlo hx rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl rfl he hfl (by simpa using hinv.queue) (by simp) (by simp)
    | some l0 =>
      simp only [hl, bind_ok, uncurry] at h
      obtain ⟨q, hq, h⟩ := expire_frame asRef cl inst EInst h hinv.queue hroom1
      obtain ⟨tt, e, a, ⟨rfl, he⟩⟩ := restart_frame asRef cl inst EInst h
      exact recv_expired asRef cl inst EInst c g T m _ tt e a _ _ hpre
        (by rcases hp with h | h | h | h <;> simp [h]) hcn hm hack hlo hx rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl rfl he hfl hq (by simp) (by simp [NotSend])
  | true =>
    simp only [hlive, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    have hok : Dhcp.LeaseTimesOk (t.t1.map UScalar.val) (t.t2.map UScalar.val)
        (t.expires.map UScalar.val) :=
      timesOk_of_live hfrom (hinv.shape.request_le.trans (le_refl _)) hlive
    obtain ⟨fz, hfz, h⟩ := bind_eq_ok _ _ _ h
    have hff := fuzz_frame asRef cl inst EInst hok hfz
    have hsrv := hff.server
    have hfexp := hff.expires
    have hfok := hff.times_ok
    have hfrom' := fuzz_from asRef cl inst EInst hfacts hfrom hok hfz
    obtain ⟨⟨conf, c3⟩, hcf, h⟩ := bind_eq_ok _ _ _ h
    rw [uncurry_apply_pair] at h
    obtain ⟨haddr, scr3, rfl, hix3⟩ := configure_frame asRef cl inst hlaw.1 hcf hix
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok _ _ _ h
    have hi1v := add_val hi1
    obtain ⟨c4, hvn, h⟩ := bind_eq_ok _ _ _ h
    obtain ⟨rv⟩ := vendor_notices_frame asRef cl inst hlaw.1 hvn
      (Indexed.congr asRef inst hix3 rfl rfl) hinv.queue hroom1
    have hc4 := rv.client_eq
    have hq1 := rv.queue_holds
    have hns1 := rv.added_len
    have hnot1 := rv.not_send
    have hix4 := rv.indexed
    set scr4 := rv.scratch
    set q1 := rv.outputs
    set ns1 := rv.added
    rw [hc4] at h
    obtain ⟨aw, haw, h⟩ := bind_eq_ok _ _ _ h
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
    have hhost : Dhcp.hostAddress (ofU32 fz.server) = true := by
      obtain ⟨-, -, -, hrest⟩ := hfrom
      obtain ⟨-, -, hsrv_host⟩ := hrest
      simpa [DhcpEngineValues.leaseOf, hsrv] using hsrv_host
    have he : i1.val = c.entropy_index.val + 1 := by rw [hi1v]; rfl
    have hfl4 : Floor inst scr4 := hix4.scratch
    have hnot2 : ∀ o ∈ ns1 ++ [Output.CheckAddress conf.address], NotSend o := by
      intro o ho
      simp only [List.mem_append, List.mem_singleton] at ho
      rcases ho with ho | ho
      · exact hnot1 o ho
      · subst ho; trivial
    unfold Client.awaits_check at haw
    have hph : (({ withScratch { withScratch (reread c idx scr) scr3 with entropy_index := i1 } scr4 with outputs := q1 } : Client B M V D W S OFFERS OUT)).phase = c.phase := rfl
    rw [hph] at haw
    rcases hp with hp | hp | hp | hp <;> rw [hp] at haw <;> simp only [Result.ok.injEq] at haw <;>
      subst haw <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
    · obtain ⟨q2, rfl, hq2⟩ := hold_candidate_frame asRef cl inst h hq1 (by have := hpre.room; simp only [List.length_append]; omega)
      rw [List.append_assoc] at hq2
      refine recv_check asRef cl inst EInst c g T m idx scr4 i1 _ q2 _ hpre hfl4 (Or.inl hp) hcn
        hm hack (by exact (hlf _ rfl rfl rfl rfl rfl rfl).1)
        (by exact (hlf _ rfl rfl rfl rfl rfl rfl).2.1) (by exact (hlf _ rfl rfl rfl rfl rfl rfl).2.2)
        hhost he hq2 (by simp; omega) hnot2
    · obtain ⟨q2, rfl, hq2⟩ := hold_candidate_frame asRef cl inst h hq1 (by have := hpre.room; simp only [List.length_append]; omega)
      rw [List.append_assoc] at hq2
      refine recv_check asRef cl inst EInst c g T m idx scr4 i1 _ q2 _ hpre hfl4 (Or.inr hp) hcn
        hm hack (by exact (hlf _ rfl rfl rfl rfl rfl rfl).1)
        (by exact (hlf _ rfl rfl rfl rfl rfl rfl).2.1) (by exact (hlf _ rfl rfl rfl rfl rfl rfl).2.2)
        hhost he hq2 (by simp; omega) hnot2
    · obtain ⟨q2, n, rfl, hq2⟩ := bind_ack_frame asRef cl inst h hq1 (by have := hpre.room; simp only [List.length_append]; omega)
      rw [List.append_assoc] at hq2
      refine recv_reacquire asRef cl inst EInst c g T m idx scr4 i1 _ q2 _ hpre hfl4 (Or.inl hp) hcn
        hm hack (by exact (hlf _ rfl rfl rfl rfl rfl rfl).1)
        (by exact (hlf _ rfl rfl rfl rfl rfl rfl).2.1) (by exact (hlf _ rfl rfl rfl rfl rfl rfl).2.2)
        hhost he hq2 (by simp; omega)
        (by intro o ho; simp only [List.mem_append, List.mem_singleton] at ho
            rcases ho with ho | ho
            · exact hnot1 o ho
            · subst ho; trivial)
    · obtain ⟨q2, n, rfl, hq2⟩ := bind_ack_frame asRef cl inst h hq1 (by have := hpre.room; simp only [List.length_append]; omega)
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
    (c c₁ : Client B M V D W S OFFERS OUT) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT))) (m : Received B)
    (idx : dhcp.Index) (scr : S) (sl : Slice U8)
    (hpre : Pre asRef inst EInst config vals entropy c g T m)
    (hfl : Floor inst scr) (hix : Indexed asRef inst (reread c idx scr) m sl)
    (hp : c.phase = .Requesting ∨ c.phase = .Rebooting ∨ c.phase = .Renewing ∨
      c.phase = .Rebinding)
    (hx : m.reading.header.xid = c.xid)
    (hid : match (msgOf asRef m).opts 61 with
        | some id => (stateOf asRef inst c g).clientId = some id
        | none => (msgOf asRef m).htype = (stateOf asRef inst c g).htype ∧
            (msgOf asRef m).hwAddr = (stateOf asRef inst c g).hw)
    (h : Client.answer asRef cl inst EInst (reread c idx scr) entropy m = ok c₁) :
    StageConcl asRef inst EInst config vals entropy g T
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
      StageConcl asRef inst EInst config vals entropy g T
          ⟨c, some (.recv (msgOf asRef m) false c.now.val), c₁⟩ ∧
        Grow c c₁ ∧ Settles asRef cl inst EInst entropy 3 c₁ := by
    intro scr' hfl' hstep hc
    subst hc
    exact recv_noop asRef cl inst EInst c g T idx scr' _ hinv hfl' hpre.stop hpre.lease hpre.next
      hstep
  have other : m.reading.kind ≠ .Ack → m.reading.kind ≠ .Nak →
      Dhcp.ClientStep (stateOf asRef inst c g) (.recv (msgOf asRef m) false c.now.val)
        (stateOf asRef inst c g) [] := by
    intro ha hn
    refine step_waiting_other _ _ _ hph4 ⟨fun h' => ha ?_, fun h' => hn ?_⟩ <;>
      rw [hmt] at h' <;> cases hk : m.reading.kind <;> rw [hk] at h' <;> simp [typeOf] at h'
  have hm : ∀ k, m.reading.kind = k → fromServer k = true →
      (stateOf asRef inst c g).matches (msgOf asRef m) := fun k hk hs =>
    matches_of asRef inst c g m hpre.built hx (by rw [hk]; exact hs) hid
  unfold Client.answer at h
  cases hk : m.reading.kind with
  | Discover | Offer | Request | Decline | Release | Inform =>
    simp only [hk, Result.ok.injEq] at h
    exact noop scr hfl (other (by rw [hk]; simp) (by rw [hk]; simp)) h.symm
  | Nak =>
    simp only [hk] at h
    have hroom1 : (itemsOf c.outputs).length < OUT.val := by have := hpre.room; omega
    obtain ⟨q, ns, hq, ⟨hns, hnot, h⟩⟩ := nak_frame asRef cl inst EInst h hinv.queue hroom1
    obtain ⟨tt, e, a, ⟨rfl, he⟩⟩ := restart_frame asRef cl inst EInst h
    exact recv_nak asRef cl inst EInst c g T m _ tt e a ns hpre hp (hm _ hk rfl)
      (by rw [hmt, hk]; rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl he hfl hq (by omega) hnot
  | Ack =>
    simp only [hk] at h
    have hack : (msgOf asRef m).msgType = some .ack := by rw [hmt, hk]; rfl
    have hmm := hm _ hk rfl
    cases hc : c.candidate with
    | some l =>
      have hc' : (reread c idx scr).candidate = some l := hc
      simp only [hc, bind_ok, uncurry, ↓reduceIte, Result.ok.injEq] at h
      refine noop scr hfl ?_ ?_
      · have hpr := (hinv.shape.candidate_phase (by rw [hc]; rfl)).1
        exact .checkDiscard _ _ _ _ (by rcases hpr with h | h <;> simp [stateOf, h, phaseOf])
          (by simp [stateOf, hc]) hmm hack
      · rw [← h, ← hc]
    | none =>
      have hc' : (reread c idx scr).candidate = none := hc
      simp only [hc, bind_ok, uncurry, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨⟨f, c2⟩, hf, h⟩ := bind_eq_ok _ _ _ h
      rw [uncurry_apply_pair] at h
      obtain ⟨f', scr2, hf', ⟨hix2, hfm⟩⟩ := facts_spec asRef cl inst hlaw.1 hix
      have hfe : (reread c idx scr) = { reread c idx scr with candidate := none } := by
        rw [← hc']
      rw [← hfe, hf', Result.ok.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl⟩ := hf
      obtain ⟨b, hb, h⟩ := bind_eq_ok _ _ _ h
      have hbiff := ack_for_iff asRef cl inst c _ g _ b hinv.shape hp rfl rfl rfl rfl hb
      have hfl2 : Floor inst scr2 := hix2.scratch
      have hunus : ¬ (∃ l, (stateOf asRef inst c g).LeaseOf (msgOf asRef m) l) →
          Dhcp.ClientStep (stateOf asRef inst c g) (.recv (msgOf asRef m) false c.now.val)
            (stateOf asRef inst c g) [] := fun hn =>
        .unusableAck _ _ _ _ hph4 hmm hack hn
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h
        refine noop scr2 hfl2 (hunus ?_) h.symm
        rintro ⟨l, hlf, hreq⟩
        have : l.addr = ofU32 m.reading.header.yiaddr := by rw [hlf.1, hmy]
        rw [this] at hreq
        exact absurd (hbiff.mpr hreq) (by simp)
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨r, hr, h⟩ := bind_eq_ok _ _ _ h
        have hreq62 : (withScratch (reread c idx scr) scr2).request_at.val ≤ 2 ^ 62 := by
          have h1 := hinv.shape.request_le
          have h2 := hinv.now_le
          show c.request_at.val ≤ _
          omega
        obtain ⟨r', hr', hspec⟩ := DhcpEngineValues.times_spec asRef cl inst
          (withScratch (reread c idx scr) scr2) m.reading.header.yiaddr f' (msgOf asRef m) hreq62
          hmy.symm hfm
        rw [hr', Result.ok.injEq] at hr
        subst hr
        cases r' with
        | none =>
          simp only [Result.ok.injEq] at h
          refine noop scr2 hfl2 (hunus ?_) h.symm
          rintro ⟨l, hlf, -⟩
          exact DhcpEngineValues.times_none_no_lease asRef cl inst
            (withScratch (reread c idx scr) scr2) m.reading.header.yiaddr f' (msgOf asRef m) hreq62
            hmy.symm hfm hr' ⟨l, hlf⟩
        | some t =>
          exact accept_ok asRef cl inst EInst hlaw c c₁ g T m idx scr2 sl f' t hpre hfl2 hix2 hp hc
            hmm hack hfm hspec.1 (hbiff.mp rfl) h

/-- SELECTING on a message of the outstanding DHCPDISCOVER that names this
client: a selectable DHCPOFFER is kept, any other message discarded. -/
theorem selecting_ok (hlaw : Lawful inst) {config : ClientConfig} {vals : Slice U8} {entropy : E}
    (c c₁ : Client B M V D W S OFFERS OUT) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT))) (m : Received B)
    (idx : dhcp.Index) (scr : S) (sl : Slice U8)
    (hpre : Pre asRef inst EInst config vals entropy c g T m)
    (hfl : Floor inst scr) (hix : Indexed asRef inst (reread c idx scr) m sl)
    (hp : c.phase = .Selecting) (hcount : c.offer_count.val < OFFERS.val)
    (hx : m.reading.header.xid = c.xid)
    (hid : match (msgOf asRef m).opts 61 with
        | some id => (stateOf asRef inst c g).clientId = some id
        | none => (msgOf asRef m).htype = (stateOf asRef inst c g).htype ∧
            (msgOf asRef m).hwAddr = (stateOf asRef inst c g).hw)
    (h : (match m.reading.kind with
        | .Discover => ok (reread c idx scr)
        | .Offer => do
          let b1 ← host_address m.reading.header.yiaddr
          if b1 then do
            let (o, self2) ← Client.word asRef cl inst (reread c idx scr) m 54#u8
            match o with
            | none => ok self2
            | some s1 => do
              let (lease, self3) ← Client.duration_option asRef cl inst self2 m 51#u8
              let (acceptable, self4) ← Client.acceptable asRef cl inst self3 m s1 lease
              Client.collect asRef cl inst self4 m s1 acceptable
          else ok (reread c idx scr)
        | .Request => ok (reread c idx scr)
        | .Decline => ok (reread c idx scr)
        | .Ack => ok (reread c idx scr)
        | .Nak => ok (reread c idx scr)
        | .Release => ok (reread c idx scr)
        | .Inform => ok (reread c idx scr)) = ok c₁) :
    StageConcl asRef inst EInst config vals entropy g T
        ⟨c, some (.recv (msgOf asRef m) false c.now.val), c₁⟩ ∧
      Grow c c₁ ∧ Settles asRef cl inst EInst entropy 3 c₁ := by
  have hinv := hpre.inv
  obtain ⟨rb⟩ := built_facts asRef hpre.built
  have hmt := rb.msg_type
  have hmx := rb.xid
  have hmy := rb.yiaddr
  have hsp : (stateOf asRef inst c g).phase = .selecting := by simp [stateOf, hp, phaseOf]
  have noop : ∀ scr', Floor inst scr' → ¬ Dhcp.selectableOffer (msgOf asRef m) →
      c₁ = reread c idx scr' →
      StageConcl asRef inst EInst config vals entropy g T
          ⟨c, some (.recv (msgOf asRef m) false c.now.val), c₁⟩ ∧
        Grow c c₁ ∧ Settles asRef cl inst EInst entropy 3 c₁ := by
    intro scr' hfl' hns hc
    subst hc
    exact recv_noop asRef cl inst EInst c g T idx scr' _ hinv hfl' hpre.stop hpre.lease hpre.next
      (.selectingDiscard _ _ _ _ hsp (fun ⟨_, h⟩ => hns h))
  have notOffer : m.reading.kind ≠ .Offer → ¬ Dhcp.selectableOffer (msgOf asRef m) := by
    rintro hk ⟨h1, -, -⟩
    rw [hmt] at h1
    cases hk' : m.reading.kind <;> rw [hk'] at h1 hk <;> simp [typeOf] at h1 hk
  cases hk : m.reading.kind with
  | Discover | Request | Decline | Ack | Nak | Release | Inform =>
    simp only [hk, Result.ok.injEq] at h
    exact noop scr hfl (notOffer (by rw [hk]; simp)) h.symm
  | Offer =>
    simp only [hk] at h
    rw [DhcpEngineValues.host_address_spec, bind_ok] at h
    cases hh : Dhcp.hostAddress (UInt32.ofNat m.reading.header.yiaddr.val) with
    | false =>
      simp only [hh, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h
      refine noop scr hfl ?_ h.symm
      rintro ⟨-, -, h3⟩
      rw [hmy] at h3
      rw [hh] at h3
      cases h3
    | true =>
      simp only [hh, ↓reduceIte] at h
      obtain ⟨⟨o, c2⟩, hw, h⟩ := bind_eq_ok _ _ _ h
      obtain ⟨r, scr2, hw', ⟨hix2, hr⟩⟩ := word_spec asRef cl inst hlaw.1 hix 54#u8
      rw [hw', Result.ok.injEq, Prod.mk.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      rw [uncurry_apply_pair] at h
      have hsid : (msgOf asRef m).serverId = r.map ofU32 := by
        rw [hr, serverId_wordOf]; rfl
      cases r with
      | none =>
        simp only [Result.ok.injEq] at h
        refine noop scr2 hix2.scratch ?_ h.symm
        rintro ⟨-, h2, -⟩
        rw [hsid] at h2
        cases h2
      | some s1 =>
        simp only at h
        obtain ⟨⟨ls, c3⟩, hd, h⟩ := bind_eq_ok _ _ _ h
        obtain ⟨r3, scr3, hd', ⟨hix3, -⟩⟩ := duration_option_spec asRef cl inst hlaw.1 hix2 51#u8
        rw [hd', Result.ok.injEq, Prod.mk.injEq] at hd
        obtain ⟨rfl, rfl⟩ := hd
        rw [uncurry_apply_pair] at h
        obtain ⟨⟨acc, c4⟩, ha, h⟩ := bind_eq_ok _ _ _ h
        rw [uncurry_apply_pair] at h
        obtain ⟨scr4, rfl, hix4⟩ := acceptable_frame asRef cl inst hlaw.1 hix3 ha
        obtain ⟨rc⟩ := collect_frame asRef cl inst (c := reread c idx scr4) hcount h
        rw [rc.client_eq]
        have hsel : Dhcp.selectableOffer (msgOf asRef m) :=
          ⟨by rw [hmt, hk]; rfl, by rw [hsid]; rfl, by rw [hmy]; exact hh⟩
        exact recv_collect asRef cl inst EInst c g T m idx scr4 s1 rc.offer_count rc.offers
          rc.choose_at rc.offer hpre hix4.scratch hp hcount
          (matches_of asRef inst c g m hpre.built hx (by rw [hk]; rfl) hid) hsel hx hsid hmx
          hmy rc.count_val rc.offer_message rc.offer_server rc.offers_val

/-- The receive stage meets its contract. -/
theorem receive_ok : ReceiveOk (OFFERS := OFFERS) (OUT := OUT) asRef cl inst EInst := by
  intro hlaw config vals entropy c c₁ g T m hinv hF hwithin hroom hquiet hbuilt hin
  obtain ⟨hroom6, hor, hselc⟩ := room_facts asRef cl inst c hinv.queue hroom
  have htn := quiet_timer_none asRef cl inst EInst entropy c
    ⟨hinv.shape.started_le, hinv.now_le⟩ hor hquiet
  obtain ⟨hlease, hcand, hnext⟩ := none_facts c htn
  have hfl0 : Floor inst c.arenas.scratch := hinv.scratch_room
  obtain ⟨rb⟩ := built_facts asRef hbuilt
  have hmt := rb.msg_type
  unfold Client.input at hin
  by_cases hstop : c.phase = .Stopped
  · rw [hstop]
    by_cases hx : m.reading.header.xid = c.xid
    · obtain ⟨rp⟩ := input_prefix asRef cl inst EInst hlaw c g T m hinv hbuilt
      simp only [hx, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, rp.as_ref, rp.build,
        rp.identified, bind_ok, uncurry] at hin
      cases hb : rp.matched <;>
        simp only [hb, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, hstop] at hin <;>
        subst hin <;> exact recv_stopped asRef cl inst EInst c g T rp.index rp.scratch hinv rp.floor
    · simp only [hx, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, Result.ok.injEq] at hin
      subst hin
      exact recv_stopped asRef cl inst EInst c g T c.index c.arenas.scratch hinv hfl0
  · have hpre : Pre asRef inst EInst config vals entropy c g T m := {
      inv := hinv, stop := hstop, lease := hlease, cand := hcand,
      next := hnext, room := hroom6, built := hbuilt }
    split
    next h => exact absurd h hstop
    next =>
      by_cases hx : m.reading.header.xid = c.xid
      · obtain ⟨rp⟩ := input_prefix asRef cl inst EInst hlaw c g T m hinv hbuilt
        simp only [hx, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, rp.as_ref, rp.build,
          rp.identified, bind_ok, uncurry] at hin
        cases hb : rp.matched with
        | false =>
          simp only [hb, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hin
          subst hin
          refine recv_noop asRef cl inst EInst c g T rp.index rp.scratch _ hinv rp.floor hstop hlease hnext
            (step_unmatched _ _ _ ?_)
          rintro ⟨-, -, h3⟩
          exact absurd (rp.matched_iff.mpr h3) (by simp [hb])
        | true =>
          have hidm := rp.matched_iff.mp hb
          simp only [hb, ↓reduceIte] at hin
          cases hp : c.phase with
          | Stopped => exact absurd hp hstop
          | Init | InitReboot | Bound | Informed =>
            simp only [hp, Result.ok.injEq] at hin
            subst hin
            exact recv_noop asRef cl inst EInst c g T rp.index rp.scratch _ hinv rp.floor hstop hlease hnext
              (step_idle _ _ _ (by simp [stateOf, hp, phaseOf]))
          | Selecting =>
            simp only [hp] at hin
            exact selecting_ok asRef cl inst EInst hlaw c c₁ g T m rp.index rp.scratch
              rp.payload_slice hpre rp.floor rp.indexed hp (hselc hp) hx hidm hin
          | Requesting | Rebooting | Renewing | Rebinding =>
            simp only [hp] at hin
            exact answer_ok asRef cl inst EInst hlaw c c₁ g T m rp.index rp.scratch
              rp.payload_slice hpre rp.floor rp.indexed (by simp [hp]) hx hidm hin
          | Informing =>
            simp only [hp] at hin
            cases hk : m.reading.kind with
            | Ack =>
              simp only [hk] at hin
              obtain ⟨ria⟩ :=
                inform_ack_frame asRef cl inst hlaw.1 hin rp.indexed hinv.queue (by omega)
              rw [ria.client_eq]
              exact recv_inform asRef cl inst EInst c g T m rp.index ria.scratch ria.outputs
                ria.added hpre ria.indexed.scratch hp
                (matches_of asRef inst c g m hbuilt hx (by rw [hk]; rfl) hidm)
                (by rw [hmt, hk]; rfl) ria.queue_holds ria.added_len ria.not_send
            | Discover | Offer | Request | Decline | Nak | Release | Inform =>
              simp only [hk, Result.ok.injEq] at hin
              subst hin
              refine recv_noop asRef cl inst EInst c g T rp.index rp.scratch _ hinv rp.floor hstop hlease hnext
                (.discard _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  ⟨by simp [stateOf, hp, phaseOf], fun ⟨_, h⟩ => ?_⟩))))))
              rw [hmt, hk] at h
              simp [typeOf] at h
      · simp only [hx, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, Result.ok.injEq] at hin
        subst hin
        exact recv_noop asRef cl inst EInst c g T c.index c.arenas.scratch _ hinv hfl0 hstop hlease
          hnext (step_unmatched _ _ _ (unmatched_xid asRef inst c g m hbuilt hx))

end Recv

end DhcpClientRecv
