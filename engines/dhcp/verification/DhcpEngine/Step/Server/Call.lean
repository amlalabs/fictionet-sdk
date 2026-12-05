import DhcpEngine.Lemmas.Server.ShouldR
import DhcpEngine.Inv.Server.Frame
import DhcpEngine.Effect.Server.Budget.ReplyBytesMax

/-! # One call of the server, from the method contracts

`call_contract`: `CallContract` from the contracts of `DhcpEngineServerStep`.
`Server::receive` (`engines/dhcp/src/server.rs`) refuses a reply buffer
under 548 octets and a datagram `Request::read` does not accept (one the
spec does not read, or reads with 'op' against its type), with nothing the
spec sees changed; it reads the joined values of the options it acts on
into the joined-value arena, hands each client message type to its method
(whose refusals are `MsgRefusal`s), and is
silent, with the state unchanged, on the server message types (DHCPOFFER,
DHCPACK, DHCPNAK), which the spec's `ServerStep` answers with no reply and
the same leases. `tick` makes a `ServerTickStep` (`TickContract`) or, when
it reports no change, leaves the state as it was.

`meets_rfc_of_contracts`: the top theorem `MeetsRfc` from the same
contracts and `NewContract`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerInv DhcpServerRun DhcpServerStep

namespace DhcpServerCall

variable {M B O D J : Type}

/-- A server message type (DHCPOFFER, DHCPACK, DHCPNAK) in a request the
spec reads as `m` makes 'op' BOOTREPLY. -/
theorem op_of_reply_kind {r : server.request.Request} {m : Dhcp.Message} {j : List U8} (hreq : ReqOf r m j)
    (hk : (DhcpDecode.typeOf r.kind).fromClient = false) : m.op = .bootReply := by
  have hd := hreq.direction
  rw [hk] at hd
  cases hop : m.op with
  | bootRequest => rw [hop] at hd; simp at hd
  | bootReply => rfl

/-- On a message with 'op' BOOTREPLY the spec allows no reply and no change
(RFC 2131 section 4.3: a server receives only client messages). -/
theorem silent_step_ok (self : Dhcp.IPv4 → Prop) (cfg : Dhcp.ServerConfig) (now : Nat)
    (rx : Dhcp.IPv4) (db : Dhcp.ServerDb) (m : Dhcp.Message) (hop : m.op = .bootReply) :
    Dhcp.ServerStepOk self cfg now rx db m none db := by
  refine ⟨?_, fun x hx => by cases hx⟩
  unfold Dhcp.ServerStep
  simp only [hop, Option.map_none, true_and]
  exact ⟨rfl, rfl, rfl⟩

/-- What `receive` owes, from state `s`, on `payload` with reply buffer
`out`: the new state keeps the invariant and the clock; a refusal changes
nothing the spec sees and is for a `Refusal`; any other outcome is a step
`ServerStepOk` allows. -/
def RecvAnswers (inst : server.Memory M B O D J)
    (config : server.config.Config) (s : server.Server M B O D J) (payload : Slice U8)
    (iface : U32) (out : Slice U8) (o : server.Outcome) (s' : server.Server M B O D J)
    (out' : Slice U8) : Prop :=
  Inv inst config s' ∧ s'.now_ms = s.now_ms ∧
  (o = .Refused → dbOf inst s' = dbOf inst s ∧ Refusal inst config s payload out) ∧
  (o ≠ .Refused → Dhcp.ServerStepOk (selfOf config) (specCfg config) (nowOf s) (ip iface)
    (dbOf inst s) (msgOf (octs payload.val)) (replyOf (msgOf (octs payload.val)) o out')
    (dbOf inst s'))

/-- The state `receive` hands its methods: the joined-value arena
rewritten. -/
abbrev withJoined (s : server.Server M B O D J) (t : J) :
    server.Server M B O D J :=
  { s with arenas := { s.arenas with joined := t } }

/-- Rewriting the joined-value arena with one at least as long keeps the
invariant. -/
theorem inv_withJoined {inst : server.Memory M B O D J}
    {config : server.config.Config} {s : server.Server M B O D J} (t : J)
    (hinv : Inv inst config s)
    (hj : 196521 ≤ (viewOf inst.coreconvertAsRefSelf_JoinedSliceU8Inst t).length) :
    Inv inst config (withJoined s t) :=
  DhcpServerInvFrame.inv_frame inst hinv [.arenasJoined]
    (by intro p hp; cases p <;> first | exact absurd (by decide) hp | rfl)
    (by intro f hf; cases f <;> first | exact hj | exact absurd hf (by decide))

/-- A method's answer from the state `receive` handed it is `receive`'s; the
joined-value arena is no part of `Holds`. -/
theorem recv_of_answers {inst : server.Memory M B O D J}
    {config : server.config.Config} {s : server.Server M B O D J} {t : J} {payload : Slice U8}
    {iface : U32} {out : Slice U8} {o : server.Outcome} {s' : server.Server M B O D J}
    {out' : Slice U8}
    (h : Answers inst config (withJoined s t) (msgOf (octs payload.val)) iface o s' out' ∧
      Holds inst config (withJoined s t) (msgOf (octs payload.val)) iface o s' out') :
    RecvAnswers inst config s payload iface out o s' out' ∧
      Holds inst config s (msgOf (octs payload.val)) iface o s' out' := by
  obtain ⟨⟨hinv, hnow, hrefused, hstep⟩, hholds⟩ := h
  refine ⟨⟨hinv, hnow, fun ho => ?_, hstep⟩, hholds⟩
  obtain ⟨hdb, hwhy⟩ := hrefused ho
  exact ⟨hdb, Or.inr (Or.inr (Or.inr hwhy))⟩

/-- `receive`'s answer when it is silent on a message with 'op' BOOTREPLY. -/
theorem silent_recv {inst : server.Memory M B O D J}
    {config : server.config.Config} {s : server.Server M B O D J} (t : J) (payload : Slice U8)
    (iface : U32) (out : Slice U8) (hinv : Inv inst config (withJoined s t))
    (hop : (msgOf (octs payload.val)).op = .bootReply) :
    RecvAnswers inst config s payload iface out .Silent (withJoined s t) out ∧
      Holds inst config s (msgOf (octs payload.val)) iface .Silent (withJoined s t) out :=
  ⟨⟨hinv, rfl, fun h => server.Outcome.noConfusion h,
    fun _ => silent_step_ok _ _ _ _ _ _ hop⟩,
    DhcpServerShouldR.holds_none inst config s _ iface _ _ out rfl (fun _ h => h)⟩

/-- Every `receive` from an invariant state answers as `RecvAnswers` says,
and keeps `Holds` on the spec's reading of the payload. -/
theorem receive_answers {inst : server.Memory M B O D J}
    (hr : ReadContract) (hd : DiscoverContract inst) (hq : RequestContract inst)
    (hl : DeclineContract inst) (he : ReleaseContract inst) (hi : InformContract inst)
    (laws : Laws inst) {config : server.config.Config} {s : server.Server M B O D J}
    {payload : Slice U8} {iface : U32} {out : Slice U8} {o : server.Outcome}
    {s' : server.Server M B O D J} {out' : Slice U8} (hinv : Inv inst config s)
    (h : server.Server.receive inst s payload iface out = ok (o, s', out')) :
    RecvAnswers inst config s payload iface out o s' out' ∧
      Holds inst config s (msgOf (octs payload.val)) iface o s' out' := by
  have hnone : ∀ (o1 : server.Outcome) (s1 : server.Server M B O D J) (out1 : Slice U8),
      replyOf (msgOf (octs payload.val)) o1 out1 = none → offersOf inst s1 = offersOf inst s →
      Holds inst config s (msgOf (octs payload.val)) iface o1 s1 out1 :=
    fun o1 s1 out1 hr ho => DhcpServerShouldR.holds_none inst config s _ iface o1 s1 out1 hr
      (fun _ h => ho ▸ h)
  unfold server.Server.receive at h
  by_cases hlen : out.len < server.budget.REPLY_BYTES_MAX
  · simp only [hlen, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have hshort : out.val.length < 548 := by
      simp only [DhcpServerEffect.REPLY_BYTES_MAX_eq, Slice.len] at hlen
      scalar_tac
    exact ⟨⟨hinv, rfl, fun _ => ⟨rfl, Or.inl hshort⟩, fun h => absurd rfl h⟩,
      hnone _ _ _ rfl rfl⟩
  · simp only [hlen, ↓reduceIte] at h
    have hroom : 548 ≤ out.val.length := by
      simp only [DhcpServerEffect.REPLY_BYTES_MAX_eq, Slice.len] at hlen
      scalar_tac
    obtain ⟨sl, back, hsl, ⟨hmut, hback⟩⟩ := laws.joined s.arenas.joined
    have hsll : 196521 ≤ sl.val.length := by
      have := hinv.joined
      simp only [viewOf, hsl, Result.match.ok] at this
      exact this
    simp only [hmut, bind_ok, uncurry] at h
    obtain ⟨⟨v, a'⟩, hrd, h⟩ := DhcpEncode.bind_eq_ok h
    try simp only [uncurry] at h
    obtain ⟨hal, hv⟩ := hr payload sl v a' hsll hrd
    have hview : viewOf inst.coreconvertAsRefSelf_JoinedSliceU8Inst (back a') = a'.val := by
      simp only [viewOf, hback a' (by simp [Slice.length, hal]), Result.match.ok]
    have hinv1 : Inv inst config (withJoined s (back a')) :=
      inv_withJoined (back a') hinv (by rw [hview]; omega)
    cases v with
      | none =>
        simp only [Result.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        refine ⟨⟨hinv1, rfl, fun _ => ⟨rfl, ?_⟩, fun h => absurd rfl h⟩, hnone _ _ _ rfl rfl⟩
        rcases hv with hv | hv
        · exact Or.inr (Or.inl hv)
        · exact Or.inr (Or.inr (Or.inl hv))
      | some r =>
        obtain ⟨hreq, hkey, hreqs⟩ := hv
        have hj1 : joinedOf inst (withJoined s (back a')) = a'.val := hview
        have prem : Premises inst config (withJoined s (back a')) r (msgOf (octs payload.val))
            out :=
          { laws := laws, inv := hinv1, req := hj1 ▸ hreq, out_len := hroom,
            key_facts := hj1 ▸ hkey, reqs_facts := hj1 ▸ hreqs }
        simp only at h
        cases hk : r.kind with
        | Discover =>
          rw [hk] at h
          exact recv_of_answers (hd config _ r _ iface out o s' out' prem hk h)
        | Request =>
          rw [hk] at h
          exact recv_of_answers (hq config _ r _ iface out o s' out' prem hk h)
        | Decline =>
          rw [hk] at h
          obtain ⟨⟨o1, x1⟩, hc, h⟩ := DhcpEncode.bind_eq_ok h
          change ok (o1, x1, out) = ok (o, s', out') at h
          simp only [ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact recv_of_answers (hl config _ r _ iface out o1 x1 prem hk hc)
        | Release =>
          rw [hk] at h
          obtain ⟨⟨o1, x1⟩, hc, h⟩ := DhcpEncode.bind_eq_ok h
          change ok (o1, x1, out) = ok (o, s', out') at h
          simp only [ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact recv_of_answers (he config _ r _ iface out o1 x1 prem hk hc)
        | Inform =>
          rw [hk] at h
          obtain ⟨⟨o1, x1⟩, hc, h⟩ := DhcpEncode.bind_eq_ok h
          change ok (o1, withJoined s (back a'), x1) = ok (o, s', out') at h
          simp only [ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact recv_of_answers (hi config _ r _ iface out o1 x1 prem hk hc)
        | Offer =>
          rw [hk] at h
          simp only [ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact silent_recv _ payload iface out hinv1 (op_of_reply_kind hreq (by rw [hk]; rfl))
        | Ack =>
          rw [hk] at h
          simp only [ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact silent_recv _ payload iface out hinv1 (op_of_reply_kind hreq (by rw [hk]; rfl))
        | Nak =>
          rw [hk] at h
          simp only [ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact silent_recv _ payload iface out hinv1 (op_of_reply_kind hreq (by rw [hk]; rfl))

/-- A `receive` that answers as `RecvAnswers` says is `CallOk`. -/
theorem call_ok_of_answers (inst : server.Memory M B O D J)
    (config : server.config.Config) (s : server.Server M B O D J) (payload : Slice U8)
    (iface : U32) (out : Slice U8) (o : server.Outcome) (s' : server.Server M B O D J)
    (out' : Slice U8) (h : RecvAnswers inst config s payload iface out o s' out') :
    CallOk inst config s (.recv payload iface out) (.received o out') s' := by
  obtain ⟨hinv, hnow, hrefused, hstep⟩ := h
  have hn : nowOf s' = nowOf s := by simp only [nowOf, hnow]
  refine ⟨hinv, le_of_eq hn.symm, ?_, ?_⟩
  · intro p f ob ob' hc ha
    simp only [Call.recv.injEq, Returned.received.injEq] at hc ha
    obtain ⟨rfl, rfl, rfl⟩ := hc
    obtain ⟨rfl, -⟩ := ha
    exact (hrefused rfl).2
  cases o with
  | Refused => exact ⟨(hrefused rfl).1, hn⟩
  | Silent =>
    exact ⟨hstep (by simp), rfl, rfl, hn.symm⟩
  | Reply n d =>
    exact ⟨hstep (by simp), rfl, rfl, hn.symm⟩
  | Commit a n d =>
    exact ⟨hstep (by simp), rfl, rfl, hn.symm⟩
  | Declined a =>
    exact ⟨hstep (by simp), rfl, rfl, hn.symm⟩
  | Released a =>
    exact ⟨hstep (by simp), rfl, rfl, hn.symm⟩

/-- Every call from an invariant state is `CallOk`, from the method
contracts and `tick`'s. -/
theorem call_contract {inst : server.Memory M B O D J}
    (hr : ReadContract) (hd : DiscoverContract inst) (hq : RequestContract inst)
    (hl : DeclineContract inst) (he : ReleaseContract inst) (hi : InformContract inst)
    (ht : TickContract inst)
    (htf : ∀ s ms s', server.Server.tick inst s ms = ok (false, s') → s' = s) :
    CallContract inst := by
  intro laws config s c a s' hinv hcall
  cases c with
  | tick ms =>
    cases a with
    | received o out => exact hcall.elim
    | ticked done =>
      cases done with
      | false =>
        have hs : s' = s := htf s ms s' hcall
        subst hs
        exact ⟨hinv, le_refl _, (fun _ _ _ _ h _ => by cases h), ⟨rfl, rfl⟩⟩
      | true =>
        obtain ⟨hinv', hnow, htick, -⟩ := ht config s ms s' laws hinv hcall
        exact ⟨hinv', hnow, (fun _ _ _ _ h _ => by cases h), ⟨htick, rfl, rfl, rfl⟩⟩
  | recv payload iface out =>
    cases a with
    | ticked done => exact hcall.elim
    | received o out' =>
      exact call_ok_of_answers inst config s payload iface out o s' out'
        (receive_answers hr hd hq hl he hi laws hinv hcall).1

/-- The top theorem from the call contracts and the constructor's. -/
theorem meets_rfc_of_contracts {inst : server.Memory M B O D J}
    (hr : ReadContract) (hd : DiscoverContract inst) (hq : RequestContract inst)
    (hl : DeclineContract inst) (he : ReleaseContract inst) (hi : InformContract inst)
    (ht : TickContract inst)
    (htf : ∀ s ms s', server.Server.tick inst s ms = ok (false, s') → s' = s)
    (hnew : NewContract inst) : MeetsRfc inst :=
  meets_rfc_of inst (call_contract hr hd hq hl he hi ht htf) hnew

end DhcpServerCall
