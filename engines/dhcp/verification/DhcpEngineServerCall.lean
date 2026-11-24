import DhcpEngineServerStep

/-! # One call of the server, from the method contracts

`call_contract`: `CallContract` from the contracts of `DhcpEngineServerStep`.
`Server::receive` (`engines/dhcp/src/server.rs`) refuses a reply buffer
under 548 octets and a datagram `Request::read` does not accept, with the
state unchanged; it hands each client message type to its method, and is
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

/-- A server message type (DHCPOFFER, DHCPACK, DHCPNAK) in a request the
spec reads as `m` makes 'op' BOOTREPLY. -/
theorem op_of_reply_kind {r : server.request.Request} {m : Dhcp.Message} (hreq : ReqOf r m)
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

/-- `receive`'s answer when it hands back the state it took, refusing. -/
theorem refused_answers {M B O D : Type} (inst : server.Memory M B O D)
    (config : server.config.Config) (s : server.Server M B O D) (m : Dhcp.Message) (iface : U32)
    (out : Slice U8) (hinv : Inv inst config s) :
    Answers inst config s m iface .Refused s out :=
  ⟨hinv, rfl, fun _ => rfl, fun h => absurd rfl h⟩

/-- `receive`'s answer when it is silent on a message with 'op' BOOTREPLY. -/
theorem silent_answers {M B O D : Type} (inst : server.Memory M B O D)
    (config : server.config.Config) (s : server.Server M B O D) (m : Dhcp.Message) (iface : U32)
    (out : Slice U8) (hinv : Inv inst config s) (hop : m.op = .bootReply) :
    Answers inst config s m iface .Silent s out :=
  ⟨hinv, rfl, fun h => server.Outcome.noConfusion h,
    fun _ => silent_step_ok _ _ _ _ _ _ hop⟩

/-- Every `receive` from an invariant state answers as `Answers` says, on
the spec's reading of the payload. -/
theorem receive_answers {M B O D : Type} {inst : server.Memory M B O D}
    (hr : ReadContract) (hd : DiscoverContract inst) (hq : RequestContract inst)
    (hl : DeclineContract inst) (he : ReleaseContract inst) (hi : InformContract inst)
    (laws : Laws inst) {config : server.config.Config} {s : server.Server M B O D}
    {payload : Slice U8} {iface : U32} {out : Slice U8} {o : server.Outcome}
    {s' : server.Server M B O D} {out' : Slice U8} (hinv : Inv inst config s)
    (h : server.Server.receive inst s payload iface out = ok (o, s', out')) :
    Answers inst config s (msgOf (octs payload.val)) iface o s' out' := by
  unfold server.Server.receive at h
  by_cases hlen : out.len < server.budget.REPLY_BYTES_MAX
  · simp only [hlen, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact refused_answers inst config s _ iface out hinv
  · simp only [hlen, ↓reduceIte] at h
    have hroom : 548 ≤ out.val.length := by
      simp only [server.budget.REPLY_BYTES_MAX, Slice.len] at hlen
      scalar_tac
    obtain ⟨v, hrd, h⟩ := DhcpEncode.bind_eq_ok h
    cases v with
      | none =>
        simp only [ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact refused_answers inst config s _ iface out hinv
      | some r =>
        obtain ⟨hreq, hid, -, hkey, hreqs⟩ := hr payload _ r hrd
        have prem : Premises inst config s r (msgOf (octs payload.val)) out :=
          ⟨laws, hinv, hreq, hid, hroom, hkey, hreqs⟩
        simp only at h
        cases hk : r.kind with
        | Discover =>
          rw [hk] at h
          exact (hd config s r _ iface out o s' out' prem hk h).1
        | Request =>
          rw [hk] at h
          exact (hq config s r _ iface out o s' out' prem hk h).1
        | Decline =>
          rw [hk] at h
          obtain ⟨⟨o1, x1⟩, hc, h⟩ := DhcpEncode.bind_eq_ok h
          change ok (o1, x1, out) = ok (o, s', out') at h
          simp only [ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact (hl config s r _ iface out o1 x1 prem hk hc).1
        | Release =>
          rw [hk] at h
          obtain ⟨⟨o1, x1⟩, hc, h⟩ := DhcpEncode.bind_eq_ok h
          change ok (o1, x1, out) = ok (o, s', out') at h
          simp only [ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact (he config s r _ iface out o1 x1 prem hk hc).1
        | Inform =>
          rw [hk] at h
          obtain ⟨⟨o1, x1⟩, hc, h⟩ := DhcpEncode.bind_eq_ok h
          change ok (o1, s, x1) = ok (o, s', out') at h
          simp only [ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact (hi config s r _ iface out o1 x1 prem hk hc).1
        | Offer =>
          rw [hk] at h
          simp only [ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact silent_answers inst config s _ iface out hinv
            (op_of_reply_kind hreq (by rw [hk]; rfl))
        | Ack =>
          rw [hk] at h
          simp only [ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact silent_answers inst config s _ iface out hinv
            (op_of_reply_kind hreq (by rw [hk]; rfl))
        | Nak =>
          rw [hk] at h
          simp only [ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact silent_answers inst config s _ iface out hinv
            (op_of_reply_kind hreq (by rw [hk]; rfl))

/-- A `receive` that answers as `Answers` says is `CallOk`. -/
theorem call_ok_of_answers {M B O D : Type} (inst : server.Memory M B O D)
    (config : server.config.Config) (s : server.Server M B O D) (payload : Slice U8)
    (iface : U32) (out : Slice U8) (o : server.Outcome) (s' : server.Server M B O D)
    (out' : Slice U8) (h : Answers inst config s (msgOf (octs payload.val)) iface o s' out') :
    CallOk inst config s (.recv payload iface out) (.received o out') s' := by
  obtain ⟨hinv, hnow, hrefused, hstep⟩ := h
  have hn : nowOf s' = nowOf s := by simp only [nowOf, hnow]
  refine ⟨hinv, le_of_eq hn.symm, ?_⟩
  cases o with
  | Refused => exact ⟨hrefused rfl, hn⟩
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
theorem call_contract {M B O D : Type} {inst : server.Memory M B O D}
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
        exact ⟨hinv, le_refl _, rfl, rfl⟩
      | true =>
        obtain ⟨hinv', hnow, htick, -⟩ := ht config s ms s' laws hinv hcall
        exact ⟨hinv', hnow, htick, rfl, rfl, rfl⟩
  | recv payload iface out =>
    cases a with
    | ticked done => exact hcall.elim
    | received o out' =>
      exact call_ok_of_answers inst config s payload iface out o s' out'
        (receive_answers hr hd hq hl he hi laws hinv hcall)

/-- The top theorem from the call contracts and the constructor's. -/
theorem meets_rfc_of_contracts {M B O D : Type} {inst : server.Memory M B O D}
    (hr : ReadContract) (hd : DiscoverContract inst) (hq : RequestContract inst)
    (hl : DeclineContract inst) (he : ReleaseContract inst) (hi : InformContract inst)
    (ht : TickContract inst)
    (htf : ∀ s ms s', server.Server.tick inst s ms = ok (false, s') → s' = s)
    (hnew : NewContract inst) : MeetsRfc inst :=
  meets_rfc_of inst (call_contract hr hd hq hl he hi ht htf) hnew

end DhcpServerCall
