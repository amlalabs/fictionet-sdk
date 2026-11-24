import DhcpEngineServerTop
import DhcpEngineServerShouldR

/-! # RFC 2131's SHOULDs on every reply of a run (`ServerRunSendShould`)

`server_send_should`: every run of the translated server from
`Server::new`, on every configuration it accepts and every lawful memory,
makes a trace `Dhcp.ServerRunSendShould` holds on: every reply meets
`Dhcp.ServerSendShould` under the RFC 2131 section 4.3.1 selection, and a
DHCPACK to a DHCPREQUEST that carries a 'server identifier' carries no
configuration parameter in conflict with the DHCPOFFER the run sent
earlier to that client with the request's 'xid' (`Dhcp.offerTo`).

Each call keeps `Holds` (`receive_holds`, from the method contracts of
`DhcpEngineServerStep`). The run keeps a history invariant on the held
offer rows (`OffersHeld`): a row held for client `k` with 'xid' `x` is the
latest DHCPOFFER the trace sent to `k` with `x`, and keeps every
configuration parameter that offer carried. A DHCPACK to a SELECTING
request answers a held row (`Holds`), so the offer it answers is that
row's DHCPOFFER. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerInv DhcpServerRun DhcpServerStep

namespace DhcpServerSendRun

/-! ## One call -/

/-- Every `receive` from an invariant state keeps `Holds`, on the spec's
reading of the payload. -/
theorem receive_holds {M B O D : Type} {inst : server.Memory M B O D} (laws : Laws inst)
    {config : server.config.Config} {s : server.Server M B O D} {payload : Slice U8}
    {iface : U32} {out : Slice U8} {o : server.Outcome} {s' : server.Server M B O D}
    {out' : Slice U8} (hinv : Inv inst config s)
    (h : server.Server.receive inst s payload iface out = ok (o, s', out')) :
    Holds inst config s (msgOf (octs payload.val)) iface o s' out' := by
  have hnone : ∀ (o1 : server.Outcome) out1, replyOf (msgOf (octs payload.val)) o1 out1 = none →
      Holds inst config s (msgOf (octs payload.val)) iface o1 s out1 := fun o1 out1 hr =>
    DhcpServerShouldR.holds_none inst config s _ iface o1 s out1 hr (fun _ h => h)
  unfold server.Server.receive at h
  by_cases hlen : out.len < server.budget.REPLY_BYTES_MAX
  · simp only [hlen, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact hnone _ _ rfl
  · simp only [hlen, ↓reduceIte] at h
    have hroom : 548 ≤ out.val.length := by
      simp only [server.budget.REPLY_BYTES_MAX, Slice.len] at hlen
      scalar_tac
    obtain ⟨v, hrd, h⟩ := DhcpEncode.bind_eq_ok h
    cases v with
      | none =>
        simp only [ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact hnone _ _ rfl
      | some r =>
        obtain ⟨hreq, hid, -, hkey, hreqs⟩ := DhcpServerRead.read_contract payload _ r hrd
        have prem : Premises inst config s r (msgOf (octs payload.val)) out :=
          ⟨laws, hinv, hreq, hid, hroom, hkey, hreqs⟩
        simp only at h
        cases hk : r.kind with
        | Discover =>
          rw [hk] at h
          exact (DhcpServerDiscover.discover_contract DhcpServerGrantReply.grant_contract inst
            config s r _ iface out o s' out' prem hk h).2
        | Request =>
          rw [hk] at h
          exact (DhcpServerRequest.request_contract inst DhcpServerGrantReply.grant_contract
            (DhcpServerNak.nak_contract inst) config s r _ iface out o s' out' prem hk h).2
        | Decline =>
          rw [hk] at h
          obtain ⟨⟨o1, x1⟩, hc, h⟩ := DhcpEncode.bind_eq_ok h
          change ok (o1, x1, out) = ok (o, s', out') at h
          simp only [ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact (DhcpServerNotice.decline_contract inst config s r _ iface out o1 x1 prem hk hc).2
        | Release =>
          rw [hk] at h
          obtain ⟨⟨o1, x1⟩, hc, h⟩ := DhcpEncode.bind_eq_ok h
          change ok (o1, x1, out) = ok (o, s', out') at h
          simp only [ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact (DhcpServerNotice.release_contract inst config s r _ iface out o1 x1 prem hk hc).2
        | Inform =>
          rw [hk] at h
          obtain ⟨⟨o1, x1⟩, hc, h⟩ := DhcpEncode.bind_eq_ok h
          change ok (o1, s, x1) = ok (o, s', out') at h
          simp only [ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact (DhcpServerInform.inform_contract inst DhcpServerInformNone.inform_reply_contract
            config s r _ iface out o1 x1 prem hk hc).2
        | Offer =>
          rw [hk] at h
          simp only [ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact hnone _ _ rfl
        | Ack =>
          rw [hk] at h
          simp only [ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact hnone _ _ rfl
        | Nak =>
          rw [hk] at h
          simp only [ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact hnone _ _ rfl

/-! ## The offer a run sent last (`Dhcp.offerTo`) -/

/-- A step that is no DHCPOFFER to client `k` with 'xid' `x` leaves the
latest one as it was. -/
theorem offerTo_skip (cfg : Dhcp.ServerConfig) (tr : List Dhcp.ServerRunStep)
    (r : Dhcp.ServerRunStep) (k : Dhcp.ClientKey) (x : UInt32)
    (h : ∀ rx req q mm b d, r.ev = .recv rx req (some (.offer q, mm, b, d)) →
      ¬ (cfg.key req rx = k ∧ mm.xid = x)) :
    Dhcp.offerTo cfg (tr ++ [r]) k x = Dhcp.offerTo cfg tr k x := by
  unfold Dhcp.offerTo
  rw [List.filterMap_append, List.getLast?_append]
  cases hr : r.ev with
  | tick => simp [hr]
  | recv rx req rep =>
    cases rep with
    | none => simp [hr]
    | some y =>
      obtain ⟨q, mm, b, d⟩ := y
      cases q with
      | offer q =>
        have hn := h rx req q mm b d hr
        simp [hr, hn]
      | ackRequest q => simp [hr]
      | ackInform q => simp [hr]
      | nak q => simp [hr]

/-- A DHCPOFFER to client `k` with 'xid' `x` is the latest one. -/
theorem offerTo_new (cfg : Dhcp.ServerConfig) (tr : List Dhcp.ServerRunStep)
    (r : Dhcp.ServerRunStep) (rx : Dhcp.IPv4) (req : Dhcp.Message) (q mm : Dhcp.Message)
    (b : Dhcp.Bytes) (d : Dhcp.Dest)
    (hr : r.ev = .recv rx req (some (.offer q, mm, b, d))) :
    Dhcp.offerTo cfg (tr ++ [r]) (cfg.key req rx) mm.xid = some mm := by
  unfold Dhcp.offerTo
  rw [List.filterMap_append, List.getLast?_append]
  simp [hr]

/-- `ServerRunSendShould` of a trace and one more step. -/
theorem run_snoc (self : Dhcp.IPv4 → Prop) (cfg : Dhcp.ServerConfig)
    (tr : List Dhcp.ServerRunStep) (r : Dhcp.ServerRunStep)
    (h : Dhcp.ServerRunSendShould self cfg tr)
    (hr : match r.ev with
      | .recv rxIface req (some x) =>
        ∀ want, cfg.SelectOk
            (match x.1 with
             | .ackInform _ => none
             | _ => r.db.binding (cfg.key req rxIface))
            (Dhcp.netOf req rxIface) req want →
          Dhcp.ServerSendShould self want x.1
            (if req.has 54 = true then Dhcp.offerTo cfg tr (cfg.key req rxIface) req.xid
             else none) x.2.1
      | _ => True) :
    Dhcp.ServerRunSendShould self cfg (tr ++ [r]) := by
  intro i hi
  by_cases hlt : i < tr.length
  · have hg : (tr ++ [r])[i] = tr[i] := List.getElem_append_left hlt
    have ht : (tr ++ [r]).take i = tr.take i := List.take_append_of_le_length (le_of_lt hlt)
    have := h i hlt
    rw [hg, ht]
    exact this
  · have hi' : i = tr.length := by simp at hi; omega
    subst hi'
    have hg : (tr ++ [r])[tr.length] = r := by simp
    have ht : (tr ++ [r]).take tr.length = tr := by simp
    rw [hg, ht]
    exact hr

/-! ## The run -/

/-- Every held offer row is the latest DHCPOFFER the trace `tr` sent to its
client with its 'xid', and keeps every configuration parameter that offer
carried. -/
def OffersHeld {M B O D : Type} (inst : server.Memory M B O D) (config : server.config.Config)
    (s : server.Server M B O D) (tr : List Dhcp.ServerRunStep) : Prop :=
  ∀ h ∈ offersOf inst s, ∃ o,
    Dhcp.offerTo (specCfg config) tr (scopedOf config.pools.val h.pool h.key)
      (UInt32.ofNat h.xid.val) = some o ∧
    ∀ c v, Dhcp.isConfigParam c = true → o.opts c = some v → paramsOf h.params c = some v

/-- A reply of a `receive` outcome is of the message it answers. -/
theorem reply_send (m : Dhcp.Message) (o : server.Outcome) (out : Slice U8)
    (x : Dhcp.ServerSend × Dhcp.Message × Dhcp.Bytes × Dhcp.Dest) (hx : replyOf m o out = some x) :
    x.1.req = m := by
  unfold replyOf at hx
  have hs : ∀ mm, (sendOf m mm).req = m := by
    intro mm
    unfold sendOf
    split <;> rfl
  split at hx
  · cases hx; exact hs _
  · cases hx; exact hs _
  · cases hx

/-- `ServerSendShould` with the earlier offer, from `ServerSendShould` with
none and the earlier offer's test. -/
theorem should_prior (self : Dhcp.IPv4 → Prop) (want : UInt8 → Option Dhcp.Bytes)
    (s : Dhcp.ServerSend) (prior : Option Dhcp.Message) (mm : Dhcp.Message)
    (h3 : match s, prior with
      | .ackRequest _, some o => ∀ c, Dhcp.isConfigParam c = true → o.has c = true →
          mm.has c = true → mm.opts c = o.opts c
      | _, _ => True)
    (hn : Dhcp.ServerSendShould self want s none mm) :
    Dhcp.ServerSendShould self want s prior mm :=
  ⟨hn.1, hn.2.1, h3, hn.2.2.2⟩

/-- What the first `n` calls of a run keep: the invariant, the held offer
rows' history, and `ServerRunSendShould` of the trace. -/
theorem send_prefix {M B O D : Type} (inst : server.Memory M B O D) (laws : Laws inst)
    (config : server.config.Config)
    (st : Nat → server.Server M B O D) (call : Nat → Call) (ans : Nat → Returned)
    (h0 : Inv inst config (st 0)) (hoff0 : offersOf inst (st 0) = []) (n : Nat)
    (hcalls : ∀ i < n, Called inst (st i) (call i) (ans i) (st (i + 1))) :
    Inv inst config (st n) ∧ OffersHeld inst config (st n) (traceOf inst st call ans n) ∧
      Dhcp.ServerRunSendShould (selfOf config) (specCfg config) (traceOf inst st call ans n) := by
  induction n with
  | zero =>
    refine ⟨h0, ?_, ?_⟩
    · intro h hh
      rw [hoff0] at hh
      cases hh
    · intro i hi
      simp [traceOf] at hi
  | succ n ih =>
    obtain ⟨hinv, hheld, hrun⟩ := ih (fun i hi => hcalls i (by omega))
    have hcall := hcalls n (by omega)
    obtain ⟨hinv', -, -⟩ := DhcpServerTop.server_call_contract inst laws config _ _ _ _ hinv hcall
    have htr : traceOf inst st call ans (n + 1) = traceOf inst st call ans n ++
        (stepOf inst (st n) (call n) (ans n) (st (n + 1))).toList := by
      unfold traceOf
      rw [List.range_succ, List.filterMap_append]
      congr 1
    rw [htr]
    refine ⟨hinv', ?_⟩
    set tr := traceOf inst st call ans n with htrdef
    cases hc : call n with
    | tick ms =>
      cases ha : ans n with
      | received o out' => rw [hc, ha] at hcall; exact hcall.elim
      | ticked done =>
        rw [hc, ha] at hcall
        cases done with
        | false =>
          have hs : st (n + 1) = st n := DhcpServerTick.tick_false inst _ ms _ hcall
          rw [hs]
          simp only [stepOf, Option.toList_none, List.append_nil]
          exact ⟨hheld, hrun⟩
        | true =>
          obtain ⟨-, -, -, hsub⟩ := DhcpServerTick.tick_contract inst config _ ms _ laws hinv hcall
          simp only [stepOf, Option.toList_some]
          refine ⟨fun h hh => ?_, run_snoc _ _ tr _ hrun trivial⟩
          obtain ⟨o, ho, hop⟩ := hheld h (hsub h hh)
          refine ⟨o, ?_, hop⟩
          rw [offerTo_skip _ _ _ _ _ (fun _ _ _ _ _ _ he => by cases he)]
          exact ho
    | recv payload iface out =>
      cases ha : ans n with
      | ticked done => rw [hc, ha] at hcall; exact hcall.elim
      | received o out' =>
        rw [hc, ha] at hcall
        obtain ⟨hsend, hoffer, hsub⟩ := receive_holds laws hinv hcall
        by_cases hre : o = .Refused
        · subst hre
          simp only [stepOf, Option.toList_none, List.append_nil]
          exact ⟨fun h hh => hheld h (hsub (fun x hx => by simp [replyOf] at hx) h hh), hrun⟩
        have hstep : stepOf inst (st n) (.recv payload iface out) (.received o out') (st (n + 1)) =
            some ⟨nowOf (st n), dbOf inst (st n),
              .recv (ip iface) (msgOf (octs payload.val))
                (replyOf (msgOf (octs payload.val)) o out'),
              dbOf inst (st (n + 1))⟩ := by
          cases o <;> first | exact absurd rfl hre | rfl
        rw [hstep]
        simp only [Option.toList_some]
        generalize hm : msgOf (octs payload.val) = m at hsend hoffer hsub ⊢
        refine ⟨?_, run_snoc _ _ tr _ hrun ?_⟩
        -- the held offer rows
        · intro h hmem
          by_cases hof : ∃ x, replyOf m o out' = some x ∧ x.1 = .offer m
          · obtain ⟨x, hx, hx1⟩ := hof
            obtain ⟨nw, hnw, hnk, hnx, hnp, hrest⟩ := hoffer x hx hx1
            rcases hrest h hmem with rfl | ⟨hold, hk⟩
            · obtain ⟨q, mm, b, d⟩ := x
              simp only at hx1 hnx hnp
              subst hx1
              refine ⟨mm, ?_, hnp⟩
              rw [hnk, hnx]
              exact offerTo_new _ tr _ (ip iface) m m mm b d (by simp [hx])
            · obtain ⟨o', ho', hop⟩ := hheld h hold
              refine ⟨o', ?_, hop⟩
              rw [offerTo_skip _ _ _ _ _ ?_]
              · exact ho'
              intro rx req q mm b d he hkx
              simp only [Dhcp.ServerRunEvent.recv.injEq] at he
              obtain ⟨rfl, rfl, -⟩ := he
              exact hk hkx.1.symm
          · obtain ⟨o', ho', hop⟩ := hheld h (hsub (fun x hx hx1 => hof ⟨x, hx, hx1⟩) h hmem)
            refine ⟨o', ?_, hop⟩
            rw [offerTo_skip _ _ _ _ _ ?_]
            · exact ho'
            intro rx req q mm b d he _
            simp only [Dhcp.ServerRunEvent.recv.injEq] at he
            obtain ⟨rfl, rfl, he⟩ := he
            have hq := reply_send m o out' _ he
            simp only [Dhcp.ServerSend.req] at hq
            subst hq
            exact hof ⟨_, he, rfl⟩
        -- the reply
        · dsimp only
          cases hx : replyOf m o out' with
          | none => trivial
          | some x =>
            dsimp only
            intro want hw
            have hn := (hsend x hx).1 want hw
            have hreq := reply_send m o out' x hx
            have hack := (hsend x hx).2
            obtain ⟨q, mm, b, d⟩ := x
            simp only at hn hreq hack ⊢
            refine should_prior _ want q _ mm ?_ hn
            cases q with
            | ackRequest q =>
              simp only [Dhcp.ServerSend.req] at hreq
              subst hreq
              by_cases h54 : q.has 54 = true
              · obtain ⟨h, hmem, hk, hxid, hpar⟩ := hack rfl h54
                obtain ⟨o', ho', hop⟩ := hheld h hmem
                simp only [h54, ↓reduceIte]
                rw [← hk, ← hxid, ho']
                intro c hc hoc hmc
                unfold Dhcp.Message.has at hoc hmc
                obtain ⟨w, hw'⟩ := Option.isSome_iff_exists.mp hoc
                obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hmc
                rw [hv, hw', hpar c v w hc hv (hop c w hc hw')]
              · simp only [h54, Bool.false_eq_true, ↓reduceIte]
            | offer q => trivial
            | ackInform q => trivial
            | nak q => trivial

/-- `ServerRunSendShould` of every run from `Server::new`. -/
def MeetsSendShould {M B O D : Type} (inst : server.Memory M B O D) : Prop :=
  Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_BindingsSliceBindingInst
      inst.coreconvertAsMutSelf_BindingsSliceBindingInst →
  Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_OffersSliceOfferInst
      inst.coreconvertAsMutSelf_OffersSliceOfferInst →
  Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst
      inst.coreconvertAsMutSelf_DeclinedSliceDeclinedInst →
  ∀ (config : server.config.Config) (arenas : server.Arenas M B O D) (now : U64)
    (restored : server.Restored) (s0 : server.Server M B O D),
    server.Server.new inst config arenas now restored = ok (some s0) →
    ∀ (n : Nat) (st : Nat → server.Server M B O D) (call : Nat → Call) (ans : Nat → Returned),
      st 0 = s0 → (∀ i < n, Called inst (st i) (call i) (ans i) (st (i + 1))) →
      Dhcp.ServerRunSendShould (selfOf config) (specCfg config) (traceOf inst st call ans n)

/-- Every run of the translated server meets RFC 2131's SHOULDs on its
replies. -/
theorem server_send_should {M B O D : Type} (inst : server.Memory M B O D) :
    MeetsSendShould inst := by
  intro hb ho hd config arenas now restored s0 hs0 n st call ans hst hcalls
  have laws : Laws inst := ⟨hb, ho, hd⟩
  have h0 : Inv inst config (st 0) :=
    hst ▸ DhcpServerRestore.new_contract inst laws config arenas now restored s0 hs0
  have hoff0 : offersOf inst (st 0) = [] :=
    hst ▸ DhcpServerRestore.new_offers inst config arenas now restored s0 hs0
  exact (send_prefix inst laws config st call ans h0 hoff0 n hcalls).2.2

#print axioms server_send_should

end DhcpServerSendRun
