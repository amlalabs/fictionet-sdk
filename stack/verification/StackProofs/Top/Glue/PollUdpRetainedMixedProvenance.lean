import StackProofs.Lemmas.StackStorageSliceVec
import UdpLayer.Top.Form.RetainedLaws
import StackProofs.Top.Glue.PollUdpConfiguredCheck
import StackProofs.Top.Glue.PollUdpRetainedSourceModel
import StackProofs.Top.Glue.PollUdpRetainedSourceNative
import StackProofs.Top.Glue.PollUdpRetainedSourceNativeRow
import StackProofs.Top.Glue.TcpPrepare

/-! Accepted-source provenance for retained-event UDP queues on the verified
`SourceCheck.Withdrawn` translation:
1. Tightens `OrdinaryAcceptedTag` to `namedSource m.local = true` and
   `sc = .Held ∨ sc = .Withdrawn` (`sc = .Held ↔ toAddress m.local ∈ hostAddressesOf cNow`,
   hence `sc = .Withdrawn` whenever absent, never `.Unchecked`), keeping named
   acceptance evidence strictly distinct from pre-synchronization zero-address
   wildcard placeholders (`WildcardPlaceholderEntry`).
2. Derives queue-level `RetainedSendingAccepted` automatically from any
   reachable `udpConfiguredForm` or `retainedUdpForm` run.
3. Proves transitivity of `QueueRechecked` (`StrictRechecked`) and preservation
   of `RetainedAcceptedEntry` / `RetainedTableAccepted` across repeated
   `check_sources` rechecks (including source withdrawal via
   `QueueRechecked.withdrawn` and an address returning after withdrawal back to
   `SourceCheck.Held` via `QueueRechecked.keeps_named`) and `(udpLayer mem).unblocked`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section RetainedAcceptedProvenance

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsProv (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Accepted-source tag witness for an ordinary queued outbound entry: records
that the entry originated from an accepted public send (`namedSource = true`,
tag strictly in `{.Held, .Withdrawn}`, never `.Unchecked`, `.Unspecified`, or
`.Revoked`) and tracks its live `Held` versus `Withdrawn` status against
`hostAddressesOf cNow` across arbitrary repeated rechecks. -/
def OrdinaryAcceptedTag (cNow : Cfg) (m : Meta) (o : Outbound) (sc : SourceCheck) : Prop :=
  m.entry = .Outbound o.srcPort sc o.tos o.ttl o.df ∧
  namedSource m.local = true ∧
  (sc = .Held ∨ sc = .Withdrawn) ∧
  (sc = .Held ↔ toAddress m.local ∈ hostAddressesOf cNow)

/-- Whenever an `OrdinaryAcceptedTag` entry's address is absent from
`hostAddressesOf cNow`, its native source check tag is `SourceCheck.Withdrawn`. -/
theorem OrdinaryAcceptedTag.withdrawn_of_absent {cNow : Cfg} {m : Meta}
    {o : Outbound} {sc : SourceCheck}
    (hTag : OrdinaryAcceptedTag cNow m o sc)
    (hAbs : toAddress m.local ∉ hostAddressesOf cNow) :
    sc = .Withdrawn ∧ m.entry = .Outbound o.srcPort .Withdrawn o.tos o.ttl o.df := by
  obtain ⟨hEnt, _, hHW, hIff⟩ := hTag
  rcases hHW with rfl | rfl
  · exact (hAbs (hIff.mp rfl)).elim
  · exact ⟨rfl, hEnt⟩

/-- Entry-level tag discipline across a socket TX queue: every queued outbound
entry carries an accepted-origin tag (never `.Unchecked`), preserved under any
operation that only pops front heads or rechecks accepted entries. -/
def MetaAcceptedTag (m : Meta) : Prop :=
  ∀ o : Outbound, m.entry = .Outbound o.srcPort o.check o.tos o.ttl o.df →
    o.check = .Unspecified ∨ o.check = .Revoked ∨ o.check = .Held ∨ o.check = .Withdrawn

/-- Table-wide accepted-origin tag discipline on every populated row `j < n`. -/
def TableAcceptedTags (mem : memory.Memory UM U P Rows Addr) (n : Usize) (u : UdpState) : Prop :=
  ∀ j sock es met pay, j.val < n.val → (uRowsProv mem).row u.rows j = ok (some sock) →
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock.tx es met pay →
    ∀ m ∈ es, MetaAcceptedTag m

/-- Pre-synchronization zero-address wildcard placeholder queued before native
builder synchronization (`m.local` is the zero address, and the entry is NOT an
IPv4 bootstrap send). Until real `prepare` resolves the source, the row carries
no fixed nonzero source, keeps its queued payload and row identity, and cannot
satisfy `OrdinaryAcceptedTag` or report a withdrawal. -/
structure WildcardPlaceholderEntry (m : Meta) : Prop where
  localZero : (toAddress m.local).zero = true
  outbound : ∃ (o : Outbound), m.entry = .Outbound o.srcPort .Unchecked o.tos o.ttl o.df

/-- Per-entry accepted-source provenance for one queued UDP send `(m, ps)`:
carries the original pending request `ps.request`, committed accepted source
`src = toAddress m.local`, acceptance-time `SendAllowed` packet `out`,
wire-encoding agreement (`SameWireSendFacts`) with `sendFactsOf cNow`, and
origin-consistent tag tracking (bootstrap vs `OrdinaryAcceptedTag`). -/
structure RetainedAcceptedEntry (cNow : Cfg) (ports boots : List Udp.Host.ReceivePort)
    (m : Meta) (ps : Udp.Host.PendingSend) : Prop where
  reported : ps.taken.source = some (toAddress m.local)
  accepted : ∃ (fAccept : Udp.Host.SendFacts) (out : Udp.Host.IpSend),
    AcceptedSendWitness fAccept ps.taken (toAddress m.local) ∧
    Udp.Host.SendAllowed fAccept ps.request (.sent out (some (toAddress m.local))) ∧
    SameWireSendFacts fAccept (sendFactsOf cNow ports boots ps.request)
  origin :
    (∃ o : Outbound,
      (m.entry = .Outbound o.srcPort .Unspecified o.tos o.ttl o.df ∨
       m.entry = .Outbound o.srcPort .Revoked o.tos o.ttl o.df) ∧
      ps.request.source = some (toAddress m.local) ∧
      (toAddress m.local).isV4 = true ∧ (toAddress m.local).zero = true) ∨
    (∃ o : Outbound, ∃ sc : SourceCheck,
      OrdinaryAcceptedTag cNow m o sc ∧
      (toAddress m.local).zero = false ∧
      (toAddress m.local).groupAddress = false ∧
      ps.taken.ended = false)

/-- Explicit separation: a pre-synchronization zero-address wildcard
placeholder never satisfies `RetainedAcceptedEntry` (neither the bootstrap
branch nor the nonzero `OrdinaryAcceptedTag` branch) and cannot be classified
as a withdrawn ordinary send. -/
theorem wildcard_placeholder_not_accepted {cNow : Cfg}
    {ports boots : List Udp.Host.ReceivePort} {m : Meta} {ps : Udp.Host.PendingSend}
    (hw : WildcardPlaceholderEntry m) :
    ¬ RetainedAcceptedEntry cNow ports boots m ps := by
  intro hEnt
  obtain ⟨oW, hEntW⟩ := hw.outbound
  rcases hEnt.origin with ⟨o, hUR, _, _, _⟩ | ⟨_, _, _, hNz, _, _⟩
  · rcases hUR with hU | hR
    · have hC := (Entry.Outbound.inj (hEntW.symm.trans hU)).2.1; cases hC
    · have hC := (Entry.Outbound.inj (hEntW.symm.trans hR)).2.1; cases hC
  · rw [hw.localZero] at hNz; cases hNz

/-- Queue-level acceptance witness: every `Taken` send in `sending` with a
reported source and empty options carries its acceptance-time
`AcceptedSendWitness`, `SendAllowed` packet, and wire-encoding agreement. -/
def RetainedSendingAccepted (cRef : Cfg) (sending : List Udp.Host.Taken) : Prop :=
  ∀ p ∈ sending, ∀ src, p.source = some src →
    p.req.options = [] → p.req.receiverLimit = none →
    ∃ (fAccept : Udp.Host.SendFacts) (out : Udp.Host.IpSend),
      AcceptedSendWitness fAccept p src ∧
      Udp.Host.SendAllowed fAccept p.req (.sent out (some src)) ∧
      SameWireSendFacts fAccept (sendFactsOf cRef [] [] p.req)

theorem SameWireSendFacts.trans {f₁ f₂ f₃ : Udp.Host.SendFacts}
    (h12 : SameWireSendFacts f₁ f₂) (h23 : SameWireSendFacts f₂ f₃) :
    SameWireSendFacts f₁ f₃ :=
  ⟨h23.route.trans h12.route, h23.routeSegmentsLeft.trans h12.routeSegmentsLeft,
   h23.tunnelPorts.trans h12.tunnelPorts, h23.receiverTunnelPorts.trans h12.receiverTunnelPorts⟩

theorem RetainedSendingAccepted.mono {c₁ c₂ : Cfg} {s₁ s₂ : List Udp.Host.Taken}
    (h : RetainedSendingAccepted c₁ s₁) (hSub : ∀ p ∈ s₂, p ∈ s₁) :
    RetainedSendingAccepted c₂ s₂ := by
  intro p hp src hRep hOpt hLim
  obtain ⟨fAcc, out, hw, hAcc, hWire⟩ := h p (hSub p hp) src hRep hOpt hLim
  exact ⟨fAcc, out, hw, hAcc, hWire.trans (sameWireSendFacts_of_sendFactsOf c₁ c₂ [] [] [] [] p.req)⟩

/-- Table-wide positional accepted-source provenance: every populated row
`j < n` carries `RetainedAcceptedEntry` at every FIFO index `k`. -/
def RetainedTableAccepted (mem : memory.Memory UM U P Rows Addr)
    (cNow : Cfg) (q : Udp.Host.RunWithResolution) (n : Usize)
    (u : UdpState) (tagged : List (Usize × Udp.Host.PendingSend)) : Prop :=
  ∀ j sock, j.val < n.val →
    (uRowsProv mem).row u.rows j = ok (some sock) →
    ∃ es met pay,
      View mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay ∧
      es.length = (pendingAtRow j tagged).length ∧
      ∀ k (hk1 : k < es.length) (hk2 : k < (pendingAtRow j tagged).length),
        RetainedAcceptedEntry cNow q.udp.host.ports q.udp.host.bootstrap
          (es[k]'hk1) ((pendingAtRow j tagged)[k]'hk2)

private theorem chosenSource_zero_false {c : Cfg} {ports boots : List Udp.Host.ReceivePort}
    {req : Udp.Host.SendRequest} {a : Udp.Host.Address}
    (ha : (sendFactsOf c ports boots req).chosenSource = some a) : a.zero = false := by
  unfold sendFactsOf at ha; dsimp only at ha
  split at ha
  · split at ha
    · cases ha
    · rename_i hNe; obtain rfl := Option.some.inj ha
      exact toAddress_v4_not_zero _ (by rw [from_to_u32]; exact hNe)
  · split at ha
    · cases ha
    · rename_i hNe; obtain rfl := Option.some.inj ha
      exact toAddress_v6_not_zero _ (by rw [from_to_u128]; exact hNe)

private theorem retainedSendingAccepted_ordinary_step {facts₀ : Udp.Host.Facts} {c₀ : Cfg}
    (hFb : FactsMatchesBase facts₀ c₀) {live : Option UdpLiveCfg}
    {q₁ q₂ : Udp.Host.Run} {ev : Udp.Host.Ev Msg}
    (hPrev : RetainedSendingAccepted c₀ q₁.sending)
    (hFact : ev.Factual (effectiveConfigFacts facts₀ c₀ live) q₁)
    (hStep : Udp.Host.RunStep (Message := Msg) q₁ ev q₂) :
    RetainedSendingAccepted c₀ q₂.sending := by
  cases ev with
  | step e r =>
    have hs := (Udp.Host.runStep_step_iff.mp hStep).sending
    intro p hp src hRep hOpt hLim
    rw [hs] at hp
    obtain ⟨p0, hp0, rfl⟩ := List.mem_map.mp hp
    unfold Udp.Host.Taken.after at hRep hOpt hLim ⊢
    obtain ⟨fAcc, out, hw, hAl, hWire⟩ := hPrev p0 hp0 src hRep hOpt hLim
    by_cases hEnds : Udp.Host.EndsSend q₁.host e r p0.req = true
    · simp only [hEnds, Bool.or_true]
      have hOrig : p0.req.source = some src ∧ src.isV4 = true ∧ src.zero = true ∧
          p0.req.destination.limitedBroadcast = true := by
        rcases hw.originSpec with hB | ⟨hNz, _, _⟩
        · exact hB
        · cases e with
          | permitBootstrap bp =>
            cases r with
            | bootstrap rb =>
              cases rb with
              | permitted =>
                simp only [Udp.Host.EndsSend, Udp.Host.FromZero, Bool.and_eq_true] at hEnds
                cases hReqS : p0.req.source with
                | none => simp [hReqS] at hEnds
                | some a =>
                  have hEqA : src = a := by
                    obtain ⟨s', _, _, _, _, _, _, _, _, hSS, hRE, _, _, _, _⟩ := hAl
                    simp [Udp.Host.sendSource, hReqS] at hSS
                    exact (hRE src rfl).trans hSS.symm
                  simp only [hReqS, Option.any_some, Bool.and_eq_true] at hEnds
                  rw [hEqA, hEnds.2.2.2] at hNz; cases hNz
              | _ => simp [Udp.Host.EndsSend] at hEnds
            | _ => simp [Udp.Host.EndsSend] at hEnds
          | _ => simp [Udp.Host.EndsSend] at hEnds
      exact ⟨fAcc, out, ⟨hRep, ⟨out, hAl⟩, ⟨hOpt, hLim⟩, Or.inl hOrig⟩, hAl, hWire⟩
    · have hF : Udp.Host.EndsSend q₁.host e r p0.req = false := Bool.eq_false_iff.mpr hEnds
      simp only [hF, Bool.or_false]
      exact ⟨fAcc, out, hw, hAl, hWire⟩
  | take f req rep =>
    have ht := Udp.Host.runStep_take_iff.mp hStep
    intro p hp src hRep hOpt hLim
    rw [ht.sending] at hp
    rcases List.mem_append.mp hp with hOld | hNew
    · exact hPrev p hOld src hRep hOpt hLim
    · obtain rfl := List.mem_singleton.mp hNew
      obtain ⟨out, hAl⟩ := ht.allowed
      have hRepEq : rep = some src := hRep
      subst hRepEq
      have hF : f = sendFactsOf (cfgWithLive c₀ live) q₁.host.ports q₁.host.bootstrap req := by
        simpa [Udp.Host.Ev.Factual, effectiveConfigFacts_sendFacts live hFb.sendFacts] using hFact
      have hWire : SameWireSendFacts f (sendFactsOf c₀ [] [] req) := by
        rw [hF]; exact sameWireSendFacts_of_sendFactsOf (cfgWithLive c₀ live) c₀
          q₁.host.ports q₁.host.bootstrap [] [] req
      have hBootExp : src.isV4 = true → src.zero = true → req.source = some src := by
        intro _ hz
        obtain ⟨s', _, _, _, _, _, _, _, _, hSS, hRE, _, _, _, _⟩ := hAl
        obtain rfl : src = s' := hRE src rfl
        cases hRS : req.source with
        | some a => simp only [Udp.Host.sendSource, hRS, Option.some.injEq] at hSS; rw [hSS]
        | none =>
          simp only [Udp.Host.sendSource, hRS, hF] at hSS
          rw [chosenSource_zero_false hSS] at hz; cases hz
      exact ⟨f, out, AcceptedSendWitness.of_sendAllowed rfl hAl ⟨hOpt, hLim⟩ (fun _ => rfl) hBootExp, hAl, hWire⟩
  | send _ _ _ _ =>
    obtain ⟨pre, post, hBefore, hAfter⟩ := (Udp.Host.runStep_send_iff.mp hStep).held
    exact hPrev.mono fun p hp => by
      rw [hAfter] at hp; rw [hBefore]
      rcases List.mem_append.mp hp with hL | hR
      · exact List.mem_append_left _ hL
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hR)
  | failSend _ _ _ _ =>
    obtain ⟨pre, post, hBefore, hAfter⟩ := (Udp.Host.runStep_failSend_iff.mp hStep).held
    exact hPrev.mono fun p hp => by
      rw [hAfter] at hp; rw [hBefore]
      rcases List.mem_append.mp hp with hL | hR
      · exact List.mem_append_left _ hL
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hR)
  | failEnded _ _ _ _ =>
    obtain ⟨pre, post, hBefore, hAfter⟩ := (Udp.Host.runStep_failEnded_iff.mp hStep).held
    exact hPrev.mono fun p hp => by
      rw [hAfter] at hp; rw [hBefore]
      rcases List.mem_append.mp hp with hL | hR
      · exact List.mem_append_left _ hL
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hR)
  | takeError _ => rw [(Udp.Host.runStep_takeError_iff.mp hStep).sending]; exact hPrev
  | deliverError _ => rw [(Udp.Host.runStep_deliverError_iff.mp hStep).sending]; exact hPrev
  | upperRefusal => cases hStep; exact hPrev

private theorem retainedSendingAccepted_configured_step {facts₀ : Udp.Host.Facts} {c₀ : Cfg}
    (hFb : FactsMatchesBase facts₀ c₀) {q₁ q₂ : RunWithConfig} {ev : UdpConfiguredEvent}
    (ih : RetainedSendingAccepted c₀ q₁.res.udp.sending)
    (hStep : UdpConfiguredEvent.step facts₀ c₀ q₁ ev q₂) :
    RetainedSendingAccepted c₀ q₂.res.udp.sending := by
  cases ev with
  | configure _ => rw [hStep]; exact ih
  | pull pe =>
    cases pe with
    | reportPull _ => rw [hStep]; exact ih
    | base re =>
      obtain ⟨_, hResStep⟩ := hStep
      cases re with
      | ordinary ev => obtain ⟨_, _, hFact, hU, _⟩ := hResStep; exact retainedSendingAccepted_ordinary_step hFb ih hFact hU
      | notice _ => obtain ⟨_, _, hUdp, _⟩ := hResStep; rw [hUdp]; exact ih
      | refill =>
        obtain ⟨_, _, hRefill⟩ := hResStep
        have hSub : ∀ p ∈ q₂.res.udp.sending, p ∈ q₁.res.udp.sending := by
          generalize hU1 : q₁.res.udp = u1 at hRefill
          generalize hP1 : q₁.res.pending = p1 at hRefill
          generalize hU2 : q₂.res.udp = u2 at hRefill
          generalize hP2 : q₂.res.pending = p2 at hRefill
          cases hRefill with
          | queue _ before after _ _ _ hPend =>
            intro p hp
            rw [hPend, List.map_append, List.map_cons]; rw [List.map_append] at hp
            rcases List.mem_append.mp hp with hL | hR
            · exact List.mem_append_left _ hL
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ hR)
        exact ih.mono hSub

/-- Every reachable `retainedUdpForm` run satisfies `RetainedSendingAccepted`. -/
theorem retainedSendingAccepted_of_retained_runs
    {facts₀ : Udp.Host.Facts} {c₀ : Cfg} {l : List RetainedUdpEvent} {q : RunWithConfig}
    (hFb : FactsMatchesBase facts₀ c₀)
    (hRun : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) l q) :
    RetainedSendingAccepted c₀ q.res.udp.sending := by
  induction hRun with
  | nil hInit => rw [hInit.2]; intro p hp; cases hp
  | snoc _ hStep ih =>
    rename_i q₁ ev q₂
    cases ev with
    | configured ce => exact retainedSendingAccepted_configured_step hFb ih hStep
    | refresh _ => rw [hStep]; exact ih
    | retainedSend _ _ _ _ | retainedRefuse _ _ _ _ _ =>
      obtain ⟨_, hAg1, _, _, pre, pkt, post, hPend, _, _, _, _, _, hUdp⟩ := hStep
      refine ih.mono fun p hp => ?_
      rw [hUdp] at hp; dsimp only at hp
      rw [← hAg1, hPend, List.map_append, List.map_cons]; rw [List.map_append] at hp
      rcases List.mem_append.mp hp with hL | hR
      · exact List.mem_append_left _ hL
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hR)

/-- Every repeated `QueueRechecked` recheck preserves `RetainedAcceptedEntry`,
marking absent accepted ordinary sources as `SourceCheck.Withdrawn`
(`QueueRechecked.withdrawn`) and restoring returning sources to
`SourceCheck.Held` (`QueueRechecked.keeps_named`). -/
theorem retainedAcceptedEntry_recheck
    {c₁ c₂ : Cfg} {ports boots : List Udp.Host.ReceivePort}
    {m m' : Meta} {ps : Udp.Host.PendingSend}
    (hOk₂ : CfgOk c₂)
    (hRec : StrictRechecked c₂.s4 c₂.s6 c₂.addrs m m')
    (hFam : same_family m.local m.remote = ok true)
    (hEnt : RetainedAcceptedEntry c₁ ports boots m ps) :
    RetainedAcceptedEntry c₂ ports boots m' ps ∧
    ((toAddress m.local).zero = false →
      toAddress m.local ∈ hostAddressesOf c₂ →
      ∃ o : Outbound, m'.entry = .Outbound o.srcPort .Held o.tos o.ttl o.df) ∧
    ((toAddress m.local).zero = false →
      toAddress m.local ∉ hostAddressesOf c₂ →
      ∃ o : Outbound, m'.entry = .Outbound o.srcPort .Withdrawn o.tos o.ttl o.df) := by
  have hLoc : m'.local = m.local := by rw [hRec.1]
  obtain ⟨fAcc, out, hw, hAcc, hWire⟩ := hEnt.accepted
  have hWire₂ : SameWireSendFacts fAcc (sendFactsOf c₂ ports boots ps.request) :=
    hWire.trans (sameWireSendFacts_of_sendFactsOf c₁ c₂ ports boots ports boots ps.request)
  rcases hEnt.origin with ⟨o, hBootEnt, hReqSrc, hV4, hZero⟩ | ⟨o, sc, hTag, hNz, hGrp, hNE⟩
  · have hEq : m'.entry = m.entry := by
      have h2 := hRec.2
      rcases hBootEnt with hU | hR
      · rw [hU] at h2; exact h2.trans hU.symm
      · rw [hR] at h2; exact h2.trans hR.symm
    refine ⟨⟨by rw [hLoc]; exact hEnt.reported,
      ⟨fAcc, out, by rw [hLoc]; exact hw, by rw [hLoc]; exact hAcc, hWire₂⟩,
      Or.inl ⟨o, by rw [hEq]; exact hBootEnt, by rw [hLoc]; exact hReqSrc,
        by rw [hLoc]; exact hV4, by rw [hLoc]; exact hZero⟩⟩,
      fun hNz' _ => (by rw [hZero] at hNz'; cases hNz'),
      fun hNz' _ => (by rw [hZero] at hNz'; cases hNz')⟩
  · obtain ⟨hMEnt, hNamed, hHW, _⟩ := hTag
    obtain ⟨sc', hM'Ent, hHW'⟩ :=
      UdpQueue.QueueRechecked.keeps_named (o := { o with check := sc }) hRec hMEnt hHW hNamed hFam
    have hHeldIff : sc' = .Held ↔ toAddress m'.local ∈ hostAddressesOf c₂ := by
      rw [hLoc]
      constructor
      · intro hH
        by_contra hAbs
        have hChk := (checkOf_unchecked_iff_not_mem_hostAddressesOf hOk₂ hNz).mpr hAbs
        have hW := UdpQueue.QueueRechecked.withdrawn (o := { o with check := sc }) hRec hMEnt hHW hNamed hFam hChk
        rw [hM'Ent, hH] at hW; cases hW
      · intro hMem
        have hChk := (checkOf_held_iff_mem_hostAddressesOf hOk₂ hNz).mpr hMem
        have h2 := hRec.2
        rw [hMEnt] at h2
        rcases hHW with rfl | rfl
        · obtain ⟨sc2, hE2, hR2⟩ := h2
          have hEq := (Entry.Outbound.inj (hM'Ent.symm.trans hE2)).2.1
          rw [hEq, ← hR2 hFam, hChk]; rfl
        · obtain ⟨sc2, hE2, hR2⟩ := h2
          have hEq := (Entry.Outbound.inj (hM'Ent.symm.trans hE2)).2.1
          rw [hEq, ← hR2 hFam, hChk]; rfl
    have hTag' : OrdinaryAcceptedTag c₂ m' o sc' := ⟨hM'Ent, by rw [hLoc]; exact hNamed, hHW', hHeldIff⟩
    refine ⟨⟨by rw [hLoc]; exact hEnt.reported,
      ⟨fAcc, out, by rw [hLoc]; exact hw, by rw [hLoc]; exact hAcc, hWire₂⟩,
      Or.inr ⟨o, sc', hTag', by rw [hLoc]; exact hNz, by rw [hLoc]; exact hGrp, hNE⟩⟩,
      fun _ hMem => ⟨o, by rw [hM'Ent, hHeldIff.mpr (by rw [hLoc]; exact hMem)]⟩,
      fun _ hAbs => ⟨o, (hTag'.withdrawn_of_absent (by rw [hLoc]; exact hAbs)).2⟩⟩

/-- Address returning after an earlier withdrawal: an accepted ordinary entry
withdrawn (`SourceCheck.Withdrawn`) under `c₁` returns to `SourceCheck.Held`
and preserves `RetainedAcceptedEntry` when a later recheck under `c₂` restores
the address. -/
theorem retainedAcceptedEntry_returns_after_withdrawal
    {c₁ c₂ : Cfg} {ports boots : List Udp.Host.ReceivePort}
    {m m' : Meta} {ps : Udp.Host.PendingSend}
    (hOk₂ : CfgOk c₂)
    (hRec : StrictRechecked c₂.s4 c₂.s6 c₂.addrs m m')
    (hFam : same_family m.local m.remote = ok true)
    (hEnt : RetainedAcceptedEntry c₁ ports boots m ps)
    (hNz : (toAddress m.local).zero = false)
    (_hWasWithdrawn : toAddress m.local ∉ hostAddressesOf c₁)
    (hReturned : toAddress m.local ∈ hostAddressesOf c₂) :
    RetainedAcceptedEntry c₂ ports boots m' ps ∧
    ∃ o : Outbound, m'.entry = .Outbound o.srcPort .Held o.tos o.ttl o.df := by
  obtain ⟨hEnt', hRet, _⟩ := retainedAcceptedEntry_recheck hOk₂ hRec hFam hEnt
  exact ⟨hEnt', hRet hNz hReturned⟩

/-- Refusing the selected head preserves the original accepted provenance of
each survivor in the same FIFO position after the removal. -/
theorem RetainedTableAccepted.after_refuse
    {mem : memory.Memory UM U P Rows Addr} (rows : RowsOk (uRowsProv mem))
    {cNow : Cfg} {q q' : Udp.Host.RunWithResolution} {n at_ : Usize}
    {u u' : UdpState} {tagged earlier later : List (Usize × Udp.Host.PendingSend)}
    {packet : Udp.Host.PendingSend}
    (accepted : RetainedTableAccepted mem cNow q n u tagged)
    (split : tagged = earlier ++ (at_, packet) :: later)
    (first : pendingAtRow at_ earlier = [])
    (ports : q'.udp.host.ports = q.udp.host.ports)
    (boots : q'.udp.host.bootstrap = q.udp.host.bootstrap)
    (returned : Udp.refuse mem u at_ = ok u') :
    RetainedTableAccepted mem cNow q' n u' (earlier ++ later) := by
  unfold RetainedTableAccepted
  simp only [ports, boots]
  have remaining (j : Usize) := pendingAtRow_drop_head (j := j) split first
  have unchanged {j sock} (ne : j ≠ at_) (lt : j.val < n.val)
      (read : (uRowsProv mem).row u.rows j = ok (some sock)) :
      ∃ es met pay,
        View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
          sock.tx es met pay ∧
        es.length = (pendingAtRow j (earlier ++ later)).length ∧
        ∀ k (hk1 : k < es.length) (hk2 : k < (pendingAtRow j (earlier ++ later)).length),
          RetainedAcceptedEntry cNow q.udp.host.ports q.udp.host.bootstrap
            (es[k]'hk1) ((pendingAtRow j (earlier ++ later))[k]'hk2) := by
    rw [remaining j, ite_eq_right ne]
    exact accepted j sock lt read
  unfold Udp.refuse at returned
  obtain ⟨⟨entry, back⟩, write, returned⟩ := Library.bind_ok_inv returned
  obtain ⟨_, _, read, agree⟩ := rows.law.agree u.rows at_
  cases (Library.ok_pair_inj (agree.symm.trans write)).1
  cases entry with
  | none =>
    cases Library.ok_inj returned
    intro j sock lt readOut
    rw [rows.none_back u.rows at_ back write] at readOut
    by_cases hEq : j = at_
    · subst j
      rw [read] at readOut
      cases Library.ok_inj readOut
    · exact unchanged hEq lt readOut
  | some sock =>
    obtain ⟨queue, pop, returned⟩ := Library.bind_ok_inv returned
    cases Library.ok_inj returned
    have fields := rows.law.write u.rows at_ sock back write { sock with tx := queue, wait_v6 := .None }
    intro j sock' lt readOut
    rw [fields.rows j] at readOut
    by_cases hEq : j = at_
    · subst j
      simp only [↓reduceIte, ok.injEq, Option.some.injEq] at readOut
      subst sock'
      obtain ⟨es, met, pay, view, len, each⟩ := accepted at_ sock lt read
      rw [remaining at_, ite_eq_left rfl]
      cases es with
      | nil =>
        have empty : sock.tx.len = 0#usize := UScalar.eq_of_val_eq (by simpa using view.len)
        unfold Queue.pop at pop
        simp [empty] at pop
        subst queue
        refine ⟨[], met, pay, view, ?_, fun k hk => by simp at hk⟩
        rw [List.length_drop, ← len]
        rfl
      | cons head tail =>
        obtain ⟨queue', popped, tailView⟩ := pop_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
          mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
          mem.coreconvertAsMutSelf_PayloadSliceU8Inst view
        obtain rfl := Library.ok_inj (popped.symm.trans pop)
        refine ⟨tail, met, pay, tailView, ?_, ?_⟩
        · rw [List.length_drop, ← len]
          simp
        · intro k hkTail hkRemaining
          have hBefore : k + 1 < (pendingAtRow at_ tagged).length := by
            rw [List.length_drop] at hkRemaining
            omega
          have hBefore' : 1 + k < (pendingAtRow at_ tagged).length := by omega
          have indexEq : (pendingAtRow at_ tagged)[1 + k]'hBefore' =
              (pendingAtRow at_ tagged)[k + 1]'hBefore :=
            getElem_congr rfl (Nat.add_comm 1 k) hBefore'
          have survivor := each (k + 1) (by simpa using hkTail) hBefore
          rw [List.getElem_cons_succ] at survivor
          rw [List.getElem_drop, indexEq]
          exact survivor
    · rw [ite_eq_right hEq] at readOut
      exact unchanged hEq lt readOut

end RetainedAcceptedProvenance

#print axioms OrdinaryAcceptedTag.withdrawn_of_absent
#print axioms wildcard_placeholder_not_accepted
#print axioms retainedSendingAccepted_of_retained_runs
#print axioms retainedAcceptedEntry_recheck
#print axioms retainedAcceptedEntry_returns_after_withdrawal
#print axioms RetainedTableAccepted.after_refuse
end StackGlue.Poll
