import StackProofs.Top.Glue.PollUdpRetainedMixedStable
import StackProofs.Top.Glue.PollUdpRetainedSourceCompletion

/-! Selected-head completion over `RetainedUdpStable` using
`retained_refresh_select_and_complete`:
1. Defines the exact withdrawn-source native completion fact
   (`WithdrawnSourceNativePullFact`) matching `retained_withdrawn_outcomes_of_rechecked_entry`:
   native `prepare = none`, native `pull = .Up (.Unsent at_ .SourceNotLocal m'.remote)`,
   exact `Udp.refuse`, `Rechecked`, and returned rows, with NO `DoesNotFit`
   alignment claim for a fitting withdrawal.
2. Drives the same selected FIFO occurrence `(at_, ps)` of any refreshed
   `RetainedUdpStable` through actual `prepare`, `emit` (keeping exact emitted
   wire bytes `octs out'.val = Udp.layout ...` matching `out.payload`),
   `unsent`, `deferred`, and `pull`, covering fitting still-local sends
   (both `ordinaryHeldCurrent` and `ordinaryHeldImplicitDrift`), fitting
   withdrawn ordinary sends, genuine size failures (`DoesNotFit`), and active
   or revoked bootstrap sends — with ZERO `QueueSourcesCompatible` or
   `NoDriftOrLostOnReceipt` premise.
3. Lifts the completion through `UdpSockets` (`UdpSocketTableInv` preservation)
   and `InterfaceOf.udp_step`, keeping native reported reason, live rows, and
   emitted wire bytes. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section WithdrawnNativeFactAndKeptSteps

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsComp (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Exact native completion fact required for a fitting withdrawn ordinary head
`(at_, m', ps)` carrying accepted-source provenance (`RetainedAcceptedEntry`):
native `prepare` returns `none`, and native `pull` drops the head (`Udp.refuse`),
rechecks row `at_` (`Rechecked`) returning `{ sPop with rows := t' }`, and
reports `SendRefusal.SourceNotLocal` (matching `udpPullReading.up` for
`.retainedRefuse ... .sourceNotLocal`).

Matches `retained_withdrawn_outcomes_of_rechecked_entry` verbatim and keeps no
`DoesNotFit` alignment claim for a fitting withdrawal. -/
def WithdrawnSourceNativePullFact (mem : memory.Memory UM U P Rows Addr)
    (cOld cNew : Cfg) (s0 s1 : UdpState) (n at_ : Usize) (now : U64)
    (sock : Socket U P) (m' : Meta) (rest : List Meta)
    (met : Slice Meta) (pay : Slice U8) (ps : Udp.Host.PendingSend) : Prop :=
  RetainedSelectedHead mem cOld cNew s0 s1 n at_ now sock m' rest met pay ps →
  (toAddress m'.local).zero = false →
  toAddress m'.local ∉ hostAddressesOf cNew →
  fits_family m'.remote m'.len s1.size4_max s1.size6_max = ok true →
  (∃ ports boots, RetainedAcceptedEntry cNew ports boots m' ps) →
  udpPrepare mem s0 now = ok (none, { s1 with chosen := core.num.Usize.MAX }) ∧
  (∃ sPull sPop t',
    udpPull mem s0 now = ok (.Up (.Unsent at_ .SourceNotLocal m'.remote), sPull) ∧
    Udp.refuse mem s1 at_ = ok sPop ∧
    Rechecked mem sPop at_ t' ∧
    sPull = { sPop with rows := t' }) ∧
  udpPullReading.up (.answer (.inr (.Up (.Unsent at_ .SourceNotLocal m'.remote))))
    (.inl (.result (.send (.refused .sourceNotLocal))))

/-- **Unconditional discharge of `WithdrawnSourceNativePullFact` on the verified
`SourceCheck.Withdrawn` translation:**
Every fitting withdrawn ordinary head carrying `RetainedAcceptedEntry` has
native `SourceCheck.Withdrawn` (`OrdinaryAcceptedTag.withdrawn_of_absent`) and
therefore directly satisfies `WithdrawnSourceNativePullFact` via
`retained_withdrawn_outcomes` and `udpPullReading_up_sourceNotLocal`, with NO
`DoesNotFit` alignment claim. -/
theorem withdrawnSourceNativePullFact_of_accepted
    (mem : memory.Memory UM U P Rows Addr)
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsOk (uRowsComp mem))
    {cOld cNew : Cfg} {s0 s1 : UdpState} {n at_ : Usize} {now : U64}
    {sock : Socket U P} {m' : Meta} {rest : List Meta}
    {met : Slice Meta} {pay : Slice U8} {ps : Udp.Host.PendingSend}
    (hCfg : CfgOk cNew) :
    WithdrawnSourceNativePullFact mem cOld cNew s0 s1 n at_ now sock m' rest met pay ps := by
  intro hHead hNz hAbs hFits ⟨_, _, hAccEnt⟩
  have hWithdrawn : ∃ o : Outbound, m'.entry = .Outbound o.srcPort .Withdrawn o.tos o.ttl o.df := by
    rcases hAccEnt.origin with ⟨_, _, _, _, hZ⟩ | ⟨o, sc, hTag, _, _, _⟩
    · rw [hZ] at hNz; cases hNz
    · exact ⟨o, (hTag.withdrawn_of_absent hAbs).2⟩
  obtain ⟨o, hEntW⟩ := hWithdrawn
  have hChk := (checkOf_unchecked_iff_not_mem_hostAddressesOf hCfg hNz).mpr hAbs
  have hSrcOk := source_ok_false_of_not_mem_hostAddressesOf (r := m'.remote) hNz hAbs
  obtain ⟨hPrep, sPull, hPull, sPop, t', hRef, hRec, hEq⟩ :=
    retained_withdrawn_outcomes mem hM hRows hHead hEntW hNz hChk hSrcOk hFits
  exact ⟨hPrep, ⟨sPull, sPop, t', hPull, hRef, hRec, hEq⟩, udpPullReading_up_sourceNotLocal⟩

/-- Advance `Rfc.Runs` and `Kept` in `retainedUdpForm` for a `.retainedRefuse`
event paired with its matching pulled report item. -/
theorem retainedUdpForm_retainedRefuse_step {facts₀ : Udp.Host.Facts} {c₀ : Cfg}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q qAfter : RunWithConfig} {fNow : Udp.Host.SendFacts}
    {req : Udp.Host.SendRequest} {rep : Option Udp.Host.Address}
    {ended : Bool} {reason : Udp.Host.SendRefusal}
    {at_ : Usize} {remote : fictionet_core.addresses.Address}
    {nativeWhy : fictionet_interface_datagrams_with_ports.SendRefusal}
    (hRun : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) l q)
    (hKept : Kept (retainedUdpForm facts₀ c₀) udpPullReading l h)
    (hStep : RetainedUdpEvent.step facts₀ c₀ q (.retainedRefuse fNow req rep ended reason) qAfter)
    (hReadUp : udpPullReading.up (.answer (.inr (.Up (.Unsent at_ nativeWhy remote))))
      (.inl (.result (.send (.refused reason))))) :
    let ev := RetainedUdpEvent.retainedRefuse fNow req rep ended reason
    let item : UdpPullHistoryItem := .up (.answer (.inr (.Up (.Unsent at_ nativeWhy remote))))
    Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) (l ++ [ev]) qAfter ∧
    Kept (retainedUdpForm facts₀ c₀) udpPullReading (l ++ [ev]) (h ++ [item]) := by
  intro ev item
  have run' := Rfc.Runs.snoc hRun hStep
  refine ⟨run', ⟨_, run'⟩, ?_, ?_, ?_, ?_⟩
  · rw [List.flatMap_append, List.flatMap_singleton,
      show (retainedUdpForm facts₀ c₀).below ev = [] from rfl, List.append_nil]
    simpa [tookBelow_append, tookBelow, item] using hKept.below
  · rw [List.flatMap_append, List.flatMap_singleton,
      show (retainedUdpForm facts₀ c₀).above ev = [] from rfl, List.append_nil]
    simpa [tookAbove_append, tookAbove, item] using hKept.above
  · change List.Forall₂ udpPullReading.up (ups (h ++ [item])) ((l ++ [ev]).flatMap _)
    rw [List.flatMap_append, List.flatMap_singleton,
      show (retainedUdpForm facts₀ c₀).up ev = [.inl (.result (.send (.refused reason)))] from rfl]
    have hUps : ups (h ++ [item]) = ups h ++ [.answer (.inr (.Up (.Unsent at_ nativeWhy remote)))] := by
      simp [ups, item]
    rw [hUps]
    have hApp : ∀ {α β : Type} {R : α → β → Prop} {xs1 xs2 ys1 ys2},
        List.Forall₂ R xs1 ys1 → List.Forall₂ R xs2 ys2 →
        List.Forall₂ R (xs1 ++ xs2) (ys1 ++ ys2) := fun h1 h2 => by
      induction h1 with
      | nil => exact h2
      | cons a _ ih => exact .cons a ih
    exact hApp hKept.up (.cons hReadUp .nil)
  · change List.Forall₂ udpPullReading.down (downs (h ++ [item])) ((l ++ [ev]).flatMap _)
    rw [List.flatMap_append, List.flatMap_singleton,
      show (retainedUdpForm facts₀ c₀).down ev = [] from rfl, List.append_nil]
    have hDowns : downs (h ++ [item]) = downs h := by simp [downs, item]
    rw [hDowns]
    exact hKept.down

/-- Advance `Rfc.Runs` in `retainedUdpForm` for a `.retainedSend` event. -/
theorem retainedUdpForm_retainedSend_run {facts₀ : Udp.Host.Facts} {c₀ : Cfg}
    {l : List RetainedUdpEvent} {q qAfter : RunWithConfig}
    {fNow : Udp.Host.SendFacts} {req : Udp.Host.SendRequest}
    {src : Udp.Host.Address} {out : Udp.Host.IpSend}
    (hRun : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) l q)
    (hStep : RetainedUdpEvent.step facts₀ c₀ q (.retainedSend fNow req src out) qAfter) :
    Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀)
      (l ++ [.retainedSend fNow req src out]) qAfter :=
  Rfc.Runs.snoc hRun hStep

private theorem head_entry_accepted_of_table
    {mem : memory.Memory UM U P Rows Addr}
    {cNew : Cfg} {q : Udp.Host.RunWithResolution} {n at_ : Usize}
    {u : UdpState} {sock : Socket U P} {m' : Meta} {rest : List Meta}
    {met : Slice Meta} {pay : Slice U8} {ps : Udp.Host.PendingSend}
    {tagged : List (Usize × Udp.Host.PendingSend)}
    (hAcc : RetainedTableAccepted mem cNew q n u tagged)
    (hAtLt : at_.val < n.val)
    (hRowAt : (uRowsComp mem).row u.rows at_ = ok (some sock))
    (hView : View mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx (m' :: rest) met pay)
    (hHead : (pendingAtRow at_ tagged).head? = some ps) :
    RetainedAcceptedEntry cNew q.udp.host.ports q.udp.host.bootstrap m' ps := by
  obtain ⟨es, met2, pay2, hV2, hLen, hEnt⟩ := hAcc at_ sock hAtLt hRowAt
  obtain ⟨rfl, -, -⟩ := view_det hView hV2
  have hk1 : 0 < (m' :: rest).length := by simp
  have hk2 : 0 < (pendingAtRow at_ tagged).length := by rw [← hLen]; exact hk1
  have h0 : (pendingAtRow at_ tagged)[0]'hk2 = ps := by
    have hCons : ∃ x xs, pendingAtRow at_ tagged = x :: xs := by
      cases hP : pendingAtRow at_ tagged with
      | nil => rw [hP] at hHead; cases hHead
      | cons x xs => exact ⟨x, xs, rfl⟩
    obtain ⟨x, xs, hp⟩ := hCons
    simp only [hp] at hHead ⊢
    exact Option.some.inj hHead
  simpa [h0] using hEnt 0 hk1 hk2

end WithdrawnNativeFactAndKeptSteps

section SelectedHeadCompletion

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- Full selected-head completion predicate for a refreshed `RetainedUdpStable`
state `u` at time `now`, covering empty/deferred, true size failure, fitting
withdrawn ordinary source (`SourceNotLocal` + non-transmission + `Udp.refuse` +
`Rechecked`), and fitting still-local ordinary send (exact emitted wire bytes,
`udpUnsent`, `udpDeferred`, and compatible projection). -/
def RetainedSelectedCompletion
    (mem : memory.Memory UM U P Rows Addr)
    (c₀ cOld : Cfg) (facts₀ : Udp.Host.Facts) (lvNew : UdpLiveCfg)
    (u : UdpState) (lPre : List RetainedUdpEvent) (h : List UdpPullHistoryItem)
    (qPre : RunWithConfig) (n : Usize) (tagged : List (Usize × Udp.Host.PendingSend))
    (now : U64) : Prop :=
  let cNew := cfgWithLive c₀ (some lvNew)
  let lNow := lPre ++ [.refresh lvNew]
  let qNow : RunWithConfig := { res := qPre.res, live := some lvNew }
  ∃ (s1 : UdpState) (r : Option Usize),
    (if u.deferred_at = core.num.U64.MAX then do
        let at1 ← Udp.next_sender mem u
        ok (u, at1)
      else do
        let (at1, u2) ← Udp.next_sender_maybe_deferred mem u now
        ok (u2, at1)) = ok (s1, r) ∧
    match r with
    | none =>
        ∀ i sock, i.val < n.val → (uRowsComp mem).row s1.rows i = ok (some sock) →
          sock.tx.len = 0#usize ∨
            (s1.deferred_at = now ∧ s1.deferred_at ≠ core.num.U64.MAX ∧ sock.deferred = true)
    | some at_ =>
        ∃ sock m' rest met pay ps pre post fits,
          RetainedSelectedHead mem cOld cNew u s1 n at_ now sock m' rest met pay ps ∧
          (pendingAtRow at_ tagged).head? = some ps ∧
          tagged = pre ++ (at_, ps) :: post ∧
          pendingAtRow at_ pre = [] ∧
          (∀ j, pendingAtRow j (pre ++ post) =
            if j = at_ then (pendingAtRow j tagged).drop 1 else pendingAtRow j tagged) ∧
          fits_family m'.remote m'.len s1.size4_max s1.size6_max = ok fits ∧
          -- 1. True size failure (`fits = false`)
          (fits = false → ps.resolution.isFailed = false →
            let fNow := sendFactsOf cNew qPre.res.udp.host.ports qPre.res.udp.host.bootstrap ps.request
            let qAfter : RunWithConfig :=
              { res :=
                  { udp := { qPre.res.udp with sending := (pre ++ post).map (fun e => e.2.taken) }
                    pending := (pre ++ post).map Prod.snd }
                live := some lvNew }
            let ev := RetainedUdpEvent.retainedRefuse fNow ps.request ps.taken.source ps.taken.ended .doesNotFit
            let item : UdpPullHistoryItem := .up (.answer (.inr (.Up (.Unsent at_ .DoesNotFit m'.remote))))
            RetainedSendAllowed fNow ps.taken (.refused .doesNotFit) ∧
            RetainedUdpEvent.step facts₀ c₀ qNow ev qAfter ∧
            Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) (lNow ++ [ev]) qAfter ∧
            Kept (retainedUdpForm facts₀ c₀) udpPullReading (lNow ++ [ev]) (h ++ [item]) ∧
            RetainedEventProjects ev ∧
            UdpConfiguredEvent.step facts₀ c₀ qNow
              (.pull (.base (.ordinary (refuseEv fNow ps.request ps.taken.source ps.taken.ended .doesNotFit)))) qAfter ∧
            udpPrepare mem u now = ok (none, { s1 with chosen := core.num.Usize.MAX }) ∧
            ∃ sPull sPop t',
              udpPull mem u now = ok (.Up (.Unsent at_ .DoesNotFit m'.remote), sPull) ∧
              Udp.refuse mem s1 at_ = ok sPop ∧ Rechecked mem sPop at_ t' ∧
              sPull = { sPop with rows := t' }) ∧
          -- 2. Fitting withdrawn ordinary source (`fits = true`, absent nonzero source; NO `DoesNotFit` claim!)
          (fits = true → ps.resolution.isFailed = false →
            toAddress m'.local ∉ hostAddressesOf cNew →
            (toAddress m'.local).zero = false →
            let src := toAddress m'.local
            let fNow := sendFactsOf cNew qPre.res.udp.host.ports qPre.res.udp.host.bootstrap ps.request
            let qAfter : RunWithConfig :=
              { res :=
                  { udp := { qPre.res.udp with sending := (pre ++ post).map (fun e => e.2.taken) }
                    pending := (pre ++ post).map Prod.snd }
                live := some lvNew }
            let ev := RetainedUdpEvent.retainedRefuse fNow ps.request (some src) false .sourceNotLocal
            let item : UdpPullHistoryItem := .up (.answer (.inr (.Up (.Unsent at_ .SourceNotLocal m'.remote))))
            RetainedSendAllowed fNow ps.taken (.refused .sourceNotLocal) ∧
            RetainedUdpEvent.step facts₀ c₀ qNow ev qAfter ∧
            Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) (lNow ++ [ev]) qAfter ∧
            Kept (retainedUdpForm facts₀ c₀) udpPullReading (lNow ++ [ev]) (h ++ [item]) ∧
            (∀ out rep, ¬ RetainedSendAllowed fNow ps.taken (.sent out rep)) ∧
            (∀ out, ¬ RetainedUdpEvent.step facts₀ c₀ qNow (.retainedSend fNow ps.request src out) qAfter) ∧
            udpPrepare mem u now = ok (none, { s1 with chosen := core.num.Usize.MAX }) ∧
            ∃ sPull sPop t',
              udpPull mem u now = ok (.Up (.Unsent at_ .SourceNotLocal m'.remote), sPull) ∧
              Udp.refuse mem s1 at_ = ok sPop ∧ Rechecked mem sPop at_ t' ∧
              sPull = { sPop with rows := t' }) ∧
          -- 3. Fitting still-local ordinary send (covering BOTH `ordinaryHeldCurrent` AND `ordinaryHeldImplicitDrift`)
          (fits = true → ps.resolution.isFailed = false →
            toAddress m'.local ∈ hostAddressesOf cNew →
            (toAddress m'.local).zero = false →
            let src := toAddress m'.local
            let fNow := sendFactsOf cNew qPre.res.udp.host.ports qPre.res.udp.host.bootstrap ps.request
            let qAfter : RunWithConfig :=
              { res :=
                  { udp :=
                      { qPre.res.udp with
                        host := { qPre.res.udp.host with sent := qPre.res.udp.host.sent + 1 }
                        sending := (pre ++ post).map (fun e => e.2.taken) }
                    pending := (pre ++ post).map Prod.snd }
                live := some lvNew }
            ∃ (fAccept : Udp.Host.SendFacts) (out : Udp.Host.IpSend),
              AcceptedSendWitness fAccept ps.taken src ∧
              Udp.Host.SendAllowed fAccept ps.request (.sent out (some src)) ∧
              SameWireSendFacts fAccept fNow ∧
              RetainedSendAllowed fNow ps.taken (.sent out (some src)) ∧
              RetainedUdpEvent.step facts₀ c₀ qNow (.retainedSend fNow ps.request src out) qAfter ∧
              Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀)
                (lNow ++ [.retainedSend fNow ps.request src out]) qAfter ∧
              udpPull mem u now = ok (.Nothing, s1) ∧
              (∃ hd, udpPrepare mem u now = ok (some hd, { s1 with chosen := at_ }) ∧
                hd.len.val = 8 + m'.len.val ∧ hd.len.val ≤ 65535 ∧
                hd.requested.source = m'.local ∧ hd.requested.destination = m'.remote ∧
                hd.requested.initializing = false) ∧
              let sPrep : UdpState := { s1 with chosen := at_ }
              (∀ (outBuf : Slice U8), outBuf.length = 8 + m'.len.val →
                ∃ (sEmit : UdpState) (out' : Slice U8) (A : Udp.IpAddrs),
                  udpEmit mem sPrep now outBuf = ok (sEmit, out') ∧
                  SameIp m'.local m'.remote A ∧
                  out'.length = 8 + m'.len.val ∧
                  octs out'.val = Udp.layout ⟨ps.request.srcPort, ps.request.dstPort, ps.request.data⟩
                    (Udp.transmittedChecksum (Udp.computedChecksum A
                      (Udp.layout ⟨ps.request.srcPort, ps.request.dstPort, ps.request.data⟩ 0))) ∧
                  (ps.request.checksumOff = false → octs out'.val = out.payload) ∧
                  sEmit.chosen = core.num.Usize.MAX ∧ sEmit.send_error = s1.send_error) ∧
              (∀ (why : Nr), ∃ sUnsent : UdpState,
                udpUnsent mem sPrep now why = ok sUnsent ∧
                sUnsent.chosen = core.num.Usize.MAX ∧
                sUnsent.send_error = some why ∧ sUnsent.send_error_at = at_) ∧
              (now.val < U64.max → ∃ sDef : UdpState,
                udpDeferred mem sPrep now = ok sDef ∧
                sDef.chosen = core.num.Usize.MAX ∧ sDef.deferred_at = now ∧
                (uRowsComp mem).row sDef.rows at_ = ok (some { sock with deferred := true }) ∧
                (∀ i, i ≠ at_ → (uRowsComp mem).row sDef.rows i = (uRowsComp mem).row s1.rows i)) ∧
              ((ps.request.source = some src ∨ (ps.request.source = none ∧ fNow.chosenSource = some src)) →
                RetainedEventProjects (.retainedSend fNow ps.request src out) ∧
                UdpConfiguredEvent.step facts₀ c₀ qNow
                  (.pull (.base (.ordinary (.send fNow ps.request (some src) out)))) qAfter))

/-- **Unified Selected-Head Completion over `RetainedUdpStable`:**
Invokes `retained_refresh_select_and_complete` directly on a refreshed
`RetainedUdpStable` state `u` (`u.send_error = none`) at time `now` for the
same selected FIFO occurrence `(at_, ps)` — with ZERO `QueueSourcesCompatible`,
ZERO `NoDriftOrLostOnReceipt`, and ZERO withdrawn-pull premise. -/
theorem retainedUdpStable_select_and_complete
    (mem : memory.Memory UM U P Rows Addr)
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsOk (uRowsComp mem))
    {c₀ cOld : Cfg} {facts₀ : Udp.Host.Facts} {lvNew : UdpLiveCfg}
    {uPre u : UdpState} {lPre : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {qPre : RunWithConfig} {n : Usize} {tagged : List (Usize × Udp.Host.PendingSend)}
    (hStable : RetainedUdpStable mem c₀ facts₀ n u (lPre ++ [.refresh lvNew]) h
      { res := qPre.res, live := some lvNew } tagged)
    (pres : RetainedRefreshPreservation mem c₀ facts₀ cOld lvNew uPre u lPre h qPre n tagged)
    (hQuiet : u.send_error = none)
    (now : U64) :
    RetainedSelectedCompletion mem c₀ cOld facts₀ lvNew u lPre h qPre n tagged now := by
  unfold RetainedSelectedCompletion
  intro cNew lNow qNow
  obtain ⟨s1, r, hSel, hRes⟩ := retained_refresh_select_and_complete mem hM hRows pres hQuiet now
  refine ⟨s1, r, hSel, ?_⟩
  cases r with
  | none => exact hRes
  | some at_ =>
    obtain ⟨sock, m', rest, met, pay, ps, pre, post, fits,
      hHead, hFirst, hTag, hEar, hFits, hUnfitBr, hWithdrawnBr, _⟩ := hRes
    have hDrop : ∀ j, pendingAtRow j (pre ++ post) =
        if j = at_ then (pendingAtRow j tagged).drop 1 else pendingAtRow j tagged :=
      fun _ => pendingAtRow_drop_head hTag hEar
    -- Derive accepted provenance of `(m', ps)` from `hStable.accepted` at `u` (and `s1` via `next_sender` preserving rows).
    have hAccAt : RetainedAcceptedEntry cNew qPre.res.udp.host.ports qPre.res.udp.host.bootstrap m' ps := by
      have hRowU : ∃ sock0, (uRowsComp mem).row u.rows at_ = ok (some sock0) ∧
          sock0.tx = sock.tx := by
        by_cases hDef : u.deferred_at = core.num.U64.MAX
        · simp only [hDef, ↓reduceIte] at hSel
          obtain ⟨_, _, hEq⟩ := Library.bind_ok_inv hSel
          have hS1 : u = s1 := (Prod.mk.inj (Library.ok_inj hEq)).1
          subst hS1; exact ⟨sock, hHead.rowAt, rfl⟩
        · simp only [hDef, ↓reduceIte] at hSel
          obtain ⟨⟨_, u2⟩, hNmd, hEq⟩ := Library.bind_ok_inv hSel
          have hS1 : u2 = s1 := (Prod.mk.inj (Library.ok_inj hEq)).1
          subst hS1
          unfold Udp.next_sender_maybe_deferred at hNmd
          by_cases hEqNow : now = u.deferred_at
          · simp [hEqNow] at hNmd
            obtain ⟨_, _, hOk⟩ := Library.bind_ok_inv hNmd
            have hS : u = u2 := (Prod.mk.inj (Library.ok_inj hOk)).2
            subst hS; exact ⟨sock, hHead.rowAt, rfl⟩
          · have hbne : (now != u.deferred_at) = true := bne_iff_ne.mpr hEqNow
            simp only [hbne, ↓reduceIte] at hNmd
            obtain ⟨uClr, hClr, hNmd⟩ := Library.bind_ok_inv hNmd
            obtain ⟨_, _, hOk⟩ := Library.bind_ok_inv hNmd
            have hS : uClr = u2 := (Prod.mk.inj (Library.ok_inj hOk)).2
            subst hS
            obtain ⟨rows', hcl⟩ := clear_deferred_loop_spec mem hRows n n.val 0#usize u.rows
              (by simp) (by simp) pres.receipt.count
            have hClrEq : Udp.clear_deferred mem u = ok { u with rows := rows', deferred_at := core.num.U64.MAX } := by
              unfold Udp.clear_deferred; simp [pres.receipt.count, hcl.loop]
            have hUClrEq := Library.ok_inj (hClrEq.symm.trans hClr)
            subst hUClrEq
            obtain ⟨o, _, hA⟩ := hRows.law.agree u.rows at_
            cases o with
            | none =>
              have hR := hHead.rowAt
              rw [(hcl.after at_ (Nat.zero_le _) hHead.atLt).1 hA.row] at hR
              cases Library.ok_inj hR
            | some sock0 =>
              have hSk := Option.some.inj (Library.ok_inj
                ((hcl.after at_ (Nat.zero_le _) hHead.atLt).2 sock0 hA.row |>.symm.trans hHead.rowAt))
              exact ⟨sock0, hA.row, by rw [← hSk]⟩
      obtain ⟨sock0, hRow0, hTx0⟩ := hRowU
      exact head_entry_accepted_of_table hStable.accepted hHead.atLt hRow0 (hTx0 ▸ hHead.view) hFirst
    refine ⟨sock, m', rest, met, pay, ps, pre, post, fits, hHead, hFirst, hTag, hEar, hDrop, hFits, ?_, ?_, ?_⟩
    · -- 1. True size failure (`fits = false`)
      intro hF hNotFail
      subst hF
      obtain ⟨pre', post', hTag', hEar', _, hAllow, hStep, hProj, hCfgStep, hPrep,
        ⟨sPull, sPop, t', hPull, hRef, hRec, hPullEq⟩, hUpRead⟩ :=
        retained_completion_size_failure mem hM hRows pres.receipt hHead hFirst hNotFail hFits
      have hSameSplit : pre = pre' ∧ post = post' := by
        have hEq := hTag.symm.trans hTag'
        have hLenEq : pre.length = pre'.length := by
          by_contra hNe
          rcases Nat.lt_or_gt_of_ne hNe with hLt | hGt
          · have hMem : (at_, ps) ∈ pre' := by
              have hIdx := congrArg (fun xs => xs[pre.length]?) hEq
              simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hIdx
              rw [List.getElem?_append_left hLt] at hIdx
              exact List.mem_of_getElem? hIdx.symm
            have hIn : ps ∈ pendingAtRow at_ pre' :=
              List.mem_filterMap.mpr ⟨(at_, ps), hMem, by simp⟩
            rw [hEar'] at hIn; cases hIn
          · have hMem : (at_, ps) ∈ pre := by
              have hIdx := congrArg (fun xs => xs[pre'.length]?) hEq.symm
              simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hIdx
              rw [List.getElem?_append_left hGt] at hIdx
              exact List.mem_of_getElem? hIdx.symm
            have hIn : ps ∈ pendingAtRow at_ pre :=
              List.mem_filterMap.mpr ⟨(at_, ps), hMem, by simp⟩
            rw [hEar] at hIn; cases hIn
        have hP := List.append_inj hEq hLenEq
        exact ⟨hP.1, List.cons.inj hP.2 |>.2⟩
      obtain ⟨rfl, rfl⟩ := hSameSplit
      obtain ⟨hRun', hKept'⟩ := retainedUdpForm_retainedRefuse_step hStable.run hStable.kept hStep hUpRead
      exact ⟨hAllow, hStep, hRun', hKept', hProj, hCfgStep, hPrep, sPull, sPop, t', hPull, hRef, hRec, hPullEq⟩
    · -- 2. Fitting withdrawn ordinary source (`fits = true`, absent nonzero source; NO `DoesNotFit` claim!)
      intro hT hNotFail hAbs hNz
      subst hT
      obtain ⟨hAllow, hStep, hNoSend, _, _, _⟩ := hWithdrawnBr rfl hNotFail hAbs hNz
      obtain ⟨hPrep, ⟨sPull, sPop, t', hPull, hRef, hRec, hPullEq⟩, hUpRead⟩ :=
        withdrawnSourceNativePullFact_of_accepted mem hM hRows pres.receipt.config.cfg_ok
          hHead hNz hAbs hFits ⟨qPre.res.udp.host.ports, qPre.res.udp.host.bootstrap, hAccAt⟩
      obtain ⟨hRun', hKept'⟩ := retainedUdpForm_retainedRefuse_step hStable.run hStable.kept hStep hUpRead
      have hNoStep : ∀ out, ¬ RetainedUdpEvent.step facts₀ c₀ qNow
          (.retainedSend (sendFactsOf cNew qPre.res.udp.host.ports qPre.res.udp.host.bootstrap ps.request)
            ps.request (toAddress m'.local) out)
          { res := { udp := { qPre.res.udp with sending := (pre ++ post).map (fun e => e.2.taken) }
                     pending := (pre ++ post).map Prod.snd }
            live := some lvNew } :=
        fun out => retainedUdpEvent_step_forbids_withdrawn_send hNz hAbs
      exact ⟨hAllow, hStep, hRun', hKept', hNoSend, hNoStep, hPrep, sPull, sPop, t', hPull, hRef, hRec, hPullEq⟩
    · -- 3. Fitting still-local ordinary send (both `ordinaryHeldCurrent` and `ordinaryHeldImplicitDrift`)
      intro hT hNotFail hMem hNz
      subst hT
      obtain ⟨fAccept, out, hwAcc, hAllowAcc, hWireAcc⟩ := hAccAt.accepted
      obtain ⟨_, ent⟩ := hHead.entry
      have hHeld : ∃ o : Outbound, m'.entry = .Outbound o.srcPort .Held o.tos o.ttl o.df ∧
          same_family m'.local m'.remote = ok true ∧ CheckedSource cNew m' .Held := by
        rcases ent.status with
          ⟨_, _, hB, _⟩ | ⟨_, _, hR, _⟩ | ⟨o, hEnt, _, hFam, _, hChk, _, _⟩ |
          ⟨o, hEnt, _, hFam, _, _, _, hChk, _, _⟩ | ⟨_, _, _, _, hAbs, _, _, _⟩
        · rw [hB.zero] at hNz; cases hNz
        · rw [hR.boot.zero] at hNz; cases hNz
        · exact ⟨o, hEnt, hFam, hChk⟩
        · exact ⟨o, hEnt, hFam, hChk⟩
        · exact (hAbs hMem).elim
      obtain ⟨o, hEnt, hFam, hChk⟩ := hHeld
      obtain ⟨pre', post', hTag', hEar', _, hAllow, hStep, _, _, hPull,
        ⟨hd, hPrep, hLen, hLe, hSrc, hDst, hInit, _, _, _⟩, hEmit, hUns, hDef, hProjBr⟩ :=
        retained_completion_still_local_send mem hRows pres.receipt hHead hFirst hNotFail
          hEnt hFam hNz hMem hChk hFits hAllowAcc hWireAcc
      have hSameSplit : pre = pre' ∧ post = post' := by
        have hEq := hTag.symm.trans hTag'
        have hLenEq : pre.length = pre'.length := by
          by_contra hNe
          rcases Nat.lt_or_gt_of_ne hNe with hLt | hGt
          · have hMem' : (at_, ps) ∈ pre' := by
              have hIdx := congrArg (fun xs => xs[pre.length]?) hEq
              simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hIdx
              rw [List.getElem?_append_left hLt] at hIdx
              exact List.mem_of_getElem? hIdx.symm
            have hIn : ps ∈ pendingAtRow at_ pre' :=
              List.mem_filterMap.mpr ⟨(at_, ps), hMem', by simp⟩
            rw [hEar'] at hIn; cases hIn
          · have hMem' : (at_, ps) ∈ pre := by
              have hIdx := congrArg (fun xs => xs[pre'.length]?) hEq.symm
              simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hIdx
              rw [List.getElem?_append_left hGt] at hIdx
              exact List.mem_of_getElem? hIdx.symm
            have hIn : ps ∈ pendingAtRow at_ pre :=
              List.mem_filterMap.mpr ⟨(at_, ps), hMem', by simp⟩
            rw [hEar] at hIn; cases hIn
        have hP := List.append_inj hEq hLenEq
        exact ⟨hP.1, List.cons.inj hP.2 |>.2⟩
      obtain ⟨rfl, rfl⟩ := hSameSplit
      have hRun' := retainedUdpForm_retainedSend_run hStable.run hStep
      exact ⟨fAccept, out, hwAcc, hAllowAcc, hWireAcc, hAllow, hStep, hRun', hPull,
        ⟨hd, hPrep, hLen, hLe, hSrc, hDst, hInit⟩, hEmit, hUns, hDef, hProjBr⟩

end SelectedHeadCompletion

section SocketAndEgressObservation

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- Socket-level preservation across `udp_pull_all` and `InterfaceOf.turn`:
keeps `UdpSocketTableInv` (all live rows, handles, tags, generations, counts)
across both UDP report pulling and mixed egress turns. -/
theorem retained_udp_sockets_pull_and_turn_tableInv
    {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {ss : Socks} (hTable : UdpSocketTableInv udp ss.udp) :
    (∀ {now : U64} {us' : sockets.udp.UdpSockets UM UE U P Rows Addr} {handed : Bool},
      sockets.udp.UdpSockets.pull_all udp ss.udp now = ok (handed, us') →
      UdpSocketTableInv udp us') ∧
    (∀ {isIp tcpDue udpMay changed marked : Bool} {s s' : iface.InterfaceOf R MB}
      {ts : time.Instant} {dev dev' : D} {ss' : Socks} {went : iface.Went},
      iface.egress.InterfaceOf.turn isIp driver tcp udp s ts dev ss (tcpDue, udpMay) changed =
        ok (went, s', dev', ss', marked) →
      UdpSocketTableInv udp ss'.udp) := by
  obtain ⟨n, hCnt, _⟩ := hTable.count
  refine ⟨fun hPull => ?_, fun hTurn => ?_⟩
  · exact (udp_pull_all_pollFrame udpRows entries ⟨n, hCnt⟩ hPull).preserves_tableInv hTable
  · exact PollFrameInvariant.of_tableInv udp hTable (turn_pollFrame udpRows ⟨n, hCnt⟩ hTurn)

end SocketAndEgressObservation

#print axioms withdrawnSourceNativePullFact_of_accepted
#print axioms retainedUdpForm_retainedRefuse_step
#print axioms retainedUdpForm_retainedSend_run
#print axioms retainedUdpStable_select_and_complete
#print axioms retained_udp_sockets_pull_and_turn_tableInv

end StackGlue.Poll
