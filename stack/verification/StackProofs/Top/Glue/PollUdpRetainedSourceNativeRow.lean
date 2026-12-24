import StackProofs.Top.Glue.PollUdpConfiguredSync
import StackProofs.Top.Glue.UdpStackHolds

/-! Per-row native retained-source readback for `Socket.check_source` and
`Queue.check_sources` without assuming `QueueSourcesCompatible` at the target.

Proves the exact equivalence between the native source-check cache
(`UdpEffect.holdsOf`, `UdpEffect.checkOf`) and `hostAddressesOf cNew` under
`CfgOk cNew`, defines the 5-way pointwise `RetainedSendStatus` and positional
`RetainedSendEntry` / `RetainedRowReceipt` receipts, and lifts per-row
`UdpQueue.SameBut` and `StrictRechecked` readback across `Socket.check_source`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section RetainedSourceRowReadback

variable {UM U P Rows Addr : Type}

/-- Exact equivalence between `UdpEffect.checkOf = .Held` and `hostAddressesOf c`
for every nonzero local address under `CfgOk c`. -/
theorem checkOf_held_iff_mem_hostAddressesOf {c : Cfg} (hOk : CfgOk c)
    {l : fictionet_core.addresses.Address} (hNonzero : (toAddress l).zero = false) :
    UdpEffect.checkOf c.s4 c.s6 c.addrs l = .Held ↔ toAddress l ∈ hostAddressesOf c := by
  have hCheck : UdpEffect.checkHeld c.s4 c.s6 c.addrs l = UdpEffect.holdsOf c.s4 c.s6 c.addrs l := by
    cases l with
    | V4 u => simp [UdpEffect.checkHeld, v4_ne_zero_of_zero_false hNonzero]
    | V6 u => simp [UdpEffect.checkHeld, v6_ne_zero_of_zero_false hNonzero]
  rw [← holdsOf_iff_mem_hostAddressesOf hOk, ← hCheck]
  unfold UdpEffect.checkOf
  cases UdpEffect.checkHeld c.s4 c.s6 c.addrs l <;> simp

/-- Exact equivalence between `UdpEffect.checkOf = .Unchecked` and absence from
`hostAddressesOf c` for every nonzero local address under `CfgOk c`. -/
theorem checkOf_unchecked_iff_not_mem_hostAddressesOf {c : Cfg} (hOk : CfgOk c)
    {l : fictionet_core.addresses.Address} (hNonzero : (toAddress l).zero = false) :
    UdpEffect.checkOf c.s4 c.s6 c.addrs l = .Unchecked ↔ toAddress l ∉ hostAddressesOf c := by
  rw [← checkOf_held_iff_mem_hostAddressesOf hOk hNonzero]
  unfold UdpEffect.checkOf
  cases UdpEffect.checkHeld c.s4 c.s6 c.addrs l <;> simp

/-- A nonzero local address absent from `hostAddressesOf c` fails `source_ok`. -/
theorem source_ok_false_of_not_mem_hostAddressesOf {c : Cfg}
    {l r : fictionet_core.addresses.Address} (hNonzero : (toAddress l).zero = false)
    (hAbsent : toAddress l ∉ hostAddressesOf c) :
    source_ok l r c.s4 c.s6 = ok false := by
  cases l with
  | V4 u =>
    have hne0 := v4_ne_zero_of_zero_false hNonzero
    have hneS4 : core.num.U32.from_be_bytes u ≠ c.s4 := by
      intro hEq; apply hAbsent
      have hS4ne : c.s4 ≠ 0#u32 := hEq ▸ hne0
      exact (mem_hostAddressesOf_v4 c u).2 (Or.inl ⟨hS4ne, hEq⟩)
    cases r with
    | V4 _ => unfold source_ok; simp [lift, hne0, hneS4, UdpEffect.group4_eq]
    | V6 _ => unfold source_ok; rfl
  | V6 u =>
    have hne0 := v6_ne_zero_of_zero_false hNonzero
    have hneS6 : core.num.U128.from_be_bytes u ≠ c.s6 := by
      intro hEq; apply hAbsent
      have hS6ne : c.s6 ≠ 0#u128 := hEq ▸ hne0
      exact (mem_hostAddressesOf_v6 c u).2 (Or.inl ⟨hS6ne, hEq⟩)
    cases r with
    | V4 _ => unfold source_ok; rfl
    | V6 _ => unfold source_ok; simp [lift, hne0, hneS6, UdpEffect.group6_eq]

/-- A source accepted by the ordinary send path is named and its native
enqueue marks it as held. -/
theorem accepted_named_source_check {c : Cfg} {loc dst : fictionet_core.addresses.Address}
    {A : Udp.IpAddrs} (hCfg : CfgOk c) (hSource : SourceFacts c loc dst A) :
    namedSource loc = true ∧ UdpEffect.checkOf c.s4 c.s6 c.addrs loc = .Held := by
  refine ⟨?_, (checkOf_held_iff_mem_hostAddressesOf hCfg hSource.not_zero).mpr hSource.host⟩
  have hHost := hSource.host
  have hGroup := hSource.not_group
  obtain ⟨g, hRun, hg⟩ := group_spec loc
  rw [hGroup] at hg
  subst g
  cases loc with
  | V4 a =>
    have hn : core.num.U32.from_be_bytes a ≠ 0#u32 := by
      rcases (mem_hostAddressesOf_v4 c a).mp hHost with ⟨hn, hEq⟩ | ⟨hn, _⟩
      · rw [hEq]
        exact hn
      · exact hn
    simp only [lift, bind_ok, UdpEffect.group4_eq, Result.ok.injEq] at hRun
    simp [namedSource, hn, hRun]
  | V6 a =>
    have hn : core.num.U128.from_be_bytes a ≠ 0#u128 := by
      rcases (mem_hostAddressesOf_v6 c a).mp hHost with ⟨hn, hEq⟩ | ⟨hn, _⟩
      · rw [hEq]
        exact hn
      · exact hn
    simp only [lift, bind_ok, UdpEffect.group6_eq, Result.ok.injEq] at hRun
    simp [namedSource, hn, hRun]

/-- Any active bootstrap send (`bootSendOf .Acquiring = true`) is same-family. -/
theorem same_family_of_bootSend {l r : fictionet_core.addresses.Address}
    (hb : bootSendOf .Acquiring l r = true) : same_family l r = ok true := by
  cases l <;> cases r <;> simp [bootSendOf, same_family] at hb ⊢

/-- The entry `m` of a send queue names a source the layer checked when it took the send. The settings
of now may no longer pick or hold it. -/
structure NamedQueued (m : Meta) (check : SourceCheck) : Prop where
  specified : check ≠ .Unspecified
  not_revoked : check ≠ .Revoked
  family : same_family m.local m.remote = ok true
  not_zero : (toAddress m.local).zero = false
  named : namedSource m.local = true

/-- `OutboundOk` without what the settings of now say of the source. -/
structure QueuedOutbound (c : Cfg) (m : Meta) (req : Udp.Host.SendRequest) (o : Outbound) : Prop where
  entry : m.entry = .Outbound o.srcPort o.check o.tos o.ttl o.df
  src_port : o.srcPort.val = req.srcPort
  tos : o.tos.val = Udp.Host.sendTos req.tos
  ttl : o.ttl.map (fun t => (⟨t.bv⟩ : UInt8)) = req.ttl
  df : Udp.Host.udpDfMode o.df = req.dfMode
  source : NamedQueued m o.check ∨ BootSource c m req o.check ∨ RevokedSource c m req o.check

/-- `SendOf` without what the settings of now say of the source: the entry `m` stands for the taken send
`p` at the source reported for it, which the request names if it names one. -/
structure QueuedSendOf (c : Cfg) (pay : List U8) (m : Meta) (p : Udp.Host.Taken) : Prop where
  outbound : ∃ o : Outbound, QueuedOutbound c m p.req o
  destination : toAddress m.remote = p.req.destination
  dst_port : m.port.val = p.req.dstPort
  data : octs (octetsOf pay m) = p.req.data
  no_options : p.req.options = [] ∧ p.req.receiverLimit = none
  reported : p.source = some (toAddress m.local)
  asked : ∀ a, p.req.source = some a → a = toAddress m.local
  fits : m.len.val + 8 ≤ Udp.maxLength
  ended : p.ended = revokedEntry m

/-- A send at the source the settings give is a queued one. -/
theorem QueuedSendOf.of_sendOf {c : Cfg} {pay : List U8} {m : Meta} {p : Udp.Host.Taken}
    (valid : CfgOk c) (send : SendOf c pay m p) : QueuedSendOf c pay m p := by
  obtain ⟨o, ho⟩ := send.outbound
  refine ⟨⟨o, ho.entry, ho.src_port, ho.tos, ho.ttl, ho.df, ho.source.imp_left fun checked => ?_⟩,
    send.destination, send.dst_port, send.data, send.no_options, send.reported, fun a named => ?_,
    send.fits, send.ended⟩
  · obtain ⟨_, facts⟩ := src_facts (checked.held.imp id And.left) checked.resolved
    refine ⟨checked.specified, checked.not_revoked, ?_, facts.not_zero,
      (accepted_named_source_check valid facts).1⟩
    rcases checked.held with held | ⟨other, -⟩
    · revert held; unfold source_ok
      rcases m.local with x | x <;> rcases m.remote with y | y <;> simp [same_family]
    · exact (check_held_of_other c.s4 c.s6 c.addrs m.local m.remote other).2
  · have picked := send.source
    simpa [Udp.Host.sendSource, named] using picked

/-- Only the bootstrap permission of the settings matters. -/
theorem QueuedSendOf.with_settings {c c' : Cfg} {pay : List U8} {m : Meta} {p : Udp.Host.Taken}
    (boot : c'.boot = c.boot) (send : QueuedSendOf c pay m p) : QueuedSendOf c' pay m p := by
  obtain ⟨o, ho⟩ := send.outbound
  refine { send with outbound := ⟨o, { ho with source := ?_ }⟩ }
  rcases ho.source with named | active | revoked
  · exact .inl named
  · exact .inr (.inl { active with acquiring := boot.trans active.acquiring })
  · exact .inr (.inr { revoked with boot := { revoked.boot with acquiring := boot.trans revoked.boot.acquiring } })

/-- A row of the table with the sends `pending` queued on it, each at its reported source. -/
structure QueuedRow (mem : memory.Memory UM U P Rows Addr) (c : Cfg) (q : Udp.Host.Run) (ups : List Up')
    (j : Usize) (sock : Socket U P) (pending : List Udp.Host.PendingSend) : Prop where
  handle : handlePort ups j = if sock.port = 0#u16 then nullPort else portOfSock sock
  rx : ∃ es met pay, RxQueue mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsRefSelf_PayloadSliceU8Inst c q.host.held sock es met pay
  tx : ∃ es met pay, View mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay ∧ c.cap ≤ pay.length ∧
    List.Forall₂ (fun m ps => QueuedSendOf c pay.val m ps.taken) es pending

/-- A row whose sends have the source the settings give is a queued one. -/
theorem QueuedRow.of_row {mem : memory.Memory UM U P Rows Addr} {c : Cfg} (valid : CfgOk c)
    {q : Udp.Host.Run} {ups : List Up'} {j : Usize} {sock : Socket U P} {pending : List Udp.Host.PendingSend}
    (row : Row mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      c q ups j sock (pending.map Udp.Host.PendingSend.taken)) : QueuedRow mem c q ups j sock pending :=
  let ⟨es, met, pay, tx⟩ := row.tx
  ⟨row.handle, row.rx, es, met, pay, tx.view, tx.cap,
    (List.forall₂_map_right_iff.mp tx.sends).imp fun _ _ send => .of_sendOf valid send⟩

/-- Pointwise current-source classification of a queued send entry `m'` after
`Udp.check_sources` against target configuration `cNew`, keeping both bootstrap
modes explicit and preserving historical addresses for implicit-source requests
whose address remains held under a different default. -/
inductive RetainedSendStatus (cOld cNew : Cfg) (m' : Meta) (ps : Udp.Host.PendingSend) : Prop where
  | bootstrapActive (o : Outbound)
      (hEntry : m'.entry = .Outbound o.srcPort .Unspecified o.tos o.ttl o.df)
      (hBoot : BootSource cNew m' ps.request .Unspecified)
      (hNotEnded : ps.taken.ended = false)
  | bootstrapRevoked (o : Outbound)
      (hEntry : m'.entry = .Outbound o.srcPort .Revoked o.tos o.ttl o.df)
      (hRev : RevokedSource cNew m' ps.request .Revoked)
      (hEnded : ps.taken.ended = true)
  | ordinaryHeldCurrent (o : Outbound)
      (hEntry : m'.entry = .Outbound o.srcPort .Held o.tos o.ttl o.df)
      (hNonzero : (toAddress m'.local).zero = false)
      (hFam : same_family m'.local m'.remote = ok true)
      (hMem : toAddress m'.local ∈ hostAddressesOf cNew)
      (hChecked : CheckedSource cNew m' .Held)
      (hSendSrc : Udp.Host.sendSource (sendFactsOf cNew [] [] ps.request) ps.request = some (toAddress m'.local))
      (hNotEnded : ps.taken.ended = false)
  | ordinaryHeldImplicitDrift (o : Outbound)
      (hEntry : m'.entry = .Outbound o.srcPort .Held o.tos o.ttl o.df)
      (hNonzero : (toAddress m'.local).zero = false)
      (hFam : same_family m'.local m'.remote = ok true)
      (hReqNone : ps.request.source = none)
      (hMem : toAddress m'.local ∈ hostAddressesOf cNew)
      (hDrift : (sendFactsOf cNew [] [] ps.request).chosenSource ≠ some (toAddress m'.local))
      (hChecked : CheckedSource cNew m' .Held)
      (hResolved : resolved m'.local cNew.s4 cNew.s6 = ok m'.local)
      (hNotEnded : ps.taken.ended = false)
  | ordinaryLost (o : Outbound)
      (hEntry : m'.entry = .Outbound o.srcPort o.check o.tos o.ttl o.df)
      (hNonzero : (toAddress m'.local).zero = false)
      (hFam : same_family m'.local m'.remote = ok true)
      (hAbsent : toAddress m'.local ∉ hostAddressesOf cNew)
      (hCheck : UdpEffect.checkOf cNew.s4 cNew.s6 cNew.addrs m'.local = .Unchecked ∧
        (o.check = .Unchecked ∨ o.check = .Withdrawn))
      (hSourceOk : source_ok m'.local m'.remote cNew.s4 cNew.s6 = ok false)
      (hNotEnded : ps.taken.ended = false)

/-- Positional TX entry readback across `Udp.check_sources`, pairing the
pre-check `m` and post-check `m'` metadata with the unchanged payload buffer
`pay` and pending send `ps`. -/
structure RetainedSendEntry (cOld cNew : Cfg) (pay : List U8) (m m' : Meta)
    (ps : Udp.Host.PendingSend) : Prop where
  sameBut : UdpQueue.SameBut cNew.s4 cNew.s6 cNew.addrs m m'
  strict : StrictRechecked cNew.s4 cNew.s6 cNew.addrs m m'
  histSend : QueuedSendOf cOld pay m ps.taken
  localEq : m'.local = m.local
  remoteEq : m'.remote = m.remote
  portEq : m'.port = m.port
  offsetEq : m'.offset = m.offset
  lenEq : m'.len = m.len
  outbound : ∃ o : Outbound,
    m'.entry = .Outbound o.srcPort o.check o.tos o.ttl o.df ∧
    o.srcPort.val = ps.request.srcPort ∧
    o.tos.val = Udp.Host.sendTos ps.request.tos ∧
    o.ttl.map (fun t => (⟨t.bv⟩ : UInt8)) = ps.request.ttl ∧
    Udp.Host.udpDfMode o.df = ps.request.dfMode
  destination : toAddress m'.remote = ps.request.destination
  dst_port : m'.port.val = ps.request.dstPort
  data : octs (octetsOf pay m') = ps.request.data
  no_options : ps.request.options = [] ∧ ps.request.receiverLimit = none
  reported : ps.reportedSource = some (toAddress m'.local)
  fits : m'.len.val + 8 ≤ Udp.maxLength
  ended : ps.taken.ended = revokedEntry m'
  status : RetainedSendStatus cOld cNew m' ps

/-- The exact refresh pass marks a previously accepted named source when its
address disappears, keeping the other fields of the same pending send. -/
theorem RetainedSendEntry.withdrawn {cOld cNew : Cfg} {pay : List U8} {m m' : Meta}
    {ps : Udp.Host.PendingSend} (h : RetainedSendEntry cOld cNew pay m m' ps)
    {o : Outbound} (hEntry : m.entry = .Outbound o.srcPort o.check o.tos o.ttl o.df)
    (hTag : o.check = .Held ∨ o.check = .Withdrawn)
    (hNamed : namedSource m.local = true)
    (hFamily : same_family m.local m.remote = ok true)
    (hAbsent : UdpEffect.checkOf cNew.s4 cNew.s6 cNew.addrs m'.local = .Unchecked) :
    m'.entry = .Outbound o.srcPort .Withdrawn o.tos o.ttl o.df := by
  rw [h.localEq] at hAbsent
  exact h.strict.withdrawn hEntry hTag hNamed hFamily hAbsent

/-- Per-row socket readback across `Socket.check_source` without assuming target
queue-source compatibility. -/
structure RetainedRowReceipt (mem : memory.Memory UM U P Rows Addr)
    (cOld cNew : Cfg) (q : Udp.Host.Run) (ups : List Up') (j : Usize)
    (sock sock' : Socket U P) (pending : List Udp.Host.PendingSend) : Prop where
  port : sock'.port = sock.port
  address : sock'.address = sock.address
  remote : sock'.remote = sock.remote
  rx : sock'.rx = sock.rx
  deferred : sock'.deferred = sock.deferred
  bootstrap : sock'.bootstrap = sock.bootstrap
  wait_v6 : sock'.wait_v6 = sock.wait_v6
  tx_payload : sock'.tx.payload = sock.tx.payload
  tx_start : sock'.tx.start = sock.tx.start
  tx_len : sock'.tx.len = sock.tx.len
  tx_tail : sock'.tx.tail = sock.tx.tail
  checkedCache :
    match sock.address with
    | none =>
        sock'.checked4 = UdpEffect.checkOf cNew.s4 cNew.s6 cNew.addrs (.V4 (Array.repeat 4#usize 0#u8)) ∧
        sock'.checked6 = UdpEffect.checkOf cNew.s4 cNew.s6 cNew.addrs (.V6 (Array.repeat 16#usize 0#u8))
    | some (.V4 o) =>
        sock'.checked4 = UdpEffect.checkOf cNew.s4 cNew.s6 cNew.addrs (.V4 o) ∧
        sock'.checked6 = .Unchecked
    | some (.V6 o) =>
        sock'.checked4 = .Unchecked ∧
        sock'.checked6 = UdpEffect.checkOf cNew.s4 cNew.s6 cNew.addrs (.V6 o)
  handle : handlePort ups j = if sock'.port = 0#u16 then nullPort else portOfSock sock'
  rxQueue : ∃ es met pay, RxQueue mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsRefSelf_PayloadSliceU8Inst cNew q.host.held sock' es met pay
  txReadback : ∃ es es' met met' pay,
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock.tx es met pay ∧
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock'.tx es' met' pay ∧
    cNew.cap ≤ pay.length ∧
    es.length = pending.length ∧
    es'.length = pending.length ∧
    List.Forall₂ (UdpQueue.SameBut cNew.s4 cNew.s6 cNew.addrs) es es' ∧
    List.Forall₂ (StrictRechecked cNew.s4 cNew.s6 cNew.addrs) es es' ∧
    ∀ k (hk1 : k < es.length) (hk2 : k < es'.length) (hkp : k < pending.length),
      RetainedSendEntry cOld cNew pay.val es[k] es'[k] pending[k]

/-- Build a complete `RetainedSendEntry` from `StrictRechecked` and the queued send
without assuming `QueueSourcesCompatible` at `cNew`. -/
theorem retainedSendEntry_of_strictRechecked {cOld cNew : Cfg} {pay : List U8}
    {m m' : Meta} {ps : Udp.Host.PendingSend}
    (hOkNew : CfgOk cNew) (hBoot : cNew.boot = cOld.boot)
    (hRec : StrictRechecked cNew.s4 cNew.s6 cNew.addrs m m')
    (hSend : QueuedSendOf cOld pay m ps.taken) :
    RetainedSendEntry cOld cNew pay m m' ps := by
  have hSame := hRec.sameBut
  have hRec' := hRec
  unfold StrictRechecked UdpQueue.QueueRechecked at hRec'
  obtain ⟨hRest, hEnt⟩ := hRec'
  have hLoc : m'.local = m.local := by rw [hRest]
  have hRem : m'.remote = m.remote := by rw [hRest]
  have hPort : m'.port = m.port := by rw [hRest]
  have hOff : m'.offset = m.offset := by rw [hRest]
  have hLen : m'.len = m.len := by rw [hRest]
  have hOct : octetsOf pay m' = octetsOf pay m := by simp [octetsOf, hOff, hLen]
  obtain ⟨o, ho⟩ := hSend.outbound
  rw [ho.entry] at hEnt
  rcases ho.source with hcs | hbs | hrv
  · have hEnt' : ∃ sc', m'.entry = .Outbound o.srcPort sc' o.tos o.ttl o.df ∧
        (same_family m.local m.remote = ok true →
          recheckOf m.local o.check (UdpEffect.checkOf cNew.s4 cNew.s6 cNew.addrs m.local) = sc') := by
      cases hsc : o.check with
      | Unspecified => exact absurd hsc hcs.specified
      | Revoked => exact absurd hsc hcs.not_revoked
      | Unchecked | Held | Withdrawn => simpa [hsc] using hEnt
    obtain ⟨sc', hM'Ent, hChk⟩ := hEnt'
    have hsf : same_family m.local m.remote = ok true := hcs.family
    have hNotZero : (toAddress m.local).zero = false := hcs.not_zero
    have hNotEnded : ps.taken.ended = false := by
      rw [hSend.ended]; exact (revokedEntry_false ho.entry hcs.not_revoked).symm
    have hScEq : sc' =
        recheckOf m.local o.check (UdpEffect.checkOf cNew.s4 cNew.s6 cNew.addrs m.local) :=
      (hChk hsf).symm
    have hScNeRev : sc' ≠ .Revoked := by
      rw [hScEq]
      exact recheckOf_not_revoked _ _ _ (check_not_revoked _ _ _ _)
    have hEnded' : ps.taken.ended = revokedEntry m' := by
      rw [hNotEnded]; exact revokedEntry_false hM'Ent hScNeRev
    have hStatus : RetainedSendStatus cOld cNew m' ps := by
      by_cases hMem : toAddress m.local ∈ hostAddressesOf cNew
      · obtain ⟨hResNew, hHeldNew, hSrcOrOth⟩ := hostAddress_source hOkNew hsf hMem
        have hScHeld : sc' = .Held := by rw [hScEq, hHeldNew, recheckOf_held]
        have hM'Held : m'.entry = .Outbound o.srcPort .Held o.tos o.ttl o.df := by rw [hM'Ent, hScHeld]
        have hChkNew : CheckedSource cNew m' .Held :=
          ⟨(by intro h; cases h), (by intro h; cases h), by rw [hLoc]; exact hResNew,
            by rw [hLoc, hRem]; exact hSrcOrOth.imp id (fun hoth => ⟨hoth, rfl⟩)⟩
        cases hReqSrc : ps.taken.req.source with
        | some reqA =>
          have hEqA : reqA = toAddress m.local := hSend.asked _ hReqSrc
          have hSendSrcNew : Udp.Host.sendSource (sendFactsOf cNew [] [] ps.request) ps.request =
              some (toAddress m'.local) := by
            show Udp.Host.sendSource (sendFactsOf cNew [] [] ps.taken.req) ps.taken.req = _
            simp [Udp.Host.sendSource, hReqSrc, hEqA, hLoc]
          exact .ordinaryHeldCurrent { o with check := .Held } hM'Held
            (by rw [hLoc]; exact hNotZero) (by rw [hLoc, hRem]; exact hsf)
            (by rw [hLoc]; exact hMem) hChkNew hSendSrcNew hNotEnded
        | none =>
          by_cases hDef : (sendFactsOf cNew [] [] ps.request).chosenSource = some (toAddress m.local)
          · exact .ordinaryHeldCurrent { o with check := .Held } hM'Held
              (by rw [hLoc]; exact hNotZero) (by rw [hLoc, hRem]; exact hsf)
              (by rw [hLoc]; exact hMem) hChkNew
              (by
                show Udp.Host.sendSource (sendFactsOf cNew [] [] ps.taken.req) ps.taken.req = _
                simp [Udp.Host.sendSource, hReqSrc]; rw [hLoc]; exact hDef) hNotEnded
          · exact .ordinaryHeldImplicitDrift { o with check := .Held } hM'Held
              (by rw [hLoc]; exact hNotZero) (by rw [hLoc, hRem]; exact hsf)
              hReqSrc (by rw [hLoc]; exact hMem)
              (by rw [hLoc]; exact hDef) hChkNew (by rw [hLoc]; exact hResNew) hNotEnded
      · have hUnchk : UdpEffect.checkOf cNew.s4 cNew.s6 cNew.addrs m.local = .Unchecked :=
          (checkOf_unchecked_iff_not_mem_hostAddressesOf hOkNew hNotZero).mpr hMem
        have hTag : sc' = .Unchecked ∨ sc' = .Withdrawn := by
          rw [hScEq, hUnchk]
          exact recheckOf_unchecked _ _
        exact .ordinaryLost { o with check := sc' } hM'Ent
          (by rw [hLoc]; exact hNotZero) (by rw [hLoc, hRem]; exact hsf)
          (by rw [hLoc]; exact hMem) ⟨by rw [hLoc]; exact hUnchk, hTag⟩
          (by rw [hLoc, hRem]; exact source_ok_false_of_not_mem_hostAddressesOf hNotZero hMem) hNotEnded
    exact ⟨hSame, hRec, hSend, hLoc, hRem, hPort, hOff, hLen,
      ⟨{ o with check := sc' }, hM'Ent, ho.src_port, ho.tos, ho.ttl, ho.df⟩,
      by rw [hRem]; exact hSend.destination, by rw [hPort]; exact hSend.dst_port,
      by rw [hOct]; exact hSend.data, hSend.no_options, by rw [hLoc]; exact hSend.reported,
      by rw [hLen]; exact hSend.fits, hEnded', hStatus⟩
  · have hmEq : m' = m := by
      have hme : m'.entry = m.entry := by simpa [hbs.unspecified, ho.entry] using hEnt
      rw [hRest, hme]
    subst hmEq
    have hNotEnded : ps.taken.ended = false := by
      rw [hSend.ended]; exact (revokedEntry_false ho.entry (by rw [hbs.unspecified]; intro h; cases h)).symm
    have hBootNew : BootSource cNew m' ps.request .Unspecified :=
      ⟨rfl, hBoot.trans hbs.acquiring, hbs.v4, hbs.zero, hbs.boot_send, hbs.asked⟩
    exact ⟨hSame, hRec, hSend, rfl, rfl, rfl, rfl, rfl,
      ⟨o, ho.entry, ho.src_port, ho.tos, ho.ttl, ho.df⟩,
      hSend.destination, hSend.dst_port, hSend.data, hSend.no_options, hSend.reported, hSend.fits,
      hSend.ended, .bootstrapActive o (hbs.unspecified ▸ ho.entry) hBootNew hNotEnded⟩
  · have hmEq : m' = m := by
      have hme : m'.entry = m.entry := by simpa [hrv.revoked, ho.entry] using hEnt
      rw [hRest, hme]
    subst hmEq
    have hEnded : ps.taken.ended = true := by
      rw [hSend.ended]; exact (revokedEntry_iff ho.entry).mpr hrv.revoked
    have hb := hrv.boot
    have hRevNew : RevokedSource cNew m' ps.request .Revoked :=
      ⟨rfl, ⟨hb.unspecified, hBoot.trans hb.acquiring, hb.v4, hb.zero, hb.boot_send, hb.asked⟩⟩
    exact ⟨hSame, hRec, hSend, rfl, rfl, rfl, rfl, rfl,
      ⟨o, ho.entry, ho.src_port, ho.tos, ho.ttl, ho.df⟩,
      hSend.destination, hSend.dst_port, hSend.data, hSend.no_options, hSend.reported, hSend.fits,
      hSend.ended, .bootstrapRevoked o (hrv.revoked ▸ ho.entry) hRevNew hEnded⟩

/-- Per-row `Socket.check_source` readback producing `RetainedRowReceipt`
(both `SameBut` and `StrictRechecked`, positional metadata/payload readback,
and pointwise `RetainedSendStatus`) without `QueueSourcesCompatible`. -/
theorem socket_check_source_retained_row {mem : memory.Memory UM U P Rows Addr}
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    {cOld cNew : Cfg} (hOkNew : CfgOk cNew)
    (hCap : cNew.cap = cOld.cap) (hBoot : cNew.boot = cOld.boot)
    {q : Udp.Host.Run} {ups : List Up'} {j : Usize}
    {sock : Socket U P} {pending : List Udp.Host.PendingSend}
    (hRow : QueuedRow mem cOld q ups j sock pending)
    (ad : Addr) (reads : UdpEffect.ReadsAs mem.AddressListInst ad cNew.addrs) :
    ∃ sock', Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst
        mem.AddressListInst sock cNew.s4 cNew.s6 ad = ok sock' ∧
      RetainedRowReceipt mem cOld cNew q ups j sock sock' pending := by
  obtain ⟨es, met, pay, hView, hCapOld, hSends⟩ := hRow.tx
  obtain ⟨t', met', hCheck⟩ :=
    check_sources_loop_spec mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.AddressListInst hM cNew.s4 cNew.s6 ad cNew.addrs reads sock.tx.start sock.tx.len (Slice.len met)
      (by rw [slice_len_val]; exact hView.entries) (by rw [slice_len_val]; exact hView.room)
      (by rw [slice_len_val]; exact hView.start) (by rw [slice_len_val]; exact hView.fitsM)
      es hView.len.symm sock.tx.len.val 0#usize sock.tx.meta met (by simp) (by scalar_tac) hView.hmeta
      (by rw [slice_len_val]) (fun k hk _ => by rw [slice_len_val]; exact hView.slots k hk)
  have hloop := hCheck.call
  have hmt' := hCheck.metas
  have hml' := hCheck.length
  have hafter := hCheck.after
  have hex : ∀ k (hk : k < es.length), ∃ m', met'.val[(sock.tx.start.val + k) % met.length]? = some m' ∧
      StrictRechecked cNew.s4 cNew.s6 cNew.addrs es[k] m' := fun k hk => by
    have := hafter k hk (Nat.zero_le _); rwa [slice_len_val] at this
  choose gM hgSlot hgRec using hex
  let es' := List.ofFn (fun i : Fin es.length => gM i.val i.isLt)
  have hEsLen : es'.length = es.length := by simp [es']
  have hLenPend : es.length = pending.length := hSends.length_eq
  have hStrict : List.Forall₂ (StrictRechecked cNew.s4 cNew.s6 cNew.addrs) es es' := by
    rw [List.forall₂_iff_get]
    refine ⟨hEsLen.symm, fun k hk1 _ => ?_⟩
    simp only [List.get_eq_getElem, es', List.getElem_ofFn]; exact hgRec k hk1
  have hSameBut : List.Forall₂ (SameBut cNew.s4 cNew.s6 cNew.addrs) es es' :=
    hStrict.imp (fun _ _ h => UdpQueue.QueueRechecked.sameBut h)
  have hLayout : UdpRing.Layout pay.length sock.tx.tail.val (es'.map UdpQueue.run) := by
    have hRuns : es'.map UdpQueue.run = es.map UdpQueue.run := by
      apply List.ext_getElem (by simp [hEsLen])
      intro k hk1 _; simp only [List.getElem_map, es', List.getElem_ofFn]
      have ⟨hR, _⟩ := hgRec k (by simpa [hEsLen] using hk1); unfold UdpQueue.run; rw [hR]
    rw [hRuns]; exact hView.layout
  have hView' : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      { sock.tx with «meta» := t' } es' met' pay :=
    ⟨hmt', hView.hpay, hml' ▸ hView.entries, (by rw [hEsLen]; exact hView.len),
      hml' ▸ hView.room, hml' ▸ hView.start,
      (fun k hk => by rw [hml']; simp only [es', List.getElem_ofFn]; exact hgSlot k (hEsLen ▸ hk)),
      hLayout, hView.fitsP, hml' ▸ hView.fitsM⟩
  have hQCall : Queue.check_sources mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst
      mem.AddressListInst sock.tx cNew.s4 cNew.s6 ad = ok { sock.tx with «meta» := t' } := by
    unfold Queue.check_sources; simp only [hView.hmeta, bind_ok, hloop]
  have hPosEntry : ∀ k (hk1 : k < es.length) (hk2 : k < es'.length) (hkp : k < pending.length),
      RetainedSendEntry cOld cNew pay.val es[k] es'[k] pending[k] := by
    intro k hk1 hk2 hkp
    have hSendK : QueuedSendOf cOld pay.val es[k] pending[k].taken :=
      (List.forall₂_iff_get.mp hSends).2 k hk1 hkp
    have hRecK : StrictRechecked cNew.s4 cNew.s6 cNew.addrs es[k] es'[k] := by
      simpa only [es', List.getElem_ofFn] using hgRec k hk1
    exact retainedSendEntry_of_strictRechecked hOkNew hBoot hRecK hSendK
  obtain ⟨esR, metR, payR, hrq⟩ := hRow.rx
  have buildReceipt : ∀ (sOut : Socket U P),
      sOut.port = sock.port → sOut.address = sock.address → sOut.remote = sock.remote →
      sOut.rx = sock.rx → sOut.deferred = sock.deferred → sOut.bootstrap = sock.bootstrap →
      sOut.wait_v6 = sock.wait_v6 → sOut.tx = { sock.tx with «meta» := t' } →
      (match sock.address with
        | none =>
            sOut.checked4 = UdpEffect.checkOf cNew.s4 cNew.s6 cNew.addrs (.V4 (Array.repeat 4#usize 0#u8)) ∧
            sOut.checked6 = UdpEffect.checkOf cNew.s4 cNew.s6 cNew.addrs (.V6 (Array.repeat 16#usize 0#u8))
        | some (.V4 o) =>
            sOut.checked4 = UdpEffect.checkOf cNew.s4 cNew.s6 cNew.addrs (.V4 o) ∧
            sOut.checked6 = .Unchecked
        | some (.V6 o) =>
            sOut.checked4 = .Unchecked ∧
            sOut.checked6 = UdpEffect.checkOf cNew.s4 cNew.s6 cNew.addrs (.V6 o)) →
      RetainedRowReceipt mem cOld cNew q ups j sock sOut pending := by
    intro sOut hp ha hr hrx hd hb hw htxEq hCache
    have hpo : portOfSock sOut = portOfSock sock := by simp [portOfSock, hp, ha, hr]
    have hent : heldOfEntry sOut payR.val = heldOfEntry sock payR.val := by
      funext m; simp [heldOfEntry, hpo, hp]
    refine ⟨hp, ha, hr, hrx, hd, hb, hw, by rw [htxEq], by rw [htxEq], by rw [htxEq], by rw [htxEq],
      hCache, by rw [hRow.handle, hp, hpo],
      ⟨esR, metR, payR, ⟨by rw [hrx]; exact hrq.view, hCap ▸ hrq.cap, hrq.datagrams,
        fun e => hrq.unbound (by rw [← hp]; exact e),
        fun e => by rw [hent, hpo]; exact hrq.held (by rw [← hp]; exact e)⟩⟩,
      ⟨es, es', met, met', pay, hView, by rw [htxEq]; exact hView', hCap ▸ hCapOld,
        hLenPend, hEsLen.trans hLenPend, hSameBut, hStrict, hPosEntry⟩⟩
  rcases ha : sock.address with _ | a'
  · let sOut : Socket U P :=
      { sock with
        address := none,
        checked4 := UdpEffect.checkOf cNew.s4 cNew.s6 cNew.addrs (.V4 (Array.repeat 4#usize 0#u8)),
        checked6 := UdpEffect.checkOf cNew.s4 cNew.s6 cNew.addrs (.V6 (Array.repeat 16#usize 0#u8)),
        tx := { sock.tx with «meta» := t' } }
    exact ⟨sOut, (by unfold Socket.check_source; simp [ha, UdpEffect.check_eq reads, hQCall, sOut]),
      buildReceipt sOut rfl ha.symm rfl rfl rfl rfl rfl rfl (by simp [ha, sOut])⟩
  · rcases a' with o | o
    · let sOut : Socket U P :=
        { sock with
          checked4 := UdpEffect.checkOf cNew.s4 cNew.s6 cNew.addrs (.V4 o),
          checked6 := .Unchecked,
          tx := { sock.tx with «meta» := t' } }
      exact ⟨sOut, (by unfold Socket.check_source; simp [ha, UdpEffect.check_eq reads, hQCall, sOut]),
        buildReceipt sOut rfl rfl rfl rfl rfl rfl rfl rfl (by simp [ha, sOut])⟩
    · let sOut : Socket U P :=
        { sock with
          checked4 := .Unchecked,
          checked6 := UdpEffect.checkOf cNew.s4 cNew.s6 cNew.addrs (.V6 o),
          tx := { sock.tx with «meta» := t' } }
      exact ⟨sOut, (by unfold Socket.check_source; simp [ha, UdpEffect.check_eq reads, hQCall, sOut]),
        buildReceipt sOut rfl rfl rfl rfl rfl rfl rfl rfl (by simp [ha, sOut])⟩

end RetainedSourceRowReadback

#print axioms accepted_named_source_check
#print axioms RetainedSendEntry.withdrawn
#print axioms checkOf_held_iff_mem_hostAddressesOf
#print axioms checkOf_unchecked_iff_not_mem_hostAddressesOf
#print axioms source_ok_false_of_not_mem_hostAddressesOf
#print axioms QueuedSendOf.of_sendOf
#print axioms QueuedRow.of_row
#print axioms retainedSendEntry_of_strictRechecked
#print axioms socket_check_source_retained_row

end StackGlue.Poll
