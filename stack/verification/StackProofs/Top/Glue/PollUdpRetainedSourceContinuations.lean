import StackProofs.Top.Glue.PollUdpRetainedSourceHead

/-! Exact native `Layer.prepare`, `Takes.pull`, and downstream
(`emit`/`unsent`/`deferred`) continuation outcomes across all five
`RetainedSendStatus` cases times `fits_family` for any `RetainedSelectedHead`,
preserving actual native outcomes throughout without `QueueSourcesCompatible`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section RetainedSourceOutcomes

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- Exact native `prepare`, `pull`, and downstream (`emit`/`unsent`/`deferred`)
outcomes for a fitting ordinary held send — covering BOTH `.ordinaryHeldCurrent`
and `.ordinaryHeldImplicitDrift` uniformly, preserving historical `m'.local`
on the wire even under implicit-source default drift. -/
theorem retained_ordinaryHeld_fit_outcomes (mem : memory.Memory UM U P Rows Addr)
    (hRows : RowsOk (uRowsCont mem))
    {cOld cNew : Cfg} {s0 s : UdpState} {n at_ : Usize} {now : U64}
    {sock : Socket U P} {m' : Meta} {rest : List Meta}
    {met : Slice Meta} {pay : Slice U8} {ps : Udp.Host.PendingSend}
    (h : RetainedSelectedHead mem cOld cNew s0 s n at_ now sock m' rest met pay ps)
    {o : Outbound} (hEnt : m'.entry = .Outbound o.srcPort .Held o.tos o.ttl o.df)
    (hFam : same_family m'.local m'.remote = ok true)
    (hChecked : CheckedSource cNew m' .Held)
    (hFits : fits_family m'.remote m'.len s.size4_max s.size6_max = ok true) :
    udpPull mem s0 now = ok (.Nothing, s) ∧
    (∃ hd, udpPrepare mem s0 now = ok (some hd, { s with chosen := at_ }) ∧
      hd.len.val = 8 + m'.len.val ∧ hd.len.val ≤ 65535 ∧
      hd.requested.source = m'.local ∧ hd.requested.destination = m'.remote ∧
      hd.requested.initializing = false ∧
      hd.requested.tos = o.tos ∧ hd.requested.hop_limit = o.ttl ∧ hd.requested.df_mode = o.df) ∧
    let sPrep : UdpState := { s with chosen := at_ }
    (∀ (out : Slice U8), out.length = 8 + m'.len.val →
      ∃ (sEmit : UdpState) (out' : Slice U8) (A : Udp.IpAddrs),
        udpEmit mem sPrep now out = ok (sEmit, out') ∧
        SameIp m'.local m'.remote A ∧
        out'.length = 8 + m'.len.val ∧
        octs out'.val = Udp.layout ⟨ps.request.srcPort, ps.request.dstPort, ps.request.data⟩
          (Udp.transmittedChecksum (Udp.computedChecksum A
            (Udp.layout ⟨ps.request.srcPort, ps.request.dstPort, ps.request.data⟩ 0))) ∧
        sEmit.chosen = core.num.Usize.MAX ∧ sEmit.send_error = s.send_error) ∧
    (∀ (why : Nr), ∃ sUnsent : UdpState,
      udpUnsent mem sPrep now why = ok sUnsent ∧
      sUnsent.chosen = core.num.Usize.MAX ∧ sUnsent.send_error = some why ∧ sUnsent.send_error_at = at_) ∧
    (now.val < U64.max → ∃ sDef : UdpState,
      udpDeferred mem sPrep now = ok sDef ∧
      sDef.chosen = core.num.Usize.MAX ∧ sDef.deferred_at = now ∧
      (uRowsCont mem).row sDef.rows at_ = ok (some { sock with deferred := true }) ∧
      (∀ i, i ≠ at_ → (uRowsCont mem).row sDef.rows i = (uRowsCont mem).row s.rows i)) := by
  have hfr := front_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
    mem.coreconvertAsMutSelf_PayloadSliceU8Inst h.view
  have hfirst : Udp.first mem s at_ = ok (some m') := (first_effect mem _ _ _).mpr (.socket h.rowAt hfr)
  have hfirstMax : Udp.first mem { s with chosen := core.num.Usize.MAX } at_ = ok (some m') := hfirst
  have hus : unspecified_source mem m' s.bootstrap = ok false := by
    rw [← UdpLayerMemory.with_boot mem h.memBoot, unspecified_source_spec mem cNew.boot m' s.bootstrap h.bootMode]
    simp [unspecOf, hEnt]
  obtain ⟨sb, hsb, hsbv⟩ := sendable_spec mem s m'
  have hsbTrue : sb = true := hsbv.mpr ⟨Or.inl (by simp [checkedOf, hEnt]), hFits⟩
  subst hsbTrue
  have hRes : resolved m'.local s.source4 s.source6 = ok m'.local := by
    rw [h.config.source4, h.config.source6]; exact hChecked.resolved
  obtain ⟨mHist, ent⟩ := h.entry
  have hsmall : m'.len.val + 8 ≤ Udp.maxLength := ent.fits
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.add_spec (x := HEADER) (y := m'.len) (by
    simp only [Udp.maxLength] at hsmall; simp only [HEADER]; scalar_tac))
  obtain ⟨l, hl⟩ : ∃ l, fictionet_interface_datagrams.length i = ok l := by
    unfold fictionet_interface_datagrams.length; simp only [lift, bind_ok]; split <;> exact ⟨_, rfl⟩
  let rq : Rd := UdpBuild.ipSend m'.local m'.remote PROTOCOL o.tos o.ttl o.df () l none false
  have hSendOf : send_of m'.local m'.remote m'.entry i false = ok rq := by
    unfold send_of; simp [hEnt, hl, rq]
  have hfb : Udp.first_boots mem { s with chosen := core.num.Usize.MAX } at_ = ok false := by
    unfold Udp.first_boots; rw [hfirstMax]; simp only [bind_ok]
    exact boots_false_of mem { s with chosen := core.num.Usize.MAX } m' hus
  have hDown := retained_prepared_downstream_outcomes mem hRows h (o := { o with check := .Held })
    hEnt hFam ⟨false, hfb, by simpa using hRes⟩
  refine ⟨?_, ⟨UdpBuild.header i rq, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    hDown.1, hDown.2.1, hDown.2.2⟩
  · simp only [udpPull,
      Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull,
      h.sendError0]
    rw [h.select]; simp [hfirst, hus, hsb]
  · unfold udpPrepare Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
    simp only [h.sendError0]; rw [h.select]; simp [hfirst, hus, hsb, hRes, hi, hSendOf]
  · rw [hiv, UdpLayerSend.header_val]
  · rw [hiv, UdpLayerSend.header_val]; simp only [Udp.maxLength] at hsmall; omega

/-- Exact native `prepare` and `pull` outcomes for an unfit ordinary held send
(`fits_family = ok false`): `prepare` returns `none`, and `pull` drops the head,
rechecks the socket, and returns `.Up (.Sent (.Refused .DoesNotFit))`. -/
theorem retained_ordinaryHeld_unfit_outcomes (mem : memory.Memory UM U P Rows Addr)
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsOk (uRowsCont mem))
    {cOld cNew : Cfg} {s0 s : UdpState} {n at_ : Usize} {now : U64}
    {sock : Socket U P} {m' : Meta} {rest : List Meta}
    {met : Slice Meta} {pay : Slice U8} {ps : Udp.Host.PendingSend}
    (h : RetainedSelectedHead mem cOld cNew s0 s n at_ now sock m' rest met pay ps)
    {o : Outbound} (hEnt : m'.entry = .Outbound o.srcPort .Held o.tos o.ttl o.df)
    (hUnfit : fits_family m'.remote m'.len s.size4_max s.size6_max = ok false) :
    udpPrepare mem s0 now = ok (none, { s with chosen := core.num.Usize.MAX }) ∧
    ∃ sPull, udpPull mem s0 now = ok (.Up (.Sent (.Refused .DoesNotFit)), sPull) ∧
      ∃ sPop t', Udp.refuse mem s at_ = ok sPop ∧ Rechecked mem sPop at_ t' ∧ sPull = { sPop with rows := t' } := by
  have hfr := front_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
    mem.coreconvertAsMutSelf_PayloadSliceU8Inst h.view
  have hfirst : Udp.first mem s at_ = ok (some m') := (first_effect mem _ _ _).mpr (.socket h.rowAt hfr)
  have hus : unspecified_source mem m' s.bootstrap = ok false := by
    rw [← UdpLayerMemory.with_boot mem h.memBoot, unspecified_source_spec mem cNew.boot m' s.bootstrap h.bootMode]
    simp [unspecOf, hEnt]
  obtain ⟨sb, hsb, hsbv⟩ := sendable_spec mem s m'
  have hsbFalse : sb = false := by
    cases sb
    · rfl
    · have hT := (hsbv.mp rfl).2; rw [hUnfit] at hT; cases Library.ok_inj hT
  subst hsbFalse
  have hheld := held_source_false_of_unfit mem s m' cNew.addrs h.config.addresses hUnfit
  have hwaits := awaits_source_false mem s m' hUnfit
  obtain ⟨back, back2, q', sock'', _, _, href, hrm2, hck⟩ := drop_and_recheck_head mem hM hRows h
  let sPop : UdpState := { s with rows := back (some { sock with tx := q', wait_v6 := .None }) }
  have hun : Udp.unsendable mem s at_ now = ok (.Up (.Sent (.Refused .DoesNotFit)), { sPop with rows := back2 (some sock'') }) :=
    (unsendable_effect mem _ _ _ _ _).mpr
      (.checked (.specified ((first_copy_ok mem _ _ _).mpr hfirst) hus hheld hwaits hUnfit) (.dropped href) (.some hrm2 hck))
  refine ⟨?_, { sPop with rows := back2 (some sock'') }, ?_, sPop, back2 (some sock''), href, .some hrm2 hck, rfl⟩
  · unfold udpPrepare Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
    simp only [h.sendError0]; rw [h.select]; simp [hfirst, hus, hsb]
  · simp only [udpPull,
      Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull,
      h.sendError0]
    rw [h.select]; simp [hfirst, hus, hsb, hun]

/-- A named source unavailable at the head is dropped and rechecked.
The withdrawal tag and the size check determine the returned refusal. -/
theorem retained_unavailable_named_outcomes (mem : memory.Memory UM U P Rows Addr)
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsOk (uRowsCont mem))
    {cOld cNew : Cfg} {s0 s : UdpState} {n at_ : Usize} {now : U64}
    {sock : Socket U P} {m' : Meta} {rest : List Meta}
    {met : Slice Meta} {pay : Slice U8} {ps : Udp.Host.PendingSend}
    (h : RetainedSelectedHead mem cOld cNew s0 s n at_ now sock m' rest met pay ps)
    {o : Outbound} {sc : SourceCheck}
    (hEnt : m'.entry = .Outbound o.srcPort sc o.tos o.ttl o.df)
    (hTag : sc = .Unchecked ∨ sc = .Withdrawn)
    (hNz : (toAddress m'.local).zero = false)
    (hCheck : UdpEffect.checkOf cNew.s4 cNew.s6 cNew.addrs m'.local = .Unchecked)
    (hSrcOk : source_ok m'.local m'.remote cNew.s4 cNew.s6 = ok false)
    {fits : Bool} (hFits : fits_family m'.remote m'.len s.size4_max s.size6_max = ok fits) :
    udpPrepare mem s0 now = ok (none, { s with chosen := core.num.Usize.MAX }) ∧
    ∃ sPull, udpPull mem s0 now = ok (answerOf false (fits && withdrawnOf m'.entry), sPull) ∧
      ∃ sPop t', Udp.refuse mem s at_ = ok sPop ∧ Rechecked mem sPop at_ t' ∧ sPull = { sPop with rows := t' } := by
  have hfr := front_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
    mem.coreconvertAsMutSelf_PayloadSliceU8Inst h.view
  have hfirst : Udp.first mem s at_ = ok (some m') := (first_effect mem _ _ _).mpr (.socket h.rowAt hfr)
  have hus : unspecified_source mem m' s.bootstrap = ok false := by
    rw [← UdpLayerMemory.with_boot mem h.memBoot, unspecified_source_spec mem cNew.boot m' s.bootstrap h.bootMode]
    rcases hTag with rfl | rfl <;> simp [unspecOf, hEnt]
  obtain ⟨sb, hsb, hsbv⟩ := sendable_spec mem s m'
  have hsbFalse : sb = false := by
    cases sb
    · rfl
    · rcases (hsbv.mp rfl).1 with hChk | hOk
      · rcases hTag with rfl | rfl <;> simp [checkedOf, hEnt] at hChk
      · rw [h.config.source4, h.config.source6, hSrcOk] at hOk; cases Library.ok_inj hOk
  subst hsbFalse
  have hheld := held_source_false_of_unchecked mem s h.config.addresses
    (by rw [h.config.source4, h.config.source6]; exact hCheck)
  have hwaits := awaits_source_false_of_nonzero mem s hNz
  obtain ⟨back, back2, q', sock'', _, _, href, hrm2, hck⟩ := drop_and_recheck_head mem hM hRows h
  let sPop : UdpState := { s with rows := back (some { sock with tx := q', wait_v6 := .None }) }
  have hun : Udp.unsendable mem s at_ now = ok (answerOf false (fits && withdrawnOf m'.entry), { sPop with rows := back2 (some sock'') }) :=
    (unsendable_effect mem _ _ _ _ _).mpr
      (.checked (.specified ((first_copy_ok mem _ _ _).mpr hfirst) hus hheld hwaits hFits) (.dropped href) (.some hrm2 hck))
  refine ⟨?_, { sPop with rows := back2 (some sock'') }, ?_, sPop, back2 (some sock''), href, .some hrm2 hck, rfl⟩
  · unfold udpPrepare Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
    simp only [h.sendError0]; rw [h.select]; simp [hfirst, hus, hsb]
  · simp only [udpPull,
      Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull,
      h.sendError0]
    rw [h.select]; simp [hfirst, hus, hsb, hun]

/-- A queued named source never marked as held keeps the existing refusal. -/
theorem retained_ordinaryLost_outcomes (mem : memory.Memory UM U P Rows Addr)
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsOk (uRowsCont mem))
    {cOld cNew : Cfg} {s0 s : UdpState} {n at_ : Usize} {now : U64}
    {sock : Socket U P} {m' : Meta} {rest : List Meta}
    {met : Slice Meta} {pay : Slice U8} {ps : Udp.Host.PendingSend}
    (h : RetainedSelectedHead mem cOld cNew s0 s n at_ now sock m' rest met pay ps)
    {o : Outbound} (hEnt : m'.entry = .Outbound o.srcPort .Unchecked o.tos o.ttl o.df)
    (hNz : (toAddress m'.local).zero = false)
    (hCheck : UdpEffect.checkOf cNew.s4 cNew.s6 cNew.addrs m'.local = .Unchecked)
    (hSrcOk : source_ok m'.local m'.remote cNew.s4 cNew.s6 = ok false) :
    udpPrepare mem s0 now = ok (none, { s with chosen := core.num.Usize.MAX }) ∧
    ∃ sPull, udpPull mem s0 now = ok (.Up (.Sent (.Refused .DoesNotFit)), sPull) ∧
      ∃ sPop t', Udp.refuse mem s at_ = ok sPop ∧ Rechecked mem sPop at_ t' ∧ sPull = { sPop with rows := t' } := by
  obtain ⟨fits, hFits, _⟩ := fits_family_ok m'.remote m'.len s.size4_max s.size6_max
  simpa [hEnt, withdrawnOf, answerOf] using
    retained_unavailable_named_outcomes mem hM hRows h hEnt (Or.inl rfl) hNz hCheck hSrcOk hFits

/-- A fitting head whose previously held named source was withdrawn returns the source refusal. -/
theorem retained_withdrawn_outcomes (mem : memory.Memory UM U P Rows Addr)
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsOk (uRowsCont mem))
    {cOld cNew : Cfg} {s0 s : UdpState} {n at_ : Usize} {now : U64}
    {sock : Socket U P} {m' : Meta} {rest : List Meta}
    {met : Slice Meta} {pay : Slice U8} {ps : Udp.Host.PendingSend}
    (h : RetainedSelectedHead mem cOld cNew s0 s n at_ now sock m' rest met pay ps)
    {o : Outbound} (hEnt : m'.entry = .Outbound o.srcPort .Withdrawn o.tos o.ttl o.df)
    (hNz : (toAddress m'.local).zero = false)
    (hCheck : UdpEffect.checkOf cNew.s4 cNew.s6 cNew.addrs m'.local = .Unchecked)
    (hSrcOk : source_ok m'.local m'.remote cNew.s4 cNew.s6 = ok false)
    (hFits : fits_family m'.remote m'.len s.size4_max s.size6_max = ok true) :
    udpPrepare mem s0 now = ok (none, { s with chosen := core.num.Usize.MAX }) ∧
    ∃ sPull, udpPull mem s0 now = ok (.Up (.Sent (.Refused .SourceNotLocal)), sPull) ∧
      ∃ sPop t', Udp.refuse mem s at_ = ok sPop ∧ Rechecked mem sPop at_ t' ∧ sPull = { sPop with rows := t' } := by
  simpa [hEnt, withdrawnOf, answerOf] using
    retained_unavailable_named_outcomes mem hM hRows h hEnt (Or.inr rfl) hNz hCheck hSrcOk hFits

/-- A previously accepted named source which disappeared gives the source
refusal for the same selected FIFO head. -/
theorem retained_withdrawn_outcomes_of_rechecked_entry
    (mem : memory.Memory UM U P Rows Addr)
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsOk (uRowsCont mem))
    {cOld cNew : Cfg} {s0 s : UdpState} {n at_ : Usize} {now : U64}
    {sock : Socket U P} {m m' : Meta} {rest : List Meta}
    {met : Slice Meta} {pay : Slice U8} {ps : Udp.Host.PendingSend}
    (h : RetainedSelectedHead mem cOld cNew s0 s n at_ now sock m' rest met pay ps)
    (hRechecked : RetainedSendEntry cOld cNew pay.val m m' ps)
    (hCfg : CfgOk cNew) {o : Outbound}
    (hEntry : m.entry = .Outbound o.srcPort o.check o.tos o.ttl o.df)
    (hTag : o.check = .Held ∨ o.check = .Withdrawn)
    (hNamed : namedSource m.local = true)
    (hFamily : same_family m.local m.remote = ok true)
    (hNonzero : (toAddress m'.local).zero = false)
    (hAbsent : toAddress m'.local ∉ hostAddressesOf cNew)
    (hFits : fits_family m'.remote m'.len s.size4_max s.size6_max = ok true) :
    udpPrepare mem s0 now = ok (none, { s with chosen := core.num.Usize.MAX }) ∧
      ∃ sPull, udpPull mem s0 now = ok (.Up (.Sent (.Refused .SourceNotLocal)), sPull) ∧
        ∃ sPop t', Udp.refuse mem s at_ = ok sPop ∧ Rechecked mem sPop at_ t' ∧
          sPull = { sPop with rows := t' } := by
  have hCheck := (checkOf_unchecked_iff_not_mem_hostAddressesOf hCfg hNonzero).mpr hAbsent
  have hWithdrawn := hRechecked.withdrawn hEntry hTag hNamed hFamily hCheck
  exact retained_withdrawn_outcomes mem hM hRows h hWithdrawn hNonzero hCheck
    (source_ok_false_of_not_mem_hostAddressesOf hNonzero hAbsent) hFits

/-- Exact native `prepare`, `pull`, and downstream outcomes for an active
bootstrap send (`.bootstrapActive`): when `BootsNow` and `fits = true`, `pull`
returns `.Nothing`, `prepare` returns `some hd` (`initializing = true`, source
`0.0.0.0`), and `emit`/`unsent`/`deferred` succeed; otherwise `prepare` returns
`none` and `pull` drops the head, rechecks the socket, and returns
`.SourceNotLocal` if `fits = true` or `.DoesNotFit` if `fits = false`. -/
theorem retained_bootstrapActive_outcomes (mem : memory.Memory UM U P Rows Addr)
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsOk (uRowsCont mem))
    {cOld cNew : Cfg} {s0 s : UdpState} {n at_ : Usize} {now : U64}
    {sock : Socket U P} {m' : Meta} {rest : List Meta}
    {met : Slice Meta} {pay : Slice U8} {ps : Udp.Host.PendingSend}
    (h : RetainedSelectedHead mem cOld cNew s0 s n at_ now sock m' rest met pay ps)
    {o : Outbound} (hEnt : m'.entry = .Outbound o.srcPort .Unspecified o.tos o.ttl o.df)
    (hBoot : BootSource cNew m' ps.request .Unspecified)
    {fits : Bool} (hFits : fits_family m'.remote m'.len s.size4_max s.size6_max = ok fits) :
    (BootsNow (uRowsCont mem) s.rows n m' ∧ fits = true →
      udpPull mem s0 now = ok (.Nothing, s) ∧
      (∃ hd, udpPrepare mem s0 now = ok (some hd, { s with chosen := at_ }) ∧
        hd.len.val = 8 + m'.len.val ∧ hd.len.val ≤ 65535 ∧
        hd.requested.source = m'.local ∧ hd.requested.destination = m'.remote ∧
        hd.requested.initializing = true) ∧
      let sPrep : UdpState := { s with chosen := at_ }
      (∀ (out : Slice U8), out.length = 8 + m'.len.val →
        ∃ (sEmit : UdpState) (out' : Slice U8) (A : Udp.IpAddrs),
          udpEmit mem sPrep now out = ok (sEmit, out') ∧ SameIp m'.local m'.remote A ∧
          out'.length = 8 + m'.len.val ∧
          octs out'.val = Udp.layout ⟨ps.request.srcPort, ps.request.dstPort, ps.request.data⟩
            (Udp.transmittedChecksum (Udp.computedChecksum A
              (Udp.layout ⟨ps.request.srcPort, ps.request.dstPort, ps.request.data⟩ 0))) ∧
          sEmit.chosen = core.num.Usize.MAX ∧ sEmit.send_error = s.send_error) ∧
      (∀ (why : Nr), ∃ sUnsent : UdpState,
        udpUnsent mem sPrep now why = ok sUnsent ∧
        sUnsent.chosen = core.num.Usize.MAX ∧ sUnsent.send_error = some why ∧ sUnsent.send_error_at = at_) ∧
      (now.val < U64.max → ∃ sDef : UdpState,
        udpDeferred mem sPrep now = ok sDef ∧
        sDef.chosen = core.num.Usize.MAX ∧ sDef.deferred_at = now ∧
        (uRowsCont mem).row sDef.rows at_ = ok (some { sock with deferred := true }) ∧
        (∀ i, i ≠ at_ → (uRowsCont mem).row sDef.rows i = (uRowsCont mem).row s.rows i))) ∧
    (¬ (BootsNow (uRowsCont mem) s.rows n m' ∧ fits = true) →
      udpPrepare mem s0 now = ok (none, { s with chosen := core.num.Usize.MAX }) ∧
      ∃ sPull, udpPull mem s0 now = ok (answerOf false fits, sPull) ∧
        ∃ sPop t', Udp.refuse mem s at_ = ok sPop ∧ Rechecked mem sPop at_ t' ∧ sPull = { sPop with rows := t' }) := by
  have hfr := front_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
    mem.coreconvertAsMutSelf_PayloadSliceU8Inst h.view
  have hfirst : Udp.first mem s at_ = ok (some m') := (first_effect mem _ _ _).mpr (.socket h.rowAt hfr)
  have hfirstMax : Udp.first mem { s with chosen := core.num.Usize.MAX } at_ = ok (some m') := hfirst
  have hus : unspecified_source mem m' s.bootstrap = ok true := by
    rw [← UdpLayerMemory.with_boot mem h.memBoot, unspecified_source_spec mem cNew.boot m' s.bootstrap h.bootMode]
    simp [unspecOf, hEnt, hBoot.acquiring, acquiringOf]
  have hrowAll : ∀ i, ∃ o, (uRowsCont mem).row s.rows i = ok o := fun i => by
    obtain ⟨o', _, hA⟩ := hRows.law.agree s.rows i; exact ⟨o', hA.row⟩
  obtain ⟨su, hsu, hsuv⟩ : ∃ su, Udp.sendable_unspecified mem s m' = ok su ∧
      (su = true ↔ (bootOf m'.entry && acquiringOf cNew.boot) = true ∧ BootsNow (uRowsCont mem) s.rows n m' ∧
        fits_family m'.remote m'.len s.size4_max s.size6_max = ok true) := by
    rw [← UdpLayerMemory.with_boot mem h.memBoot]
    exact sendable_unspecified_spec mem cNew.boot s h.bootMode m' n h.count hrowAll
  constructor
  · rintro ⟨hbn, rfl⟩
    have hba : (bootOf m'.entry && acquiringOf cNew.boot) = true := by
      simp [bootOf, hEnt, hBoot.acquiring, acquiringOf]
    have hsuT : su = true := hsuv.mpr ⟨hba, hbn, hFits⟩
    subst hsuT
    obtain ⟨mHist, ent⟩ := h.entry
    have hsmall : m'.len.val + 8 ≤ Udp.maxLength := ent.fits
    obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.add_spec (x := HEADER) (y := m'.len) (by
      simp only [Udp.maxLength] at hsmall; simp only [HEADER]; scalar_tac))
    obtain ⟨l, hl⟩ : ∃ l, fictionet_interface_datagrams.length i = ok l := by
      unfold fictionet_interface_datagrams.length; simp only [lift, bind_ok]; split <;> exact ⟨_, rfl⟩
    let rq : Rd := UdpBuild.ipSend m'.local m'.remote PROTOCOL o.tos o.ttl o.df () l none true
    have hSendOf : send_of m'.local m'.remote m'.entry i true = ok rq := by
      unfold send_of; simp [hEnt, hl, rq]
    have hfb : Udp.first_boots mem { s with chosen := core.num.Usize.MAX } at_ = ok true := by
      unfold Udp.first_boots; rw [hfirstMax]; simp only [bind_ok]
      obtain ⟨cb, hcb, hcbv⟩ := boots_spec mem cNew.boot { s with chosen := core.num.Usize.MAX }
        h.bootMode m' n h.count hrowAll
      rw [← UdpLayerMemory.with_boot mem h.memBoot, hcb, hcbv.mpr ⟨hba, hbn⟩]
    have hDown := retained_prepared_downstream_outcomes mem hRows h (o := { o with check := .Unspecified })
      hEnt (same_family_of_bootSend hBoot.boot_send) ⟨true, hfb, rfl⟩
    refine ⟨?_, ⟨UdpBuild.header i rq, ?_, ?_, ?_, rfl, rfl, rfl⟩,
      hDown.1, hDown.2.1, hDown.2.2⟩
    · simp only [udpPull,
        Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull,
        h.sendError0]
      rw [h.select]; simp [hfirst, hus, hsu]
    · unfold udpPrepare Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      simp only [h.sendError0]; rw [h.select]; simp [hfirst, hus, Udp.prepare_unspecified, hsu, hi, hSendOf]
    · rw [hiv, UdpLayerSend.header_val]
    · rw [hiv, UdpLayerSend.header_val]; simp only [Udp.maxLength] at hsmall; omega
  · intro hNot
    have hsuF : su = false := by
      cases su
      · rfl
      · obtain ⟨_, hbn, hfT⟩ := hsuv.mp rfl
        have hF : fits = true := Library.ok_inj (hFits.symm.trans hfT)
        exact absurd ⟨hbn, hF⟩ hNot
    subst hsuF
    obtain ⟨back, back2, q', sock'', _, _, href, hrm2, hck⟩ := drop_and_recheck_head mem hM hRows h
    let sPop : UdpState := { s with rows := back (some { sock with tx := q', wait_v6 := .None }) }
    have hun : Udp.unsendable mem s at_ now = ok (answerOf false fits, { sPop with rows := back2 (some sock'') }) :=
      (unsendable_effect mem _ _ _ _ _).mpr
        (.checked (.unspecified ((first_copy_ok mem _ _ _).mpr hfirst) hus hFits) (.dropped href) (.some hrm2 hck))
    refine ⟨?_, { sPop with rows := back2 (some sock'') }, ?_, sPop, back2 (some sock''), href, .some hrm2 hck, rfl⟩
    · unfold udpPrepare Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      simp only [h.sendError0]; rw [h.select]; simp [hfirst, hus, Udp.prepare_unspecified, hsu]
    · simp only [udpPull,
        Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull,
        h.sendError0]
      rw [h.select]; simp [hfirst, hus, hsu, hun]

/-- Exact native `prepare` and `pull` outcomes for a revoked bootstrap send
(`.bootstrapRevoked`): unconditionally `prepare` returns `none`, and `pull`
drops the head, rechecks the socket, and returns `.SourceNotLocal` if
`fits = true` or `.DoesNotFit` if `fits = false`. -/
theorem retained_bootstrapRevoked_outcomes (mem : memory.Memory UM U P Rows Addr)
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsOk (uRowsCont mem))
    {cOld cNew : Cfg} {s0 s : UdpState} {n at_ : Usize} {now : U64}
    {sock : Socket U P} {m' : Meta} {rest : List Meta}
    {met : Slice Meta} {pay : Slice U8} {ps : Udp.Host.PendingSend}
    (h : RetainedSelectedHead mem cOld cNew s0 s n at_ now sock m' rest met pay ps)
    {o : Outbound} (hEnt : m'.entry = .Outbound o.srcPort .Revoked o.tos o.ttl o.df)
    (hRev : RevokedSource cNew m' ps.request .Revoked)
    {fits : Bool} (hFits : fits_family m'.remote m'.len s.size4_max s.size6_max = ok fits) :
    udpPrepare mem s0 now = ok (none, { s with chosen := core.num.Usize.MAX }) ∧
    ∃ sPull, udpPull mem s0 now = ok (answerOf false fits, sPull) ∧
      ∃ sPop t', Udp.refuse mem s at_ = ok sPop ∧ Rechecked mem sPop at_ t' ∧ sPull = { sPop with rows := t' } := by
  have hfr := front_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
    mem.coreconvertAsMutSelf_PayloadSliceU8Inst h.view
  have hfirst : Udp.first mem s at_ = ok (some m') := (first_effect mem _ _ _).mpr (.socket h.rowAt hfr)
  have hus : unspecified_source mem m' s.bootstrap = ok true := by
    rw [← UdpLayerMemory.with_boot mem h.memBoot, unspecified_source_spec mem cNew.boot m' s.bootstrap h.bootMode]
    simp [unspecOf, hEnt, hRev.boot.acquiring, acquiringOf]
  have hrowAll : ∀ i, ∃ o, (uRowsCont mem).row s.rows i = ok o := fun i => by
    obtain ⟨o', _, hA⟩ := hRows.law.agree s.rows i; exact ⟨o', hA.row⟩
  obtain ⟨su, hsu, hsuv⟩ : ∃ su, Udp.sendable_unspecified mem s m' = ok su ∧
      (su = true ↔ (bootOf m'.entry && acquiringOf cNew.boot) = true ∧ BootsNow (uRowsCont mem) s.rows n m' ∧
        fits_family m'.remote m'.len s.size4_max s.size6_max = ok true) := by
    rw [← UdpLayerMemory.with_boot mem h.memBoot]
    exact sendable_unspecified_spec mem cNew.boot s h.bootMode m' n h.count hrowAll
  have hsuF : su = false := by
    cases su
    · rfl
    · have hb := (hsuv.mp rfl).1; simp [bootOf, hEnt] at hb
  subst hsuF
  obtain ⟨back, back2, q', sock'', _, _, href, hrm2, hck⟩ := drop_and_recheck_head mem hM hRows h
  let sPop : UdpState := { s with rows := back (some { sock with tx := q', wait_v6 := .None }) }
  have hun : Udp.unsendable mem s at_ now = ok (answerOf false fits, { sPop with rows := back2 (some sock'') }) :=
    (unsendable_effect mem _ _ _ _ _).mpr
      (.checked (.unspecified ((first_copy_ok mem _ _ _).mpr hfirst) hus hFits) (.dropped href) (.some hrm2 hck))
  refine ⟨?_, { sPop with rows := back2 (some sock'') }, ?_, sPop, back2 (some sock''), href, .some hrm2 hck, rfl⟩
  · unfold udpPrepare Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
    simp only [h.sendError0]; rw [h.select]; simp [hfirst, hus, Udp.prepare_unspecified, hsu]
  · simp only [udpPull,
      Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull,
      h.sendError0]
    rw [h.select]; simp [hfirst, hus, hsu, hun]

/-- Exhaustive native outcome classification for any `RetainedSelectedHead`,
matching actual native `prepare` and `pull` behavior across all five
`RetainedSendStatus` cases and `fits_family` without modifying or weakening
native outcomes. -/
inductive RetainedNativeHeadOutcome (mem : memory.Memory UM U P Rows Addr)
    (s0 s : UdpState) (at_ : Usize) (now : U64) (m' : Meta) : Prop where
  | prepared (hd : fictionet_core.layer.Header Rd) (initializing : Bool)
      (hPull : udpPull mem s0 now = ok (.Nothing, s))
      (hPrep : udpPrepare mem s0 now = ok (some hd, { s with chosen := at_ }))
      (hSrc : hd.requested.source = m'.local)
      (hDst : hd.requested.destination = m'.remote)
      (hInit : hd.requested.initializing = initializing)
      (hLen : hd.len.val = 8 + m'.len.val ∧ hd.len.val ≤ 65535)
  | refused (why : fictionet_interface_datagrams_with_ports.SendRefusal) (sPull sPop : UdpState) (t' : Rows)
      (hPrep : udpPrepare mem s0 now = ok (none, { s with chosen := core.num.Usize.MAX }))
      (hPull : udpPull mem s0 now = ok (.Up (.Sent (.Refused why)), sPull))
      (hDrop : Udp.refuse mem s at_ = ok sPop)
      (hRecheck : Rechecked mem sPop at_ t')
      (hPullEq : sPull = { sPop with rows := t' })

/-- Unified five-way dispatch from any `RetainedSelectedHead` and `fits_family`
value to its exact `RetainedNativeHeadOutcome`. A fitting withdrawn source
and a fitting revoked bootstrap source return `.SourceNotLocal`. A fitting
`.ordinaryHeldImplicitDrift` prepares with its historical `m'.local`. -/
theorem retained_selectedHead_outcome (mem : memory.Memory UM U P Rows Addr)
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsOk (uRowsCont mem))
    {cOld cNew : Cfg} {s0 s : UdpState} {n at_ : Usize} {now : U64}
    {sock : Socket U P} {m' : Meta} {rest : List Meta}
    {met : Slice Meta} {pay : Slice U8} {ps : Udp.Host.PendingSend}
    (h : RetainedSelectedHead mem cOld cNew s0 s n at_ now sock m' rest met pay ps) :
    ∃ fits : Bool, fits_family m'.remote m'.len s.size4_max s.size6_max = ok fits ∧
      RetainedNativeHeadOutcome mem s0 s at_ now m' := by
  obtain ⟨fits, hFits, _⟩ := fits_family_ok m'.remote m'.len s.size4_max s.size6_max
  obtain ⟨mHist, ent⟩ := h.entry
  refine ⟨fits, hFits, ?_⟩
  rcases ent.status with
    ⟨o, hEnt, hBoot, _⟩ | ⟨o, hEnt, hRev, _⟩ | ⟨o, hEnt, _, hFam, _, hChk, _, _⟩ |
    ⟨o, hEnt, _, hFam, _, _, _, _, hChk, _, _⟩ | ⟨o, hEnt, hNz, _, _, hChk, hSrcOk, _⟩
  · have hOut := retained_bootstrapActive_outcomes mem hM hRows h hEnt hBoot hFits
    by_cases hSend : BootsNow (uRowsCont mem) s.rows n m' ∧ fits = true
    · obtain ⟨hPull, ⟨hd, hPrep, hLen, hLe, hSrc, hDst, hInit⟩, _⟩ := hOut.1 hSend
      exact .prepared hd true hPull hPrep hSrc hDst hInit ⟨hLen, hLe⟩
    · obtain ⟨hPrep, sPull, hPull, sPop, t', hDrop, hRec, hEq⟩ := hOut.2 hSend
      cases fits
      · exact .refused .DoesNotFit sPull sPop t' hPrep hPull hDrop hRec hEq
      · exact .refused .SourceNotLocal sPull sPop t' hPrep hPull hDrop hRec hEq
  · obtain ⟨hPrep, sPull, hPull, sPop, t', hDrop, hRec, hEq⟩ :=
      retained_bootstrapRevoked_outcomes mem hM hRows h hEnt hRev hFits
    cases fits
    · exact .refused .DoesNotFit sPull sPop t' hPrep hPull hDrop hRec hEq
    · exact .refused .SourceNotLocal sPull sPop t' hPrep hPull hDrop hRec hEq
  · cases fits
    · obtain ⟨hPrep, sPull, hPull, sPop, t', hDrop, hRec, hEq⟩ :=
        retained_ordinaryHeld_unfit_outcomes mem hM hRows h hEnt hFits
      exact .refused .DoesNotFit sPull sPop t' hPrep hPull hDrop hRec hEq
    · obtain ⟨hPull, ⟨hd, hPrep, hLen, hLe, hSrc, hDst, hInit, _⟩, _⟩ :=
        retained_ordinaryHeld_fit_outcomes mem hRows h hEnt hFam hChk hFits
      exact .prepared hd false hPull hPrep hSrc hDst hInit ⟨hLen, hLe⟩
  · cases fits
    · obtain ⟨hPrep, sPull, hPull, sPop, t', hDrop, hRec, hEq⟩ :=
        retained_ordinaryHeld_unfit_outcomes mem hM hRows h hEnt hFits
      exact .refused .DoesNotFit sPull sPop t' hPrep hPull hDrop hRec hEq
    · obtain ⟨hPull, ⟨hd, hPrep, hLen, hLe, hSrc, hDst, hInit, _⟩, _⟩ :=
        retained_ordinaryHeld_fit_outcomes mem hRows h hEnt hFam hChk hFits
      exact .prepared hd false hPull hPrep hSrc hDst hInit ⟨hLen, hLe⟩
  · obtain ⟨hPrep, sPull, hPull, sPop, t', hDrop, hRec, hEq⟩ :=
      retained_unavailable_named_outcomes mem hM hRows h hEnt hChk.2 hNz hChk.1 hSrcOk hFits
    rcases hChk.2 with hUnchecked | hWithdrawn
    · have hReason : answerOf false (fits && withdrawnOf m'.entry) =
          .Up (.Sent (.Refused .DoesNotFit)) := by simp [hEnt, hUnchecked, withdrawnOf, answerOf]
      exact .refused .DoesNotFit sPull sPop t' hPrep (by rw [← hReason]; exact hPull) hDrop hRec hEq
    · cases fits
      · exact .refused .DoesNotFit sPull sPop t' hPrep (by simpa [answerOf] using hPull) hDrop hRec hEq
      · exact .refused .SourceNotLocal sPull sPop t' hPrep
          (by simpa [hEnt, hWithdrawn, withdrawnOf, answerOf] using hPull) hDrop hRec hEq

end RetainedSourceOutcomes

#print axioms retained_ordinaryHeld_fit_outcomes
#print axioms retained_ordinaryHeld_unfit_outcomes
#print axioms retained_withdrawn_outcomes
#print axioms retained_withdrawn_outcomes_of_rechecked_entry
#print axioms retained_ordinaryLost_outcomes
#print axioms retained_bootstrapActive_outcomes
#print axioms retained_bootstrapRevoked_outcomes
#print axioms retained_selectedHead_outcome

end StackGlue.Poll
