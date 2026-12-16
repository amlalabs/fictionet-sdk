import StackProofs.Top.Glue.PollUdpExplicitSourceRecheckEntry
import StackProofs.Top.Glue.PollUdpExplicitSourceRecheckRow

/-! # The next native source check or pull after a send from a named source

The native code reads the entry again at these places:
- `Udp::check_sources`, which `sync_sockets_slow` calls when the host's
  addresses or sizes changed, checks every entry of every row;
- `Udp::pull`, in every poll, selects one row. A head it may send as it stands
  stays, unchecked when its source is the interface's own address. Otherwise
  `Udp::unsendable` looks the source up: a head the host holds stays and its
  whole row is checked again; any other is dropped and refused, and the entries
  behind it are checked again.
So a poll with no address change moves an unchecked entry only when a pull
reaches its row. `udp_explicit_unchecked_recheck_of_run` reads back each case. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section ExplicitUdpRecheck

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- A native step that reads queued sources. -/
inductive UdpSourceStep where
  | check
  | pull (now : U64) (answer : fictionet_core.layer.Pulled Ab)

/-- `s` holds the addresses and sizes of `c`, but for the IPv4 source that
`Udp::check_sources` may still choose. -/
structure UdpSourcesAt (mem : memory.Memory UM U P Rows Addr) (c : Cfg) (s : UdpState) : Prop where
  cfgOk : CfgOk c
  source6 : s.source6 = c.s6
  size4 : s.size4_max = c.z4
  size6 : s.size6_max = c.z6
  addresses : UdpEffect.ReadsAs mem.AddressListInst s.addresses c.addrs

/-- The native run of `step` from `s` to `s'`, at the host addresses of `c`. -/
inductive UdpSourceStep.Runs (mem : memory.Memory UM U P Rows Addr) (c : Cfg) (s : UdpState) :
    UdpSourceStep → UdpState → Prop
  | check {s' : UdpState} (source4 : UdpEffect.source4Of s.source4 c.addrs = c.s4)
      (run : Udp.check_sources mem s = ok s') : Runs mem c s .check s'
  | pull {s' : UdpState} {now : U64} {answer : fictionet_core.layer.Pulled Ab}
      (source4 : s.source4 = c.s4) (idle : s.send_error = none)
      (run : udpPull mem s now = ok (answer, s')) : Runs mem c s (.pull now answer) s'

/-- The pull answers a refusal. -/
def UdpSourceStep.Refused (step : UdpSourceStep)
    (why : fictionet_interface_datagrams_with_ports.SendRefusal) : Prop :=
  ∃ now, step = .pull now (.Up (.Sent (.Refused why)))

/-- Why the native pull refuses `occ`'s entry `m`, queued with check `sc`. -/
inductive ExplicitUdpRefusal (c : Cfg) (occ : ExplicitUdpOccurrence) (sc : SourceCheck) (m : Meta) :
    fictionet_interface_datagrams_with_ports.SendRefusal → Prop
  /-- It is larger than IP now sends. -/
  | unfit (size : fits_family m.remote m.len c.z4 c.z6 = ok false) :
      ExplicitUdpRefusal c occ sc m .DoesNotFit
  /-- No check ever held the fitting datagram's named source, and the host
  does not hold it at the time of the native pull. -/
  | neverHeld (size : fits_family m.remote m.len c.z4 c.z6 = ok true)
      (absent : toAddress occ.source ∉ hostAddressesOf c) (tag : sc = .Unchecked) :
      ExplicitUdpRefusal c occ sc m .SourceNotLocal
  /-- A check held its source, and the host lost it since. -/
  | withdrawn (size : fits_family m.remote m.len c.z4 c.z6 = ok true)
      (absent : toAddress occ.source ∉ hostAddressesOf c) (tag : sc = .Withdrawn) :
      ExplicitUdpRefusal c occ sc m .SourceNotLocal

/-- Why a step left `occ`'s row unchecked. -/
inductive ExplicitUdpUntouched (mem : memory.Memory UM U P Rows Addr) (c : Cfg) (s : UdpState)
    (occ : ExplicitUdpOccurrence) (sc : SourceCheck) (before : List Meta) (m : Meta) :
    UdpSourceStep → Prop
  /-- Another entry is ahead of it. -/
  | behind {now answer} (ahead : before ≠ []) :
      ExplicitUdpUntouched mem c s occ sc before m (.pull now answer)
  /-- The pull selected no row, or another one. -/
  | otherRow {now answer} {s1 : UdpState} {o : Option Usize}
      (select : udpSelectSender mem s now = ok (s1, o)) (other : o ≠ some occ.slot) :
      ExplicitUdpUntouched mem c s occ sc before m (.pull now answer)
  /-- It is the selected head and goes as it stands: it fits, and it was held,
  or its source is the interface's own address. -/
  | sendable {now} {s1 : UdpState} (head : before = [])
      (select : udpSelectSender mem s now = ok (s1, some occ.slot))
      (size : fits_family m.remote m.len c.z4 c.z6 = ok true)
      (source : sc = .Held ∨ (source_ok occ.source occ.remote c.s4 c.s6 = ok true ∧
        toAddress occ.source ∈ hostAddressesOf c)) :
      ExplicitUdpUntouched mem c s occ sc before m (.pull now .Nothing)

/-- The row of `occ` after a step checked it again. The entries ahead of `m`
are the ones before the step, less the head when the pull refused that. Every
entry keeps its place in line and its octets. -/
structure ExplicitUdpRechecked (mem : memory.Memory UM U P Rows Addr) (c : Cfg) (s' : UdpState)
    (step : UdpSourceStep) (occ : ExplicitUdpOccurrence) (sc' : SourceCheck)
    (before : List Meta) (m : Meta) (after : List Meta) (pay : Slice U8)
    (sock' : Socket U P) (kept before' : List Meta) (m' : Meta) (after' : List Meta)
    (met' : Slice Meta) : Prop where
  fifo : kept = before ∨ ∃ head why, before = head :: kept ∧ step.Refused why
  at_ : ExplicitUdpAt mem s' occ sc' sock' before' m' after' met' pay
  aheadChecked : List.Forall₂ (QueueRechecked c.s4 c.s6 c.addrs) kept before'
  entryChecked : QueueRechecked c.s4 c.s6 c.addrs m m'
  behindChecked : List.Forall₂ (QueueRechecked c.s4 c.s6 c.addrs) after after'

/-- What a native source check or pull leaves of `occ`'s entry `m`, queued with
check `sc` between `before` and `after`. -/
inductive ExplicitUdpNext (mem : memory.Memory UM U P Rows Addr) (c : Cfg) (s s' : UdpState)
    (occ : ExplicitUdpOccurrence) (sc : SourceCheck) (before : List Meta) (m : Meta)
    (after : List Meta) (pay : Slice U8) (step : UdpSourceStep) : Prop
  /-- The entry and its row's queue are as they were. -/
  | untouched {sock' : Socket U P} {met' : Slice Meta}
      (at_ : ExplicitUdpAt mem s' occ sc sock' before m after met' pay)
      (why : ExplicitUdpUntouched mem c s occ sc before m step)
  /-- The host has the source: the entry is held, and stands for its request
  when it fits. -/
  | held {sock' : Socket U P} {kept before' : List Meta} {m' : Meta} {after' : List Meta}
      {met' : Slice Meta}
      (row : ExplicitUdpRechecked mem c s' step occ .Held before m after pay sock' kept before' m'
        after' met')
      (present : toAddress occ.source ∈ hostAddressesOf c)
      (accepted : ∀ ports boots ps, ExplicitUdpRequest occ ps →
        fits_family m'.remote m'.len c.z4 c.z6 = ok true → RetainedSendOf c ports boots pay.val m' ps)
  /-- The host has no such source: an entry no check held stays unchecked, and
  one a check held is withdrawn and still stands for its accepted request. -/
  | absent {sock' : Socket U P} {kept before' : List Meta} {m' : Meta} {after' : List Meta}
      {met' : Slice Meta}
      (row : ExplicitUdpRechecked mem c s' step occ (recheckOf occ.source sc .Unchecked) before m
        after pay sock' kept before' m' after' met')
      (missing : toAddress occ.source ∉ hostAddressesOf c)
      (accepted : ∀ c₀ ports boots ps, c.boot = c₀.boot → RetainedSendOf c₀ ports boots pay.val m ps →
        RetainedSendOf c ports boots pay.val m' ps)
  /-- The pull dropped the entry at its head and answered why. -/
  | refused {why : fictionet_interface_datagrams_with_ports.SendRefusal}
      {sock' : Socket U P} {after' : List Meta} {met' : Slice Meta}
      (head : before = []) (answer : step.Refused why) (reason : ExplicitUdpRefusal c occ sc m why)
      (rowAt : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s'.rows occ.slot = ok (some sock'))
      (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock'.tx after' met' pay)
      (behindChecked : List.Forall₂ (QueueRechecked c.s4 c.s6 c.addrs) after after')

private theorem forall₂_split {α β : Type} {r : α → β → Prop} {entry : α} {suffix : List α} :
    ∀ (front : List α) {out : List β}, List.Forall₂ r (front ++ [entry] ++ suffix) out →
      ∃ front' entry' suffix', out = front' ++ [entry'] ++ suffix' ∧ List.Forall₂ r front front' ∧
        r entry entry' ∧ List.Forall₂ r suffix suffix'
  | [], _, .cons head tail => ⟨[], _, _, rfl, .nil, head, tail⟩
  | _ :: front, _, .cons head tail => by
    obtain ⟨front', entry', suffix', rfl, h1, h2, h3⟩ := forall₂_split front tail
    exact ⟨_ :: front', entry', suffix', rfl, .cons head h1, h2, h3⟩

/-- A row checked again holds `occ`'s entry, held or not as the host has its
source. -/
private theorem explicit_next_of_rechecked {mem : memory.Memory UM U P Rows Addr} {c : Cfg}
    {s s' : UdpState} {occ : ExplicitUdpOccurrence} {sc : SourceCheck} {before after kept : List Meta}
    {m : Meta} {pay : Slice U8} {step : UdpSourceStep} {sock' : Socket U P} {es' : List Meta}
    {met' : Slice Meta}
    (hOk : CfgOk c) (hSc : NamedCheck sc) (entry : ExplicitUdpEntry occ sc pay.val m)
    (fifo : kept = before ∨ ∃ head why, before = head :: kept ∧ step.Refused why)
    (rowAt : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s'.rows occ.slot = ok (some sock'))
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock'.tx es' met' pay)
    (entries : List.Forall₂ (QueueRechecked c.s4 c.s6 c.addrs) (kept ++ [m] ++ after) es') :
    ExplicitUdpNext mem c s s' occ sc before m after pay step := by
  obtain ⟨before', m', after', rfl, hAhead, hEntry, hBehind⟩ := forall₂_split kept entries
  obtain ⟨sc', hChecked, entry'⟩ := entry.recheck hOk hSc hEntry
  rcases hChecked with ⟨hHost, rfl⟩ | ⟨hAbsent, rfl⟩
  · exact .held ⟨fifo, ⟨rowAt, view, entry'⟩, hAhead, hEntry, hBehind⟩ hHost
      fun ports boots ps req hFits => entry'.retainedSendOf ports boots hOk hHost req hFits
  · exact .absent ⟨fifo, ⟨rowAt, view, entry'⟩, hAhead, hEntry, hBehind⟩ hAbsent
      fun c₀ ports boots ps hBoot h => h.recheck hOk hBoot hEntry

private theorem named_not_unspecified {mem : memory.Memory UM U P Rows Addr}
    {occ : ExplicitUdpOccurrence} {sc : SourceCheck} {pay : List U8} {m : Meta}
    (hSc : NamedCheck sc) (entry : ExplicitUdpEntry occ sc pay m)
    (boot : fictionet_layer_udp.BootstrapMode UM) : unspecified_source mem m boot = ok false := by
  unfold unspecified_source
  rw [entry.entryEq]
  rcases hSc with rfl | rfl | rfl <;> simp [bind_ok]

private theorem held_source_of_host {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s : UdpState}
    {occ : ExplicitUdpOccurrence} {sc : SourceCheck} {pay : List U8} {m : Meta}
    (hAt : UdpSourcesAt mem c s) (source4 : s.source4 = c.s4) (entry : ExplicitUdpEntry occ sc pay m)
    {fits : Bool} (hFits : fits_family m.remote m.len s.size4_max s.size6_max = ok fits) :
    Udp.held_source mem s m = ok (decide (toAddress occ.source ∈ hostAddressesOf c) && fits) := by
  have hCheck := UdpEffect.check_eq hAt.addresses s.source4 s.source6 m.local
  rw [entry.remoteEq] at hFits
  unfold Udp.held_source
  by_cases hHost : toAddress occ.source ∈ hostAddressesOf c
  · have hHeld := (checkOf_held_iff_mem_hostAddressesOf hAt.cfgOk occ.nonzero).mpr hHost
    rw [source4, hAt.source6, entry.localEq, hHeld] at hCheck
    simp [source4, hAt.source6, entry.localEq, entry.remoteEq, occ.sameFamily, hCheck, hFits, hHost]
  · have hNot := (checkOf_unchecked_iff_not_mem_hostAddressesOf hAt.cfgOk occ.nonzero).mpr hHost
    rw [source4, hAt.source6, entry.localEq, hNot] at hCheck
    simp [source4, hAt.source6, entry.localEq, entry.remoteEq, occ.sameFamily, hCheck, hFits, hHost]

/-- The same readback for an entry with any check a named source carries. -/
theorem udp_explicit_recheck_of_run {mem : memory.Memory UM U P Rows Addr}
    (storage : UdpStorageLaws mem) {c : Cfg} {s s' : UdpState} {step : UdpSourceStep}
    {occ : ExplicitUdpOccurrence} {sc : SourceCheck} {sock : Socket U P} {before after : List Meta}
    {m : Meta} {met : Slice Meta} {pay : Slice U8}
    (sources : UdpSourcesAt mem c s) (named : NamedCheck sc)
    (queued : ExplicitUdpAt mem s occ sc sock before m after met pay)
    (run : step.Runs mem c s s') :
    ExplicitUdpNext mem c s s' occ sc before m after pay step := by
  have hM := Lawful.of_chain storage.metas
  cases run with
  | check source4 run =>
    obtain ⟨_, sock', hCheck, hRow⟩ := udpCheckSources_row storage.rows sources.addresses run queued.rowAt
    rw [source4, sources.source6] at hCheck
    obtain ⟨es', met', view, entries⟩ := socketCheckSource_entries hM queued.view sources.addresses hCheck
    exact explicit_next_of_rechecked sources.cfgOk named queued.entry (Or.inl rfl) hRow view entries
  | @pull _ now answer source4 idle run =>
    obtain ⟨s1, o, hSelect, hCase⟩ := udpPull_idle_cases idle run
    have hKeeps := udpSelectSender_rows storage.rows hSelect
    obtain ⟨d, hRow1⟩ := hKeeps.row _ _ queued.rowAt
    have hS4 : s1.source4 = c.s4 := by rw [hKeeps.fields]; exact source4
    have hSources1 : UdpSourcesAt mem c s1 := by
      have hf := hKeeps.fields
      exact ⟨sources.cfgOk, by rw [hf]; exact sources.source6, by rw [hf]; exact sources.size4,
        by rw [hf]; exact sources.size6, by rw [hf]; exact sources.addresses⟩
    have hAt1 : ExplicitUdpAt mem s1 occ sc { sock with deferred := d } before m after met pay :=
      ⟨hRow1, queued.view, queued.entry⟩
    obtain ⟨fits, hFits, _⟩ := fits_family_ok m.remote m.len s1.size4_max s1.size6_max
    have hFitsC : fits_family m.remote m.len c.z4 c.z6 = ok fits := by
      rw [← hSources1.size4, ← hSources1.size6]; exact hFits
    obtain ⟨b, hSendable, hSendableIff⟩ := sendable_spec mem s1 m
    have hUnspec := named_not_unspecified (mem := mem) named queued.entry s1.bootstrap
    have hHeadFirst : before = [] → Udp.first mem s1 occ.slot = ok (some m) := fun hNil =>
      (first_effect mem _ _ _).mpr (.socket hRow1 (front_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        mem.coreconvertAsMutSelf_PayloadSliceU8Inst (es := after) (by
          have hv := queued.view; rw [hNil] at hv; exact hv)))
    rcases hCase with ⟨rfl, rfl, hSendableHead⟩ | ⟨at_, m₀, rfl, hFirst, hNotSendable, hRun⟩
    · refine .untouched hAt1 ?_
      by_cases hSel : o = some occ.slot
      · subst hSel
        by_cases hNil : before = []
        · have hTrue := hSendableHead _ m rfl (hHeadFirst hNil) hUnspec
          obtain ⟨hSource, hFit⟩ := hSendableIff.mp (Library.ok_inj (hSendable.symm.trans hTrue))
          refine .sendable hNil hSelect (by rw [← hSources1.size4, ← hSources1.size6]; exact hFit) ?_
          rcases hSource with hChecked | hOk
          · left
            rcases named with rfl | rfl | rfl
            · simp [checkedOf, queued.entry.entryEq] at hChecked
            · rfl
            · simp [checkedOf, queued.entry.entryEq] at hChecked
          · right
            rw [hS4, hSources1.source6, queued.entry.localEq, queued.entry.remoteEq] at hOk
            refine ⟨hOk, ?_⟩
            by_contra hAbsent
            rw [source_ok_false_of_not_mem_hostAddressesOf occ.nonzero hAbsent] at hOk
            cases Library.ok_inj hOk
        · exact .behind hNil
      · exact .otherRow hSelect hSel
    · have hRowRun := unsendable_row hM storage.rows hSources1.addresses hRow1 hAt1.view (by simp) hRun
      cases hRowRun with
      | other different hRow' =>
        exact .untouched ⟨hRow', queued.view, queued.entry⟩
          (.otherRow hSelect fun h => different (Option.some.inj h))
      | waits isHead verdict hRow' =>
        subst isHead
        refine .untouched ⟨hRow', queued.view, queued.entry⟩ (.behind fun hNil => ?_)
        cases verdict with
        | specified first _ _ hWaits _ =>
          have hm := Library.ok_inj ((hHeadFirst hNil).symm.trans ((first_copy_ok mem _ _ _).mp first))
          obtain rfl := Option.some.inj hm
          rw [awaits_source_false_of_nonzero mem s1 (by rw [queued.entry.localEq]; exact occ.nonzero)]
            at hWaits
          cases Library.ok_inj hWaits
      | @checked isHead held notLocal verdict sock' es' met' row =>
        subst isHead
        have hEntries := row.entries
        rw [hS4, hSources1.source6] at hEntries
        cases held with
        | true =>
          exact explicit_next_of_rechecked sources.cfgOk named queued.entry (Or.inl rfl) row.rowAt
            row.view (by simpa using hEntries)
        | false =>
          cases before with
          | cons head kept =>
            obtain ⟨why, hWhy⟩ : ∃ why, answerOf false notLocal = .Up (.Sent (.Refused why)) := by
              cases notLocal <;> exact ⟨_, rfl⟩
            exact explicit_next_of_rechecked sources.cfgOk named queued.entry
              (Or.inr ⟨head, why, rfl, now, by rw [hWhy]⟩) row.rowAt row.view (by simpa using hEntries)
          | nil =>
            have hHead := hHeadFirst rfl
            obtain rfl := Option.some.inj (Library.ok_inj (hHead.symm.trans hFirst))
            have hb : b = false := Library.ok_inj (hSendable.symm.trans (hNotSendable hUnspec))
            subst hb
            have hBehind : List.Forall₂ (QueueRechecked c.s4 c.s6 c.addrs) after es' := by
              simpa using hEntries
            cases verdict with
            | empty first =>
              cases Library.ok_inj (hHead.symm.trans ((first_copy_ok mem _ _ _).mp first))
            | unspecified first unspec _ =>
              obtain rfl := Option.some.inj
                (Library.ok_inj (hHead.symm.trans ((first_copy_ok mem _ _ _).mp first)))
              cases Library.ok_inj (hUnspec.symm.trans unspec)
            | specified first _ hHeld _ hFit =>
              obtain rfl := Option.some.inj
                (Library.ok_inj (hHead.symm.trans ((first_copy_ok mem _ _ _).mp first)))
              obtain rfl := Library.ok_inj (hFits.symm.trans hFit)
              have hLookup := Library.ok_inj
                (hHeld.symm.trans (held_source_of_host hSources1 hS4 queued.entry hFits))
              cases fits with
              | false =>
                exact .refused rfl ⟨now, rfl⟩ (.unfit hFitsC) row.rowAt row.view hBehind
              | true =>
                have hAbsent : toAddress occ.source ∉ hostAddressesOf c := by simpa using hLookup
                have sameFamily : same_family m.local m.remote = ok true := by
                  rw [queued.entry.localEq, queued.entry.remoteEq]
                  exact occ.sameFamily
                have nonzero : (toAddress m.local).zero = false := by
                  rw [queued.entry.localEq]
                  exact occ.nonzero
                have namedHead := udp_namedOf_of_nonzero sameFamily nonzero
                rcases named with rfl | rfl | rfl
                · exact .refused rfl ⟨now, by simp [namedHead, answerOf]⟩
                    (.neverHeld hFitsC hAbsent rfl) row.rowAt row.view hBehind
                · have := hSendableIff.mpr ⟨Or.inl (by simp [checkedOf, queued.entry.entryEq]), hFits⟩
                  cases this
                · exact .refused rfl ⟨now, by simp [namedHead, answerOf]⟩
                    (.withdrawn hFitsC hAbsent rfl) row.rowAt row.view hBehind

/-- The next native source check or pull after a send from a named nonzero
source queued it unchecked. The entry is left as it is, or it becomes held and
then stands for its request, or the host has no such address and it stays
unchecked in its place, or the pull refuses it at the head of its row. -/
theorem udp_explicit_unchecked_recheck_of_run {mem : memory.Memory UM U P Rows Addr}
    (storage : UdpStorageLaws mem) {c : Cfg} {s s' : UdpState} {step : UdpSourceStep}
    {occ : ExplicitUdpOccurrence} {sock : Socket U P} {before after : List Meta}
    {m : Meta} {met : Slice Meta} {pay : Slice U8}
    (sources : UdpSourcesAt mem c s)
    (queued : ExplicitUdpAt mem s occ .Unchecked sock before m after met pay)
    (run : step.Runs mem c s s') :
    ExplicitUdpNext mem c s s' occ .Unchecked before m after pay step :=
  udp_explicit_recheck_of_run storage sources (Or.inl rfl) queued run

/-- What the model allows where the native pull refuses the entry. A datagram
too large may be refused with `doesNotFit`, and a source the host does not have
with `sourceNotLocal`, whether or not a prior native source check held it. -/
theorem explicitUdpRefusal_model {c : Cfg} {occ : ExplicitUdpOccurrence} {sc : SourceCheck}
    {pay : List U8} {m : Meta} {why : fictionet_interface_datagrams_with_ports.SendRefusal}
    {ps : Udp.Host.PendingSend} (ports boots : List Udp.Host.ReceivePort)
    (entry : ExplicitUdpEntry occ sc pay m) (req : ExplicitUdpRequest occ ps)
    (reason : ExplicitUdpRefusal c occ sc m why) :
    let f := sendFactsOf c ports boots ps.request
    (fits_family m.remote m.len c.z4 c.z6 = ok false ∧ why = .DoesNotFit ∧
      RetainedSendAllowed f ps.taken (.refused .doesNotFit)) ∨
    (sc = .Withdrawn ∧ why = .SourceNotLocal ∧
      RetainedSendAllowed f ps.taken (.refused .sourceNotLocal)) ∨
    (sc = .Unchecked ∧ why = .SourceNotLocal ∧
      RetainedSendAllowed f ps.taken (.refused .sourceNotLocal) ∧
      ¬ RetainedSendAllowed f ps.taken (.refused .doesNotFit)) := by
  intro f
  have hFits := entry.fits_iff (c := c) ports boots req
  have hTaken : ps.taken.source = some (toAddress occ.source) := req.reported
  have hSame := (retainedSendAllowed_agrees_with_existing_on_compatible (fNow := f) hTaken)
  have hLost (hAbsent : toAddress occ.source ∉ hostAddressesOf c) :
      RetainedSendAllowed f ps.taken (.refused .sourceNotLocal) :=
    (hSame.2.1 req.source _).mpr
      (current_rfc_ordinaryLost_explicit_sourceNotLocal (fNow := f) req.source occ.nonzero hAbsent).1
  cases reason with
  | unfit size =>
    refine Or.inl ⟨size, rfl, hSame.1.mpr (current_rfc_replay_unfit_doesNotFit (fNow := f) ?_).1⟩
    intro h
    rw [hFits.mpr h] at size; cases Library.ok_inj size
  | neverHeld size absent tag =>
    exact Or.inr (Or.inr ⟨tag, rfl, hLost absent,
      retainedSendAllowed_forbids_doesNotFit_when_fits (hFits.mp size)⟩)
  | withdrawn size absent tag => exact Or.inr (Or.inl ⟨tag, rfl, hLost absent⟩)

end ExplicitUdpRecheck

#print axioms udp_explicit_recheck_of_run
#print axioms udp_explicit_unchecked_recheck_of_run
#print axioms explicitUdpRefusal_model

end StackGlue.Poll
