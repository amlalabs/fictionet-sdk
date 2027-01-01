import UdpLayer.Top.SendAddresses
import StackProofs.Top.Glue.PollNetTraceBootstrapPermission
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressEntry
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressOrdinarySelected
import StackProofs.Top.Glue.PollUdpColdWildcardPullQuietOutcome
import StackProofs.Top.Glue.PollUdpRetainedBundleSelect
import StackProofs.Top.Glue.PollUdpRetainedSourceHead
import UdpLayer.Top.NamedSource
import UdpLayer.Top.PreparedHead

/-! # The first entry of the row native `prepare` chose

`PublicSourceState.prepare_front` is the state after any `prepare` that answered a
SEND. `PublicSourceState.entry_asked` and `.ordinary_selected` read that SEND back
from the row's first entry, which is one of `entries` or an ordinary packet. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- The native fields of a queued entry. `check` is the one it carries. -/
structure PublicSourceWire (e : PublicSourceEntry) (check : SourceCheck) (pay : List U8) (m : Meta) : Prop where
  entryEq : m.entry = .Outbound e.srcPort check 0#u8 e.hop e.df e.options
  remoteEq : m.remote = e.remote
  portEq : m.port = e.dstPort
  octetsEq : octetsOf pay m = e.payload
  lenEq : m.len.val = e.payload.length
  named : e.occ.initializing = false → NamedCheck check
  boot : e.occ.initializing = true → check = .Unspecified ∨ check = .Revoked

theorem PublicSourceWire.options {e : PublicSourceEntry} {check : SourceCheck} {pay : List U8} {m : Meta}
    (w : PublicSourceWire e check pay m) : (optionsOf m).val = e.options.len.val := by
  rw [optionsOf, w.entryEq]; exact U8.cast_Usize_val_eq _

/-- The octets of an entry inside the storage are as many as its length says. -/
theorem octetsOf_length {pay : List U8} {m : Meta} (bound : m.offset.val + m.len.val ≤ pay.length) :
    (UdpQueue.octetsOf pay m).length = m.len.val := by
  rw [UdpQueue.octetsOf, List.length_take, List.length_drop]; omega

theorem PublicSourceEntry.Match.wire {e : PublicSourceEntry} {c : Cfg} {pay : List U8} {m : Meta} (entry : e.Match pay m)
    (phase : e.QueuedPhase c) (bound : m.offset.val + m.len.val ≤ pay.length) : ∃ check, PublicSourceWire e check pay m := by
  cases e with
  | wildcard t =>
    have w : ColdWildcardEntryMatch t.occ t.check pay m := entry.entry
    exact ⟨_, w.entryEq, w.remoteEq, w.portEq, w.octetsEq, w.lenEq,
      fun _ => (ColdWildcardTracked.QueuedPhase.cases phase).imp_right .inl, fun no => nomatch no⟩
  | named t =>
    have w : ExplicitUdpEntry t.occ t.check pay m := entry.entry
    exact ⟨_, w.entryEq, w.remoteEq, w.portEq, w.octetsEq, w.lenEq,
      fun _ => ExplicitUdpTracked.QueuedPhase.named phase, fun no => nomatch no⟩
  | bootstrap t =>
    have w : BootstrapUdpEntry t.occ t.check pay m := entry.entry
    exact ⟨_, w.entryEq, w.remoteEq, w.portEq, w.octetsEq, (octetsOf_length bound).symm.trans (congrArg List.length w.octetsEq),
      (fun no => nomatch no), fun _ => w.checkOf⟩

theorem PublicSourceWire.specified {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr}
    {e : PublicSourceEntry} {check : SourceCheck} {pay : List U8} {m : Meta} (w : PublicSourceWire e check pay m)
    (ordinary : e.occ.initializing = false) : unspecOf m.entry = false ∧ ∀ boot : fictionet_layer_udp.BootstrapMode UM,
      unspecified_source mem m boot = ok false := by
  refine ⟨?_, fun boot => ?_⟩
  · rw [w.entryEq]; rcases w.named ordinary with rfl | rfl | rfl <;> rfl
  · unfold unspecified_source
    rw [w.entryEq]
    rcases w.named ordinary with rfl | rfl | rfl <;> simp [bind_ok]

theorem PublicSourceEntry.isV6_remote (e : PublicSourceEntry) : e.occ.isV6 ↔ ∃ o, e.remote = .V6 o := by
  unfold PublicSourceEntry.remote
  cases e.occ with
  | named t => exact Iff.rfl
  | bootstrap t => exact ⟨False.elim, fun ⟨_, no⟩ => nomatch no⟩
  | wildcard t =>
    have family := t.remoteOk
    change t.family = .v6 ↔ ∃ o, t.remote = .V6 o
    cases fam : t.family with
    | v4 => rw [fam] at family; obtain ⟨o, eq, _⟩ := family; simp [eq]
    | v6 => rw [fam] at family; obtain ⟨o, eq, _⟩ := family; simp [eq]

/-- The wildcard's source in a family the host has an address in is the host's. -/
theorem coldWildcard_resolved_mem_host {fam : ColdWildcardFamily} {c : Cfg}
    (fallback : coldWildcardFallbackOk fam c.s4 c.s6 = true) :
    toAddress (coldWildcardResolvedAddr fam c.s4 c.s6) ∈ hostAddressesOf c := by
  cases fam with
  | v4 =>
    unfold coldWildcardFallbackOk at fallback
    simp only [Bool.and_eq_true, decide_eq_true_eq] at fallback
    exact (mem_hostAddressesOf_v4 c _).mpr (.inl ⟨fallback.1, from_to_u32 _⟩)
  | v6 =>
    unfold coldWildcardFallbackOk at fallback
    simp only [Bool.and_eq_true, decide_eq_true_eq] at fallback
    exact (mem_hostAddressesOf_v6 c _).mpr (.inl ⟨fallback.1, from_to_u128 _⟩)

theorem sameIp_of_family {a b : addresses.Address} (family : same_family a b = ok true) :
    ∃ addrs, SameIp a b addrs := by
  revert family
  cases a with
  | V4 a =>
    cases b with
    | V4 b => exact fun _ => ⟨Udp.IpAddrs.v4 (octs a.val) (octs b.val)
        (by rw [octs_length]; exact a.property) (by rw [octs_length]; exact b.property), rfl, rfl⟩
    | V6 _ => intro no; simp [same_family] at no
  | V6 a =>
    cases b with
    | V4 _ => intro no; simp [same_family] at no
    | V6 b => exact fun _ => ⟨Udp.IpAddrs.v6 (octs a.val) (octs b.val)
        (by rw [octs_length]; exact a.property) (by rw [octs_length]; exact b.property), rfl, rfl⟩

section Front

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsFr (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

theorem PublicSourceEntry.sameIp (e : PublicSourceEntry) (u : UdpState) :
    ∃ addrs, SameIp (e.sendSource u) e.remote addrs := by
  refine sameIp_of_family ?_
  unfold PublicSourceEntry.sendSource PublicSourceEntry.remote
  cases e.occ with
  | named t => exact t.sameFamily
  | bootstrap t => simp [same_family, bootstrapUdpZero, PublicSourceOccurrence.remote]
  | wildcard t =>
    have family := t.remoteOk
    change same_family (coldWildcardResolvedAddr t.family u.source4 u.source6) t.remote = _
    cases fam : t.family with
    | v4 => rw [fam] at family; obtain ⟨o, eq, _⟩ := family; rw [eq]; simp [same_family, coldWildcardResolvedAddr]
    | v6 => rw [fam] at family; obtain ⟨o, eq, _⟩ := family; rw [eq]; simp [same_family, coldWildcardResolvedAddr]

/-- With no SEND error owed nothing is: not by the run and not for an entry. -/
theorem PublicSourceBody.free {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (b : PublicSourceBody mem c s q ups n tagged entries refusal) (idle : s.send_error = none) :
    refusal = none ∧ q.udp.errors = [] := by
  have old := b.report
  cases refusal with
  | none => unfold PublicSourceReport at old; rw [idle] at old; exact ⟨rfl, old⟩
  | some r => have := old.1; rw [idle] at this; cases this

/-- The native entry of the datagram `e`. -/
theorem PublicSourceBody.front {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {e : PublicSourceEntry} {sock : Socket U P} {es : List Meta} {met : Slice Meta} {pay : Slice U8} {m : Meta}
    (b : PublicSourceBody mem c s q ups n tagged entries refusal) (queued : e ∈ entries)
    (at_ : UdpQueuedAt mem s e.slot e.pos sock es met pay m) :
    e.Match pay.val m ∧ ∃ check, PublicSourceWire e check pay.val m := by
  obtain ⟨_, _, _, tx⟩ := (b.fifo _ sock (b.present e queued).1 at_.read).tx
  obtain ⟨rfl, rfl, rfl⟩ := view_det at_.view tx.view
  obtain ⟨_, get, entry⟩ := tx.tracked e queued rfl
  rw [at_.get] at get
  obtain rfl := Option.some.inj get
  exact ⟨entry, entry.wire (b.queuedPhase e queued) at_.bound⟩

/-- The packet an ordinary datagram stands for. -/
theorem PublicSourceBody.ordinary_front {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n i : Usize} {k : Nat}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {sock : Socket U P} {es : List Meta} {met : Slice Meta} {pay : Slice U8} {m : Meta}
    (b : PublicSourceBody mem c s q ups n tagged entries refusal) (inside : i.val < n.val)
    (at_ : UdpQueuedAt mem s i k sock es met pay m) (ordinary : publicSourceAt entries i k = false) :
    ∃ earlier packet later, tagged = earlier ++ (i, packet) :: later ∧
      (pendingAtRow i earlier).length = publicOrdinaryBefore entries i k ∧
      RetainedSendOf c q.udp.host.ports q.udp.host.bootstrap pay.val m packet ∧ packet ∈ q.pending := by
  obtain ⟨_, _, _, tx⟩ := (b.fifo _ sock inside at_.read).tx
  obtain ⟨rfl, rfl, rfl⟩ := view_det at_.view tx.view
  obtain ⟨here, rfl⟩ := List.getElem?_eq_some_iff.1 at_.get
  have sends := tx.ordinary
  rw [publicOrdinaryFrom_split entries i here, ite_eq_right (by simp [ordinary]), List.append_assoc] at sends
  obtain ⟨before, rest, first, others, split⟩ := UdpLayerTop.forall₂_split sends
  obtain ⟨packet, later, one, _, rfl⟩ := List.forall₂_cons_left_iff.mp others
  obtain ⟨earlier, later, rfl, count⟩ := pendingAtRow_split (tagged := tagged) (i := i) (packet := packet)
    (place := before.length) (by rw [split]; simp)
  refine ⟨earlier, packet, later, rfl, (count.trans first.length_eq.symm).trans (publicOrdinaryFrom_take_length entries i (Nat.le_of_lt here)), one, ?_⟩
  rw [← b.queueMap, List.map_append, List.map_cons]
  exact List.mem_append_right _ List.mem_cons_self

/-- Every datagram queued on a row has an allowed length. -/
theorem PublicSourceBody.lengths {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n i : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)} {sock : Socket U P}
    (b : PublicSourceBody mem c s q ups n tagged entries refusal) (inside : i.val < n.val)
    (read : (uRowsFr mem).row s.rows i = ok (some sock)) :
    ∃ es met pay, View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay ∧
      ∀ m ∈ es, LengthAllowed m.remote m.len := by
  obtain ⟨es, met, pay, tx⟩ := (b.fifo i sock inside read).tx
  refine ⟨es, met, pay, tx.view, fun m queued => ?_⟩
  obtain ⟨k, get⟩ := List.getElem?_of_mem queued
  have at_ : UdpQueuedAt mem s i k sock es met pay m := ⟨read, tx.view, get⟩
  cases one : publicSourceAt entries i k with
  | true =>
    obtain ⟨e, here, rfl, rfl⟩ := publicSourceAt_iff.mp one
    exact (b.front here at_).1.allowed
  | false =>
    obtain ⟨_, _, _, _, _, sent, _⟩ := b.ordinary_front inside at_ one
    exact sent.fits

theorem PublicSourceState.prepare_front {mem : memory.Memory UM U P Rows Addr}
    (laws : RowsOk (uRowsFr mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u ready : UdpState}
    {l : List RetainedUdpEvent} {h : List PublicUdpHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)} {now : U64}
    {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged entries refusal)
    (run : udpPrepare mem u now = ok (some unit, ready)) :
    refusal = none ∧ (∃ s1, UdpPreparedHead mem n u s1 ready now unit) ∧ ready.chosen.val < n.val ∧
      ready.send_error = none ∧ ready.source4 = u.source4 ∧ ready.source6 = u.source6 ∧
      PublicSourceState mem c₀ facts₀ n ready l h q tagged entries none := by
  obtain ⟨s1, prepared⟩ := udp_prepare_head_of_run laws st.body.count st.body.boot.mode st.body.bootstrapMode
    (fun _ _ => st.body.lengths) run
  obtain ⟨rfl, _⟩ := st.body.free prepared.noError
  have state := prepared.state
  have frame : UdpPullFrame u ready := by
    have old := prepared.select.frame
    unfold UdpPullFrame at old ⊢
    rw [state, old]
  refine ⟨rfl, ⟨s1, prepared⟩, (prepared.select.chosen _ rfl).1, ?_, ?_, ?_,
    st.with_selection laws frame (by rw [state]; exact prepared.select.count)
      (by rw [state]; exact prepared.select.rows)⟩
  · rw [frame]; exact prepared.noError
  · rw [frame]
  · rw [frame]

/-- The SEND of the entry the chosen row sends next. -/
theorem PublicSourceBody.entry_asked {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {e : PublicSourceEntry} {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
    (b : PublicSourceBody mem c s q ups n tagged entries refusal) (queued : e ∈ entries)
    {sock : Socket U P} {es : List Meta} {met : Slice Meta} {pay : Slice U8} {m : Meta}
    (next : UdpNextAt mem s e.slot e.pos sock es met pay m)
    (ready : RetainedReady mem s n unit) (chosen : s.chosen = e.slot) : e.Asked c s unit := by
  obtain ⟨noError, i, sock', es', met', pay', m', source, initializing, rfl, inside, read, view, place, _, total,
    request, _, case_⟩ := ready.ready
  rw [chosen] at read
  obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans next.read))
  obtain ⟨rfl, rfl, rfl⟩ := view_det view next.view
  obtain rfl := Option.some.inj (place.symm.trans next.place)
  have phase := b.queuedPhase _ queued
  obtain ⟨entry, check, w⟩ := b.front queued next.toUdpQueuedAt
  have len : unit.len.val = 8 + e.payload.length := by
    have add := UScalar.add_equiv HEADER m'.len
    rw [total] at add
    rw [add.2.1, UdpLayerSend.header_val, w.lenEq]
  have finish : source = e.sendSource s →
      (e.fromHost → toAddress (e.sendSource s) ∈ hostAddressesOf c) →
      initializing = e.occ.initializing → e.Asked c s unit := by
    rintro rfl held rfl
    unfold send_of at request
    rw [w.entryEq] at request
    obtain ⟨_, _, request⟩ := Library.bind_ok_inv request
    have fields := Library.ok_inj request
    exact ⟨len, by rw [← fields], held, by rw [← fields]; exact w.remoteEq, by rw [← fields], by rw [← fields],
      by rw [← fields], by rw [← fields], by rw [← fields], by rw [← fields]⟩
  cases zero_ : e.occ.initializing with
  | true =>
    cases e with
    | wildcard _ | named _ => cases zero_
    | bootstrap t =>
      have match_ : BootstrapUdpEntry t.occ t.check pay'.val m' := entry.entry
      have on : c.boot = .Acquiring := phase
      obtain ⟨_, off, _⟩ | ⟨rfl, rfl, _⟩ := case_
      · have no := off _ b.boot.mode
        rw [on, match_.entryEq] at no
        rcases match_.checkOf with is_ | is_ <;> rw [is_] at no <;> cases no
      · exact finish match_.localEq False.elim rfl
  | false =>
  obtain ⟨named, notBoot⟩ := w.specified (mem := mem) zero_
  obtain ⟨rfl, _, resolves⟩ | ⟨_, _, isBoot, _⟩ := case_
  swap
  · rw [w.entryEq] at isBoot
    rcases w.named zero_ with rfl | rfl | rfl <;> cases isBoot
  have config := b.config
  have sendable := ready.sendable _ _ _ _ _ (chosen ▸ read) view place (by rw [named]; rfl)
  obtain ⟨_, again, sendableIff⟩ := sendable_spec mem s _
  obtain rfl := Library.ok_inj (again.symm.trans sendable)
  have origin := sendableIff.mp rfl
  -- The address native code resolved, and that the host has it.
  obtain ⟨from_, held⟩ : source = e.sendSource s ∧
      (e.fromHost → toAddress (e.sendSource s) ∈ hostAddressesOf c) := by
    cases e with
    | bootstrap _ => cases zero_
    | wildcard t =>
      have wild : ColdWildcardEntryMatch t.occ t.check pay'.val m' := entry.entry
      refine ⟨?_, fun _ => ?_⟩
      · rw [wild.localEq, coldWildcard_resolved_eq] at resolves; exact (Library.ok_inj resolves).symm
      · change toAddress (coldWildcardResolvedAddr t.occ.family s.source4 s.source6) ∈ _
        rw [config.source4, config.source6]
        refine coldWildcard_resolved_mem_host ?_
        rcases origin with checked | own
        · rw [wild.entryEq] at checked
          have held : t.check = .Held := by
            rcases ColdWildcardTracked.QueuedPhase.cases phase with is_ | is_
            · rw [is_] at checked; cases checked
            · exact is_
          have phase : t.QueuedPhase c := phase
          unfold ColdWildcardTracked.QueuedPhase at phase
          rw [held] at phase; exact phase
        · rw [wild.localEq, wild.remoteEq, coldWildcard_source_ok t.occ.remoteOk, config.source4, config.source6] at own
          exact Library.ok_inj own
    | named t =>
      have named : ExplicitUdpEntry t.occ t.check pay'.val m' := entry.entry
      have phase : t.QueuedPhase c := phase
      refine ⟨?_, fun _ => ?_⟩
      · rw [named.localEq, named_source_kept t.occ.nonzero] at resolves
        exact (Library.ok_inj resolves).symm
      · change toAddress t.occ.source ∈ _
        rcases origin with checked | own
        · rw [named.entryEq] at checked
          have : t.check = .Held := by
            rcases ExplicitUdpTracked.QueuedPhase.named phase with eq | eq | eq
            · rw [eq] at checked; cases checked
            · exact eq
            · rw [eq] at checked; cases checked
          unfold ExplicitUdpTracked.QueuedPhase at phase; rw [this] at phase; exact phase
        · by_contra absent
          rw [named.localEq, config.source4, config.source6,
            source_ok_false_of_not_mem_hostAddressesOf t.occ.nonzero absent] at own
          cases Library.ok_inj own
  exact finish from_ held zero_.symm

/-- The datagram from 0.0.0.0 that the chosen row sends next has its permission. -/
theorem PublicSourceBody.bootstrap_goes {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {t : BootstrapUdpTracked} {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
    (b : PublicSourceBody mem c s q ups n tagged entries refusal) (queued : .bootstrap t ∈ entries)
    (sends : UdpSendsAt mem s t.occ.slot t.pos) (ready : RetainedReady mem s n unit) (chosen : s.chosen = t.occ.slot) :
    t.check = .Unspecified ∧ ∃ i, UdpHolds mem s t.occ.srcPort i := by
  obtain ⟨_, _, _, _, _, next⟩ := sends
  obtain ⟨_, _, _, _, _, _, m, _, _, rfl, _, read, view, place, _, _, _, _, case_⟩ := ready.ready
  rw [chosen] at read
  obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans next.read))
  obtain ⟨rfl, rfl, rfl⟩ := view_det view next.view
  obtain rfl := Option.some.inj (place.symm.trans next.place)
  have is_ : BootstrapUdpEntry t.occ t.check _ m := (b.front queued next.toUdpQueuedAt).1.entry
  obtain ⟨_, off, _⟩ | ⟨_, _, boot, _, _, i, row, holder⟩ := case_
  · have on : c.boot = .Acquiring := b.queuedPhase _ queued
    have no := off _ b.boot.mode
    rw [on, is_.entryEq] at no
    rcases is_.checkOf with check | check <;> rw [check] at no <;> cases no
  · refine ⟨is_.checkOf.resolve_right fun revoked => ?_, i, row, holder.row,
      holder.port_eq.trans (by rw [is_.entryEq]; rfl), holder.acquiring⟩
    rw [is_.entryEq, revoked] at boot; cases boot

/-- The SEND of the ordinary packet the chosen row sends next. -/
theorem PublicSourceState.ordinary_selected {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState} {l : List RetainedUdpEvent}
    {h : List PublicUdpHistoryItem} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {entries : List PublicSourceEntry}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
    (st : PublicSourceState mem c₀ facts₀ n s l h q tagged entries refusal)
    {k : Nat} (ready : RetainedReady mem s n unit) (sends : UdpSendsAt mem s s.chosen k)
    (ordinary : publicSourceAt entries s.chosen k = false) :
    ∃ earlier packet later src addrs sent,
      ColdWildcardOrdinarySelected mem c₀ s q tagged earlier later entries k packet src addrs sent unit ∧
      packet.request.dfMode = Udp.Host.udpDfMode unit.requested.df_mode ∧
      packet.request.destination = toAddress unit.requested.destination := by
  have b := st.body
  obtain ⟨_, _, _, _, _, next⟩ := sends
  obtain ⟨noError, _, sock', es', met', pay', m', source, initializing, rfl, inside, read, view, place, _, total,
    request, _, case_⟩ := ready.ready
  obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans next.read))
  obtain ⟨rfl, rfl, rfl⟩ := view_det view next.view
  obtain rfl := Option.some.inj (place.symm.trans next.place)
  obtain ⟨_, noErrors⟩ := b.free noError
  obtain ⟨earlier, packet, later, split, before, sent, queued⟩ := b.ordinary_front inside next.toUdpQueuedAt ordinary
  obtain ⟨live, addrs, sp, out_⟩ := udp_prepared_sendable b.config b.bootstrapMode b.boot ready next
    total request case_ sent
  have committed : committedReq packet.request packet.taken.source =
      { packet.request with source := some (toAddress m'.local) } := by rw [sent.reported]; rfl
  obtain ⟨out, allowed, asks, unit_⟩ := out_.sends _ rfl
  have options : Udp.Host.optionOctets (committedReq packet.request packet.taken.source) =
      Udp.Host.optionOctets packet.request := by rw [committed]; rfl
  obtain ⟨hSource, hDestination⟩ := UdpEffect.send_of_addresses request
  refine ⟨earlier, packet, later, toAddress m'.local, addrs, out,
    { split := split
      source := congrArg (fun a => (packet.request, a)) sent.reported
      live := live
      notFailed := st.slotSound noError noErrors packet queued
      allowed := ?_
      len := by rw [← options]; simpa [committed] using out_.len
      sameIp := by rw [hSource, hDestination]; exact out_.same_ip
      request := asks
      unit := fun raw h => unit_ raw (by rw [← options] at h; simpa [committed] using h)
      before, ordinary
      entry := ⟨_, _, _, _, _, next, sent⟩ }, ?_, by rw [hDestination]; exact sent.destination.symm⟩
  · unfold RetainedSendAllowed
    rw [live, show committedReq packet.taken.req packet.taken.source = _ from committed]
    rw [committed] at allowed
    exact allowed
  · obtain ⟨o, entry, _, _, _, df, _⟩ := sent.outbound
    unfold send_of at request
    rw [entry] at request
    obtain ⟨_, _, request⟩ := Library.bind_ok_inv request
    rw [← Library.ok_inj request]
    exact df.symm

end Front

end StackGlue.Poll
