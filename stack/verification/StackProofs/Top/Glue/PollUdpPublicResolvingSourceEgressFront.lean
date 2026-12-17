import Batteries.Tactic.OpenPrivate
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressEntry
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressOrdinarySelected
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressOrdinaryNoSendNative

/-! # The first entry of the row native `prepare` chose

`PublicSourceState.prepare_front` is the state after any `prepare` that answered a
SEND. `PublicSourceState.entry_asked` and `.ordinary_selected` read that SEND back
from the row's first entry, which is one of `entries` or an ordinary packet. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

open private resolved_of_nonzero from StackProofs.Top.Glue.PollUdpColdWildcardManyEgressOrdinarySendable

/-- The native fields of a queued entry. `check` is the one it carries. -/
structure PublicSourceWire (e : PublicSourceEntry) (check : SourceCheck) (pay : List U8) (m : Meta) : Prop where
  entryEq : m.entry = .Outbound e.srcPort check 0#u8 e.hop e.df
  remoteEq : m.remote = e.remote
  portEq : m.port = e.dstPort
  octetsEq : octetsOf pay m = e.payload
  lenEq : m.len.val = e.payload.length
  named : e.occ.initializing = false → NamedCheck check
  boot : e.occ.initializing = true → check = .Unspecified ∨ check = .Revoked

/-- The octets of an entry inside the storage are as many as its length says. -/
theorem octetsOf_length {pay : List U8} {m : Meta} (bound : m.offset.val + m.len.val ≤ pay.length) :
    (octetsOf pay m).length = m.len.val := by
  rw [octetsOf, List.length_take, List.length_drop]; omega

theorem PublicSourceEntry.Match.wire {e : PublicSourceEntry} {c : Cfg} {chosen : Usize}
    {err : Option fictionet_interface_datagrams.SendRefusal} {pay : List U8} {m : Meta} (entry : e.Match pay m)
    (phase : e.QueuedPhase c chosen err) (bound : m.offset.val + m.len.val ≤ pay.length) : ∃ check, PublicSourceWire e check pay m := by
  cases e with
  | wildcard t =>
    obtain ⟨check, queued, w⟩ := entry
    refine ⟨check, w.entryEq, w.remoteEq, w.portEq, w.octetsEq, w.lenEq, fun _ => ?_, fun no => nomatch no⟩
    rcases ColdWildcardPhase.queuedCheck_cases queued with rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
  | named t =>
    have w : ExplicitUdpEntry t.occ t.check pay m := entry
    exact ⟨_, w.entryEq, w.remoteEq, w.portEq, w.octetsEq, w.lenEq,
      fun _ => ExplicitUdpTracked.QueuedPhase.named phase, fun no => nomatch no⟩
  | bootstrap t =>
    have w : BootstrapUdpEntry t.occ t.check pay m := entry
    exact ⟨_, w.entryEq, w.remoteEq, w.portEq, w.octetsEq, (octetsOf_length bound).symm.trans (congrArg List.length w.octetsEq),
      (fun no => nomatch no), fun _ => w.checkOf⟩
  | late occ pos =>
    cases occ with
    | wildcard occ =>
      have w : ColdWildcardEntryMatch occ .Held pay m := entry
      exact ⟨_, w.entryEq, w.remoteEq, w.portEq, w.octetsEq, w.lenEq, fun _ => .inr (.inl rfl), fun no => nomatch no⟩
    | named occ =>
      have w : ExplicitUdpEntry occ .Held pay m := entry
      exact ⟨_, w.entryEq, w.remoteEq, w.portEq, w.octetsEq, w.lenEq, fun _ => .inr (.inl rfl), fun no => nomatch no⟩
    | bootstrap _ => exact False.elim entry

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

theorem PublicSourceEntry.asked_settled {e : PublicSourceEntry} {c : Cfg} {u : UdpState}
    {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)} :
    e.settled.Asked c u unit ↔ e.Asked c u unit := by
  cases e <;> exact ⟨fun ⟨a, b, d, f, g, h, i, j, k⟩ => ⟨a, b, d, f, g, h, i, j, k⟩,
    fun ⟨a, b, d, f, g, h, i, j, k⟩ => ⟨a, b, d, f, g, h, i, j, k⟩⟩

/-- With no SEND error owed nothing is: not by the run and not for an entry. -/
theorem PublicSourceBody.free {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (b : PublicSourceBody mem c s q ups n tagged entries lookups refusal) (idle : s.send_error = none) :
    refusal = none ∧ q.udp.errors = [] := by
  have old := b.report
  cases refusal with
  | none => unfold PublicSourceReport at old; rw [idle] at old; exact ⟨rfl, old⟩
  | some r => have := old.1; rw [idle] at this; cases this

/-- The first native entry of a row whose first entry is `e`. -/
theorem PublicSourceBody.front {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {e : PublicSourceEntry} {sock : Socket U P} {m : Meta} {rest : List Meta} {met : Slice Meta} {pay : Slice U8}
    (b : PublicSourceBody mem c s q ups n tagged entries lookups refusal) (queued : e ∈ entries) (head : e.pos = 0)
    (read : (uRowsFr mem).row s.rows e.slot = ok (some sock))
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock.tx (m :: rest) met pay) :
    publicSourceAt entries e.slot 0 = true ∧ e.Match pay.val m ∧ (∃ check, PublicSourceWire e check pay.val m) ∧
      (∀ a, m.remote = .V4 a → sock.wait_v6 = .None) := by
  have inside := (b.present e queued).1
  have top : publicSourceAt entries e.slot 0 = true := publicSourceAt_iff.mpr ⟨e, queued, rfl, head⟩
  obtain ⟨es, met', pay', tx⟩ := (b.fifo _ sock inside read).tx
  obtain ⟨rfl, rfl, rfl⟩ := view_det view tx.view
  have same_ : ∀ o ∈ entries, o.slot = e.slot → o.pos = 0 → o.Match pay.val m := fun o ho slot pos => by
    obtain ⟨x, get, entry⟩ := tx.tracked o ho slot
    rw [pos] at get
    obtain rfl := Option.some.inj get
    exact entry
  have entry := same_ e queued rfl head
  have bound : m.offset.val + m.len.val ≤ pay.val.length :=
    UdpRing.layout_bounds view.layout (UdpQueue.run m) (List.mem_map.2 ⟨m, List.mem_cons_self, rfl⟩)
  refine ⟨top, entry, entry.wire (b.queuedPhase e queued) bound, fun a v4 => ?_⟩
  have live : sock.tx.len ≠ 0#usize := fun empty => by
    have := view.len; rw [empty] at this; simp at this
  have wait := b.heads _ sock inside read live
  rw [top] at wait
  by_cases none_ : lookups e.slot = .none
  · rw [none_] at wait; exact wait
  · obtain ⟨o, ho, slot, pos, v6⟩ := b.lookupHead _ none_
    obtain ⟨_, w⟩ := (same_ o ho slot pos).wire (b.queuedPhase o ho) bound
    obtain ⟨x, remote⟩ := o.isV6_remote.mp v6
    rw [w.remoteEq, remote] at v4; cases v4

/-- An ordinary first entry: its row has no lookup of an entry. -/
theorem PublicSourceBody.ordinary_idle {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n i : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (b : PublicSourceBody mem c s q ups n tagged entries lookups refusal)
    (ordinary : publicSourceAt entries i 0 = false) : lookups i = .none := by
  by_contra some_
  obtain ⟨e, he, slot, pos, _⟩ := b.lookupHead i some_
  rw [publicSourceAt_iff.mpr ⟨e, he, slot, pos⟩] at ordinary; cases ordinary

/-- The packet an ordinary first entry stands for. -/
theorem PublicSourceBody.ordinary_front {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n i : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {sock : Socket U P} {m : Meta} {rest : List Meta} {met : Slice Meta} {pay : Slice U8}
    (b : PublicSourceBody mem c s q ups n tagged entries lookups refusal) (inside : i.val < n.val)
    (ordinary : publicSourceAt entries i 0 = false)
    (read : (uRowsFr mem).row s.rows i = ok (some sock))
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock.tx (m :: rest) met pay) :
    ∃ earlier packet later, tagged = earlier ++ (i, packet) :: later ∧ pendingAtRow i earlier = [] ∧
      HeadResolution sock.wait_v6 packet.resolution ∧
      RetainedSendOf c q.udp.host.ports q.udp.host.bootstrap pay.val m packet ∧ packet ∈ q.pending := by
  have live : sock.tx.len ≠ 0#usize := fun empty => by
    have := view.len; rw [empty] at this; simp at this
  have head := b.heads _ sock inside read live
  rw [ite_eq_right (by simp [ordinary])] at head
  obtain ⟨packet, first, status⟩ := head
  obtain ⟨earlier, later, split, noEarlier, _⟩ := pendingAtRow_head_position first
  obtain ⟨es, met', pay', tx⟩ := (b.fifo _ sock inside read).tx
  obtain ⟨rfl, rfl, rfl⟩ := view_det view tx.view
  have sends := tx.ordinary
  rw [show m :: rest = [m] ++ rest from rfl, publicOrdinaryFrom_append, publicOrdinaryFrom_one,
    ite_eq_right (by simp [ordinary])] at sends
  obtain ⟨more, all⟩ := List.head?_eq_some_iff.mp first
  rw [all] at sends
  refine ⟨earlier, packet, later, split, noEarlier, status, ?_, ?_⟩
  · cases sends with | cons one _ => exact one
  · rw [← b.queueMap, split, List.map_append, List.map_cons]
    exact List.mem_append_right _ List.mem_cons_self

theorem PublicSourceState.prepare_front {mem : memory.Memory UM U P Rows Addr}
    (laws : RowsOk (uRowsFr mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u ready : UdpState}
    {l : List RetainedUdpEvent} {h : List PublicUdpHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)} {now : U64}
    {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged entries lookups refusal)
    (run : udpPrepare mem u now = ok (some unit, ready)) :
    refusal = none ∧ (∃ s1, UdpPreparedHead mem n u s1 ready now unit) ∧ ready.chosen.val < n.val ∧
      ready.send_error = none ∧ ready.source4 = u.source4 ∧ ready.source6 = u.source6 ∧
      PublicSourceState mem c₀ facts₀ n ready l h q tagged (entries.map (·.settled)) lookups none := by
  obtain ⟨s1, prepared⟩ := udp_prepare_head_of_run laws st.body.count st.body.boot.mode st.body.bootstrapMode
    (fun i sock inside read => let ⟨es, met, pay, tx⟩ := (st.body.fifo i sock inside read).tx; ⟨es, met, pay, tx.view⟩)
    run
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

/-- The SEND of the entry first on the chosen row. -/
theorem PublicSourceBody.entry_asked {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {e : PublicSourceEntry} {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (b : PublicSourceBody mem c s q ups n tagged (entries.map (·.settled)) lookups refusal) (queued : e ∈ entries)
    (head : e.pos = 0) (ready : RetainedReady mem s n unit) (chosen : s.chosen = e.slot) : e.Asked c s unit := by
  rw [← PublicSourceEntry.asked_settled]
  obtain ⟨noError, i, sock, met, pay, m, rest, source, initializing, at_, inside, read, view, fits, total,
    request, _, case_⟩ := ready.ready
  obtain rfl : i = e.settled.slot := at_.symm.trans (chosen.trans e.settled_slot.symm)
  have member : e.settled ∈ entries.map (·.settled) := List.mem_map_of_mem queued
  have phase := b.queuedPhase _ member
  obtain ⟨_, entry, ⟨check, w⟩, _⟩ := b.front member (by simpa using head) read view
  have len : unit.len.val = 8 + e.settled.payload.length := by
    have add := UScalar.add_equiv HEADER m.len
    rw [total] at add
    rw [add.2.1, UdpLayerSend.header_val, w.lenEq]
  have finish : source = e.settled.sendSource s →
      (e.settled.fromHost → toAddress (e.settled.sendSource s) ∈ hostAddressesOf c) →
      initializing = e.settled.occ.initializing → e.settled.Asked c s unit := by
    rintro rfl held rfl
    unfold send_of at request
    rw [w.entryEq] at request
    obtain ⟨_, _, request⟩ := Library.bind_ok_inv request
    have fields := Library.ok_inj request
    exact ⟨len, by rw [← fields], held, by rw [← fields]; exact w.remoteEq, by rw [← fields], by rw [← fields],
      by rw [← fields], by rw [← fields], by rw [← fields]⟩
  cases zero_ : e.settled.occ.initializing with
  | true =>
    cases e with
    | wildcard _ | named _ => cases zero_
    | late occ _ =>
      cases occ with
      | wildcard _ | named _ => cases zero_
      | bootstrap _ => exact False.elim entry
    | bootstrap t =>
      have match_ : BootstrapUdpEntry t.occ t.check pay.val m := entry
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
  have sendable := ready.sendable _ sock met pay m rest at_ read view (by rw [named]; rfl)
  obtain ⟨_, again, sendableIff⟩ := sendable_spec mem s m
  obtain rfl := Library.ok_inj (again.symm.trans sendable)
  obtain ⟨origin, _⟩ := sendableIff.mp rfl
  -- The address native code resolved, and that the host has it.
  obtain ⟨from_, held⟩ : source = e.settled.sendSource s ∧
      (e.settled.fromHost → toAddress (e.settled.sendSource s) ∈ hostAddressesOf c) := by
    cases e with
    | bootstrap _ => cases zero_
    | late occ _ =>
      refine ⟨?_, False.elim⟩
      cases occ with
      | bootstrap _ => cases zero_
      | wildcard occ =>
        have wild : ColdWildcardEntryMatch occ .Held pay.val m := entry
        rw [wild.localEq, coldWildcard_resolved_eq] at resolves; exact (Library.ok_inj resolves).symm
      | named occ =>
        have named : ExplicitUdpEntry occ .Held pay.val m := entry
        rw [named.localEq, resolved_of_nonzero _ _ _ occ.nonzero] at resolves
        exact (Library.ok_inj resolves).symm
    | wildcard t =>
      obtain ⟨chk, queued, wild⟩ := entry
      refine ⟨?_, fun _ => ?_⟩
      · rw [wild.localEq, coldWildcard_resolved_eq] at resolves; exact (Library.ok_inj resolves).symm
      · change toAddress (coldWildcardResolvedAddr t.occ.family s.source4 s.source6) ∈ _
        rw [config.source4, config.source6]
        refine coldWildcard_resolved_mem_host ?_
        rcases ColdWildcardPhase.queuedCheck_cases queued with rfl | rfl
        · rcases origin with checked | own
          · rw [wild.entryEq] at checked; cases checked
          · rw [wild.localEq, wild.remoteEq, coldWildcard_source_ok t.settled.occ.remoteOk, config.source4,
              config.source6] at own
            exact Library.ok_inj own
        · obtain ⟨occ, pos, kind⟩ := t
          cases kind with
          | unchecked => cases queued
          | syncedHeld => exact phase
          | prepared _ => exact phase
          | pendingUnsentRefusal _ => cases queued
    | named t =>
      have named : ExplicitUdpEntry t.occ t.check pay.val m := entry
      have phase : t.QueuedPhase c := phase
      refine ⟨?_, fun _ => ?_⟩
      · rw [named.localEq, resolved_of_nonzero _ _ _ t.occ.nonzero] at resolves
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

/-- The SEND of the ordinary packet first on the chosen row. -/
theorem PublicSourceState.ordinary_selected {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState} {l : List RetainedUdpEvent}
    {h : List PublicUdpHistoryItem} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (st : PublicSourceState mem c₀ facts₀ n s l h q tagged entries lookups refusal)
    (ready : RetainedReady mem s n unit) (ordinary : publicSourceAt entries s.chosen 0 = false) :
    ∃ earlier packet later src addrs sent,
      ColdWildcardOrdinarySelected mem c₀ s q tagged earlier later packet src addrs sent unit ∧
      packet.request.dfMode = Udp.Host.udpDfMode unit.requested.df_mode ∧
      packet.request.destination = toAddress unit.requested.destination := by
  have b := st.body
  obtain ⟨noError, i, sock, met, pay, m, rest, source, initializing, rfl, inside, read, view, fits, total,
    request, _, case_⟩ := ready.ready
  obtain ⟨_, noErrors⟩ := b.free noError
  obtain ⟨earlier, packet, later, split, first, status, sent, queued⟩ := b.ordinary_front inside ordinary read view
  have bound : m.offset.val + m.len.val ≤ pay.length :=
    UdpRing.layout_bounds view.layout (UdpQueue.run m) (List.mem_map.2 ⟨m, List.mem_cons_self, rfl⟩)
  obtain ⟨live, addrs, sp, out_⟩ := udp_prepared_sendable b.config b.bootstrapMode b.boot ready rfl read view
    fits total request case_ sent bound
  have committed : committedReq packet.request packet.taken.source =
      { packet.request with source := some (toAddress m.local) } := by rw [sent.reported]; rfl
  obtain ⟨out, allowed, asks, unit_⟩ := out_.sends _ rfl
  obtain ⟨hSource, hDestination⟩ := send_of_addresses request
  refine ⟨earlier, packet, later, toAddress m.local, addrs, out,
    { split := split
      first := first
      source := congrArg (fun a => (packet.request, a)) sent.reported
      live := live
      notFailed := st.slotSound noError noErrors packet queued
      allowed := ?_
      len := by simpa [committed] using out_.len
      sameIp := by rw [hSource, hDestination]; exact out_.same_ip
      request := asks
      unit := fun raw h => unit_ raw (by simpa [committed] using h)
      entry := ⟨sock, m, rest, met, pay, read, view, status, sent⟩ }, ?_, by rw [hDestination]; exact sent.destination.symm⟩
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
