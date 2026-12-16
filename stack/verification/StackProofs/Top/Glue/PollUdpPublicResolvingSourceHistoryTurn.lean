import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryMove
import StackProofs.Top.Glue.PollUdpExplicitSourceRecheck
import StackProofs.Top.Glue.PollUdpExplicitSourceRecheckEmit
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressOrdinaryNative
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressOrdinaryEmitNative

/-! # A datagram from a named source at the front of the row native code chose

Four native calls, each on the whole table:
- `pull`: it stays for `prepare`, or its source is looked up and found, or it is
  dropped with the reason;
- `prepare`: its SEND names the caller's source and DF mode;
- `emit`: the octets of the datagram, and the entry leaves;
- `unsent`: the entry leaves and its report is owed.
Each keeps the model's run and history: the ordinary run never held it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section Turn

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

private abbrev uRowsPt (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

private theorem named_specified {mem : memory.Memory UM U P Rows Addr} {occ : ExplicitUdpOccurrence}
    {sc : SourceCheck} {pay : List U8} {m : Meta} (named : NamedCheck sc) (entry : ExplicitUdpEntry occ sc pay m)
    (boot : fictionet_layer_udp.BootstrapMode UM) : unspecified_source mem m boot = ok false := by
  unfold unspecified_source
  rw [entry.entryEq]
  rcases named with rfl | rfl | rfl <;> simp [bind_ok]

private theorem named_held_source {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s : UdpState}
    {occ : ExplicitUdpOccurrence} {sc : SourceCheck} {pay : List U8} {m : Meta}
    (config : SimConfig mem c s.source4 s.source6 s.size4_max s.size6_max s.addresses s.send_error s.send_error_at)
    (entry : ExplicitUdpEntry occ sc pay m) {fits : Bool}
    (size : fits_family m.remote m.len s.size4_max s.size6_max = ok fits) :
    Udp.held_source mem s m = ok (decide (toAddress occ.source ∈ hostAddressesOf c) && fits) := by
  have check := UdpEffect.check_eq config.addresses s.source4 s.source6 m.local
  rw [entry.remoteEq] at size
  unfold Udp.held_source
  by_cases host : toAddress occ.source ∈ hostAddressesOf c
  · have held := (checkOf_held_iff_mem_hostAddressesOf config.cfg_ok occ.nonzero).mpr host
    rw [config.source4, config.source6, entry.localEq, held] at check
    simp [config.source4, config.source6, entry.localEq, entry.remoteEq, occ.sameFamily, check, size, host]
  · have not_ := (checkOf_unchecked_iff_not_mem_hostAddressesOf config.cfg_ok occ.nonzero).mpr host
    rw [config.source4, config.source6, entry.localEq, not_] at check
    simp [config.source4, config.source6, entry.localEq, entry.remoteEq, occ.sameFamily, check, size, host]

/-- The row of a named entry at its front. -/
private theorem PublicSourceBody.named_front {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)} {t : ExplicitUdpTracked}
    (b : PublicSourceBody mem c s q ups n tagged entries lookups refusal) (queued : .named t ∈ entries)
    (head : t.pos = 0) :
    t.occ.slot.val < n.val ∧ publicSourceAt entries t.occ.slot 0 = true ∧ NamedCheck t.check ∧
      ∃ sock m rest met, ∃ pay : Slice U8, (uRowsPt mem).row s.rows t.occ.slot = ok (some sock) ∧
        View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
          sock.tx (m :: rest) met pay ∧ ExplicitUdpEntry t.occ t.check pay.val m ∧
        Udp.first mem s t.occ.slot = ok (some m) ∧ (∀ a, t.occ.remote = .V4 a → sock.wait_v6 = .None) := by
  obtain ⟨inside, sock, read⟩ := b.present _ queued
  have top : publicSourceAt entries t.occ.slot 0 = true := publicSourceAt_iff.mpr ⟨_, queued, rfl, head⟩
  obtain ⟨es, met, pay, tx⟩ := (b.fifo _ sock inside read).tx
  obtain ⟨m, get, entry⟩ := tx.tracked _ queued rfl
  rw [show PublicSourceEntry.pos (.named t) = 0 from head] at get
  cases es with
  | nil => cases get
  | cons m' rest =>
    obtain rfl := Option.some.inj get
    refine ⟨inside, top, ExplicitUdpTracked.QueuedPhase.named (b.queuedPhase _ queued), sock, m', rest, met, pay,
      read, tx.view, entry, (first_effect mem _ _ _).mpr (.socket read
        (front_view mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
          mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst tx.view)),
      fun a4 v4 => ?_⟩
    have live : sock.tx.len ≠ 0#usize := fun empty => by
      have := tx.view.len; rw [empty] at this; simp at this
    have wait := b.heads _ sock inside read live
    rw [show PublicSourceEntry.slot (.named t) = t.occ.slot from rfl, top] at wait
    by_cases none_ : lookups t.occ.slot = .none
    · rw [none_] at wait; exact wait
    · obtain ⟨e, he, slot, pos, v6⟩ := b.lookupHead _ none_
      obtain ⟨x, get', entry'⟩ := tx.tracked e he slot
      rw [pos] at get'
      obtain rfl := Option.some.inj get'
      have remote : m'.remote = t.occ.remote := entry.remoteEq
      cases e with
      | bootstrap o => exact v6.elim
      | late occ _ =>
        cases occ with
        | named o =>
          obtain ⟨a, isV6⟩ := v6
          rw [← remote, show m'.remote = o.remote from (show ExplicitUdpEntry _ _ _ _ from entry').remoteEq,
            isV6] at v4
          cases v4
        | wildcard o =>
          have wild : ColdWildcardEntryMatch o .Held _ _ := entry'
          have family := o.remoteOk
          rw [show o.family = .v6 from v6, ← wild.remoteEq, remote] at family
          obtain ⟨a, isV6, _⟩ := family
          rw [isV6] at v4; cases v4
        | bootstrap _ => exact v6.elim
      | named o =>
        obtain ⟨a, isV6⟩ := v6
        rw [← remote, show m'.remote = o.occ.remote from (show ExplicitUdpEntry _ _ _ _ from entry').remoteEq,
          isV6] at v4
        cases v4
      | wildcard o =>
        obtain ⟨_, _, wild⟩ := entry'
        have family := o.occ.remoteOk
        rw [show o.occ.family = .v6 from v6, ← wild.remoteEq, remote] at family
        obtain ⟨a, isV6, _⟩ := family
        rw [isV6] at v4; cases v4

/-- What `entries` are after the head of row `i` left and the row was checked. -/
def publicSourceDropped (c : Cfg) (entries : List PublicSourceEntry) (i : Usize) : List PublicSourceEntry :=
  (publicSourceLeft (entries.map (·.settled)) i).map (.onRow i (·.rechecked c.s4 c.s6 c.addrs))

theorem PublicSourceState.pull_named {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u s1 u' : UdpState} {l : List RetainedUdpEvent}
    {h : List PublicUdpHistoryItem} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {t : ExplicitUdpTracked} {now : U64} {p : fictionet_core.layer.Pulled Ab}
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged entries lookups refusal)
    (idle : u.send_error = none) (queued : .named t ∈ entries) (head : t.pos = 0)
    (select : UdpSelectRun mem n u now s1 (some t.occ.slot)) (run : udpPull mem u now = ok (p, u')) :
    ∃ m, ∃ pay : List U8, ExplicitUdpEntry t.occ t.check pay m ∧
      ((p = .Nothing ∧ u' = s1 ∧ fits_family m.remote m.len u.size4_max u.size6_max = ok true ∧
          toAddress t.occ.source ∈ hostAddressesOf (cfgWithLive c₀ q.live) ∧
          (t.check = .Held ∨ source_ok t.occ.source t.occ.remote u.source4 u.source6 = ok true) ∧
          PublicSourceState mem c₀ facts₀ n u' l h q tagged (entries.map (·.settled)) lookups refusal) ∨
        (p = .Nothing ∧ t.check ≠ .Held ∧ toAddress t.occ.source ∈ hostAddressesOf (cfgWithLive c₀ q.live) ∧
          PublicSourceState mem c₀ facts₀ n u' l h q tagged
            ((entries.map (·.settled)).map (.onRow t.occ.slot (·.rechecked (cfgWithLive c₀ q.live).s4
              (cfgWithLive c₀ q.live).s6 (cfgWithLive c₀ q.live).addrs))) lookups refusal) ∨
        ∃ why, p = .Up (.Sent (.Refused why)) ∧ ExplicitUdpRefusal (cfgWithLive c₀ q.live) t.occ t.check m why ∧
          PublicSourceState mem c₀ facts₀ n u' l h q tagged
            (publicSourceDropped (cfgWithLive c₀ q.live) entries t.occ.slot) (lookups.set t.occ.slot .none)
            refusal) := by
  have laws := udpRowsOkOfLawful storage.rows
  have hM := Lawful.of_chain storage.metas
  have idle1 : s1.send_error = none := by rw [select.frame]; exact idle
  have st1 := st.with_selection laws select.frame select.count select.rows
  have config := st1.body.config
  have queued1 : PublicSourceEntry.named t ∈ entries.map (·.settled) := List.mem_map.mpr ⟨_, queued, rfl⟩
  obtain ⟨inside, top, named, sock, m, rest, met, pay, read, view, entry, first, _⟩ :=
    st1.body.named_front queued1 head
  have phase : t.QueuedPhase (cfgWithLive c₀ q.live) := st.body.queuedPhase _ queued
  have z4 : s1.size4_max = u.size4_max := by rw [select.frame]
  have z6 : s1.size6_max = u.size6_max := by rw [select.frame]
  have e4 : s1.source4 = u.source4 := by rw [select.frame]
  have e6 : s1.source6 = u.source6 := by rw [select.frame]
  refine ⟨m, pay.val, entry, ?_⟩
  obtain ⟨s1', o, chose, which⟩ := udpPull_idle_cases idle run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (select.run.symm.trans chose)
  have specified := named_specified (mem := mem) named entry s1.bootstrap
  obtain ⟨b, sendable, sendableIff⟩ := sendable_spec mem s1 m
  obtain ⟨fits, size, _⟩ := fits_family_ok m.remote m.len s1.size4_max s1.size6_max
  rcases which with ⟨rfl, rfl, ready⟩ | ⟨slot, m', same_, first', blocked, ran⟩
  · -- It goes as it stands.
    have yes := ready _ m rfl first specified
    obtain ⟨source, fit⟩ := sendableIff.mp (Library.ok_inj (sendable.symm.trans yes))
    rw [z4, z6] at fit
    have held : t.check = .Held ∨ source_ok t.occ.source t.occ.remote u.source4 u.source6 = ok true := by
      rcases source with checked | own
      · left
        rcases named with eq | eq | eq
        · simp [checkedOf, entry.entryEq, eq] at checked
        · exact eq
        · simp [checkedOf, entry.entryEq, eq] at checked
      · right; rwa [entry.localEq, entry.remoteEq, e4, e6] at own
    refine .inl ⟨rfl, rfl, fit, ?_, held, st1⟩
    rcases held with eq | own
    · unfold ExplicitUdpTracked.QueuedPhase at phase; rw [eq] at phase; exact phase
    · by_contra absent
      rw [← e4, ← e6, config.source4, config.source6,
        source_ok_false_of_not_mem_hostAddressesOf t.occ.nonzero absent] at own
      cases Library.ok_inj own
  · obtain rfl := Option.some.inj same_
    obtain rfl := Option.some.inj (Library.ok_inj (first.symm.trans first'))
    obtain rfl : b = false := Library.ok_inj (sendable.symm.trans (blocked specified))
    have notHeld : fits = true → t.check ≠ .Held := fun fit eq => by
      have := sendableIff.mpr ⟨.inl (by simp [checkedOf, entry.entryEq, eq]), fit ▸ size⟩
      cases this
    have lookup := named_held_source config entry size
    have waits := awaits_source_false_of_nonzero mem s1 (by rw [entry.localEq]; exact t.occ.nonzero)
    have isNamed : namedOf m = true := udp_namedOf_of_nonzero
      (by rw [entry.localEq, entry.remoteEq]; exact t.occ.sameFamily) (by rw [entry.localEq]; exact t.occ.nonzero)
    cases ran with
    | deferred verdict _ =>
      cases verdict with
      | specified first₂ _ _ waits₂ _ =>
        obtain rfl := Option.some.inj (Library.ok_inj (first.symm.trans ((first_copy_ok mem _ _ _).mp first₂)))
        cases Library.ok_inj (waits.symm.trans waits₂)
    | @checked held notLocal s2 rows' verdict drop recheck =>
      obtain ⟨heldEq, localEq⟩ : held = (decide (toAddress t.occ.source ∈
          hostAddressesOf (cfgWithLive c₀ q.live)) && fits) ∧ notLocal = fits := by
        cases verdict with
        | empty first₂ => cases Library.ok_inj (first.symm.trans ((first_copy_ok mem _ _ _).mp first₂))
        | unspecified first₂ un _ =>
          obtain rfl := Option.some.inj (Library.ok_inj (first.symm.trans ((first_copy_ok mem _ _ _).mp first₂)))
          cases Library.ok_inj (specified.symm.trans un)
        | specified first₂ _ held₂ _ size₂ =>
          obtain rfl := Option.some.inj (Library.ok_inj (first.symm.trans ((first_copy_ok mem _ _ _).mp first₂)))
          obtain rfl := Library.ok_inj (size.symm.trans size₂)
          exact ⟨Library.ok_inj (held₂.symm.trans lookup), by rw [isNamed, Bool.and_true]⟩
      cases drop with
      | kept =>
        -- Found: the entry stays and its row is checked again.
        obtain ⟨host, rfl⟩ := (Bool.and_eq_true _ _).mp heldEq.symm
        obtain ⟨sock', es', met', w, wait, checks, view', checked⟩ := udp_row_rechecked hM laws
          config.source4 config.source6 config.addresses read view recheck
        exact .inr (.inl ⟨rfl, notHeld rfl, of_decide_eq_true host,
          st1.moved (st1.body.row_rechecked inside w wait view view' checked) rfl rfl (fun _ _ h => h)
            (st1.checks.written w (checks (st1.checks _ _ read).1))⟩)
      | dropped refuse =>
        obtain ⟨tx', taken⟩ := refuse_takes_head laws read view refuse
        have w2 : UdpSendRowWritten mem s1 s2 t.occ.slot sock { sock with tx := tx', wait_v6 := .None } :=
          ⟨taken.frame, taken.count, read, taken.rowAt, taken.rowOther, rfl, rfl, rfl, rfl, rfl⟩
        have st2 := st1.moved (st1.body.entry_left inside top w2 rfl view taken.view) (by rw [taken.frame])
          (by rw [taken.frame]) (fun _ _ => set_none_failed) (st1.checks.written w2
          (show UdpRowChecksTrue _ sock from st1.checks _ _ read))
        have config2 := st2.body.config
        obtain ⟨sock', es', met', w, wait, checks, view', checked⟩ := udp_row_rechecked hM laws
          config2.source4 config2.source6 config2.addresses taken.rowAt taken.view recheck
        have done := st2.moved (st2.body.row_rechecked inside w wait taken.view view' checked) rfl rfl
          (fun _ _ h => h) (st2.checks.written w (checks (st1.checks _ _ read).1))
        refine .inr (.inr ?_)
        rw [config.size4_max, config.size6_max] at size
        cases fits with
        | false => exact ⟨.DoesNotFit, by rw [localEq]; rfl, .unfit size, done⟩
        | true =>
          have absent : toAddress t.occ.source ∉ hostAddressesOf (cfgWithLive c₀ q.live) := by
            simpa using heldEq.symm
          refine ⟨.SourceNotLocal, by rw [localEq]; rfl, ?_, done⟩
          rcases named with eq | eq | eq
          · exact .neverHeld size absent eq
          · exact (notHeld rfl eq).elim
          · exact .withdrawn size absent eq

theorem PublicSourceState.prepare_named {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u u' : UdpState} {l : List RetainedUdpEvent}
    {h : List PublicUdpHistoryItem} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {t : ExplicitUdpTracked} {now : U64} {header : fictionet_core.layer.Header Rd}
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged entries lookups refusal)
    (queued : .named t ∈ entries) (head : t.pos = 0) (run : udpPrepare mem u now = ok (some header, u'))
    (chosen : u'.chosen = t.occ.slot) :
    ExplicitUdpHeader t.occ header ∧ (∃ s1, UdpPreparedHead mem n u s1 u' now header) ∧
      toAddress t.occ.source ∈ hostAddressesOf (cfgWithLive c₀ q.live) ∧
      PublicSourceState mem c₀ facts₀ n u' l h q tagged (entries.map (·.settled)) lookups refusal := by
  have laws := udpRowsOkOfLawful storage.rows
  have config := st.body.config
  obtain ⟨s1, prepared⟩ := udp_prepare_head_of_run laws st.body.count st.body.boot.mode st.body.bootstrapMode
    (fun i sock inside read => let ⟨es, met, pay, tx⟩ := (st.body.fifo i sock inside read).tx; ⟨es, met, pay, tx.view⟩)
    run
  have select := prepared.select
  rw [chosen] at select
  obtain ⟨_, _, named, sock, m, rest, met, pay, read, view, entry, _, _⟩ := st.body.named_front queued head
  have phase : t.QueuedPhase (cfgWithLive c₀ q.live) := st.body.queuedPhase _ queued
  obtain ⟨_, ⟨_, same_, asked, _, _, held⟩ | ⟨none_, _⟩⟩ :=
    udp_explicit_prepare_of_run storage named ⟨read, view, entry⟩ prepared.noError select.run run
  swap
  · cases none_
  obtain rfl := Option.some.inj same_
  have state := prepared.state
  have frame : UdpPullFrame u u' := by
    have old := select.frame
    unfold UdpPullFrame at old ⊢
    rw [state, old]
  refine ⟨asked, ⟨s1, prepared⟩, ?_,
    st.with_selection laws frame (by rw [state]; exact select.count) (by rw [state]; exact select.rows)⟩
  rcases held with eq | own
  · unfold ExplicitUdpTracked.QueuedPhase at phase; rw [eq] at phase; exact phase
  · by_contra absent
    rw [config.source4, config.source6, source_ok_false_of_not_mem_hostAddressesOf t.occ.nonzero absent] at own
    cases Library.ok_inj own

theorem PublicSourceState.emit_named {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u₀ s1 u u' : UdpState} {l : List RetainedUdpEvent}
    {h : List PublicUdpHistoryItem} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {t : ExplicitUdpTracked} {now tick : U64} {header : fictionet_core.layer.Header Rd} {out wire : Slice U8}
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged entries lookups refusal)
    (queued : .named t ∈ entries) (head : t.pos = 0) (chosen : u.chosen = t.occ.slot)
    (prepared : UdpPreparedHead mem n u₀ s1 u tick header) (asked : ExplicitUdpHeader t.occ header)
    (size : out.length = header.len.val) (run : udpEmit mem u now out = ok (u', wire)) :
    (∃ addrs : Udp.IpAddrs, SameIp t.occ.source t.occ.remote addrs ∧
      UdpHeadEmitted mem u u' ⟨t.occ.srcPort.val, t.occ.dstPort.val, octs t.occ.payload⟩ addrs wire) ∧
      PublicSourceState mem c₀ facts₀ n u' l h q tagged
        (publicSourceLeft (entries.map (·.settled)) t.occ.slot) (lookups.set t.occ.slot .none) refusal := by
  have laws := udpRowsOkOfLawful storage.rows
  have settled : PublicSourceState mem c₀ facts₀ n u l h q tagged (entries.map (·.settled)) lookups refusal :=
    st.moved st.body.settled rfl rfl (fun _ _ h => h) st.checks
  obtain ⟨inside, top, _, sock, m, rest, met, pay, read, view, entry, _, wait⟩ :=
    settled.body.named_front (List.mem_map.mpr ⟨_, queued, rfl⟩) head
  obtain ⟨addrs, sameIp⟩ : ∃ addrs : Udp.IpAddrs, SameIp t.occ.source t.occ.remote addrs := by
    have family := t.occ.sameFamily
    revert family
    cases t.occ.source with
    | V4 a =>
      cases t.occ.remote with
      | V4 b => exact fun _ => ⟨Udp.IpAddrs.v4 (octs a.val) (octs b.val)
          (by rw [octs_length]; exact a.property) (by rw [octs_length]; exact b.property), rfl, rfl⟩
      | V6 _ => intro no; simp [same_family] at no
    | V6 a =>
      cases t.occ.remote with
      | V4 _ => intro no; simp [same_family] at no
      | V6 b => exact fun _ => ⟨Udp.IpAddrs.v6 (octs a.val) (octs b.val)
          (by rw [octs_length]; exact a.property) (by rw [octs_length]; exact b.property), rfl, rfl⟩
  obtain ⟨u₁, wire₁, ran, emitted⟩ := udp_emit_head (now := now) storage.rows st.body.count st.body.boot.mode
    st.body.bootstrapMode prepared.ready.ready (by rw [chosen]; exact read) view entry.entryEq
    (fun a v4 => wait a (entry.remoteEq ▸ v4)) (by rw [asked.source, asked.destination]; exact sameIp) size
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans run)
  rw [entry.portEq, entry.octetsEq] at emitted
  refine ⟨⟨addrs, sameIp, emitted⟩, ?_⟩
  obtain ⟨sock₁, tx', m₁, rest₁, met₁, pay₁, read₁, written, view₁, _, view'⟩ := emitted.row
  rw [chosen] at read₁ written
  obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans read₁))
  have frame := emitted.frame
  have w : UdpSendRowWritten mem u { u with rows := u₁.rows } t.occ.slot sock
      { sock with tx := tx', wait_v6 := .None } :=
    ⟨rfl, emitted.count, read, written, fun j other => emitted.other j (by rw [chosen]; exact other),
      rfl, rfl, rfl, rfl, rfl⟩
  have left := settled.moved (settled.body.entry_left inside top w rfl view₁ view') rfl rfl
    (fun _ _ => set_none_failed) (settled.checks.written w (show UdpRowChecksTrue _ sock from settled.checks _ _ read))
  have done := left.with_selection laws (u' := u₁) (by unfold UdpPullFrame; rw [frame]) left.body.count
    fun i _ => .refl mem _ i
  rwa [publicSourceLeft_settled] at done

theorem PublicSourceState.unsent_named {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u u' : UdpState} {l : List RetainedUdpEvent}
    {h : List PublicUdpHistoryItem} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {t : ExplicitUdpTracked} {now : U64} {why : fictionet_interface_datagrams.SendRefusal}
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged entries lookups refusal) (idle : u.send_error = none)
    (queued : .named t ∈ entries) (head : t.pos = 0) (chosen : u.chosen = t.occ.slot)
    (run : udpUnsent mem u now why = ok u') :
    u'.send_error = some why ∧ u'.send_error_at = t.occ.slot ∧
      PublicSourceState mem c₀ facts₀ n u' l h q tagged
        (publicSourceLeft (entries.map (·.settled)) t.occ.slot) (lookups.set t.occ.slot .none)
        (some (.named t.occ, why)) := by
  have laws := udpRowsOkOfLawful storage.rows
  have settled : PublicSourceState mem c₀ facts₀ n u l h q tagged (entries.map (·.settled)) lookups refusal :=
    st.moved st.body.settled rfl rfl (fun _ _ h => h) st.checks
  obtain rfl : refusal = none := by
    cases refusal with
    | none => rfl
    | some r => have := st.body.report.1; rw [idle] at this; cases this
  obtain ⟨inside, top, _, sock, m, rest, met, pay, read, view, entry, _, _⟩ :=
    settled.body.named_front (List.mem_map.mpr ⟨_, queued, rfl⟩) head
  unfold udpUnsent Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent at run
  rw [chosen] at run
  obtain ⟨left, refused, run⟩ := Library.bind_ok_inv run
  obtain ⟨next, _, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  obtain ⟨tx', taken⟩ := refuse_takes_head laws (s := { u with chosen := core.num.Usize.MAX }) read view refused
  have w : UdpSendRowWritten mem u { u with rows := left.rows } t.occ.slot sock
      { sock with tx := tx', wait_v6 := .None } :=
    ⟨rfl, taken.count, read, taken.rowAt, taken.rowOther, rfl, rfl, rfl, rfl, rfl⟩
  have body := settled.body.entry_left inside top w rfl view taken.view
  have owed := body.owes (occ := .named t.occ) idle (publicSourceLeft_settled entries t.occ.slot) inside
    ⟨_, taken.rowAt⟩ next core.num.Usize.MAX why
  have checks := settled.checks.written w (show UdpRowChecksTrue _ sock from settled.checks _ _ read)
  have frame := taken.frame
  rw [frame]
  exact ⟨rfl, rfl, st.run, st.kept, .inr (owed.config.send_error.resolve_left (by simp)), owed,
    (fun free => nomatch free), (fun free => nomatch free),
    fun i sock read => checks i sock read⟩

end Turn

#print axioms PublicSourceState.pull_named
#print axioms PublicSourceState.prepare_named
#print axioms PublicSourceState.emit_named
#print axioms PublicSourceState.unsent_named

end StackGlue.Poll
