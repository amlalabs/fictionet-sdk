import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupHead
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullOwedFirst
import StackProofs.Top.Glue.PollUdpColdWildcardManySizePop
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingRefill

/-! # What one native scan, and one native pull of an owed report, takes

`queue_failed_v6`, `drop_unfit`, and the pull that runs them, read as
`PublicSourceScan`. The state gives which entry the native head was; the state
itself does not move here. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section Scan

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsSn (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- The state says nothing of the report slot. -/
theorem PublicSourceDraining.slot {mem : memory.Memory UM U P Rows Addr} {c₀ c : Cfg} {facts₀ : Udp.Host.Facts}
    {n : Usize} {s4 : U32} {s6 : U128} {ad : Addr} {u : UdpState} {l : List RetainedUdpEvent}
    {h : List PublicUdpHistoryItem} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups}
    (st : PublicSourceDraining mem c₀ c facts₀ n s4 s6 ad u l h q tagged entries lookups)
    (err : Option fictionet_interface_datagrams.SendRefusal) :
    PublicSourceDraining mem c₀ c facts₀ n s4 s6 ad { u with send_error := err } l h q tagged entries lookups :=
  ⟨st.base, st.near, st.body, st.checks⟩

/-- Native `refuse` of the nonempty row `i`, for the cause `cause`. -/
theorem PublicSourceDraining.head_drop {mem : memory.Memory UM U P Rows Addr}
    (laws : RowsOk (uRowsSn mem)) {c₀ c : Cfg} {facts₀ : Udp.Host.Facts}
    {n i : Usize} {s4 : U32} {s6 : U128} {ad : Addr} {u popped : UdpState} {l : List RetainedUdpEvent}
    {h : List PublicUdpHistoryItem} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups} {sock : Socket U P} {gone : Usize → Nat}
    (st : PublicSourceDraining mem c₀ c facts₀ n s4 s6 ad u l h q tagged entries lookups) (inside : i.val < n.val)
    (read : (uRowsSn mem).row u.rows i = ok (some sock)) (live : sock.tx.len ≠ 0#usize)
    (refuse : Udp.refuse mem u i = ok popped) :
    ∃ m, Queue.front mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx =
          ok (some m) ∧
      popped = { u with rows := popped.rows } ∧
      ∀ cause : PublicSourceDropCause, (cause.Holds mem u.rows i m (publicSourceOccAt entries i 0) (lookups i)
          sock.wait_v6) →
        PublicSourceHeadDrop mem n u.rows popped.rows gone entries lookups
          ⟨i, gone i, m, publicSourceOccAt entries i 0, cause⟩ := by
  obtain ⟨es, met, pay, queue⟩ := (st.body.fifo i sock inside read).tx
  cases es with
  | nil => exact (live (UScalar.eq_of_val_eq (by simpa using queue.view.len))).elim
  | cons m es =>
    obtain ⟨tx', taken⟩ := refuse_takes_head laws read queue.view refuse
    refine ⟨m, front_view mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst queue.view,
      taken.frame, fun cause holds => ⟨inside, rfl, rfl,
        ⟨sock, tx', es, met, pay, read, taken.rowAt, queue.view, taken.view, holds, fun e he slot pos => ?_⟩,
        taken.rowOther, taken.count⟩⟩
    obtain ⟨x, get, entry⟩ := queue.tracked e he slot
    rw [pos] at get
    obtain rfl := Option.some.inj get
    exact entry

/-- `queue_failed_v6` with the slot empty. `fit` is what an earlier look at the
size limits found in the same call. -/
theorem PublicSourceDraining.scan_failed {mem : memory.Memory UM U P Rows Addr}
    (laws : RowsOk (uRowsSn mem)) {c₀ c : Cfg} {facts₀ : Udp.Host.Facts}
    {n : Usize} {s4 : U32} {s6 : U128} {ad : Addr} {u u' : UdpState} {l : List RetainedUdpEvent}
    {h : List PublicUdpHistoryItem} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups}
    (st : PublicSourceDraining mem c₀ c facts₀ n s4 s6 ad u l h q tagged entries lookups) {sized : Prop}
    (free : u.send_error = none) (fit : sized → AllFrontsFitBelow mem u.rows u.size4_max u.size6_max n)
    (run : Udp.queue_failed_v6 mem u = ok u') (gone : Usize → Nat) :
    ∃ first entries' lookups',
      PublicSourceScan mem n sized u u' gone entries lookups first entries' lookups' ∧
      ∀ d ∈ first, ∃ token, d.cause = .lookup token := by
  have count : (uRowsSn mem).count u.rows = ok n := st.body.count
  have readback := queue_failed_resolution_readback mem u u' n count run
  have below := queue_failed_first mem free run
  cases readback.1 with
  | unchanged => exact ⟨[], _, _, .nothing free (readback.2 free) fit rfl, fun _ h => nomatch h⟩
  | @queued i sock popped inside read failed live refuse =>
    obtain ⟨m, _, frame, drop⟩ := st.head_drop (gone := gone) laws inside read live refuse
    have holds : (PublicSourceDropCause.lookup ((publicSourceOccAt entries i 0).bind fun _ => (lookups i).hop?)).Holds
        mem u.rows i m (publicSourceOccAt entries i 0) (lookups i) sock.wait_v6 := by
      refine ⟨failed, below (by simp), ?_⟩
      cases occ : publicSourceOccAt entries i 0 with
      | none => rfl
      | some _ =>
        have top : publicSourceAt entries i 0 = true := by rw [← publicSourceOccAt_isSome, occ]; rfl
        have head := st.body.heads i sock inside read live
        rw [top, failed] at head
        obtain ⟨hop, was⟩ := ColdWildcardLookup.native_failed head.symm
        exact ⟨hop, by rw [was]; rfl, was⟩
    refine ⟨_, _, _, .took _ free (drop _ holds) (fun _ _ no => nomatch no) ?_,
      fun d hd => by rw [List.mem_singleton.mp hd]; exact ⟨_, rfl⟩⟩
    conv_lhs => rw [frame]
    rfl

/-- `drop_unfit` with the slot empty, at the limits of `live`. -/
theorem PublicSourceDraining.scan_unfit {mem : memory.Memory UM U P Rows Addr}
    (laws : RowsOk (uRowsSn mem)) {c₀ c : Cfg} {facts₀ : Udp.Host.Facts}
    {n : Usize} {s4 : U32} {s6 : U128} {ad : Addr} {u u' : UdpState} {l : List RetainedUdpEvent}
    {h : List PublicUdpHistoryItem} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups}
    (st : PublicSourceDraining mem c₀ c facts₀ n s4 s6 ad u l h q tagged entries lookups) {sized : Prop} (asked : sized)
    (free : u.send_error = none) {live : UdpLiveCfg} (z4 : live.z4 = u.size4_max) (z6 : live.z6 = u.size6_max)
    (run : Udp.drop_unfit mem u = ok u') (gone : Usize → Nat) :
    (u' = u ∧ AllFrontsFitBelow mem u.rows u.size4_max u.size6_max n) ∨
    ∃ d, PublicSourceScan mem n sized u u' gone entries lookups [d] (publicSourceLeft entries d.slot)
        (lookups.set d.slot .none) ∧
      d.cause = .size live (udpSlotLimit (live.z4, live.z6) d.entry.remote) ∧ u'.send_error ≠ none := by
  have count : (uRowsSn mem).count u.rows = ok n := st.body.count
  cases drop_unfit_exact mem count run with
  | none fit same_ => exact .inl ⟨same_, fit⟩
  | dropped i sock m popped lim limit inside earlier unfit refuse limEq lenEq next =>
    have nonempty : sock.tx.len ≠ 0#usize := fun h => by
      have := unfit.front; unfold Queue.front at this
      simp only [h, ↓reduceIte] at this; cases Library.ok_inj this
    obtain ⟨m', front, frame, drop⟩ := st.head_drop (gone := gone) laws inside unfit.row nonempty refuse
    obtain rfl : m' = m := Option.some.inj (Library.ok_inj (front.symm.trans unfit.front))
    have number : limit = udpSlotLimit (live.z4, live.z6) m'.remote := by
      refine Library.ok_inj (lenEq.symm.trans ?_)
      rw [← udpSlotLimit_read, limEq, z4, z6]
      cases m'.remote <;> rfl
    have taken := drop (.size live limit) ⟨unfit.notFailed, by rw [z4, z6]; exact earlier,
      by rw [z4, z6]; exact unfit.unfit, number⟩
    refine .inr ⟨_, .took _ free (by rw [next]; exact taken) (fun _ _ same_ => ?_) ?_, ?_, by rw [next]; simp⟩
    · cases same_; exact ⟨asked, z4, z6⟩
    · rw [next]; conv_lhs => rw [frame]
      rfl
    · dsimp only; rw [number]

/-- Native `pull` while the slot holds `why`: its literal answer, and the scan the
same call runs. -/
theorem PublicSourceDraining.pull_owed {mem : memory.Memory UM U P Rows Addr}
    (laws : RowsOk (uRowsSn mem)) {c₀ c : Cfg} {facts₀ : Udp.Host.Facts}
    {n : Usize} {s4 : U32} {s6 : U128} {ad : Addr} {u u' : UdpState} {l : List RetainedUdpEvent}
    {h : List PublicUdpHistoryItem} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups}
    (st : PublicSourceDraining mem c₀ c facts₀ n s4 s6 ad u l h q tagged entries lookups)
    {why : fictionet_interface_datagrams.SendRefusal} (owed : u.send_error = some why) {now : U64}
    {p : layer.Pulled Ab} (run : udpPull mem u now = ok (p, u')) {live : UdpLiveCfg}
    (limits : u.send_error_at = UNFIT → live.z4 = u.size4_max ∧ live.z6 = u.size6_max) (gone : Usize → Nat) :
    p = .Up (udpSlotReport u why) ∧ ∃ first entries' lookups',
      PublicSourceScan mem n (u.send_error_at = UNFIT) { u with send_error := none } u' gone entries lookups first
        entries' lookups' ∧
      ∀ d ∈ first, (∃ token, d.cause = .lookup token) ∨
        d.cause = .size live (udpSlotLimit (live.z4, live.z6) d.entry.remote) := by
  have empty := st.slot none
  by_cases unfit : u.send_error_at = UNFIT
  · obtain ⟨rfl, mid, drop, _, failed, full⟩ := pull_unfit_exact mem owed unfit
      (show (uRowsSn mem).count u.rows = ok n from st.body.count) run
    refine ⟨by rw [udpSlotReport, ite_eq_left unfit], ?_⟩
    rcases empty.scan_unfit laws unfit rfl (limits unfit).1 (limits unfit).2 drop gone with
      ⟨rfl, fit⟩ | ⟨d, scan, cause, taken⟩
    · obtain ⟨first, entries', lookups', scan, causes⟩ :=
        empty.scan_failed laws (sized := u.send_error_at = UNFIT) rfl (fun _ => fit) failed gone
      exact ⟨first, entries', lookups', scan, fun d hd => .inl (causes d hd)⟩
    · rw [full taken]
      exact ⟨_, _, _, scan, fun e he => by rw [List.mem_singleton.mp he]; exact .inr cause⟩
  · have ran := (pull_ip_refusal_effect mem u now owed unfit).symm.trans run
    obtain ⟨_, failed, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    refine ⟨by rw [udpSlotReport, ite_eq_right unfit], ?_⟩
    obtain ⟨first, entries', lookups', scan, causes⟩ :=
      empty.scan_failed laws (sized := u.send_error_at = UNFIT) rfl (fun yes => (unfit yes).elim) failed gone
    exact ⟨first, entries', lookups', scan, fun d hd => .inl (causes d hd)⟩

/-- The state after a scan. -/
theorem PublicSourceDraining.scanned {mem : memory.Memory UM U P Rows Addr} {c₀ c : Cfg} {facts₀ : Udp.Host.Facts}
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀) {n : Usize} {s4 : U32} {s6 : U128} {ad : Addr}
    {u u' : UdpState} {l : List RetainedUdpEvent} {h : List PublicUdpHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries entries' : List PublicSourceEntry}
    {lookups lookups' : ColdWildcardLookups} {gone : Usize → Nat} {sized : Prop} {first : List PublicSourceDrop}
    (st : PublicSourceDraining mem c₀ c facts₀ n s4 s6 ad u l h q tagged entries lookups)
    (scan : PublicSourceScan mem n sized u u' gone entries lookups first entries' lookups') :
    ∃ es q' tagged', PublicSourceDraining mem c₀ c facts₀ n s4 s6 ad u' (l ++ es)
        (h ++ (PublicUdpLog.model (first.flatMap (·.log)))) q' tagged' entries' lookups' ∧
      q'.live = q.live ∧ ((∀ d ∈ first, d.occ.isSome) → es = []) := by
  cases scan with
  | occupied _ same_ | nothing _ _ _ same_ =>
    subst same_
    exact ⟨[], q, tagged, by simpa [PublicUdpLog.model] using st, rfl, fun _ => rfl⟩
  | took d free drop limits frame =>
    obtain ⟨es, q', tagged', next, live, quiet⟩ := st.drop sendFacts drop (fun a b eq => (limits a b eq).2) frame
    exact ⟨es, q', tagged', by simpa using next, live, fun all => quiet (all d List.mem_cons_self)⟩

end Scan

end StackGlue.Poll
