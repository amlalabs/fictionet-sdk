import IpRustExpireSlots

/-! # `tick` against `Transition.tick` and `tickFull`

* Spec side: `agingNotices`, `tickWith_storage`,
  `tickWith_fits_iff`: the storage and the fit of `IpSpec.tickWith`, the
  tick with its reports raised at once.
* `tick_reports_spec`: the engine sends with the longest quotes exactly
  when that result fits, else with the shortest when that fits, else
  sends nothing (`Reports::Silent`), and then the shortest-quote result does
  not fit.
* `tick_refines`: both sides of the step. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpSpec

/-- The Path MTU aging notices a tick queues (`Machine.tick`). -/
def agingNotices (cfg : Config) (m : Machine) (now : Nat) : List Output :=
  (m.pathMtu.filter (pmtuAgeDue cfg m now)).map (fun e =>
    .pathMtuProbeDue e.ipv6 e.source e.destination e.tos e.mtu)

theorem storageList_split {α : Type} (size : α → Nat) (p : α → Bool) (xs : List α) :
    storageList size (xs.filter p) + storageList size (xs.filter (fun x => !p x)) =
      storageList size xs :=
  Admission.charge_filter_add_filter_not _ p xs

/-- The storage of a tick's result: the machine's, less the due reassemblies
and the expired histories, plus the aging notices and the raised messages. -/
theorem tickWith_storage (cfg : Config) (q : List UInt8 → List UInt8) (m : Machine) (now : Nat)
    (l : List PickedReport) (he : m.errors = []) :
    (tickWith cfg q m now l).storage +
        storageList (fun e : Key × Reassembly => e.1.storage + e.2.storage) (m.slots.filter (due cfg now)) +
        storageList (fun e : Key × Nat => e.1.storage) (m.recent.filter (fun e => !decide (now < e.2))) +
        storageList (fun p : SentPacket => p.bytes.length) (m.sent.filter (fun p => !decide (now < p.expires))) =
      m.storage + storageList Output.storage (agingNotices cfg m now) +
        storageList IcmpOutgoing.storage (raised cfg q m.ttl m.hopLimit (m.tick cfg now).errorCredit l).1 := by
  have s1 : storageList (fun e : Key × Reassembly => e.1.storage + e.2.storage)
        (m.slots.filter (fun e => !due cfg now e)) +
      storageList (fun e : Key × Reassembly => e.1.storage + e.2.storage) (m.slots.filter (due cfg now)) =
      storageList (fun e : Key × Reassembly => e.1.storage + e.2.storage) m.slots := by
    have h := storageList_split (fun e : Key × Reassembly => e.1.storage + e.2.storage)
      (fun e => !due cfg now e) m.slots
    simp only [Bool.not_not] at h
    exact h
  have s2 := storageList_split (fun e : Key × Nat => e.1.storage) (fun e => decide (now < e.2)) m.recent
  have s3 := storageList_split (fun p : SentPacket => p.bytes.length) (fun p => decide (now < p.expires))
    m.sent
  unfold tickWith raiseAll
  rw [Machine.tick_eq]
  simp only [Machine.storage, storageList, Admission.charge_append, he, Admission.charge_nil,
    agingNotices] at s1 s2 s3 ⊢
  omega

/-- A tick's result fits exactly when its storage is within the budget and
the upper and ICMP queues have rows for the notices and the messages; the
other tables only lose rows. -/
theorem tickWith_fits_iff (cfg : Config) (q : List UInt8 → List UInt8) (m : Machine) (now : Nat)
    (l : List PickedReport) (fits : m.Fits cfg) :
    (tickWith cfg q m now l).Fits cfg ↔
      (tickWith cfg q m now l).storage ≤ cfg.stateBudget ∧
        m.received.length + (agingNotices cfg m now).length ≤ cfg.receivedRows ∧
        m.icmpTransmitted.length +
          (raised cfg q m.ttl m.hopLimit (m.tick cfg now).errorCredit l).1.length ≤ cfg.outgoingRows := by
  have fr := sum_map_filter_le (fun e : Key × Reassembly => e.2.fragments.length)
    (fun e => !due cfg now e) m.slots
  have rc := List.length_filter_le (fun e : Key × Nat => decide (now < e.2)) m.recent
  unfold Machine.Fits at fits ⊢
  unfold tickWith raiseAll
  rw [Machine.tick_eq]
  simp only [List.length_append, agingNotices] at ⊢ fr
  constructor
  · intro h; exact ⟨h.1, h.2.1, h.2.2.2.1⟩
  · rintro ⟨st, r, o⟩
    refine ⟨st, r, fits.2.2.1, o, fits.2.2.2.2.1, by omega, by omega, fits.2.2.2.2.2.2.2⟩

end IpSpec

namespace IpRust

section TickStep

variable {B : Type} (bytes : B → List U8)

/-- The aging notices take what `agingDue`'s entries are charged. -/
theorem agingNotices_charge (cfg : IpSpec.Config) (m : IpSpec.Machine) (now : Nat)
    (ps : List engine.PathMtu) (hp : m.pathMtu = ps.map path) :
    (IpSpec.agingNotices cfg m now).length = (agingDue cfg m now ps).length ∧
      IpSpec.storageList IpSpec.Output.storage (IpSpec.agingNotices cfg m now) =
        pathCharges (agingDue cfg m now ps) := by
  unfold IpSpec.agingNotices agingDue pathCharges
  rw [hp, List.filter_map]
  refine ⟨by simp [Function.comp_def], ?_⟩
  simp only [IpSpec.storageList, Admission.charge, List.map_map]
  rfl

/-- `tick_reports` under `Rel`, on a machine whose histories hold only rows
live at `now` (the tick expires them first), with the aging notices of the
path table `ps`: it sends with a quote rule exactly when the tick's result
with that rule fits (the longest first), and sends nothing only when the
result with the shortest quotes does not fit. -/
theorem tick_reports_spec {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (xs : List (engine.Reassembly B)) (holds : ChainHolds s.slots s.slot_chain xs)
    (sok : List.Forall₂ (SlotOk bytes) xs m.slots)
    (ps : List engine.PathMtu) (hpm : m.pathMtu = ps.map path)
    (now : U64) (later : s.now.val ≤ now.val)
    (liveRecent : ∀ e ∈ m.recent, now.val < e.2) (liveSent : ∀ p ∈ m.sent, now.val < p.expires)
    (aging : engine.Notices)
    (an : aging.notices.val = (agingDue (conf s.config Q S F H) m now.val ps).length)
    (ao : aging.octets.val = pathCharges (agingDue (conf s.config Q S F H) m now.val ps)) :
    ∃ rep, engine.Ip.tick_reports inst s now aging = ok rep ∧
      (∀ q, rep = .Send q → (IpSpec.tickWith (conf s.config Q S F H) (quoteRule q) m now.val
        (duePicks bytes inst s now.val xs)).Fits (conf s.config Q S F H)) ∧
      (rep = .Silent → ¬ (IpSpec.tickWith (conf s.config Q S F H) IpSpec.shortQuote4 m now.val
        (duePicks bytes inst s now.val xs)).Fits (conf s.config Q S F H)) := by
  have he := rel.errors
  obtain ⟨rxs, hrx, hrm, -, -⟩ := rel.received
  obtain ⟨ics, hic, him, -⟩ := rel.icmp
  have pick := duePicks_picked bytes laws s m rel now.val xs
    (fun r hr => by
      obtain ⟨e, -, gs, -, -, rin, -⟩ := forall2_left sok r hr
      exact rin)
    (fun r hr z hz => by
      obtain ⟨e, -, hre⟩ := forall2_left sok r hr
      exact SlotOk.zero bytes hre z hz)
  -- The spec side: the storage of the result with any quote rule.
  have recE : m.recent.filter (fun e => !decide (now.val < e.2)) = [] :=
    List.filter_eq_nil_iff.mpr (fun e h => by simp [liveRecent e h])
  have sentE : m.sent.filter (fun p => !decide (now.val < p.expires)) = [] :=
    List.filter_eq_nil_iff.mpr (fun p h => by simp [liveSent p h])
  have ag := agingNotices_charge (conf s.config Q S F H) m now.val ps hpm
  have stq : ∀ q, (IpSpec.tickWith (conf s.config Q S F H) q m now.val
      (duePicks bytes inst s now.val xs)).storage +
        slotCharges (m.slots.filter (IpSpec.due (conf s.config Q S F H) now.val)) =
      m.storage + pathCharges (agingDue (conf s.config Q S F H) m now.val ps) +
        IpSpec.storageList IpSpec.IcmpOutgoing.storage (IpSpec.raised (conf s.config Q S F H) q
          s.ttl.val s.hop_limit.val (m.tick (conf s.config Q S F H) now.val).errorCredit
          (duePicks bytes inst s now.val xs)).1 := by
    intro q
    have h := IpSpec.tickWith_storage (conf s.config Q S F H) q m now.val
      (duePicks bytes inst s now.val xs) he
    rw [recE, sentE, ag.2, rel.ttl, rel.hopLimit] at h
    simp only [IpSpec.storageList, Admission.charge_nil] at h
    unfold slotCharges
    simp only [IpSpec.storageList] at ⊢
    omega
  have fitsIff := fun q => IpSpec.tickWith_fits_iff (conf s.config Q S F H) q m now.val
    (duePicks bytes inst s now.val xs) rel.fits
  have lens : ∀ q q', (IpSpec.raised (conf s.config Q S F H) q s.ttl.val s.hop_limit.val
      (m.tick (conf s.config Q S F H) now.val).errorCredit (duePicks bytes inst s now.val xs)).1.length =
      (IpSpec.raised (conf s.config Q S F H) q' s.ttl.val s.hop_limit.val
      (m.tick (conf s.config Q S F H) now.val).errorCredit (duePicks bytes inst s now.val xs)).1.length :=
    fun q q' => (IpSpec.raised_credit _ q q' _ _ _ _).2
  have recvLen : m.received.length = rxs.length := by rw [hrm, List.length_map]
  have icmpLen : m.icmpTransmitted.length = ics.length := by rw [him, List.length_map]
  -- Bounds: what is freed is held; the notices and the messages fit in 64 bits.
  have pathLe : pathCharges (agingDue (conf s.config Q S F H) m now.val ps) ≤
      IpSpec.storageList (fun p : IpSpec.PathMtu => p.source.length + p.destination.length) m.pathMtu := by
    rw [hpm]; exact (agingDue_charge_le _ _ _ ps).2
  have slotLe : slotCharges (m.slots.filter (IpSpec.due (conf s.config Q S F H) now.val)) ≤
      slotCharges m.slots := Admission.charge_filter_le _ _ _
  have total : IpSpec.storageList (fun p : IpSpec.PathMtu => p.source.length + p.destination.length)
      m.pathMtu + slotCharges m.slots ≤ m.storage := by
    unfold slotCharges IpSpec.Machine.storage; omega
  have st : m.storage = s.storage.val := rel.storage
  have st64 : s.storage.val < 2 ^ 64 := by scalar_tac
  have rq : ∀ quote, IpSpec.storageList IpSpec.IcmpOutgoing.storage (IpSpec.raised
      (conf s.config Q S F H) (quoteRule quote) s.ttl.val s.hop_limit.val
      (m.tick (conf s.config Q S F H) now.val).errorCredit (duePicks bytes inst s now.val xs)).1 ≤
      slotCharges (m.slots.filter (IpSpec.due (conf s.config Q S F H) now.val)) := fun quote =>
    raised_le_slots bytes laws s now.val (quoteRule quote)
      (fun d => (quoteFor4_quoted d quote).1.length_le) s.ttl.val s.hop_limit.val xs m.slots _ sok pick
  -- The engine side.
  obtain ⟨dl, hdl, dl1, dl2, dl3⟩ := due_reports_spec bytes laws s m rel xs holds sok now later .Longest
  obtain ⟨ds, hds, ds1, ds2, ds3⟩ := due_reports_spec bytes laws s m rel xs holds sok now later .Shortest
  obtain ⟨nr, hnr, hnrv⟩ := Upper.len_spec bytes s rxs hrx
  have rxQ : rxs.length ≤ Q.val := Upper.length_le bytes hrx
  have icQ : ics.length ≤ Q.val := hic.2.1
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.sub_spec (x := Q) (y := nr) (by omega))
  obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (Usize.sub_spec (x := Q) (y := s.icmp.len) (by have := hic.1; omega))
  have icLen : s.icmp.len.val = ics.length := hic.1
  have le : dl.freed.val ≤ s.storage.val := by rw [dl3, ← st]; omega
  obtain ⟨sl, hsl, hslv⟩ := add_ok aging.octets dl.added (by rw [ao, dl2]; have := rq .Longest; omega)
  obtain ⟨ss, hss, hssv⟩ := add_ok aging.octets ds.added (by rw [ao, ds2]; have := rq .Shortest; omega)
  have fl := fits_after_spec inst s sl dl.freed le rel.room
  have fsh := fits_after_spec inst s ss ds.freed (by rw [ds3, ← st]; omega) rel.room
  have shortRule : quoteRule .Shortest = IpSpec.shortQuote4 := rfl
  have cb : (conf s.config Q S F H).stateBudget = s.config.state_budget.val := rfl
  have cr : (conf s.config Q S F H).receivedRows = Q.val := rfl
  have co : (conf s.config Q S F H).outgoingRows = Q.val := rfl
  have fitL : (IpSpec.tickWith (conf s.config Q S F H) (quoteRule .Longest) m now.val
      (duePicks bytes inst s now.val xs)).Fits (conf s.config Q S F H) ↔
      s.storage.val - dl.freed.val + sl.val ≤ s.config.state_budget.val ∧
        rxs.length + aging.notices.val ≤ Q.val ∧ ics.length + dl.reports.val ≤ Q.val := by
    have h1 := stq (quoteRule .Longest)
    have h2 := rq .Longest
    rw [fitsIff]
    simp only [cb, cr, co, rel.ttl, rel.hopLimit, recvLen, icmpLen, ag.1, ← an, ← dl1]
    rw [hslv, ao, dl2, dl3]
    constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨by omega, b, c⟩
  have fitS : (IpSpec.tickWith (conf s.config Q S F H) IpSpec.shortQuote4 m now.val
      (duePicks bytes inst s now.val xs)).Fits (conf s.config Q S F H) ↔
      s.storage.val - ds.freed.val + ss.val ≤ s.config.state_budget.val ∧
        rxs.length + aging.notices.val ≤ Q.val ∧ ics.length + dl.reports.val ≤ Q.val := by
    have h1 := stq (quoteRule .Shortest)
    have h2 := rq .Shortest
    rw [← shortRule, fitsIff]
    simp only [cb, cr, co, rel.ttl, rel.hopLimit, recvLen, icmpLen, ag.1, ← an,
      lens (quoteRule .Shortest) (quoteRule .Longest), ← dl1]
    rw [hssv, ao, ds2, ds3]
    constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨by omega, b, c⟩
  unfold engine.Ip.tick_reports
  simp only [hdl, hnr, hi1, fictionet_core.deque.Deque.impl.len, hi3, bind_ok]
  by_cases rows : aging.notices.val ≤ i1.val ∧ dl.reports.val ≤ i3.val
  · have r1 : aging.notices ≤ i1 := (UScalar.le_equiv _ _).mpr rows.1
    have r2 : dl.reports ≤ i3 := (UScalar.le_equiv _ _).mpr rows.2
    have rowsQ : rxs.length + aging.notices.val ≤ Q.val ∧ ics.length + dl.reports.val ≤ Q.val := by
      have := hi1v.1; have := hi3v.1; omega
    simp only [r1, r2, decide_true, Bool.and_self, ↓reduceIte, hsl, fl, bind_ok]
    by_cases fitsL : s.storage.val - dl.freed.val + sl.val ≤ s.config.state_budget.val
    · refine ⟨.Send .Longest, by simp [fitsL], ?_, by simp⟩
      intro q hq; cases hq
      exact fitL.mpr ⟨fitsL, rowsQ⟩
    · simp only [fitsL, decide_false, Bool.false_eq_true, ↓reduceIte, hds, hss, fsh, bind_ok]
      by_cases fitsS : s.storage.val - ds.freed.val + ss.val ≤ s.config.state_budget.val
      · refine ⟨.Send .Shortest, by simp [fitsS], ?_, by simp⟩
        intro q hq; cases hq
        rw [shortRule]
        exact fitS.mpr ⟨fitsS, rowsQ⟩
      · refine ⟨.Silent, by simp [fitsS], by simp, fun _ h => fitsS (fitS.mp h).1⟩
  · refine ⟨.Silent, ?_, by simp, fun _ h => rows ?_⟩
    · simp
      intro a b
      exact absurd ⟨(UScalar.le_equiv _ _).mp a, (UScalar.le_equiv _ _).mp b⟩ rows
    · obtain ⟨-, b, c⟩ := fitS.mp h
      have := hi1v.1; have := hi3v.1
      omega


/-- A handle is fresh in a state exactly when it is in another with the same
delivery table, chain, serials and next serial. -/
theorem handleFresh_same {Q S F H : Usize} {s s' : engine.Ip B Q S F H}
    (d : s'.delivered = s.delivered) (c : s'.delivered_chain = s.delivered_chain)
    (r : s'.serials = s.serials) (n : s'.next_serial = s.next_serial) (o : engine.Output B)
    (h : HandleFresh bytes s o) : HandleFresh bytes s' o := by
  cases o with
  | Deliver dl hd =>
    obtain ⟨lt, holds⟩ := h
    refine ⟨by rw [n]; exact lt, fun row nm => ?_⟩
    have nm' : Names s hd row := by unfold Names serialOf at nm ⊢; rw [d, c, r] at nm; exact nm
    obtain ⟨d', hd', e⟩ := holds row nm'
    exact ⟨d', by rw [d]; exact hd', e⟩
  | _ => trivial

/-- A filter twice is the filter once. -/
theorem filter_filter_self {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).filter p = xs.filter p := by
  rw [List.filter_filter]; simp


/-- `SlotOk` of held reassemblies, from `Rel.slots` and `Rel.zeroHeaders`. -/
theorem slotOk_list {F : Usize} (f : types.Links (engine.Fragment B) F) :
    ∀ (xs : List (engine.Reassembly B)) (ys : List (IpSpec.Key × IpSpec.Reassembly)),
      List.Forall₂ (fun r e => ∃ fs, ChainHolds f r.fragments fs ∧
          Arranged bytes r fs e ∧ ∀ g ∈ fs, FragmentIn bytes g) xs ys →
      (∀ r ∈ xs, ReassemblyIn bytes r) →
      (∀ e ∈ ys, IpSpec.ZeroHasHeader e) → List.Forall₂ (SlotOk bytes) xs ys
  | [], [], .nil, _, _ => .nil
  | r :: xs, e :: ys, .cons h rest, rin, zh => by
    obtain ⟨fs, -, ⟨-, gs, -, -, held_, he⟩, -⟩ := h
    exact .cons ⟨gs, he, held_, rin r (by simp), zh e (by simp)⟩
      (slotOk_list f xs ys rest (fun r' h' => rin r' (by simp [h'])) (fun e' h' => zh e' (by simp [h'])))

/-- A spec machine whose histories hold only rows live at `now` keeps them
on a tick to `now`. -/
theorem live_filter_recent (m : IpSpec.Machine) (now : Nat) (live : ∀ e ∈ m.recent, now < e.2) :
    m.recent.filter (fun e => decide (now < e.2)) = m.recent :=
  List.filter_eq_self.mpr (fun e h => by simp [live e h])

theorem live_filter_sent (m : IpSpec.Machine) (now : Nat) (live : ∀ p ∈ m.sent, now < p.expires) :
    m.sent.filter (fun p => decide (now < p.expires)) = m.sent :=
  List.filter_eq_self.mpr (fun p h => by simp [live p h])

/-- The storage of `Machine.expire` on a machine with live histories: the
machine's less the due reassemblies. -/
theorem expire_storage_live (cfg : IpSpec.Config) (m : IpSpec.Machine) (now : Nat)
    (liveR : ∀ e ∈ m.recent, now < e.2) (liveS : ∀ p ∈ m.sent, now < p.expires) :
    (m.expire cfg now).storage + slotCharges (m.slots.filter (IpSpec.due cfg now)) = m.storage := by
  have s1 : IpSpec.storageList (fun e : IpSpec.Key × IpSpec.Reassembly => e.1.storage + e.2.storage)
        (m.slots.filter (fun e => !IpSpec.due cfg now e)) +
      slotCharges (m.slots.filter (IpSpec.due cfg now)) =
      IpSpec.storageList (fun e : IpSpec.Key × IpSpec.Reassembly => e.1.storage + e.2.storage) m.slots := by
    have h := IpSpec.storageList_split (fun e : IpSpec.Key × IpSpec.Reassembly => e.1.storage + e.2.storage)
      (fun e => !IpSpec.due cfg now e) m.slots
    simp only [Bool.not_not] at h
    exact h
  rw [IpSpec.Machine.expire_eq, live_filter_recent m now liveR, live_filter_sent m now liveS]
  unfold slotCharges at s1 ⊢
  simp only [IpSpec.Machine.storage] at s1 ⊢
  omega

/-- After a tick that sends nothing: the engine with the due reassemblies
freed (`kept` in the slot and fragment tables, the storage less their
charges), the clock at `now` and the credits refilled, is related to
`Machine.expire`. -/
theorem tick_rel_silent {Q S F H : Usize} (s : engine.Ip B Q S F H) (m : IpSpec.Machine)
    (rel : Rel bytes s m) (now : U64) (later : s.now.val ≤ now.val)
    (liveR : ∀ e ∈ m.recent, now.val < e.2) (liveS : ∀ p ∈ m.sent, now.val < p.expires)
    (c0 sc : U64) (hc0 : c0.val = (m.expire (conf s.config Q S F H) now.val).errorCredit)
    (hsc : sc.val = (m.expire (conf s.config Q S F H) now.val).errorSendCredit)
    (l : types.Links (engine.Reassembly B) S) (ch : types.Chain)
    (f : types.Links (engine.Fragment B) F) (q : fictionet_core.deque.Deque (engine.IcmpOutgoing B) Q)
    (v c : U64) (kept : List (engine.Reassembly B))
    (okS : LinksOk l [ch]) (holdS : ChainHolds l ch kept)
    (okF : LinksOk f (kept.map (fun r => r.fragments)))
    (inF : List.Forall₂ (fun r e => ∃ fs, ChainHolds f r.fragments fs ∧
          Arranged bytes r fs e ∧ ∀ g ∈ fs, FragmentIn bytes g) kept
        (m.slots.filter (fun e => !IpSpec.due (conf s.config Q S F H) now.val e)))
    (rin : ∀ r ∈ kept, ReassemblyIn bytes r)
    (icmp0 : List (engine.IcmpOutgoing B)) (ring0 : m.icmpTransmitted = icmp0.map (outgoing bytes))
    (inIcmp : ∀ o ∈ icmp0, OutgoingIn bytes o) (ring : DequeProofs.Holds q icmp0)
    (hc : c.val = c0.val)
    (hv : v.val + slotCharges (m.slots.filter (IpSpec.due (conf s.config Q S F H) now.val)) = s.storage.val)
    (trans : IpSpec.Transition (conf s.config Q S F H) m (.tick now.val)
      (m.expire (conf s.config Q S F H) now.val)) :
    Rel bytes { s with now := now, error_credit := c, error_send_credit := sc, slots := l,
                       slot_chain := ch, fragments := f, icmp := q, storage := v }
      (m.expire (conf s.config Q S F H) now.val) := by
  have exp := IpSpec.Machine.expire_eq (conf s.config Q S F H) m now.val
  obtain ⟨rxs, hrx, hrm, rin', rfresh⟩ := rel.received
  obtain ⟨recs, hrec, hrecm, rsorted, rat⟩ := rel.recent
  obtain ⟨sents, hsent, hsentm, ssorted, sin, sat⟩ := rel.sent
  have st := expire_storage_live (conf s.config Q S F H) m now.val liveR liveS
  refine { now := ?_, ttl := ?_, hopLimit := ?_, errorCredit := ?_, errorSendCredit := ?_
           sizes := rel.sizes, received := ?_, transmitted := ?_, icmp := ?_, delivered := ?_
           slots := ?_, recent := ?_, sent := ?_, paths := ?_, routes := ?_, failed := ?_
           controls := ?_, errors := ?_, storage := ?_, fits := ?_, distinct := ?_
           oneRoute := ?_, onePath := ?_, pathFamily := ?_, routeFamily := ?_, oneFailed := ?_
           freshSlots := ?_, zeroHeaders := ?_, valid := rel.valid, issued := rel.issued
           ids := rel.ids }
  · rw [exp]
  · rw [exp]; exact rel.ttl
  · rw [exp]; exact rel.hopLimit
  · rw [hc, hc0]
  · rw [hsc]
  · refine ⟨rxs, hrx, by rw [exp]; exact hrm, rin', fun o ho => ?_⟩
    exact handleFresh_same bytes rfl rfl rfl rfl o (rfresh o ho)
  · rw [exp]; exact rel.transmitted
  · exact ⟨icmp0, ring, by rw [exp]; exact ring0, inIcmp⟩
  · rw [exp]; exact rel.delivered
  · rw [exp]; exact ⟨okS, kept, holdS, okF, inF, rin⟩
  · refine ⟨recs, hrec, ?_, rsorted, fun e he => le_trans (rat e he) later⟩
    rw [exp]; simp only; rw [live_filter_recent m now.val liveR]; exact hrecm
  · refine ⟨sents, hsent, ?_, ssorted, sin, fun p hp => le_trans (sat p hp) later⟩
    rw [exp]; simp only; rw [live_filter_sent m now.val liveS]; exact hsentm
  · rw [exp]; exact rel.paths
  · rw [exp]; exact rel.routes
  · rw [exp]; exact rel.failed
  · rw [exp]; exact rel.controls
  · rw [exp]; exact rel.errors
  · have := rel.storage; simp only; omega
  · exact IpSpec.expire_fits _ m now.val rel.fits
  · exact IpSpec.transition_distinct trans rel.distinct
  · rw [exp]; exact rel.oneRoute
  · rw [exp]; exact rel.onePath
  · rw [exp]; exact rel.pathFamily
  · rw [exp]; exact rel.routeFamily
  · rw [exp]; exact rel.oneFailed
  · exact IpSpec.transition_fresh rel.valid trans rel.freshSlots
  · rw [exp]; intro e he; exact rel.zeroHeaders e (List.mem_of_mem_filter he)

/-- The aging notices, as the engine queues them. -/
theorem agingNotices_map (cfg : IpSpec.Config) (m : IpSpec.Machine) (now : Nat)
    (ps : List engine.PathMtu) (hp : m.pathMtu = ps.map path) :
    IpSpec.agingNotices cfg m now = ((agingDue cfg m now ps).map agingNotice).map (output bytes) := by
  unfold IpSpec.agingNotices agingDue
  rw [hp, List.filter_map, List.map_map, List.map_map]
  rfl

/-- After a tick that sends: the engine with the due reassemblies freed,
their reports raised (`os`), the aging notices queued, the clock at `now`
and the credits refilled, is related to `IpSpec.tickWith`. -/
theorem tick_rel_send {Q S F H : Usize} (s : engine.Ip B Q S F H) (m : IpSpec.Machine)
    (rel : Rel bytes s m) (now : U64) (later : s.now.val ≤ now.val)
    (liveR : ∀ e ∈ m.recent, now.val < e.2) (liveS : ∀ p ∈ m.sent, now.val < p.expires)
    (qr : List UInt8 → List UInt8) (picks : List IpSpec.PickedReport)
    (sc : U64) (hsc : sc.val = (m.tick (conf s.config Q S F H) now.val).errorSendCredit)
    (l : types.Links (engine.Reassembly B) S) (ch : types.Chain)
    (f : types.Links (engine.Fragment B) F) (q : fictionet_core.deque.Deque (engine.IcmpOutgoing B) Q)
    (rq : fictionet_core.queue.Queue engine.Pending Q)
    (ro : fictionet_core.queue.Queue (engine.Output B) Q)
    (v c : U64) (kept : List (engine.Reassembly B))
    (okS : LinksOk l [ch]) (holdS : ChainHolds l ch kept)
    (okF : LinksOk f (kept.map (fun r => r.fragments)))
    (inF : List.Forall₂ (fun r e => ∃ fs, ChainHolds f r.fragments fs ∧
          Arranged bytes r fs e ∧ ∀ g ∈ fs, FragmentIn bytes g) kept
        (m.slots.filter (fun e => !IpSpec.due (conf s.config Q S F H) now.val e)))
    (rin : ∀ r ∈ kept, ReassemblyIn bytes r)
    (ps : List engine.PathMtu) (hpm : m.pathMtu = ps.map path)
    (rxs : List (engine.Output B)) (hrxm : m.received = rxs.map (output bytes))
    (inRx : ∀ o ∈ rxs, OutputIn bytes o) (freshRx : ∀ o ∈ rxs, HandleFresh bytes s o)
    (hrq : Upper bytes { s with received := rq, outputs := ro }
      (rxs ++ (agingDue (conf s.config Q S F H) m now.val ps).map agingNotice))
    (icmp0 os : List (engine.IcmpOutgoing B)) (ring0 : m.icmpTransmitted = icmp0.map (outgoing bytes))
    (inIcmp : ∀ o ∈ icmp0, OutgoingIn bytes o) (ring : DequeProofs.Holds q (icmp0 ++ os))
    (hos : os.map (outgoing bytes) = (IpSpec.raised (conf s.config Q S F H) qr m.ttl m.hopLimit
      (m.tick (conf s.config Q S F H) now.val).errorCredit picks).1)
    (inOs : ∀ o ∈ os, OutgoingIn bytes o)
    (hc : c.val = (IpSpec.raised (conf s.config Q S F H) qr m.ttl m.hopLimit
      (m.tick (conf s.config Q S F H) now.val).errorCredit picks).2)
    (hv : v.val = (IpSpec.tickWith (conf s.config Q S F H) qr m now.val picks).storage)
    (fits : (IpSpec.tickWith (conf s.config Q S F H) qr m now.val picks).Fits (conf s.config Q S F H))
    (trans : IpSpec.Transition (conf s.config Q S F H) m (.tick now.val)
      (IpSpec.tickWith (conf s.config Q S F H) qr m now.val picks)) :
    Rel bytes { s with now := now, error_credit := c, error_send_credit := sc, slots := l,
                       slot_chain := ch, fragments := f, icmp := q, received := rq, outputs := ro,
                       storage := v }
      (IpSpec.tickWith (conf s.config Q S F H) qr m now.val picks) := by
  have tw : IpSpec.tickWith (conf s.config Q S F H) qr m now.val picks =
      IpSpec.raiseAll (conf s.config Q S F H) qr { m.tick (conf s.config Q S F H) now.val with errors := [] }
        picks := rfl
  have tk := IpSpec.Machine.tick_eq (conf s.config Q S F H) m now.val
  obtain ⟨recs, hrec, hrecm, rsorted, rat⟩ := rel.recent
  obtain ⟨sents, hsent, hsentm, ssorted, sin, sat⟩ := rel.sent
  have ttlE : (IpSpec.tickWith (conf s.config Q S F H) qr m now.val picks).ttl = m.ttl := by
    simp only [tw, IpSpec.raiseAll, tk]
  refine { now := ?_, ttl := ?_, hopLimit := ?_, errorCredit := ?_, errorSendCredit := ?_
           sizes := rel.sizes, received := ?_, transmitted := ?_, icmp := ?_, delivered := ?_
           slots := ?_, recent := ?_, sent := ?_, paths := ?_, routes := ?_, failed := ?_
           controls := ?_, errors := ?_, storage := ?_, fits := fits, distinct := ?_
           oneRoute := ?_, onePath := ?_, pathFamily := ?_, routeFamily := ?_, oneFailed := ?_
           freshSlots := ?_, zeroHeaders := ?_, valid := rel.valid, issued := rel.issued
           ids := rel.ids }
  · simp only [tw, IpSpec.raiseAll, tk]
  · simp only [tw, IpSpec.raiseAll, tk]; exact rel.ttl
  · simp only [tw, IpSpec.raiseAll, tk]; exact rel.hopLimit
  · rw [hc]; rfl
  · simp only [tw, IpSpec.raiseAll, tk]; rw [hsc, tk]
  · refine ⟨rxs ++ (agingDue (conf s.config Q S F H) m now.val ps).map agingNotice, hrq, ?_, ?_, ?_⟩
    · simp only [tw, IpSpec.raiseAll, tk]
      rw [hrxm, List.map_append]
      congr 1
      exact agingNotices_map bytes _ m now.val ps hpm
    · intro o ho
      rcases List.mem_append.mp ho with h | h
      · exact inRx o h
      · obtain ⟨e, -, rfl⟩ := List.mem_map.mp h; trivial
    · intro o ho
      rcases List.mem_append.mp ho with h | h
      · exact handleFresh_same bytes rfl rfl rfl rfl o (freshRx o h)
      · obtain ⟨e, -, rfl⟩ := List.mem_map.mp h; trivial
  · simp only [tw, IpSpec.raiseAll, tk]; exact rel.transmitted
  · refine ⟨icmp0 ++ os, ring, ?_, ?_⟩
    · rw [List.map_append, hos, ← ring0]; rfl
    · intro o ho
      rcases List.mem_append.mp ho with h | h
      · exact inIcmp o h
      · exact inOs o h
  · simp only [tw, IpSpec.raiseAll, tk]; exact rel.delivered
  · simp only [tw, IpSpec.raiseAll, tk]; exact ⟨okS, kept, holdS, okF, inF, rin⟩
  · refine ⟨recs, hrec, ?_, rsorted, fun e he => le_trans (rat e he) later⟩
    simp only [tw, IpSpec.raiseAll, tk]; rw [live_filter_recent m now.val liveR]; exact hrecm
  · refine ⟨sents, hsent, ?_, ssorted, sin, fun p hp => le_trans (sat p hp) later⟩
    simp only [tw, IpSpec.raiseAll, tk]; rw [live_filter_sent m now.val liveS]; exact hsentm
  · simp only [tw, IpSpec.raiseAll, tk]; exact rel.paths
  · simp only [tw, IpSpec.raiseAll, tk]; exact rel.routes
  · simp only [tw, IpSpec.raiseAll, tk]; exact rel.failed
  · simp only [tw, IpSpec.raiseAll, tk]; exact rel.controls
  · simp only [tw, IpSpec.raiseAll, tk]
  · exact hv.symm
  · exact IpSpec.transition_distinct trans rel.distinct
  · simp only [tw, IpSpec.raiseAll, tk]; exact rel.oneRoute
  · simp only [tw, IpSpec.raiseAll, tk]; exact rel.onePath
  · simp only [tw, IpSpec.raiseAll, tk]; exact rel.pathFamily
  · simp only [tw, IpSpec.raiseAll, tk]; exact rel.routeFamily
  · simp only [tw, IpSpec.raiseAll, tk]; exact rel.oneFailed
  · exact IpSpec.transition_fresh rel.valid trans rel.freshSlots
  · simp only [tw, IpSpec.raiseAll, tk]; intro e he; exact rel.zeroHeaders e (List.mem_of_mem_filter he)

theorem step_tick {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (now : U64) :
    engine.Ip.step inst s (.Tick now) = engine.Ip.tick inst s now := rfl

/-- A tick's result reads `Machine.tick` only: the machine with its
histories expired gives the same result. -/
theorem tickWith_kept (cfg : IpSpec.Config) (q : List UInt8 → List UInt8) (m : IpSpec.Machine)
    (now : Nat) (l : List IpSpec.PickedReport) :
    IpSpec.tickWith cfg q (keptHistories m now) now l = IpSpec.tickWith cfg q m now l := by
  have e : (keptHistories m now).tick cfg now = m.tick cfg now := by
    rw [IpSpec.Machine.tick_eq, IpSpec.Machine.tick_eq]
    simp only [keptHistories, filter_filter_self]
    rfl
  unfold IpSpec.tickWith
  rw [e]

/-- RFC 1122 3.3.2 ("MUST be discarded" at the reassembly timeout, and the
Time Exceeded report), RFC 8200 4.5, RFC 6864 4.3 (Identifications released
after one MDL), RFC 1191 6.3 (aging notices): `tick` refines the spec, both
sides, under `Rel` alone. A clock earlier than the engine's is refused with
the engine unchanged, and no step is admitted. Otherwise the tick is taken:
with the longest quotes when that result fits, else the shortest when that
fits (`Transition.tick`), else nothing is sent and everything due is
released (`Transition.tickFull`, admitted exactly when no drain of the tick
fits, `IpSpec.tick_least`). -/
theorem tick_refines {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (now : U64) :
    ∃ r s', engine.Ip.tick inst s now = ok (r, s') ∧ UpperStep bytes s m (.tick now.val) r s' := by
  by_cases early : now.val < s.now.val
  · -- Refused: the clock does not move back, and no transition has an earlier clock.
    have lt : now < s.now := (UScalar.lt_equiv _ _).mpr early
    refine ⟨false, s, by unfold engine.Ip.tick; simp [lt], rfl, HandlesStep.refl s, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, true_and]
    rintro ⟨m', adm⟩
    cases adm with
    | accept action _ =>
      have hn := rel.now
      cases action with
      | tick _ _ _ later => omega
      | tickFull _ _ later => omega
    | congested lower => exact lower.elim
  · have later : s.now.val ≤ now.val := by omega
    have nlt : ¬ now < s.now := fun h => early ((UScalar.lt_equiv _ _).mp h)
    -- The histories.
    obtain ⟨s1, s2, h1, h2, ⟨fr, gs, vs, hs2⟩, hs12, rel2, tickEq, expEq⟩ :=
      expire_histories_rel bytes inst s m rel now
    have cfgE : s2.config = s.config := by rw [hs2]
    have nowE : s2.now = s.now := by rw [hs2]
    have later2 : s2.now.val ≤ now.val := by rw [nowE]; exact later
    have liveR : ∀ e ∈ (keptHistories m now.val).recent, now.val < e.2 := fun e he => by
      simpa using (List.mem_filter.mp he).2
    have liveS : ∀ p ∈ (keptHistories m now.val).sent, now.val < p.expires := fun p hp => by
      simpa using (List.mem_filter.mp hp).2
    obtain ⟨ps, hps, hpm⟩ := rel2.paths
    obtain ⟨okS, xs, holds, okF, rs, rin⟩ := rel2.slots
    have sok := slotOk_list bytes _ xs _ rs rin rel2.zeroHeaders
    -- The aging notices.
    have smallA : pathCharges (agingDue (conf s2.config Q S F H) (keptHistories m now.val) now.val ps) ≤
        U64.max := by
      have a := (agingDue_charge_le (conf s2.config Q S F H) (keptHistories m now.val) now.val ps).2
      have b : pathCharges ps ≤ (keptHistories m now.val).storage := by
        unfold pathCharges IpSpec.Machine.storage; rw [← hpm]; omega
      have c := rel2.storage
      have d : s2.storage.val ≤ U64.max := by scalar_tac
      omega
    obtain ⟨ag, hag, an, ao⟩ := aging_due_spec inst s2 hps now _ rel2.now smallA
    -- What the tick sends.
    obtain ⟨rep, hrep, sendFits, silentNo⟩ := tick_reports_spec bytes laws s2 _ rel2 xs holds sok ps hpm
      now later2 liveR liveS ag an ao
    -- The refilled credits.
    obtain ⟨el, hel, helv⟩ := ok_of_spec (U64.sub_spec (x := now) (y := s2.now) later2)
    obtain ⟨c0, hc0, hc0v⟩ := refill_spec inst s2 s2.error_credit el rel2.valid.errorRate
    obtain ⟨sc, hsc, hscv⟩ := refill_spec inst { s2 with error_credit := c0 } s2.error_send_credit el
      rel2.valid.errorRate
    have c0t : c0.val = ((keptHistories m now.val).tick (conf s2.config Q S F H) now.val).errorCredit := by
      rw [hc0v, IpSpec.Machine.tick_eq]
      simp only [conf, rel2.errorCredit, rel2.now, helv.1]
    have sct : sc.val =
        ((keptHistories m now.val).tick (conf s2.config Q S F H) now.val).errorSendCredit := by
      rw [hscv, IpSpec.Machine.tick_eq]
      simp only [conf, rel2.errorSendCredit, rel2.now, helv.1]
    -- The picks and their reports.
    have pick := duePicks_picked bytes laws s2 _ rel2 now.val xs
      (fun r hr => by
        obtain ⟨e, -, gs', -, -, rin', -⟩ := forall2_left sok r hr
        exact rin')
      (fun r hr z hz => by
        obtain ⟨e, -, hre⟩ := forall2_left sok r hr
        exact SlotOk.zero bytes hre z hz)
    have hl : (duePicks bytes inst s2 now.val xs).map Prod.fst =
        ((keptHistories m now.val).tick (conf s2.config Q S F H) now.val).errors := by
      rw [duePicks_fst bytes laws s2 now.val xs (keptHistories m now.val).slots
        (sok.imp (fun r e h => by obtain ⟨gs', he, -⟩ := h; exact ⟨gs', he⟩)),
        IpSpec.Machine.tick_eq, rel2.errors, List.nil_append]
    -- The slot loop.
    obtain ⟨icmp0, ring, ring0, inIcmp⟩ := rel2.icmp
    have room : icmp0.length + (raisedFor bytes inst s2 now.val c0.val rep xs).1.length ≤ Q.val := by
      cases rep with
      | Send quote =>
        have f := (IpSpec.tickWith_fits_iff _ (quoteRule quote) (keptHistories m now.val) now.val _
          rel2.fits).mp (sendFits quote rfl)
        have := f.2.2
        rw [ring0, List.length_map, rel2.ttl, rel2.hopLimit, ← c0t] at this
        exact this
      | Silent => simpa [raisedFor] using ring.2.1
    have start := expireAt_start bytes inst s2 _ rel2 now c0 sc xs holds rs okF icmp0 ring rep
    obtain ⟨t', hloop, fin⟩ := expire_slots_loop_spec bytes laws s2 _ rel2 now c0 sc xs holds sok icmp0
      ring rep room xs.length 0#usize s2.slot_chain.head _ (by simp)
      (fun h => by simpa using rowsOf_head s2.slots s2.slot_chain (by rw [holds.length]; simpa using h))
      start
    have hexp : engine.Ip.expire_slots inst { s2 with now := now, error_credit := c0, error_send_credit := sc }
        now rep = ok t' := hloop
    have ty : (keptHistories m now.val).slots.take xs.length = (keptHistories m now.val).slots :=
      List.take_of_length_le (by rw [sok.length_eq])
    have dy : (keptHistories m now.val).slots.drop xs.length = [] :=
      List.drop_eq_nil_of_le (by rw [sok.length_eq])
    obtain ⟨l, ch, f, q, v, c, ht', okL, holdL, -, okF', inF', ⟨os, hq, hos, inOs⟩, hc, hv⟩ := fin
    simp only [List.take_length, List.drop_length, List.append_nil, ty, dy] at holdL okF' inF' hos hc hv
    have rin' : ∀ r ∈ xs.filter (fun r => !dueE (conf s2.config Q S F H) now.val r),
        ReassemblyIn bytes r := fun r hr => rin r (List.mem_of_mem_filter hr)
    cases rep with
    | Silent =>
      have pre : engine.Ip.tick inst s now = ok (true, t') := by
        unfold engine.Ip.tick
        simp only [nlt, ↓reduceIte, h1, h2, hag, hrep, hel, hc0, hsc, hexp, bind_ok]
      -- Nothing fits: `tickFull`, everything due released.
      have full : ¬ ∃ after, IpSpec.IcmpDrain (conf s.config Q S F H) (m.tick (conf s.config Q S F H) now.val)
          after ∧ after.Fits (conf s.config Q S F H) := by
        intro anyFit
        rw [← tickEq, ← cfgE] at anyFit
        have least := IpSpec.tick_least (keptHistories m now.val) now.val rel2.controls _ pick hl anyFit
        exact silentNo rfl least
      have trans : IpSpec.Transition (conf s.config Q S F H) m (.tick now.val)
          (m.expire (conf s.config Q S F H) now.val) := .tickFull m now.val (by rw [rel.now]; exact later) full
      have trans2 : IpSpec.Transition (conf s2.config Q S F H) (keptHistories m now.val) (.tick now.val)
          ((keptHistories m now.val).expire (conf s2.config Q S F H) now.val) :=
        .tickFull _ now.val (by rw [rel2.now]; exact later2) (by rw [cfgE, tickEq]; exact full)
      have relT := tick_rel_silent bytes s2 _ rel2 now later2 liveR liveS c0 sc
        (by rw [hc0v, IpSpec.Machine.expire_eq]; simp only [conf, rel2.errorCredit, rel2.now, helv.1])
        (by rw [hscv, IpSpec.Machine.expire_eq]; simp only [conf, rel2.errorSendCredit, rel2.now, helv.1])
        l ch f q v c _ okL holdL okF' inF' rin' icmp0 ring0 inIcmp
        (by
          have h0 : os.map (outgoing bytes) = [] := by simpa [raisedFor] using hos
          have e : os = [] := List.map_eq_nil_iff.mp h0
          rw [e, List.append_nil] at hq
          exact hq)
        (by simpa [raisedFor] using hc) (by simpa [raisedFor, IpSpec.storageList] using hv) trans2
      subst ht'
      refine ⟨true, _, pre, cfgE, ?_, ?_⟩
      · exact HandlesStep.of_same (by subst hs2; rfl) (by subst hs2; rfl) (by subst hs2; rfl) (by subst hs2; rfl)
      · simp only [↓reduceIte]
        refine ⟨m.expire (conf s.config Q S F H) now.val,
          .accept trans (IpSpec.expire_fits _ m now.val rel.fits), ?_⟩
        rw [← expEq, ← cfgE]
        exact relT
    | Send quote =>
      have pre : engine.Ip.tick inst s now =
          (do let s4 ← engine.Ip.announce_aging inst t' s2.now now; ok (true, s4)) := by
        unfold engine.Ip.tick
        simp only [nlt, ↓reduceIte, h1, h2, hag, hrep, hel, hc0, hsc, hexp, bind_ok]
      -- The result with `quote`'s rule fits: `Transition.tick`.
      have fitsT := sendFits quote rfl
      have fi := (IpSpec.tickWith_fits_iff _ (quoteRule quote) _ now.val _ rel2.fits).mp fitsT
      obtain ⟨rxs, hrx, hrxm, inRx, freshRx⟩ := rel2.received
      have ag2 := agingNotices_charge (conf s2.config Q S F H) (keptHistories m now.val) now.val ps hpm
      have roomA : rxs.length + (agingDue (conf s2.config Q S F H) (keptHistories m now.val) now.val
          (ps.drop (0#usize : Usize).val)).length ≤ Q.val := by
        have := fi.2.1
        rw [hrxm, List.length_map, ag2.1] at this
        have e0 : ps.drop (0#usize : Usize).val = ps := by simp
        rw [e0]; exact this
      -- The storage after the loop and after the notices.
      have stT := IpSpec.tickWith_storage (conf s2.config Q S F H) (quoteRule quote) (keptHistories m now.val)
        now.val (duePicks bytes inst s2 now.val xs) rel2.errors
      have recE : (keptHistories m now.val).recent.filter (fun e => !decide (now.val < e.2)) = [] :=
        List.filter_eq_nil_iff.mpr (fun e he => by simp [liveR e he])
      have sentE : (keptHistories m now.val).sent.filter (fun p => !decide (now.val < p.expires)) = [] :=
        List.filter_eq_nil_iff.mpr (fun p hp => by simp [liveS p hp])
      have z1 : IpSpec.storageList (fun e : IpSpec.Key × Nat => e.1.storage) [] = 0 := rfl
      have z2 : IpSpec.storageList (fun p : IpSpec.SentPacket => p.bytes.length) [] = 0 := rfl
      rw [recE, sentE, ag2.2, z1, z2] at stT
      simp only [Nat.add_zero] at stT
      have stT' : (IpSpec.tickWith (conf s2.config Q S F H) (quoteRule quote) (keptHistories m now.val)
          now.val (duePicks bytes inst s2 now.val xs)).storage +
            slotCharges ((keptHistories m now.val).slots.filter (IpSpec.due (conf s2.config Q S F H) now.val)) =
          (keptHistories m now.val).storage +
            pathCharges (agingDue (conf s2.config Q S F H) (keptHistories m now.val) now.val ps) +
            IpSpec.storageList IpSpec.IcmpOutgoing.storage (IpSpec.raised (conf s2.config Q S F H)
              (quoteRule quote) (keptHistories m now.val).ttl (keptHistories m now.val).hopLimit
              ((keptHistories m now.val).tick (conf s2.config Q S F H) now.val).errorCredit
              (duePicks bytes inst s2 now.val xs)).1 := stT
      have st2 := rel2.storage
      simp only [raisedFor] at hv hos hc
      rw [← rel2.ttl, ← rel2.hopLimit, c0t] at hv hos hc
      have hv2 : v.val +
            slotCharges ((keptHistories m now.val).slots.filter (IpSpec.due (conf s2.config Q S F H) now.val)) =
          s2.storage.val + IpSpec.storageList IpSpec.IcmpOutgoing.storage (IpSpec.raised (conf s2.config Q S F H)
              (quoteRule quote) (keptHistories m now.val).ttl (keptHistories m now.val).hopLimit
              ((keptHistories m now.val).tick (conf s2.config Q S F H) now.val).errorCredit
              (duePicks bytes inst s2 now.val xs)).1 := hv
      have budget := fi.1
      have cb2 : (conf s2.config Q S F H).stateBudget = s2.config.state_budget.val := rfl
      have bmax : s2.config.state_budget.val ≤ U64.max := by scalar_tac
      have ps0 : ps.drop (0#usize : Usize).val = ps := by simp
      subst ht'
      have smallB : v.val + pathCharges (agingDue (conf s2.config Q S F H) (keptHistories m now.val)
          now.val (ps.drop (0#usize : Usize).val)) ≤ U64.max := by
        rw [ps0]
        omega
      obtain ⟨rq, ro, v', hann, hrq, hv'⟩ := announce_aging_loop_spec bytes inst (ys := ps) s2.now now
        (keptHistories m now.val) rel2.now ps.length
        { s2 with now := now, error_credit := c, error_send_credit := sc, slots := l, slot_chain := ch,
                  fragments := f, icmp := q, storage := v }
        0#usize rxs hps hrx (by simp) (by simp) roomA smallB
      rw [ps0] at hrq hv'
      have hA : engine.Ip.announce_aging inst
          { s2 with now := now, error_credit := c, error_send_credit := sc, slots := l, slot_chain := ch,
                    fragments := f, icmp := q, storage := v } s2.now now =
          ok { s2 with now := now, error_credit := c, error_send_credit := sc, slots := l, slot_chain := ch,
                       fragments := f, icmp := q, received := rq, outputs := ro, storage := v' } := by
        unfold engine.Ip.announce_aging
        rw [hann]
        simp [fieldsOf]
      -- The transition, from `m` and from the machine with its histories expired.
      have trans2 := IpSpec.tickWith_step (quoteRule_ok quote) (keptHistories m now.val) now.val
        (by rw [rel2.now]; exact later2) rel2.controls _ pick hl
      have relT := tick_rel_send bytes s2 _ rel2 now later2 liveR liveS (quoteRule quote)
        (duePicks bytes inst s2 now.val xs) sc sct l ch f q rq ro v' c _ okL holdL okF' inF' rin' ps hpm
        rxs hrxm inRx freshRx hrq icmp0 os ring0 inIcmp hq hos inOs hc
        (by
          rw [hv']
          dsimp only
          omega)
        fitsT trans2
      have pick' : IpSpec.Picked (conf s.config Q S F H) (duePicks bytes inst s2 now.val xs) := by
        rw [← cfgE]; exact pick
      have hl' : (duePicks bytes inst s2 now.val xs).map Prod.fst =
          (m.tick (conf s.config Q S F H) now.val).errors := by
        rw [hl, cfgE, tickEq]
      have trans := IpSpec.tickWith_step (quoteRule_ok quote) m now.val (by rw [rel.now]; exact later)
        rel.controls _ pick' hl'
      rw [pre, hA, bind_ok]
      refine ⟨true, _, rfl, cfgE, ?_, ?_⟩
      · exact HandlesStep.of_same (by subst hs2; rfl) (by subst hs2; rfl) (by subst hs2; rfl)
          (by subst hs2; rfl)
      · simp only [↓reduceIte]
        refine ⟨IpSpec.tickWith (conf s.config Q S F H) (quoteRule quote) m now.val
          (duePicks bytes inst s2 now.val xs), .accept trans ?_, ?_⟩
        · rw [← tickWith_kept, ← cfgE]; exact fitsT
        · rw [← tickWith_kept, ← cfgE]; exact relT
end TickStep

end IpRust

#print axioms IpSpec.tickWith_storage
#print axioms IpSpec.tickWith_fits_iff
#print axioms IpRust.tick_reports_spec
#print axioms IpRust.tick_rel_silent
#print axioms IpRust.tick_rel_send
#print axioms IpRust.tick_refines
