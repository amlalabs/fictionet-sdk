import StackProofs.Top.Glue.PollUdpColdWildcardManySizeDrops

/-! # Frames for the many-wildcard UDP table

Each lemma changes one thing in `ColdWildcardManyBody` and keeps the rest:
the history's handles (`with_ups`), the size limits (`with_sizes`), the stored
sources (`with_sources`), the owed report (`with_report_taken`), and the front
entry of one row (`pop_row`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

/-- One entry gone from the front of row `i`. -/
abbrev coldWildcardOneGone (i : Usize) : Usize → Nat := fun j => if j = i then 1 else 0

theorem coldWildcardAt_eq_isSome (tracked : List ColdWildcardTracked) (i : Usize) (k : Nat) :
    coldWildcardAt tracked i k = (coldWildcardOccAt tracked i k).isSome := by
  rw [Bool.eq_iff_iff]
  simp [coldWildcardAt, coldWildcardOccAt]

theorem coldWildcardAt_afterDrops (gone : Usize → Nat) (tracked : List ColdWildcardTracked)
    (i : Usize) (k : Nat) :
    coldWildcardAt (coldWildcardAfterDrops gone tracked) i k = coldWildcardAt tracked i (gone i + k) := by
  rw [coldWildcardAt_eq_isSome, coldWildcardAt_eq_isSome, coldWildcardOccAt_afterDrops]

theorem coldWildcardOrdinaryFrom_cons (tracked : List ColdWildcardTracked) (i : Usize) (k : Nat)
    (m : Meta) (es : List Meta) :
    coldWildcardOrdinaryFrom tracked i k (m :: es) =
      if coldWildcardAt tracked i k then coldWildcardOrdinaryFrom tracked i (k + 1) es
      else m :: coldWildcardOrdinaryFrom tracked i (k + 1) es := by
  unfold coldWildcardOrdinaryFrom
  rw [List.zipIdx_cons, List.filter_cons]
  cases coldWildcardAt tracked i k <;> rfl

theorem coldWildcardOrdinaryFrom_afterDrops (gone : Usize → Nat) (tracked : List ColdWildcardTracked)
    (i : Usize) (k : Nat) (es : List Meta) :
    coldWildcardOrdinaryFrom (coldWildcardAfterDrops gone tracked) i k es =
      coldWildcardOrdinaryFrom tracked i (gone i + k) es := by
  induction es generalizing k with
  | nil => rfl
  | cons m es ih =>
    rw [coldWildcardOrdinaryFrom_cons, coldWildcardOrdinaryFrom_cons, coldWildcardAt_afterDrops, ih]
    rfl

theorem coldWildcardAfterDrops_ordered {gone : Usize → Nat} {tracked : List ColdWildcardTracked}
    (ordered : tracked.Pairwise fun a b => a.occ.slot = b.occ.slot → a.pos < b.pos) :
    (coldWildcardAfterDrops gone tracked).Pairwise
      fun a b => a.occ.slot = b.occ.slot → a.pos < b.pos := by
  refine List.Pairwise.filterMap _ (fun a b hab a' ha b' hb hSlot => ?_) ordered
  split at ha <;> split at hb <;> cases ha <;> cases hb
  rename_i hA hB
  have := hab hSlot
  dsimp only at hSlot ⊢
  rw [← hSlot] at hB ⊢
  omega

section ColdWildcardManySizeFrame

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsSizeFr (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

theorem ColdWildcardManyBody.with_ups {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s : UdpState} {q : Udp.Host.RunWithResolution} {ups ups' : List Up'}
    {n : Usize} {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (b : ColdWildcardManyBody mem c s q ups n tagged tracked refusal)
    (same_ : ∀ i : Usize, handlePort ups' i = handlePort ups i) :
    ColdWildcardManyBody mem c s q ups' n tagged tracked refusal :=
  { b with
    far := fun i hi => by rw [same_]; exact b.far i hi
    emptyRow := fun i hi hR => by rw [same_]; exact b.emptyRow i hi hR
    fifo := fun i sock hi hR =>
      let r := b.fifo i sock hi hR
      ⟨by rw [same_]; exact r.handle, r.rx, r.tx⟩ }

theorem ColdWildcardManyBody.with_sizes {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'}
    {n : Usize} {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (b : ColdWildcardManyBody mem c s q ups n tagged tracked refusal) (z4 z6 : Usize) :
    ColdWildcardManyBody mem { c with z4 := z4, z6 := z6 } { s with size4_max := z4, size6_max := z6 }
      q ups n tagged tracked refusal :=
  { b with
    config := ⟨b.config.source4, b.config.source6, rfl, rfl, b.config.addresses, b.config.send_error,
      { b.config.cfg_ok with }⟩
    boot := ⟨b.boot.mode, fun p => by
        rw [b.boot.ports p]
        constructor <;> rintro ⟨i, sock, hb, hp⟩ <;>
          exact ⟨i, sock, ⟨hb.lt, hb.row, hb.bound, hb.acquiring, hb.boot⟩, hp⟩,
      b.boot.acquiring⟩
    queuedPhase := b.queuedPhase
    report := b.report
    fifo := fun i sock hi hR => by
      obtain ⟨handle, ⟨esR, metR, payR, rx⟩, es, met, pay, tx⟩ := b.fifo i sock hi hR
      exact ⟨handle, ⟨esR, metR, payR, ⟨rx.view, rx.cap, rx.datagrams, rx.unbound, rx.held⟩⟩,
        es, met, pay, tx.view, tx.cap, tx.wildcards, tx.ordinary.imp fun _ _ sent => sent.with_sizes⟩ }

theorem ColdWildcardManyBody.with_sources {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'}
    {n : Usize} {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (b : ColdWildcardManyBody mem c s q ups n tagged tracked refusal)
    {v4 : U32} {v6 : U128} {ad : Addr}
    (h4 : v4 = c.s4) (h6 : v6 = c.s6) (ha : UdpEffect.ReadsAs mem.AddressListInst ad c.addrs) :
    ColdWildcardManyBody mem c { s with source4 := v4, source6 := v6, addresses := ad }
      q ups n tagged tracked refusal :=
  { b with
    config := ⟨h4, h6, b.config.size4_max, b.config.size6_max, ha, b.config.send_error, b.config.cfg_ok⟩
    report := b.report }

/-- The pull took the report out of the `send_error` slot. -/
theorem ColdWildcardManyBody.with_report_taken {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'}
    {n : Usize} {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (b : ColdWildcardManyBody mem c s q ups n tagged tracked refusal)
    (phases : ∀ t ∈ tracked, t.phase = .unchecked ∨ t.phase = .syncedHeld) (sent' : Nat) :
    ColdWildcardManyBody mem c { s with send_error := none }
      { q with udp := { q.udp with host := { q.udp.host with sent := sent' }, errors := [] } }
      ups n tagged tracked none :=
  { b with
    config := { b.config with send_error := Or.inl rfl }
    report := rfl
    sentBound := Nat.zero_le _
    queuedPhase := fun t ht => by
      have old := b.queuedPhase t ht
      unfold ColdWildcardTracked.QueuedPhase at old ⊢
      rcases phases t ht with h | h <;> rw [h] at old ⊢ <;> exact old
    fifo := fun i sock hi hR =>
      let r := b.fifo i sock hi hR
      ⟨r.handle, r.rx, r.tx⟩ }

/-- The run left when only `tagged'` is still queued. -/
abbrev coldWildcardRunWith (q : Udp.Host.RunWithResolution)
    (tagged' : List (Usize × Udp.Host.PendingSend)) (sent' : Nat)
    (errs' : List StackBoundary.SendRefusal) : Udp.Host.RunWithResolution :=
  { udp := { q.udp with
      host := { q.udp.host with sent := sent' }
      sending := (tagged'.map Prod.snd).map Udp.Host.PendingSend.taken
      errors := errs' }
    pending := tagged'.map Prod.snd }

/-- Frame for a step that takes the first entry off row `i`. It states the
row's new queue and ordinary packets; everything else comes from `b`. -/
theorem ColdWildcardManyBody.pop_row {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'}
    {n i : Usize} {tagged tagged' : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked} {sock : Socket U P} {tx' : Queue U P} {rows' : Rows}
    (b : ColdWildcardManyBody mem c s q ups n tagged tracked none)
    (inside : i.val < n.val) (hRow : (uRowsSizeFr mem).row s.rows i = ok (some sock))
    (hCount : (uRowsSizeFr mem).count rows' = (uRowsSizeFr mem).count s.rows)
    (hAt : (uRowsSizeFr mem).row rows' i = ok (some { sock with tx := tx', wait_v6 := .None }))
    (hOther : ∀ j, j ≠ i → (uRowsSizeFr mem).row rows' j = (uRowsSizeFr mem).row s.rows j)
    (sub : ∀ e ∈ tagged', e ∈ tagged)
    (pendingOther : ∀ j, j ≠ i → pendingAtRow j tagged' = pendingAtRow j tagged)
    (ready : ∀ p ∈ pendingAtRow i tagged', p.resolution = .ready)
    (queue : ∃ es met pay, ColdWildcardManyTxQueue mem c q.udp.host.ports q.udp.host.bootstrap
      (coldWildcardAfterDrops (coldWildcardOneGone i) tracked) i tx' (pendingAtRow i tagged') es met pay)
    (se' : Option Nr) (sea' : Usize) (sent' : Nat) (errs' : List StackBoundary.SendRefusal)
    (errsEq : errs' = match se' with | none => [] | some f => [ipSendRefusalOf f])
    (bound : errs'.length ≤ sent') (atRow : se' = none ∨ sea' ≠ UNFIT)
    (phases : se' = s.send_error ∨
      ∀ t ∈ tracked, t.phase = .unchecked ∨ t.phase = .syncedHeld) :
    ColdWildcardManyBody mem c { s with rows := rows', send_error := se', send_error_at := sea' }
      (coldWildcardRunWith q tagged' sent' errs') ups n tagged'
      (coldWildcardAfterDrops (coldWildcardOneGone i) tracked) none := by
  let sock' : Socket U P := { sock with tx := tx', wait_v6 := .None }
  have hRows : ∀ j, (uRowsSizeFr mem).row rows' j =
      if j = i then ok (some sock') else (uRowsSizeFr mem).row s.rows j := fun j => by
    by_cases h : j = i
    · subst h; simpa using hAt
    · simpa [h] using hOther j h
  have hCases : ∀ {j sk}, (uRowsSizeFr mem).row rows' j = ok (some sk) →
      (j = i ∧ sk = sock') ∨ (j ≠ i ∧ (uRowsSizeFr mem).row s.rows j = ok (some sk)) := by
    intro j sk hR
    rw [hRows] at hR
    by_cases h : j = i
    · rw [ite_eq_left h] at hR; exact Or.inl ⟨h, (Option.some.inj (Library.ok_inj hR)).symm⟩
    · rw [ite_eq_right h] at hR; exact Or.inr ⟨h, hR⟩
  have hLive : ∀ {j}, (∃ sk, (uRowsSizeFr mem).row s.rows j = ok (some sk)) →
      ∃ sk, (uRowsSizeFr mem).row rows' j = ok (some sk) := by
    intro j old
    rw [hRows]; split
    · exact ⟨_, rfl⟩
    · exact old
  have atOther : ∀ {j}, j ≠ i → ∀ k,
      coldWildcardAt (coldWildcardAfterDrops (coldWildcardOneGone i) tracked) j k =
        coldWildcardAt tracked j k := fun h k => by
    rw [coldWildcardAt_afterDrops]; simp [coldWildcardOneGone, h]
  have memOther : ∀ {t : ColdWildcardTracked}, t.occ.slot ≠ i →
      t ∈ coldWildcardAfterDrops (coldWildcardOneGone i) tracked → t ∈ tracked := fun h ht => by
    simpa [coldWildcardOneGone, h] using mem_coldWildcardAfterDrops.mp ht
  have hCount' : (uRowsSizeFr mem).count rows' = ok n := hCount.trans b.count
  refine
    { b with
      config := { b.config with send_error := atRow }
      count := hCount'
      slots := (udpSlotCount_replace (uRowsSizeFr mem) b.count hCount' fun j _ => by
        rw [hRows]; split
        · rename_i h; subst h; exact ⟨fun _ => ⟨sock, hRow⟩, fun _ => ⟨_, rfl⟩⟩
        · exact Iff.rfl).trans b.slots
      ports := fun p => ?_
      apart := fun j k sj sk hj hk hRj hRk hPj hPk hNe => ?_
      report := errsEq
      sentBound := bound
      perm := flatMap_filterMap_perm_map fun e he => (b.tagPresent e (sub e he)).1
      boot := boot_replace b.boot rfl i sock sock' hRow hRows rfl rfl rfl rfl
      agrees := rfl
      queueMap := rfl
      ordered := coldWildcardAfterDrops_ordered b.ordered
      queuedPhase := fun t ht => ?_
      present := fun t ht => ?_
      heads := fun j sk hj hR hLen => ?_
      emptyRow := fun j hj hR => ?_
      fifo := fun j sk hj hR => ?_
      tailsReady := fun j p hp => ?_
      tagPresent := fun e he =>
        ⟨(b.tagPresent e (sub e he)).1, hLive (b.tagPresent e (sub e he)).2⟩
      emptyReady := fun j sk hj hR hLen => ?_ }
  · rw [b.ports p]
    constructor
    · rintro ⟨j, sj, hb, rfl⟩
      by_cases h : j = i
      · subst h
        obtain rfl := Option.some.inj (Library.ok_inj (hb.row.symm.trans hRow))
        exact ⟨j, sock', ⟨hb.lt, hAt, hb.bound⟩, rfl⟩
      · exact ⟨j, sj, { hb with row := (hOther j h).trans hb.row }, rfl⟩
    · rintro ⟨j, sj, hb, rfl⟩
      rcases hCases hb.row with ⟨rfl, rfl⟩ | ⟨_, old⟩
      · exact ⟨j, sock, ⟨hb.lt, hRow, hb.bound⟩, rfl⟩
      · exact ⟨j, sj, { hb with row := old }, rfl⟩
  · rcases hCases hRj with ⟨rfl, rfl⟩ | ⟨_, oldJ⟩ <;> rcases hCases hRk with ⟨hK, rfl⟩ | ⟨_, oldK⟩
    · exact (hNe hK.symm).elim
    · exact b.apart j k sock sk hj hk hRow oldK hPj hPk hNe
    · subst hK; exact b.apart j k sj sock hj hk oldJ hRow hPj hPk hNe
    · exact b.apart j k sj sk hj hk oldJ oldK hPj hPk hNe
  · have hOld := mem_coldWildcardAfterDrops.mp ht
    have old := b.queuedPhase _ hOld
    unfold ColdWildcardTracked.QueuedPhase at old ⊢
    rcases phases with hErr | hPh
    · rw [hErr]
      cases hP : t.phase with
      | prepared _ => rw [hP] at old; exact ⟨Nat.eq_zero_of_add_eq_zero_right old.1, old.2⟩
      | _ => rw [hP] at old; exact old
    · rcases hPh _ hOld with h | h <;> (dsimp only at h old; rw [h] at old ⊢; exact old)
  · obtain ⟨lt, live⟩ := b.present _ (mem_coldWildcardAfterDrops.mp ht)
    exact ⟨lt, hLive live⟩
  · rcases hCases hR with ⟨rfl, rfl⟩ | ⟨h, old⟩
    · split
      · rfl
      · rename_i hTop
        obtain ⟨es, met, pay, tx⟩ := queue
        cases es with
        | nil => exact (hLen (UScalar.eq_of_val_eq tx.view.len)).elim
        | cons m rest =>
          have ordinary := tx.ordinary
          rw [coldWildcardOrdinaryFrom_cons, ite_eq_right hTop] at ordinary
          cases hP : pendingAtRow j tagged' with
          | nil => rw [hP] at ordinary; cases ordinary
          | cons p ps =>
            refine ⟨p, rfl, ?_⟩
            rw [ready p (by rw [hP]; exact List.mem_cons_self)]
            exact .ready
    · rw [atOther h, pendingOther j h]; exact b.heads j sk hj old hLen
  · rw [hRows] at hR
    by_cases h : j = i
    · rw [ite_eq_left h] at hR; cases Library.ok_inj hR
    · rw [ite_eq_right h] at hR
      rw [pendingOther j h]; exact b.emptyRow j hj hR
  · rcases hCases hR with ⟨rfl, rfl⟩ | ⟨h, old⟩
    · have prior := b.fifo j sock hj hRow
      exact ⟨prior.handle, RxQueue.socket prior.rx rfl rfl rfl rfl, queue⟩
    · obtain ⟨handle, rx, es, met, pay, tx⟩ := b.fifo j sk hj old
      refine ⟨handle, rx, es, met, pay, tx.view, tx.cap,
        fun t ht hSlot => tx.wildcards t (memOther (hSlot ▸ h) ht) hSlot, ?_⟩
      rw [coldWildcardOrdinaryFrom_congr fun k _ _ => atOther h k, pendingOther j h]
      exact tx.ordinary
  · by_cases h : j = i
    · subst h; exact ready p (List.mem_of_mem_drop hp)
    · rw [atOther h, pendingOther j h] at hp; exact b.tailsReady j p hp
  · rcases hCases hR with ⟨rfl, rfl⟩ | ⟨_, old⟩
    · rfl
    · exact b.emptyReady j sk hj old hLen

end ColdWildcardManySizeFrame

#print axioms ColdWildcardManyBody.with_ups
#print axioms ColdWildcardManyBody.with_sizes
#print axioms ColdWildcardManyBody.with_sources
#print axioms ColdWildcardManyBody.with_report_taken
#print axioms ColdWildcardManyBody.pop_row

end StackGlue.Poll
