import StackProofs.Top.Glue.PollNetTraceBootstrapPermission
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryState
import StackProofs.Top.Glue.PollPublicPollJoinUdpEmit

/-! # The native table under a reached history holds exactly its datagrams from 0.0.0.0 -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private theorem at_or_ordinary {entries : List PublicSourceEntry} {i : Usize} {es : List Meta} {k : Nat} {m : Meta}
    (at_ : es[k]? = some m) : publicSourceAt entries i k = true ∨ m ∈ publicOrdinaryFrom entries i 0 es := by
  cases top : publicSourceAt entries i k with
  | true => exact .inl rfl
  | false =>
    exact .inr (List.mem_map.mpr ⟨(m, k), List.mem_filter.mpr ⟨List.mem_zipIdx_iff_getElem?.mpr at_, by simp [top]⟩, rfl⟩)

/-- What an entry of the history says of the ends of its native one. -/
private theorem match_ends {e : PublicSourceEntry} {pay : List U8} {m : Meta} (is_ : e.Match pay m) :
    same_family m.local m.remote = ok true ∧ m.remote = e.occ.remote ∧
      ∃ port check tos hop df, m.entry = .Outbound port check tos hop df := by
  have wildcard : ∀ {occ : ColdWildcardOccurrence} {check : SourceCheck}, ColdWildcardEntryMatch occ check pay m →
      same_family m.local m.remote = ok true ∧ m.remote = occ.remote ∧
        ∃ port check tos hop df, m.entry = .Outbound port check tos hop df := by
    intro occ check is_
    refine ⟨?_, is_.remoteEq, _, _, _, _, _, is_.entryEq⟩
    have ok_ := occ.remoteOk
    rw [is_.localEq, is_.remoteEq]
    cases family : occ.family <;> rw [family] at ok_ <;> obtain ⟨_, remote, _⟩ := ok_ <;> rw [remote] <;> rfl
  have named : ∀ {occ : ExplicitUdpOccurrence} {check : SourceCheck}, ExplicitUdpEntry occ check pay m →
      same_family m.local m.remote = ok true ∧ m.remote = occ.remote ∧
        ∃ port check tos hop df, m.entry = .Outbound port check tos hop df := fun {occ _} is_ =>
    ⟨by rw [is_.localEq, is_.remoteEq]; exact occ.sameFamily, is_.remoteEq, _, _, _, _, _, is_.entryEq⟩
  cases e with
  | wildcard t => obtain ⟨_, _, is_⟩ := is_; exact wildcard is_
  | named t => exact named is_
  | bootstrap t =>
    have is_ : BootstrapUdpEntry t.occ t.check pay m := is_
    exact ⟨by rw [is_.localEq, is_.remoteEq]; rfl, is_.remoteEq, _, _, _, _, _, is_.entryEq⟩
  | late occ pos =>
    cases occ with
    | wildcard occ => exact wildcard is_
    | named occ => exact named is_
    | bootstrap _ => exact is_.elim

theorem PublicSourceState.bootstrap_table {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr}
    (storage : UdpStorageLaws mem) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u : Udp UM U P Rows Addr}
    {l : List RetainedUdpEvent} {h : List PublicUdpHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged entries lookups refusal) :
    BootstrapUdpTable mem n u (publicBootstraps entries) ∧ UdpTxPlain mem u := by
  have b := st.body
  have inside : ∀ {i : Usize} {row}, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows i = ok (some row) →
      i.val < n.val := by
    intro i row read
    by_contra past
    cases Library.ok_inj (read.symm.trans (storage.rows.2.2.1 _ _ i b.count (Nat.le_of_not_lt past)))
  have queue : ∀ {i : Usize} {row es met pay},
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows i = ok (some row) → UdpTxView mem row.tx es met pay →
      PublicSourceTxQueue mem (cfgWithLive c₀ q.live) q.res.udp.host.ports q.res.udp.host.bootstrap entries i row.tx
        (pendingAtRow i tagged) es met pay := by
    intro i row es met pay read view
    obtain ⟨es', met', pay', tx⟩ := (b.fifo i row (inside read) read).tx
    obtain ⟨rfl, rfl, rfl⟩ := view_det view tx.view
    exact tx
  -- Each queued entry is one of the history's, with its place, or an ordinary packet.
  have each : ∀ {i : Usize} {row es met pay k m},
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows i = ok (some row) → UdpTxView mem row.tx es met pay →
      es[k]? = some m → (∃ e ∈ entries, e.slot = i ∧ e.pos = k ∧ e.Match pay.val m) ∨
        m ∈ publicOrdinaryFrom entries i 0 es := by
    intro i row es met pay k m read view at_
    refine (at_or_ordinary at_).imp_left fun top => ?_
    obtain ⟨e, here, slot, pos⟩ := publicSourceAt_iff.mp top
    obtain ⟨m', at', is_⟩ := (queue read view).tracked e here slot
    rw [pos, at_] at at'
    obtain rfl := Option.some.inj at'
    exact ⟨e, here, slot, pos, is_⟩
  have sent : ∀ {i : Usize} {row es met pay m},
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows i = ok (some row) → UdpTxView mem row.tx es met pay →
      m ∈ publicOrdinaryFrom entries i 0 es → ∃ packet, RetainedSendOf (cfgWithLive c₀ q.live)
        q.res.udp.host.ports q.res.udp.host.bootstrap pay.val m packet := by
    intro i row es met pay m read view here
    obtain ⟨k, at_⟩ := List.mem_iff_getElem?.mp here
    obtain ⟨size, pairs⟩ := List.forall₂_iff_get.mp (queue read view).ordinary
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp at_
    exact ⟨_, pairs k lt (by omega)⟩
  have allowed : (cfgWithLive c₀ q.live).boot = .Acquiring → BootstrapMode.acquiring mem u.bootstrap = ok true := by
    intro on
    have is_ := bootstrap_acquiring_spec mem _ u.bootstrap b.bootstrapMode
    rw [on] at is_
    have same_ : mem = { mem with BOOTSTRAP := ok .Acquiring } := by
      have := b.boot.mode; rw [on] at this; rw [← this]
    rw [same_]; exact is_
  have plain : ∀ {c : Cfg} {a : addresses.Address} {sc : SourceCheck}, UdpRowCheckTrue c a sc →
      sc = .Unchecked ∨ sc = .Held := fun h => h.imp id And.left
  refine ⟨{ count := b.count, views := ?_, checks := ?_, families := ?_, holder := ?_, alone := ?_, mode := ?_,
            present := ?_, tracked := ?_, complete := ?_, ordered := ?_ }, ⟨?_, ?_, ?_⟩⟩
  · intro i row read
    obtain ⟨es, met, pay, tx⟩ := (b.fifo i row (inside read) read).tx
    exact ⟨es, met, pay, tx.view⟩
  · intro i row read
    have checks := (st.checks i row read).2
    split at checks
    · exact ⟨plain checks.1, plain checks.2⟩
    · exact ⟨plain checks.1, .inl checks.2⟩
    · exact ⟨.inl checks.1, plain checks.2⟩
  · intro i row es met pay read view m here
    obtain ⟨k, at_⟩ := List.mem_iff_getElem?.mp here
    rcases each read view at_ with ⟨e, _, _, _, is_⟩ | ordinary
    · exact (match_ends is_).1
    · obtain ⟨_, is_⟩ := sent read view ordinary
      exact is_.sameFamily
  · intro i row read holds
    obtain ⟨port, address, remote⟩ := b.boot.acquiring i row (inside read) read holds
    exact ⟨port, address, remote⟩
  · intro i j row other read holds readOther ne same_
    obtain ⟨port, address, remote⟩ := b.boot.acquiring i row (inside read) read holds
    refine b.apart i j row other (inside read) (inside readOther) read readOther port (by rw [same_]; exact port)
      (fun h => ne h.symm) ⟨congrArg UScalar.val same_.symm, .inl ?_, .inl ?_, .inl ?_⟩
    · unfold portOfSock; rw [address]; rfl
    · unfold portOfSock; rw [remote]; rfl
    · unfold portOfSock Udp.Host.ReceivePort.family; rw [address, remote]; rfl
  · rintro (some_ | ⟨i, row, read, holds⟩)
    · obtain ⟨t, here⟩ := List.exists_mem_of_ne_nil _ some_
      exact allowed (b.queuedPhase _ (mem_publicBootstraps.mp here))
    · exact allowed ((st.checks i row read).1 holds)
  · exact fun t here => (b.present _ (mem_publicBootstraps.mp here)).2
  · exact fun t here row es met pay read view => (queue read view).tracked _ (mem_publicBootstraps.mp here) rfl
  · intro i row es met pay k m read view at_ is_
    rcases each read view at_ with ⟨e, here, slot, pos, match_⟩ | ordinary
    · cases e with
      | bootstrap t => exact ⟨t, mem_publicBootstraps.mpr here, slot, pos⟩
      | _ => exact (PublicSourceEntry.Match.not_bootstrap (b.queuedPhase _ here) match_ (fun _ no => nomatch no) is_).elim
    · exact ((queue read view).plain m ordinary is_).elim
  · refine List.pairwise_filterMap.mpr (b.ordered.imp fun {x y} rank a isA c isC => ?_)
    cases x <;> cases isA
    cases y <;> cases isC
    exact rank
  · intro i row es met pay read view m here
    obtain ⟨k, at_⟩ := List.mem_iff_getElem?.mp here
    rcases each read view at_ with ⟨e, _, _, _, is_⟩ | ordinary
    · exact (match_ends is_).2.2
    · obtain ⟨_, is_⟩ := sent read view ordinary
      obtain ⟨_, entry, _⟩ := is_.outbound
      exact ⟨_, _, _, _, _, entry⟩
  · intro i row es met pay read view waits
    cases es with
    | nil => exact (waits (b.emptyReady i row (inside read) read (UScalar.eq_of_val_eq (by simpa using view.len)))).elim
    | cons m rest =>
    have nonempty : row.tx.len ≠ 0#usize := fun no => by have := view.len; rw [no] at this; simp at this
    have first := b.heads i row (inside read) read nonempty
    refine ⟨m, ?_⟩
    cases top : publicSourceAt entries i 0 with
    | true =>
      rw [top, ite_eq_left rfl] at first
      obtain ⟨e, here, slot, pos, v6⟩ := b.lookupHead i fun no => waits (by rw [first, no]; rfl)
      obtain ⟨m', at_, is_⟩ := (queue read view).tracked e here slot
      rw [pos] at at_
      obtain rfl := Option.some.inj at_
      obtain ⟨o, remote⟩ : ∃ o, e.occ.remote = .V6 o := by
        revert v6
        cases e.occ with
        | wildcard occ =>
          intro v6
          have ok_ := occ.remoteOk
          rw [show occ.family = .v6 from v6] at ok_
          obtain ⟨o, remote, _⟩ := ok_
          exact ⟨o, remote⟩
        | named occ => exact id
        | bootstrap occ => exact fun v6 => v6.elim
      exact ⟨o, rfl, (match_ends is_).2.1.trans remote⟩
    | false =>
      rw [top, ite_eq_right Bool.false_ne_true] at first
      obtain ⟨packet, head, status⟩ := first
      have mine : publicOrdinaryFrom entries i 0 (m :: rest) = m :: publicOrdinaryFrom entries i 1 rest := by
        rw [show m :: rest = [m] ++ rest from rfl, publicOrdinaryFrom_append, publicOrdinaryFrom_one, top]; rfl
      have pairs := (queue read view).ordinary
      rw [mine] at pairs
      cases packets : pendingAtRow i tagged with
      | nil => rw [packets] at head; cases head
      | cons packet' later =>
      rw [packets] at pairs head
      obtain rfl := Option.some.inj head
      obtain ⟨is_, _⟩ := List.forall₂_cons.mp pairs
      cases remote : m.remote with
      | V6 o => exact ⟨o, rfl, rfl⟩
      | V4 a =>
        have isV4 : packet'.request.destination.isV4 = true := by rw [← is_.destination, remote]; rfl
        have pending : packet' ∈ q.res.pending := by
          rw [← b.queueMap]
          have here : packet' ∈ pendingAtRow i tagged := by rw [packets]; exact List.mem_cons_self
          unfold pendingAtRow at here
          obtain ⟨entry, inside_, is_⟩ := List.mem_filterMap.mp here
          split at is_
          · exact List.mem_map.mpr ⟨entry, inside_, Option.some.inj is_⟩
          · cases is_
        rw [ipv4SendsReady_of_retained_run st.run packet' pending isV4] at status
        generalize row.wait_v6 = w at status waits
        cases status; exact (waits rfl).elim
  · rw [b.boot.mode, b.bootstrapMode]

#print axioms PublicSourceState.bootstrap_table

end StackGlue.Poll
