import StackProofs.Top.Glue.PollNetTraceBootstrapPermission
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressFront
import UdpLayer.Top.RowsOk

/-! # The native table under a reached history holds exactly its datagrams from 0.0.0.0 -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr}

/-- What an entry of the history says of its native one: the family of both ends is one, and it was queued to send. -/
private theorem match_ends {e : PublicSourceEntry} {pay : List U8} {m : Meta} (is_ : e.Match pay m) :
    same_family m.local m.remote = ok true ∧
      ∃ port check tos hop df opts, m.entry = .Outbound port check tos hop df opts := by
  cases e with
  | wildcard t =>
    have is_ : ColdWildcardEntryMatch t.occ t.check pay m := is_.entry
    refine ⟨?_, _, _, _, _, _, _, is_.entryEq⟩
    have ok_ := t.occ.remoteOk
    rw [is_.localEq, is_.remoteEq]
    cases family : t.occ.family <;> rw [family] at ok_ <;> obtain ⟨_, remote, _⟩ := ok_ <;> rw [remote] <;> rfl
  | named t =>
    have is_ : ExplicitUdpEntry t.occ t.check pay m := is_.entry
    exact ⟨by rw [is_.localEq, is_.remoteEq]; exact t.occ.sameFamily, _, _, _, _, _, _, is_.entryEq⟩
  | bootstrap t =>
    have is_ : BootstrapUdpEntry t.occ t.check pay m := is_.entry
    exact ⟨by rw [is_.localEq, is_.remoteEq]; rfl, _, _, _, _, _, _, is_.entryEq⟩

section Table

variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u : Udp UM U P Rows Addr}
variable {l : List RetainedUdpEvent} {h : List PublicUdpHistoryItem} {q : RunWithConfig}
variable {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
variable {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}

/-- Each queued native entry is one of the history's, with its place, or an ordinary packet. -/
private theorem PublicSourceState.stands (st : PublicSourceState mem c₀ facts₀ n u l h q tagged entries refusal)
    {i : Usize} {row : Socket U P} {es : List Meta} {met : Slice Meta} {pay : Slice U8} {k : Nat} {m : Meta}
    (inside : i.val < n.val) (at_ : UdpQueuedAt mem u i k row es met pay m) :
    (∃ e ∈ entries, e.slot = i ∧ e.pos = k ∧ e.Match pay.val m) ∨
      m ∈ publicOrdinaryFrom entries i 0 es ∧ ∃ packet, RetainedSendOf (cfgWithLive c₀ q.live) q.res.udp.host.ports
        q.res.udp.host.bootstrap pay.val m packet := by
  cases top : publicSourceAt entries i k with
  | true =>
    obtain ⟨e, here, rfl, rfl⟩ := publicSourceAt_iff.mp top
    exact .inl ⟨e, here, rfl, rfl, (st.body.front here at_).1⟩
  | false =>
    obtain ⟨_, packet, _, _, _, is_, _⟩ := st.body.ordinary_front inside at_ top
    exact .inr ⟨List.mem_map.mpr ⟨(m, k), List.mem_filter.mpr ⟨List.mem_zipIdx_iff_getElem?.mpr at_.get, by simp [top]⟩,
      rfl⟩, packet, is_⟩

/-- Every queued datagram was queued to send. -/
theorem PublicSourceState.outbound (storage : UdpStorageLaws mem)
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged entries refusal) {i : Usize} {row : Socket U P}
    {es : List Meta} {met : Slice Meta} {pay : Slice U8} {k : Nat} {m : Meta}
    (at_ : UdpQueuedAt mem u i k row es met pay m) :
    ∃ port check tos hop df opts, m.entry = .Outbound port check tos hop df opts := by
  rcases st.stands ((udpRowsOkOfLawful storage.rows).inside st.body.count at_.read) at_ with
    ⟨e, _, _, _, is_⟩ | ⟨_, _, is_⟩
  · exact (match_ends is_).2
  · obtain ⟨_, entry, _⟩ := is_.outbound
    exact ⟨_, _, _, _, _, _, entry⟩

theorem PublicSourceState.bootstrap_table (storage : UdpStorageLaws mem)
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged entries refusal) :
    BootstrapUdpTable mem n u (publicBootstraps entries) := by
  have b := st.body
  have inside : ∀ {i : Usize} {row}, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows i = ok (some row) →
      i.val < n.val := fun read => (udpRowsOkOfLawful storage.rows).inside b.count read
  have queue : ∀ {i : Usize} {row es met pay},
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows i = ok (some row) → UdpTxView mem row.tx es met pay →
      PublicSourceTxQueue mem (cfgWithLive c₀ q.live) q.res.udp.host.ports q.res.udp.host.bootstrap entries i row.tx
        (pendingAtRow i tagged) es met pay := by
    intro i row es met pay read view
    obtain ⟨es', met', pay', tx⟩ := (b.fifo i row (inside read) read).tx
    obtain ⟨rfl, rfl, rfl⟩ := view_det view tx.view
    exact tx
  have allowed : (cfgWithLive c₀ q.live).boot = .Acquiring → BootstrapMode.acquiring mem u.bootstrap = ok true := by
    intro on
    have is_ := bootstrap_acquiring_spec mem _ u.bootstrap b.bootstrapMode
    rw [on] at is_
    have same_ : mem = { mem with BOOTSTRAP := ok .Acquiring } := by
      have := b.boot.mode; rw [on] at this; rw [← this]
    rw [same_]; exact is_
  have plain : ∀ {c : Cfg} {a : addresses.Address} {sc : SourceCheck}, UdpRowCheckTrue c a sc →
      sc = .Unchecked ∨ sc = .Held := fun h => h.imp id And.left
  refine { count := b.count, views := ?_, checks := ?_, families := ?_, holder := ?_, alone := ?_, mode := ?_,
           present := ?_, tracked := ?_, complete := ?_, ordered := ?_ }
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
    rcases st.stands (inside read) ⟨read, view, at_⟩ with ⟨e, _, _, _, is_⟩ | ⟨_, _, is_⟩
    · exact (match_ends is_).1
    · exact is_.sameFamily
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
  · intro t here row es met pay read view
    obtain ⟨m, at_, is_⟩ := (queue read view).tracked _ (mem_publicBootstraps.mp here) rfl
    exact ⟨m, at_, is_.entry⟩
  · intro i row es met pay k m read view at_ is_
    rcases st.stands (inside read) ⟨read, view, at_⟩ with ⟨e, here, slot, pos, match_⟩ | ⟨ordinary, _⟩
    · cases e with
      | bootstrap t => exact ⟨t, mem_publicBootstraps.mpr here, slot, pos⟩
      | _ => exact (PublicSourceEntry.Match.not_bootstrap (b.queuedPhase _ here) match_ (fun _ no => nomatch no) is_).elim
    · exact ((queue read view).plain m ordinary is_).elim
  · refine List.pairwise_filterMap.mpr (b.ordered.imp fun {x y} rank a isA c isC => ?_)
    cases x <;> cases isA
    cases y <;> cases isC
    exact rank

end Table

#print axioms PublicSourceState.bootstrap_table

end StackGlue.Poll
