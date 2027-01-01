import NetProofs.Acceptance.OpenCalls
import NetProofs.Acceptance.QueuedNetwork
import NetProofs.Lemmas.Calls.Live
import StackProofs.Top.Glue.PollPublicUdpSplitSendTable

/-! # Wrong binds do not meet the statement

* `ownBind` gives a socket that has other options than those asked for, where there is one.
* `misdirects`: a `bind_udp` that refuses port 0 also sends the datagram that waits in another socket to another port. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls NetAccept.Queued

set_option autoImplicit false

namespace NetAccept

/-- A UDP socket of a network that reads back other options than `asked`. -/
def UdpReadsOther {p : PublicProfile} (asked : UdpOptions) (found : BoundSocket × NetOf p) : Prop :=
  ∃ read, sockets.udp_calls.UdpSockets.options p.udp found.2.sockets.udp found.1.h = ok (.Ok read) ∧ read ≠ asked

open Classical in
noncomputable def ownBind : OpenCalls :=
  { nativeOpens with
    bindUdp := fun p _ into n at_ buffers options =>
      if other : ∃ found : BoundSocket × NetOf p, UdpReadsOther options found then
        ok (.Ok other.choose.1, other.choose.2)
      else nativeOpens.bindUdp p into n at_ buffers options }

theorem ownBind_refuted : ¬ OpensMeet ownBind := by
  intro meets
  obtain ⟨_, _, start, ⟨e⟩⟩ := some_exchange
  obtain ⟨_, _, named, _⟩ := a_row_may_go start e
  obtain ⟨entry, place⟩ := udpSplitEntryAt_of_row_of (entries := e.queued.entries.slice) rfl named
  obtain ⟨entries, as_ref, here⟩ := place.read
  let asked : UdpOptions := ⟨entry.hop_limit.elim (some 1#u8) fun _ => none, entry.df_mode, .NONE⟩
  have other : ∃ found : BoundSocket × NetOf Lo, UdpReadsOther asked found := by
    refine ⟨({ h := e.handleA }, queuedNet e), ⟨entry.hop_limit, entry.df_mode, entry.ip_options⟩, ?_, fun same => ?_⟩
    · show sockets.udp_calls.UdpSockets.options Lo.udp e.queued e.handleA = _
      simp only [sockets.udp_calls.UdpSockets.options, named, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, as_ref,
        core.slice.Slice.get, core.slice.index.Usize.get, slice_getElem?_eq_val, here]
    · have := congrArg sockets.udp.UdpOptions.hop_limit same
      cases hop : entry.hop_limit <;> simp [asked, hop] at this
  obtain ⟨_, _, _, _, _, reads, _⟩ := meets.binds (into := ⟨ok⟩) (at_ := { address := none, port := .Number 53#u16 })
    (buffers := ⟨4#usize, 1500#usize⟩) (options := asked) ⟨_, _, ⟨start⟩, ⟨e.setUp (one (sending e))⟩⟩ (.inl rfl) rfl (dite_eq_left other)
  obtain ⟨_, reads', differ⟩ := other.choose_spec
  cases Library.ok_inj (reads.symm.trans reads')
  exact differ rfl

/-- The first datagram that waits on row `i` goes to another port. -/
def misdirected (i : Usize) (p : PublicProfile) (ss : p.Sockets) : Result p.Sockets := do
  let mem := p.udp.fictionet_layer_udpmemoryMemoryInst
  let (row, back) ← mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut ss.udp.udp.rows i
  match row with
  | none => ok ss
  | some sock => do
    let (metas, left) ← mem.coreconvertAsMutSelf_MetaSliceMetaInst.as_mut sock.tx.«meta»
    let first ← Slice.index_usize metas sock.tx.start
    let metas ← Slice.update metas sock.tx.start { first with port := if first.port = 1#u16 then 2#u16 else 1#u16 }
    let rows := back (some { sock with tx := { sock.tx with «meta» := left metas } })
    ok { ss with udp := { ss.udp with udp := { ss.udp.udp with rows } } }

private theorem asSent_port (datagram : fictionet_layer_udp.Meta) : (asSent datagram).port = datagram.port := by
  unfold asSent
  split <;> rfl

def misdirects (i : Usize) : OpenCalls :=
  { nativeOpens with
    bindUdp := fun p _ into n at_ buffers options => do
      let named ← into.into at_
      match forStack named with
      | none => do
        let ss ← misdirected i p n.sockets
        ok (.Err .Unaddressable, withSockets n ss)
      | some _ => nativeOpens.bindUdp p into n at_ buffers options }

theorem misdirects_refuted : ∃ i, ¬ OpensMeet (misdirects i) := by
  obtain ⟨_, _, start, ⟨e⟩⟩ := some_exchange
  obtain ⟨i, sock, named, read, waits⟩ := a_row_may_go start e
  refine ⟨i, fun meets => ?_⟩
  have reached : Reached (queuedNet e) := ⟨_, _, ⟨start⟩, ⟨e.setUp (one (sending e))⟩⟩
  obtain ⟨⟨answer, _⟩, ran⟩ := meets.bindReturns (into := ⟨ok⟩) (at_ := { address := none, port := .Number 0#u16 })
    (buffers := ⟨4#usize, 1500#usize⟩) (options := ⟨none, .Want, .NONE⟩) (fun _ next => ⟨next, rfl⟩) reached (.inl rfl) rfl
  have tried := fun e (is : answer = .Err e) => meets.bindLeaves (e := e) reached (.inl rfl) (is ▸ ran)
  obtain ⟨_, is, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj is
  obtain ⟨_, sent, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
  replace tried := tried _ rfl
  have laws := Lo.storage.udpLayer
  obtain ⟨⟨row, back⟩, lent, sent⟩ := Library.bind_ok_inv sent
  obtain ⟨_, _, there, again⟩ := laws.rows.1 e.queued.udp.rows i
  cases Library.ok_inj (there.symm.trans read)
  cases Library.ok_inj (again.symm.trans lent)
  obtain ⟨⟨metas, left⟩, lentMetas, sent⟩ := Library.bind_ok_inv sent
  obtain ⟨_, _, was, again, writes⟩ := laws.metas sock.tx.«meta»
  cases Library.ok_inj (again.symm.trans lentMetas)
  obtain ⟨first, at_, sent⟩ := Library.bind_ok_inv sent
  obtain ⟨changed, wrote, sent⟩ := Library.bind_ok_inv sent
  cases Library.ok_inj sent
  -- The socket is one that `UdpRowTried` keeps.
  obtain ⟨entry, place⟩ := udpSplitEntryAt_of_row_of (entries := e.queued.entries.slice) rfl named
  obtain ⟨entries, as_ref, here⟩ := place.read
  obtain ⟨_, _, live, -⟩ := reached.live
  obtain ⟨-, new, now_, kept⟩ := tried.udpRows as_ref ((slice_getElem?_eq_val ..).trans here) read
    (.inl (place.named live.udp.carrier.table e.mintedA))
  obtain ⟨-, written⟩ := laws.rows.2.1 e.queued.udp.rows i _ _ lent
    { sock with tx := { sock.tx with «meta» := left changed } }
  cases Library.ok_inj (now_.symm.trans ((written i).trans (ite_eq_left rfl)))
  obtain ⟨is, reads, -, same⟩ := kept.waiting was
  -- The first datagram that waits stands at the start of the queue.
  have at_ : metas.val[sock.tx.start.val]? = some first := by
    unfold Slice.index_usize at at_
    split at at_
    · simp at at_
    · next found => exact found.trans (congrArg some (Library.ok_inj at_))
  have inside := (List.getElem?_eq_some_iff.mp at_).1
  obtain ⟨_, ran, rfl⟩ := Library.ok_of_spec (Slice.update_spec metas sock.tx.start
    { first with port := if first.port = 1#u16 then 2#u16 else 1#u16 } inside)
  cases Library.ok_inj (ran.symm.trans wrote)
  cases Library.ok_inj ((writes _ (by simp)).symm.trans reads)
  have same := same 0 (Nat.zero_lt_of_lt waits)
  have now_ {x} : (metas.set sock.tx.start x).val[sock.tx.start.val]? = some x := by simp [inside]
  simp only [Nat.add_zero, Nat.mod_eq_of_lt inside, at_] at same
  have ports := congrArg fictionet_layer_udp.Meta.port
    (Option.some.inj ((congrArg (Option.map asSent) now_).symm.trans same))
  rw [asSent_port, asSent_port] at ports
  dsimp only at ports
  split at ports <;> simp_all

end NetAccept
