import RfcFormTcpCalls.OldestTo
import TcpLayer.Effect.Tcp.TakeOwed
import TcpLayer.Effect.Tcp.WriteReset
import TcpLayer.Top.CallForm.OwedEncodes

/-! # The queue of a host whose rows are all closed

It holds resets alone. The chosen one is the oldest the log holds to its address, it leaves the
queue to the others in their order, and it is written as the log's octets. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTop

/-- The reset `o` answers the arrival `a` with the segment `seg` in `octets`, with the Diffserv field `diffserv`. -/
structure ClosedReply (o : Owed) (a : Arriving) (diffserv : Nat) (seg : Segment) (octets : Bytes) : Prop where
  segment : seg = owedSentSeg o
  encoded : octets = owedBytes o
  destination : a.destination = localAddrOf o.ends.network
  source : a.source = remoteAddrOf o.ends.network
  tos : o.tos.val = 4 * diffserv
  reset : o.syn_mss = 0#u16

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
    mem.coreconvertAsMutSelf_OwedSliceOwedInst}
  {cap : Nat} {s : Tcp M Bf Rn Rw Ow} {q : List QueuedReply}

theorem QueueMatch.ring (queued : QueueMatch lw cap s q) : OwedRing lw s :=
  ⟨queued.cap_eq ▸ queued.start_lt, queued.cap_eq ▸ queued.len_le⟩

/-- Each owed reply is the log's at the same place. -/
theorem QueueMatch.item (queued : QueueMatch lw cap s q) {k : Nat} (inside : k < s.owed_len.val)
    {o : Owed} (read : owedAt lw s k = some o) :
    ∃ a diffserv seg octets, q[k]? = some (.reply a diffserv seg octets) ∧
      ClosedReply o a diffserv seg octets := by
  have inside : k < q.length := queued.q_len ▸ inside
  rw [owedAt, ringAt, queued.cap_eq] at read
  obtain ⟨a, diffserv, seg, octets, same, segment, encoded, destination, source, tos⟩ := queued.entry k inside
  have reset := queued.syn_mss k inside o read
  obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp read
  exact ⟨a, diffserv, seg, octets, by rw [List.getElem?_eq_getElem inside, same],
    segment, encoded, destination, source, tos, reset⟩

/-- The chosen reply is the oldest the log holds to its address, from the same address with the same type of service. -/
theorem QueueMatch.chosen (queued : QueueMatch lw cap s q) {o : Owed}
    (chosen : ChosenReply lw s o) :
    ∃ a diffserv seg octets, ClosedReply o a diffserv seg octets ∧ takeOldestTo (a.destination, a.source, diffserv) q =
      some (.reply a diffserv seg octets, q.eraseIdx (TcpEffect.chosenOwed s).val) := by
  obtain ⟨a, diffserv, seg, octets, at_, same⟩ := queued.item chosen.below chosen.read
  refine ⟨a, diffserv, seg, octets, same, takeOldestTo_of_first at_ fun k lt _ otherAt => ?_⟩
  obtain ⟨other, read⟩ := queued.ring.some k
  obtain ⟨_, _, _, _, there, reply⟩ := queued.item (lt.trans chosen.below) read
  obtain rfl := Option.some.inj (otherAt.symm.trans there)
  refine fun way => chosen.alone k lt other read (Prod.ext ?_ (UScalar.eq_of_val_eq ?_))
  · exact TcpLayerTop.network_ext (reply.destination.symm.trans ((congrArg (·.1) way).trans same.destination))
      (reply.source.symm.trans ((congrArg (·.2.1) way).trans same.source))
  · exact reply.tos.trans ((congrArg (4 * ·.2.2) way).trans same.tos.symm)

/-- The queue without the chosen reply matches the log's without it. -/
theorem QueueMatch.taken (queued : QueueMatch lw cap s q)
    (below : (TcpEffect.chosenOwed s).val < s.owed_len.val) {owed : Ow} {start len : Usize}
    (taken : TcpEffect.OwedTaken lw s owed start len) :
    QueueMatch lw cap { s with owed := owed, owed_start := start, owed_len := len }
      (q.eraseIdx (TcpEffect.chosenOwed s).val) := by
  have fewer := taken.fewer
  have size : (lw.view owed).length = cap := taken.size.trans queued.cap_eq
  have length_ : (q.eraseIdx (TcpEffect.chosenOwed s).val).length = len.val := by
    rw [List.length_eraseIdx_of_lt (queued.q_len ▸ below), queued.q_len]
    omega
  have item (k : Nat) (inside : k < len.val) : ∃ o a diffserv seg octets,
      (lw.view owed).val[(start.val + k) % cap]? = some o ∧
      (q.eraseIdx (TcpEffect.chosenOwed s).val)[k]? = some (.reply a diffserv seg octets) ∧
      ClosedReply o a diffserv seg octets := by
    have read := taken.others k inside
    rw [ringAt, size] at read
    obtain ⟨o, here⟩ := queued.ring.some (if k < (TcpEffect.chosenOwed s).val then k else k + 1)
    obtain ⟨a, diffserv, seg, octets, at_, same⟩ := queued.item (by split <;> omega) here
    refine ⟨o, a, diffserv, seg, octets, read.trans here, ?_, same⟩
    rw [List.getElem?_eraseIdx]
    split at at_ <;> rename_i side <;> simpa only [side, ↓reduceIte] using at_
  exact
    { cap_eq := size
      cap_pos := queued.cap_pos
      cap_add := queued.cap_add
      start_lt := size ▸ taken.start_lt
      len_le := by have := queued.len_le; dsimp only; omega
      q_len := length_
      entry := fun k inside => by
        obtain ⟨o, a, diffserv, seg, octets, read, at_, same⟩ := item k (length_ ▸ inside)
        obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp read
        exact ⟨a, diffserv, seg, octets, (List.getElem?_eq_some_iff.mp at_).2,
          same.segment, same.encoded, same.destination, same.source, same.tos⟩
      syn_mss := fun k inside o read => by
        obtain ⟨_, _, _, _, _, here, _, same⟩ := item k (length_ ▸ inside)
        obtain rfl := Option.some.inj (here.symm.trans read)
        exact same.reset }

/-- A reset is written in the log's octets. -/
theorem write_reset_closed {left : Tcp M Bf Rn Rw Ow} {o : Owed} (reset : o.syn_mss = 0#u16)
    (take : Tcp.take_owed mem s = ok (o, left)) {out : Slice U8}
    (room : out.length = (owedLen o).val) :
    ∃ out', Tcp.write_reset mem s out = ok (left, out') ∧ out'.length = (owedLen o).val ∧
      octsN out'.val = owedBytes o := by
  obtain ⟨out', write, size, octets, -⟩ := owed_write_spec o out room
  refine ⟨out', ?_, size, octets⟩
  rw [TcpEffect.Tcp.write_reset_eq, take, bind_ok]
  cases stamped : o.ts_present <;>
    simp only [stamped, reset, bne_self_eq_false, TcpEffect.owed_wire_len_reset_eq reset,
      Bool.false_eq_true, ↓reduceIte, fixed_len_add_12, owedLen,
      fictionet_proto_tcp.segment.Summary.absent_eq, lift, bind_ok, uncurry]
      at write ⊢ <;>
    (rw [write]; simp only [bind_ok, uncurry_apply_pair, ite_self])

end TcpLayerTop
