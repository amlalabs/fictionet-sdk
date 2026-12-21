import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressGuardedPullAllNative

/-! # The native loops of `UdpSockets.pull_all`, for any local step

`pull_all` is one of two things:
- `UdpPullAllFast`: one row, nothing owed, nothing deferred, and the first entry
  may go as it stands. Native code returns and writes nothing;
- the loop of `pull_single` or of `pull_heads`. With one row it stops at the first
  pull that reports nothing. With more rows such a pull is followed by another one
  while it moved `turn`, as a silent deferral does. It stops at a pull that reports
  nothing and leaves `turn` where it was.

`UdpPullDrain` lists the pulls of a loop in order. What one pull does to a history
is a parameter, and `udp_pull_all_drain` takes its law as a premise. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- One row whose first entry may go, with no report owed and no row deferred. -/
structure UdpPullAllFast (mem : memory.Memory UM U P Rows Addr) (u : UdpState) : Prop where
  one : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count u.rows = ok 1#usize
  free : u.send_error = none
  clear : u.deferred_at = core.num.U64.MAX
  head : ∃ sock m, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows 0#usize = ok (some sock) ∧
    Queue.front mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx =
        ok (some m) ∧
    Udp.queued_is_sendable mem u m = ok true

/-- The pulls of one loop at `now`, with the state and the history after each.
`Did h u p left h' u'` is what one pull that answered `p` did, and `left` what left
its row. The last pull is not in the list. It reported nothing. -/
inductive UdpPullDrain {H L : Type} (mem : memory.Memory UM U P Rows Addr) (now : U64) (single : Bool)
    (Did : H → UdpState → layer.Pulled Ab → List L → H → UdpState → Prop) :
    H → UdpState → List (layer.Pulled Ab × UdpState) → List L → H → UdpState → Prop
  | last {h h' : H} {u out : UdpState} {left : List L} (read : (udpLayerTakes mem).pull u now = ok (.Nothing, out))
      (stop : single = true ∨ out.turn = u.turn) (did : Did h u .Nothing left h' out) :
      UdpPullDrain mem now single Did h u [] left h' out
  | step {h middle h' : H} {u mid out : UdpState} {p : layer.Pulled Ab} {left lefts : List L}
      {reads : List (layer.Pulled Ab × UdpState)} (read : (udpLayerTakes mem).pull u now = ok (p, mid))
      (more : p ≠ .Nothing ∨ (single = false ∧ mid.turn ≠ u.turn)) (did : Did h u p left middle mid)
      (rest : UdpPullDrain mem now single Did middle mid reads lefts h' out) :
      UdpPullDrain mem now single Did h u ((p, mid) :: reads) (left ++ lefts) h' out

/-- The native pulls with the law of one pull. -/
theorem UdpPullAllReads.drain {H L : Type} {mem : memory.Memory UM U P Rows Addr} {now : U64} {single : Bool}
    {Did : H → UdpState → layer.Pulled Ab → List L → H → UdpState → Prop} {At : H → UdpState → Prop}
    (local_ : ∀ {h : H} {u u' : UdpState} {p : layer.Pulled Ab}, At h u →
      (udpLayerTakes mem).pull u now = ok (p, u') → ∃ left h', Did h u p left h' u' ∧ At h' u')
    {u out : UdpState} {reads : List (layer.Pulled Ab × UdpState)} {h : H} (at_ : At h u)
    (native : UdpPullAllReads mem now single u reads out) :
    ∃ lefts h', UdpPullDrain mem now single Did h u reads lefts h' out ∧ At h' out := by
  induction native generalizing h with
  | last read stop =>
    obtain ⟨left, h', did, after⟩ := local_ at_ read
    exact ⟨_, h', .last read stop did, after⟩
  | step read more _ ih =>
    obtain ⟨left, middle, did, after⟩ := local_ at_ read
    obtain ⟨lefts, h', drain, last⟩ := ih after
    exact ⟨_, h', .step read more did drain, last⟩

/-- Every `pull_all` that returns, with the law of one pull as a premise. -/
theorem udp_pull_all_drain {H L : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Did : H → UdpState → layer.Pulled Ab → List L → H → UdpState → Prop} {At : H → UdpState → Prop} {now : U64}
    (local_ : ∀ {h : H} {u u' : UdpState} {p : layer.Pulled Ab}, At h u →
      (udpLayerTakes udp.fictionet_layer_udpmemoryMemoryInst).pull u now = ok (p, u') →
      ∃ left h', Did h u p left h' u' ∧ At h' u')
    {s out : UdpSocks} {h : H} (at_ : At h s.udp) (run : sockets.udp.UdpSockets.pull_all udp s now = ok out) :
    (UdpPullAllFast udp.fictionet_layer_udpmemoryMemoryInst s.udp ∧ out = s) ∨
    (¬ UdpPullAllFast udp.fictionet_layer_udpmemoryMemoryInst s.udp ∧
      ∃ (rows : Usize) (reads : List (layer.Pulled Ab × UdpState)) (lefts : List L) (h' : H),
        UdpSetAfter udp s out out.udp (udpPullReports (reads.map Prod.fst)) ∧
        udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count s.udp.rows =
          ok rows ∧
        UdpPullDrain udp.fictionet_layer_udpmemoryMemoryInst now (decide (rows = 1#usize)) Did h s.udp reads lefts
          h' out.udp ∧ At h' out.udp) := by
  by_cases fast : UdpPullAllFast udp.fictionet_layer_udpmemoryMemoryInst s.udp
  · refine .inl ⟨fast, ?_⟩
    obtain ⟨one, free, clear, sock, m, row, head, sendable⟩ := fast
    unfold sockets.udp.UdpSockets.pull_all at run
    obtain ⟨rows, count, run⟩ := Library.bind_ok_inv run
    obtain rfl : rows = 1#usize := Library.ok_inj (count.symm.trans one)
    unfold sockets.udp.UdpSockets.pull_single at run
    simp only [↓reduceIte, free, core.option.Option.is_none, Option.isNone_none, clear, row, head, sendable,
      Std.bind_ok] at run
    exact (Library.ok_inj run).symm
  · obtain ⟨rows, reads, count, native, frame⟩ := udp_pull_all_reads udp run
    obtain ⟨lefts, h', drain, last⟩ := UdpPullAllReads.drain local_ at_ native
    exact .inr ⟨fast, rows, reads, lefts, h', frame, count, drain, last⟩

/-- What each pull did, added up over the loop. -/
theorem UdpPullDrain.total {H L : Type} {mem : memory.Memory UM U P Rows Addr} {now : U64} {single : Bool}
    {Did : H → UdpState → layer.Pulled Ab → List L → H → UdpState → Prop}
    {Total : H → UdpState → List (layer.Pulled Ab) → List L → H → UdpState → Prop}
    (one : ∀ {h u p left h' u'}, Did h u p left h' u' → Total h u [p] left h' u')
    (join : ∀ {h u first left h₁ u₁ later lefts h' u'}, Total h u first left h₁ u₁ → Total h₁ u₁ later lefts h' u' →
      Total h u (first ++ later) (left ++ lefts) h' u')
    {h h' : H} {u out : UdpState} {reads : List (layer.Pulled Ab × UdpState)} {lefts : List L}
    (drain : UdpPullDrain mem now single Did h u reads lefts h' out) :
    Total h u (reads.map Prod.fst ++ [.Nothing]) lefts h' out := by
  induction drain with
  | last _ _ did => exact one did
  | @step _ _ _ _ _ _ p _ _ _ _ _ did _ ih => exact join (first := [p]) (one did) ih

#print axioms udp_pull_all_drain
#print axioms UdpPullDrain.total

end StackGlue.Poll
