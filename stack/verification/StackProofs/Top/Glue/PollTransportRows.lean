import StackProofs.Top.Glue.PollTurnTrace
import StackProofs.Top.Glue.PollTcpPrepareRows
import StackProofs.Top.Glue.PollTcpRetryRows
import StackProofs.Top.Driven.IfaceChain
import LayerJoin.ChainIdle

/-! The TCP and UDP pair carries two actual TCP tables through its
transport calls when their visible rows agree. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackDriven.Prepare (transportsTakes transportsLearns networkTakes networkTold ifacePrepare ifaceEmit)

set_option autoImplicit false

open Machines.Storage (RowsAgree)

namespace StackGlue.Poll

variable {R MB : Usize} {T U B G C O M P D A : Type}
variable {tcp : fictionet_layer_tcp.memory.Memory T B G C O}
variable {udp : fictionet_layer_udp.memory.Memory U M P D A}

local notation "Pair" => TransportPair T U B G C O M P D A
local notation "rowOps" => tcp.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

private def withPairRows (pair : Pair) (rows : C) : Pair :=
  { pair with first := { pair.first with rows } }

private theorem pair_prepare_rows (law : Machines.Storage.RowsLawful rowOps)
    {pair next : Pair} {other : C} {now : U64}
    {offer : Option (layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))}
    (same : RowsAgree rowOps pair.first.rows other)
    (run : (transportsTakes tcp udp).LayerInst.prepare pair now = ok (offer, next)) :
    ∃ written, (transportsTakes tcp udp).LayerInst.prepare (withPairRows pair other) now =
      ok (offer, withPairRows next written) ∧ RowsAgree rowOps next.first.rows written := by
  unfold transportsTakes at run ⊢
  dsimp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
    layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable] at run ⊢
  unfold layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.prepare at run ⊢
  cases turn : pair.turn
  · simp only [turn, withPairRows, Std.bind_ok, uncurry_apply_pair, ↓reduceIte] at run ⊢
    obtain ⟨⟨chosen, nextTcp⟩, selected, run⟩ := Library.bind_ok_inv run
    obtain ⟨written, selectedOther, agrees⟩ := tcp_prepare_rows law same selected
    rw [selectedOther, Std.bind_ok, uncurry_apply_pair]
    cases chosen with
    | some header =>
      cases Library.ok_inj run
      exact ⟨written, rfl, agrees⟩
    | none =>
      obtain ⟨⟨chosenUdp, nextUdp⟩, choseUdp, run⟩ := Library.bind_ok_inv run
      rw [choseUdp, Std.bind_ok, uncurry_apply_pair]
      cases chosenUdp <;> cases Library.ok_inj run <;> exact ⟨written, rfl, agrees⟩
  · simp only [turn, withPairRows, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true,
      ↓reduceIte] at run ⊢
    obtain ⟨⟨chosen, nextUdp⟩, choseUdp, run⟩ := Library.bind_ok_inv run
    rw [choseUdp, Std.bind_ok, uncurry_apply_pair]
    cases chosen with
    | some header =>
      cases Library.ok_inj run
      exact ⟨other, rfl, same⟩
    | none =>
      obtain ⟨⟨chosenTcp, nextTcp⟩, selected, run⟩ := Library.bind_ok_inv run
      obtain ⟨written, selectedOther, agrees⟩ := tcp_prepare_rows law same selected
      rw [selectedOther, Std.bind_ok, uncurry_apply_pair]
      cases chosenTcp <;> cases Library.ok_inj run <;> exact ⟨written, rfl, agrees⟩

private theorem pair_emit_rows (law : Machines.Storage.RowsLawful rowOps)
    {pair next : Pair} {other : C} {now : U64} {out bytes : Slice U8}
    (same : RowsAgree rowOps pair.first.rows other)
    (run : (transportsTakes tcp udp).LayerInst.emit pair now out = ok (next, bytes)) :
    ∃ written, (transportsTakes tcp udp).LayerInst.emit (withPairRows pair other) now out =
      ok (withPairRows next written, bytes) ∧ RowsAgree rowOps next.first.rows written := by
  unfold transportsTakes at run ⊢
  dsimp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
    layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable] at run ⊢
  unfold layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.emit at run ⊢
  cases turn : pair.turn
  · simp only [turn, withPairRows, Std.bind_ok, ↓reduceIte] at run ⊢
    obtain ⟨⟨written, wire⟩, emit, run⟩ := Library.bind_ok_inv run
    obtain ⟨otherWritten, emitted, agrees⟩ := tcp_emit_rows law same emit
    cases Library.ok_inj run
    exact ⟨otherWritten, by rw [emitted, Std.bind_ok, uncurry_apply_pair], agrees⟩
  · simp only [turn, withPairRows, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at run ⊢
    obtain ⟨⟨written, wire⟩, emit, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact ⟨other, by rw [emit, Std.bind_ok, uncurry_apply_pair], same⟩

/-- Prepare the transport pair with the TCP rows used by the joined view. -/
theorem transport_prepare_rows (law : Machines.Storage.RowsLawful rowOps)
    {before staged : Joined R MB T U B G C O M P D A} {other : C} {tick : U64}
    {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (same : RowsAgree rowOps before.upper.first.rows other)
    (prepared : (transportsTakes tcp udp).LayerInst.prepare before.upper tick = ok (some unit, staged.upper)) :
    ∃ written, (transportsTakes tcp udp).LayerInst.prepare (withTcpRows before other).upper tick =
      ok (some unit, (withTcpRows staged written).upper) ∧ RowsAgree rowOps staged.upper.first.rows written :=
  pair_prepare_rows law same prepared

/-- Rebase a native transport reservation on the joined TCP rows. The
network header, granted length and pending request stay the same. -/
theorem scheduled_upper_reservation_by_rows (law : Machines.Storage.RowsLawful rowOps)
    {before after : Joined R MB T U B G C O M P D A} {other : C} {tick : U64} {total : Usize}
    {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {outer : layer.Header fictionet_interface_frames.Device}
    (same : RowsAgree rowOps before.upper.first.rows other)
    (prepared : (transportsTakes tcp udp).LayerInst.prepare before.upper tick = ok (some unit, after.upper))
    (header : (networkTakes R MB).LayerInst.header before.lower unit.requested = ok (.Now outer, after.lower))
    (added : outer.len + unit.len = ok total)
    (pending : after.pending = .Upper outer.len unit.requested total) :
    ∃ rows,
      Machines.Calls.scheduledUpperReserve (networkTakes R MB).LayerInst (transportsTakes tcp udp).LayerInst
        (withTcpRows before other) tick =
          ok (some (withTcpRows after rows, if total < outer.least then outer.least else total)) ∧
      RowsAgree rowOps after.upper.first.rows rows := by
  obtain ⟨rows, preparedRows, agrees⟩ := transport_prepare_rows law same prepared
  have reserved := Machines.Calls.scheduledUpperReserve.of_parts preparedRows
    (show (networkTakes R MB).LayerInst.header (withTcpRows before other).lower unit.requested =
      ok (.Now outer, after.lower) from header) added
  have rebased : (⟨after.lower, (withTcpRows after rows).upper, .Upper outer.len unit.requested total⟩ :
      Joined R MB T U B G C O M P D A) = withTcpRows after rows := by
    cases after
    cases pending
    rfl
  rw [rebased] at reserved
  exact ⟨rows, reserved, agrees⟩

private theorem pair_deferred_rows (law : Machines.Storage.RowsLawful rowOps)
    {pair next : Pair} {other : C} {now : U64}
    (same : RowsAgree rowOps pair.first.rows other) (run : (transportsTakes tcp udp).LayerInst.deferred pair now = ok next) :
    ∃ written, (transportsTakes tcp udp).LayerInst.deferred (withPairRows pair other) now = ok (withPairRows next written) ∧
      RowsAgree rowOps next.first.rows written := by
  unfold transportsTakes at run ⊢
  dsimp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
    layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable] at run ⊢
  unfold layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.deferred at run ⊢
  cases turn : pair.turn
  · simp only [turn, withPairRows, Std.bind_ok, ↓reduceIte] at run ⊢
    obtain ⟨written, ran, run⟩ := Library.bind_ok_inv run
    obtain ⟨otherWritten, ranOther, agrees⟩ := tcp_deferred_rows law same ran
    cases Library.ok_inj run
    exact ⟨otherWritten, by rw [ranOther, Std.bind_ok], agrees⟩
  · simp only [turn, withPairRows, Std.bind_ok, ↓reduceIte, Bool.false_eq_true] at run ⊢
    obtain ⟨written, ran, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact ⟨other, by rw [ran, Std.bind_ok], same⟩

private theorem pair_unsent_rows (law : Machines.Storage.RowsLawful rowOps)
    {pair next : Pair} {other : C} {now : U64} {why : fictionet_interface_datagrams.SendRefusal}
    (same : RowsAgree rowOps pair.first.rows other) (run : (transportsTakes tcp udp).LayerInst.unsent pair now why = ok next) :
    ∃ written, (transportsTakes tcp udp).LayerInst.unsent (withPairRows pair other) now why = ok (withPairRows next written) ∧
      RowsAgree rowOps next.first.rows written := by
  unfold transportsTakes at run ⊢
  dsimp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
    layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable] at run ⊢
  unfold layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.unsent at run ⊢
  cases turn : pair.turn
  · simp only [turn, withPairRows, Std.bind_ok, ↓reduceIte] at run ⊢
    obtain ⟨written, ran, run⟩ := Library.bind_ok_inv run
    obtain ⟨otherWritten, ranOther, agrees⟩ := tcp_unsent_rows law same ran
    cases Library.ok_inj run
    exact ⟨otherWritten, by rw [ranOther, Std.bind_ok], agrees⟩
  · simp only [turn, withPairRows, Std.bind_ok, ↓reduceIte, Bool.false_eq_true] at run ⊢
    obtain ⟨written, ran, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact ⟨other, by rw [ran, Std.bind_ok], same⟩

private theorem pair_waiting_for_v6_rows (law : Machines.Storage.RowsLawful rowOps)
    {pair next : Pair} {other : C} {hop : U128}
    (same : RowsAgree rowOps pair.first.rows other) (run : (transportsTakes tcp udp).LayerInst.waiting_for_v6 pair hop = ok next) :
    ∃ written, (transportsTakes tcp udp).LayerInst.waiting_for_v6 (withPairRows pair other) hop = ok (withPairRows next written) ∧
      RowsAgree rowOps next.first.rows written := by
  unfold transportsTakes at run ⊢
  dsimp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
    layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable] at run ⊢
  unfold layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.waiting_for_v6 at run ⊢
  cases turn : pair.turn
  · simp only [turn, withPairRows] at run ⊢
    obtain ⟨written, ran, run⟩ := Library.bind_ok_inv run
    obtain ⟨otherWritten, ranOther, agrees⟩ := tcp_waiting_for_v6_rows law same ran
    cases Library.ok_inj run
    exact ⟨otherWritten, by rw [ranOther, Std.bind_ok], agrees⟩
  · simp only [turn, withPairRows] at run ⊢
    obtain ⟨written, ran, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact ⟨other, by rw [ran, Std.bind_ok], same⟩

local notation "JoinedState" => Joined R MB T U B G C O M P D A

local notation "Request" => fictionet_interface_datagrams.IpSend U32 Unit
local notation "MediumLayer" => layer.Layer (Network R MB) Request fictionet_interface_frames.Device
  fictionet_interface_datagrams.SendRefusal

private theorem emit_through_rows (law : Machines.Storage.RowsLawful rowOps)
    (network : MediumLayer) {lower lower' : Network R MB} {upper upper' : Pair}
    {pending pending' : layer.Pending Request} {other : C} {now : U64} {out bytes : Slice U8}
    (same : RowsAgree rowOps upper.first.rows other)
    (run : layer.emit_through network (transportsTakes tcp udp).LayerInst lower upper pending now out =
      ok (lower', upper', pending', bytes)) :
    ∃ written, layer.emit_through network (transportsTakes tcp udp).LayerInst
      lower (withPairRows upper other) pending now out =
      ok (lower', withPairRows upper' written, pending', bytes) ∧ RowsAgree rowOps upper'.first.rows written := by
  unfold layer.emit_through at run ⊢
  cases pending with
  | Nothing =>
    cases Library.ok_inj run
    exact ⟨other, rfl, same⟩
  | Lower =>
    obtain ⟨⟨lower, wire⟩, emitted, run⟩ := Library.bind_ok_inv run
    simp only [emitted, layer.Layer.lower_progress.default, Std.bind_ok, uncurry_apply_pair]
    simp only [layer.Layer.lower_progress.default, Std.bind_ok, uncurry_apply_pair] at run
    cases Library.ok_inj run
    exact ⟨other, rfl, same⟩
  | Upper off request stop =>
    dsimp only
    obtain ⟨⟨loan, put⟩, borrowed, run⟩ := Library.bind_ok_inv run
    rw [borrowed, Std.bind_ok, uncurry_apply_pair]
    simp only [uncurry_apply_pair] at run
    obtain ⟨⟨upper, sent⟩, emitted, run⟩ := Library.bind_ok_inv run
    obtain ⟨written, emittedOther, sameUpper⟩ := pair_emit_rows law same emitted
    unfold transportsTakes at emittedOther
    dsimp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
      layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable] at emittedOther
    rw [emittedOther, Std.bind_ok, uncurry_apply_pair]
    simp only [uncurry_apply_pair] at run
    obtain ⟨⟨packet, back⟩, borrowedPacket, run⟩ := Library.bind_ok_inv run
    rw [borrowedPacket, Std.bind_ok, uncurry_apply_pair]
    simp only [uncurry_apply_pair] at run
    obtain ⟨⟨lower, wire⟩, wrapped, run⟩ := Library.bind_ok_inv run
    rw [wrapped, Std.bind_ok, uncurry_apply_pair]
    simp only [uncurry_apply_pair] at run
    by_cases pad : stop < (back wire).len
    · rw [ite_eq_left pad] at run ⊢
      obtain ⟨⟨tail, putTail⟩, borrowedTail, run⟩ := Library.bind_ok_inv run
      rw [borrowedTail, Std.bind_ok, uncurry_apply_pair]
      obtain ⟨_, padded, run⟩ := Library.bind_ok_inv run
      rw [padded, Std.bind_ok]
      cases Library.ok_inj run
      exact ⟨written, rfl, sameUpper⟩
    · rw [ite_eq_right pad] at run ⊢
      cases Library.ok_inj run
      exact ⟨written, rfl, sameUpper⟩

/-- The joined emit produces the same buffer, including network framing
and padding, while each run retains its transport table. -/
theorem iface_emit_rows (law : Machines.Storage.RowsLawful rowOps)
    {joined next : JoinedState} {other : C} {now : U64} {out bytes : Slice U8}
    (same : RowsAgree rowOps joined.upper.first.rows other)
    (run : ifaceEmit tcp udp R MB joined now out = ok (next, bytes)) :
    ∃ written, ifaceEmit tcp udp R MB (withTcpRows joined other) now out =
      ok (withTcpRows next written, bytes) ∧ RowsAgree rowOps next.upper.first.rows written := by
  unfold ifaceEmit layer.Chain.Insts.Fictionet_coreLayerLayer.emit at run ⊢
  obtain ⟨⟨lower, upper, pending, wire⟩, emitted, run⟩ := Library.bind_ok_inv run
  obtain ⟨written, emittedOther, agrees⟩ := emit_through_rows law _ same emitted
  cases Library.ok_inj run
  exact ⟨written, by erw [emittedOther, Std.bind_ok, uncurry_apply_pair]; rfl, agrees⟩

private def pairMark (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
    (udp : fictionet_layer_udp.memory.Memory U M P D A) (pair : Pair) (token : Option U128) : Result Pair :=
  match token with
  | none => ok pair
  | some hop => (transportsTakes tcp udp).LayerInst.waiting_for_v6 pair hop

private theorem pair_resolution_rows (law : Machines.Storage.RowsLawful rowOps)
    {pair next : Pair} {other : C} {token : Option U128}
    (same : RowsAgree rowOps pair.first.rows other) (run : pairMark tcp udp pair token = ok next) :
    ∃ written, pairMark tcp udp (withPairRows pair other) token = ok (withPairRows next written) ∧
      RowsAgree rowOps next.first.rows written := by
  cases token with
  | none =>
    cases Library.ok_inj run
    exact ⟨other, rfl, same⟩
  | some hop => exact pair_waiting_for_v6_rows law same run

/-- Retry preserves the component writebacks when replayed with the joined
TCP table, including any resolution token recorded by the waiting transport. -/
theorem scheduled_upper_retry_by_rows (law : Machines.Storage.RowsLawful rowOps)
    {before after : JoinedState} {other : C} {tick : U64}
    (same : RowsAgree rowOps before.upper.first.rows other)
    (run : Machines.Calls.scheduledUpperRetry (networkTakes R MB).LayerInst
      (transportsTakes tcp udp).LayerInst before tick = ok (some after)) :
    ∃ rows, Machines.Calls.scheduledUpperRetry (networkTakes R MB).LayerInst
        (transportsTakes tcp udp).LayerInst (withTcpRows before other) tick =
      ok (some (withTcpRows after rows)) ∧ RowsAgree rowOps after.upper.first.rows rows := by
  unfold Machines.Calls.scheduledUpperRetry at run
  obtain ⟨⟨offer, upper⟩, prepared, run⟩ := Library.bind_ok_inv run
  obtain ⟨preparedRows, preparedOther, agrees⟩ := pair_prepare_rows law same prepared
  cases offer with
  | none => cases Library.ok_inj run
  | some unit =>
    simp only [uncurry_apply_pair] at run
    obtain ⟨⟨resolved, lower⟩, header, run⟩ := Library.bind_ok_inv run
    cases resolved with
    | Now _ => cases Library.ok_inj run
    | Never why =>
      simp only [uncurry_apply_pair] at run
      obtain ⟨written, unsent, run⟩ := Library.bind_ok_inv run
      obtain ⟨rows, unsentOther, kept⟩ := pair_unsent_rows law agrees unsent
      cases Library.ok_inj run
      exact ⟨rows, Machines.Calls.scheduledUpperRetry.of_refusal preparedOther header unsentOther, kept⟩
    | Later =>
      simp only [uncurry_apply_pair] at run
      obtain ⟨wanted, want, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨token, lowerWritten⟩, resolving, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain ⟨waiting, wait, run⟩ := Library.bind_ok_inv run
      obtain ⟨waitingRows, waitOther, waitingAgrees⟩ := pair_resolution_rows law agrees wait
      obtain ⟨written, deferred, run⟩ := Library.bind_ok_inv run
      obtain ⟨rows, deferredOther, kept⟩ := pair_deferred_rows law waitingAgrees deferred
      cases Library.ok_inj run
      exact ⟨rows, Machines.Calls.scheduledUpperRetry.of_deferral
        preparedOther header want resolving waitOther deferredOther, kept⟩

private theorem prepare_through_rows (law : Machines.Storage.RowsLawful rowOps)
    (network : MediumLayer) {lower lower' : Network R MB} {upper upper' : Pair}
    {pending pending' : layer.Pending Request} {other : C} {now : U64}
    {offer : Option (layer.Header fictionet_interface_frames.Device)}
    (same : RowsAgree rowOps upper.first.rows other)
    (run : layer.prepare_through network (transportsTakes tcp udp).LayerInst lower upper pending now =
      ok (offer, lower', upper', pending')) :
    ∃ written, layer.prepare_through network (transportsTakes tcp udp).LayerInst
      lower (withPairRows upper other) pending now =
      ok (offer, lower', withPairRows upper' written, pending') ∧ RowsAgree rowOps upper'.first.rows written := by
  unfold layer.prepare_through at run ⊢
  obtain ⟨⟨lowerOffer, lower⟩, prepared, run⟩ := Library.bind_ok_inv run
  rw [prepared, Std.bind_ok, uncurry_apply_pair]
  cases lowerOffer with
  | some header =>
    simp only [uncurry_apply_pair] at run
    cases Library.ok_inj run
    exact ⟨other, rfl, same⟩
  | none =>
    simp only [uncurry_apply_pair] at run
    obtain ⟨⟨upperOffer, upper⟩, chose, run⟩ := Library.bind_ok_inv run
    obtain ⟨upperRows, choseOther, sameUpper⟩ := pair_prepare_rows law same chose
    erw [choseOther, Std.bind_ok, uncurry_apply_pair]
    cases upperOffer with
    | none =>
      simp only [uncurry_apply_pair] at run
      cases Library.ok_inj run
      exact ⟨upperRows, rfl, sameUpper⟩
    | some unit =>
      dsimp only
      simp only [uncurry_apply_pair] at run
      obtain ⟨⟨answer, headed⟩, header, run⟩ := Library.bind_ok_inv run
      rw [header, Std.bind_ok, uncurry_apply_pair]
      cases answer with
      | Now outer =>
        try dsimp only
        simp only [uncurry_apply_pair] at run
        obtain ⟨extent, added, run⟩ := Library.bind_ok_inv run
        rw [added, Std.bind_ok]
        by_cases padded : extent < outer.least
        · simp only [padded, ↓reduceIte] at run ⊢
          cases Library.ok_inj run
          exact ⟨upperRows, rfl, sameUpper⟩
        · simp only [padded, ↓reduceIte] at run ⊢
          cases Library.ok_inj run
          exact ⟨upperRows, rfl, sameUpper⟩
      | Never why =>
        try dsimp only
        simp only [uncurry_apply_pair] at run
        obtain ⟨refused, refusedCall, run⟩ := Library.bind_ok_inv run
        obtain ⟨written, refusedOther, agrees⟩ := pair_unsent_rows law sameUpper refusedCall
        unfold transportsTakes at refusedOther
        dsimp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
          layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable] at refusedOther
        rw [refusedOther, Std.bind_ok]
        obtain ⟨⟨_, _, _⟩, lowerCall, run⟩ := Library.bind_ok_inv run
        rw [lowerCall, Std.bind_ok, uncurry_apply_pair]
        simp only [uncurry_apply_pair] at run
        cases Library.ok_inj run
        exact ⟨written, rfl, agrees⟩
      | Later =>
        try dsimp only
        simp only [uncurry_apply_pair] at run
        obtain ⟨⟨retry, requested⟩, wanted, run⟩ := Library.bind_ok_inv run
        rw [wanted, Std.bind_ok, uncurry_apply_pair]
        obtain ⟨⟨token, resolving⟩, resolution, run⟩ := Library.bind_ok_inv run
        rw [resolution, Std.bind_ok, uncurry_apply_pair]
        obtain ⟨waiting, wait, run⟩ := Library.bind_ok_inv run
        obtain ⟨waitingRows, pairedWait, sameWait⟩ := pair_resolution_rows law sameUpper wait
        change ∃ written, Std.bind (pairMark tcp udp (withPairRows upper upperRows) token) _ = _ ∧ _
        rw [pairedWait, Std.bind_ok]
        obtain ⟨⟨lowerOffer, lower, pending⟩, lowerCall, run⟩ := Library.bind_ok_inv run
        rw [lowerCall, Std.bind_ok, uncurry_apply_pair]
        let finish (pair : Pair) : Result (_ × _ × Pair × _) := do
          let deferred ← (transportsTakes tcp udp).LayerInst.deferred pair now
          ok (lowerOffer, lower, deferred, pending)
        have complete (run : finish waiting = ok (offer, lower', upper', pending')) :
            ∃ written, finish (withPairRows waiting waitingRows) =
              ok (offer, lower', withPairRows upper' written, pending') ∧
              RowsAgree rowOps upper'.first.rows written := by
          unfold finish at run ⊢
          obtain ⟨deferred, defer, run⟩ := Library.bind_ok_inv run
          obtain ⟨written, deferOther, agrees⟩ := pair_deferred_rows law sameWait defer
          cases Library.ok_inj run
          exact ⟨written, by rw [deferOther, Std.bind_ok], agrees⟩
        simp only [uncurry_apply_pair] at run
        cases retry with
        | none => exact complete run
        | some retry =>
          cases retry with
          | At _ => exact complete run
          | OnLowerProgress =>
            cases lowerOffer with
            | some _ => exact complete run
            | none =>
              obtain ⟨wake, wakes, run⟩ := Library.bind_ok_inv run
              dsimp only
              simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte, uncurry_apply_pair]
              rw [wakes, Std.bind_ok]
              by_cases later : wake > now
              · rw [ite_eq_left later] at run ⊢
                by_cases finite : (wake != core.num.U64.MAX) = true
                · rw [ite_eq_left finite] at run ⊢
                  exact complete run
                · rw [ite_eq_right finite] at run ⊢
                  exact complete run
              · rw [ite_eq_right later] at run ⊢
                exact complete run

/-- The full joined prepare keeps the network result and reservation,
and couples each actual TCP writeback through the selected transport. -/
theorem iface_prepare_rows (law : Machines.Storage.RowsLawful rowOps)
    {joined next : JoinedState} {other : C} {now : U64}
    {offer : Option (layer.Header fictionet_interface_frames.Device)}
    (same : RowsAgree rowOps joined.upper.first.rows other)
    (run : ifacePrepare tcp udp R MB joined now = ok (offer, next)) :
    ∃ written, ifacePrepare tcp udp R MB (withTcpRows joined other) now =
      ok (offer, withTcpRows next written) ∧ RowsAgree rowOps next.upper.first.rows written := by
  unfold ifacePrepare layer.Chain.Insts.Fictionet_coreLayerLayer.prepare at run ⊢
  obtain ⟨⟨unit, lower, upper, pending⟩, prepared, run⟩ := Library.bind_ok_inv run
  obtain ⟨written, preparedOther, agrees⟩ := prepare_through_rows law _ same prepared
  cases Library.ok_inj run
  exact ⟨written, by erw [preparedOther, Std.bind_ok, uncurry_apply_pair]; rfl, agrees⟩

#print axioms iface_prepare_rows
#print axioms iface_emit_rows
#print axioms scheduled_upper_reservation_by_rows
#print axioms scheduled_upper_retry_by_rows

section TurnReplay

variable {Dev TE UE : Type}
variable {driver : device.Device Dev} {timestamp : time.Instant}
variable {tcpMem : sockets.TcpMemory T TE B G C O} {udpMem : sockets.UdpMemory U UE M P D A}

local notation "Sockets" => sockets.SocketSet T U TE B G C O UE M P D A
local notation "TcpMem" => tcpMem.fictionet_layer_tcpmemoryMemoryInst
local notation "UdpMem" => udpMem.fictionet_layer_udpmemoryMemoryInst
local notation "opsRows" => tcpMem.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- Replay a matched transport step using the actual joined table. The
native before/after sockets, frame, and device writebacks are shared. -/
theorem TransportStep.replayRows
    {s s' : iface.InterfaceOf R MB} {dev dev' : Dev}
    {set set' : Sockets} {control control' : Control} {joined joined' : JoinedState}
    {went : iface.Went} {frames : List (FrameOp Dev)} {other : C}
    (law : Machines.Storage.RowsLawful opsRows)
    (step : TurnStepJoined driver tcpMem udpMem timestamp s dev set control joined went frames
      s' dev' set' control' joined')
    (same : RowsAgree opsRows joined.upper.first.rows other) :
    ∃ written, TurnStepJoinedByRows driver tcpMem udpMem timestamp s dev set control
      (withTcpRows joined other) went frames s' dev' set' control' (withTcpRows joined' written) ∧
      RowsAgree opsRows joined'.upper.first.rows written := by
  cases step with
  | sent pre prepare mid clock transmit size emit send post clear =>
    obtain ⟨staged, prepared, sameStaged⟩ := iface_prepare_rows law same prepare
    obtain ⟨written, emitted, sameWritten⟩ := iface_emit_rows law sameStaged emit
    exact ⟨written, .sent (pre.byRows.writeTcpRows same) prepared
      (mid.byRows.writeTcpRows sameStaged) clock transmit size emitted send
      (post.byRows.writeTcpRows sameWritten) clear, sameWritten⟩
  | fullNone pre prepare transmit device post pending =>
    obtain ⟨written, prepared, sameWritten⟩ := iface_prepare_rows law same prepare
    exact ⟨written, .fullNone (pre.byRows.writeTcpRows same) prepared transmit device
      (post.byRows.writeTcpRows sameWritten) pending, sameWritten⟩
  | fullShort pre prepare transmit short device post pending =>
    obtain ⟨written, prepared, sameWritten⟩ := iface_prepare_rows law same prepare
    exact ⟨written, .fullShort (pre.byRows.writeTcpRows same) prepared transmit short device
      (post.byRows.writeTcpRows sameWritten) pending, sameWritten⟩
  | retry pre prepare post lower upper pending clear =>
    obtain ⟨written, prepared, sameWritten⟩ := iface_prepare_rows law same prepare
    have sameRetry := sameWritten
    rw [upper] at sameRetry
    exact ⟨written, .retry (pre.byRows.writeTcpRows same) prepared
      (post.byRows.writeTcpRows sameRetry) lower
      (congrArg (fun pair : Pair => withPairRows pair written) upper) pending clear, sameRetry⟩
  | nothingJoined pre prepare post clear =>
    obtain ⟨written, prepared, sameWritten⟩ := iface_prepare_rows law same prepare
    exact ⟨written, .nothingJoined (pre.byRows.writeTcpRows same) prepared
      (post.byRows.writeTcpRows sameWritten) clear, sameWritten⟩
  | nothingHalf pre idle post =>
    have nativeRows : joined.upper.first.rows = set.tcp.host.rows :=
      congrArg (fun state : JoinedState => state.upper.first.rows) pre
    have fromNative : RowsAgree opsRows set.tcp.host.rows other := nativeRows ▸ same
    have forPost : ∃ written, RowsAgree opsRows set'.tcp.host.rows written := by
      rcases idle with tcpIdle | udpIdle
      · obtain ⟨written, _, agrees⟩ := tcp_prepare_rows law fromNative tcpIdle.1
        exact ⟨written, agrees⟩
      · exact ⟨other, udpIdle.2.symm ▸ fromNative⟩
    obtain ⟨written, sameWritten⟩ := forPost
    have afterRows : joined'.upper.first.rows = set'.tcp.host.rows :=
      congrArg (fun state : JoinedState => state.upper.first.rows) post
    have agrees : RowsAgree opsRows joined'.upper.first.rows written := afterRows.symm ▸ sameWritten
    exact ⟨written, .nothingHalf (pre.byRows.writeTcpRows same) idle
      (post.byRows.writeTcpRows agrees), agrees⟩

#print axioms TransportStep.replayRows

/-- Replay the native TCP iterations with the joined table, preserving
the order and contents of the device calls. -/
theorem TcpTransportTrace.replayRows {isIp eligible sent finished : Bool}
    {s s' : iface.InterfaceOf R MB} {dev dev' : Dev}
    {set set' : Sockets} {control control' : Control} {joined joined' : JoinedState}
    {went : iface.Went} {frames : List (FrameOp Dev)}
    (law : Machines.Storage.RowsLawful opsRows)
    (trace : TcpTurnTrace isIp driver tcpMem udpMem timestamp eligible s dev set control joined sent
      s' dev' set' control' joined' finished went frames) :
    ∀ {other}, RowsAgree opsRows joined.upper.first.rows other →
      ∃ written, TcpTurnTraceByRows isIp driver tcpMem udpMem timestamp eligible s dev set control
        (withTcpRows joined other) sent s' dev' set' control' (withTcpRows joined' written)
        finished went frames ∧ RowsAgree opsRows joined'.upper.first.rows written := by
  induction trace with
  | stop stops ran step =>
    intro other same
    obtain ⟨written, lifted, agrees⟩ := step.replayRows law same
    exact ⟨written, .stop stops ran lifted, agrees⟩
  | sentIdle ran step wake nonzero future =>
    intro other same
    obtain ⟨written, lifted, agrees⟩ := step.replayRows law same
    exact ⟨written, .sentIdle ran lifted wake nonzero future, agrees⟩
  | sentYieldWake ran step wake nonzero due yield =>
    intro other same
    obtain ⟨written, lifted, agrees⟩ := step.replayRows law same
    exact ⟨written, .sentYieldWake ran lifted wake nonzero due yield, agrees⟩
  | sentMoreWake ran step wake nonzero due keep _ ih =>
    intro other same
    obtain ⟨written, lifted, agrees⟩ := step.replayRows law same
    obtain ⟨final, tail, agreesOut⟩ := ih agrees
    exact ⟨final, .sentMoreWake ran lifted wake nonzero due keep tail, agreesOut⟩
  | sentYield ran step wake yield =>
    intro other same
    obtain ⟨written, lifted, agrees⟩ := step.replayRows law same
    exact ⟨written, .sentYield ran lifted wake yield, agrees⟩
  | sentMore ran step wake keep _ ih =>
    intro other same
    obtain ⟨written, lifted, agrees⟩ := step.replayRows law same
    obtain ⟨final, tail, agreesOut⟩ := ih agrees
    exact ⟨final, .sentMore ran lifted wake keep tail, agreesOut⟩

#print axioms TcpTransportTrace.replayRows

/-- Replay the native UDP iterations with the joined table, preserving
the order and contents of the device calls. -/
theorem UdpTransportTrace.replayRows {isIp eligible sent finished : Bool}
    {s s' : iface.InterfaceOf R MB} {dev dev' : Dev}
    {set set' : Sockets} {control control' : Control} {joined joined' : JoinedState}
    {went : iface.Went} {frames : List (FrameOp Dev)}
    (law : Machines.Storage.RowsLawful opsRows)
    (trace : UdpTurnTrace isIp driver tcpMem udpMem timestamp eligible s dev set control joined sent
      s' dev' set' control' joined' finished went frames) :
    ∀ {other}, RowsAgree opsRows joined.upper.first.rows other →
      ∃ written, UdpTurnTraceByRows isIp driver tcpMem udpMem timestamp eligible s dev set control
        (withTcpRows joined other) sent s' dev' set' control' (withTcpRows joined' written)
        finished went frames ∧ RowsAgree opsRows joined'.upper.first.rows written := by
  induction trace with
  | stop stops ran step =>
    intro other same
    obtain ⟨written, lifted, agrees⟩ := step.replayRows law same
    exact ⟨written, .stop stops ran lifted, agrees⟩
  | sentYield ran step yield =>
    intro other same
    obtain ⟨written, lifted, agrees⟩ := step.replayRows law same
    exact ⟨written, .sentYield ran lifted yield, agrees⟩
  | sentMore ran step keep _ ih =>
    intro other same
    obtain ⟨written, lifted, agrees⟩ := step.replayRows law same
    obtain ⟨final, tail, agreesOut⟩ := ih agrees
    exact ⟨final, .sentMore ran lifted keep tail, agreesOut⟩

#print axioms UdpTransportTrace.replayRows

end TurnReplay

end StackGlue.Poll
